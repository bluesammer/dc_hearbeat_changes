#!/usr/bin/env python
# coding: utf-8

# In[1]:


# dynacare_all_in_one_push.py
# Single script:
# - Scrape Dynacare locations
# - Maintain baseline snapshots
# - Compute diffs (added, removed, changed)
# - Track province totals deltas
# - Build RSS when events exist, optional empty RSS on quiet runs
# - Discord daily always, Discord changes only on events
# - Email via Resend, optional
# - Push to Lovable feed only when events exist (added, removed, changed, province deltas)
#
# Railway env vars to set (no secrets in code)
#http://Dynacare%20locations/DC_Locations_V9_railway.ipynb
#
# Feed push
# - DYN_FEED_POST_URL = https://tcgdugdhwtbyeygdqdob.supabase.co/functions/v1/feed
# - DYN_FEED_API_KEY  = your x-api-key value expected by your Supabase function
# - DYN_FEED_DRY_RUN  = 1 to skip POST
#
# Discord
# - DISCORD_WEBHOOK_URL_DAILY
# - DISCORD_WEBHOOK_URL_CHANGES

# Resend
# - RESEND_API_KEY
# - RESEND_FROM
# - RESEND_TO_DAILY
# - RESEND_TO_CHANGES

import hashlib
import json
import os
import re
import sys
import unicodedata
from dataclasses import dataclass, asdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Tuple
from xml.sax.saxutils import escape

import requests
from bs4 import BeautifulSoup


FORCE_NEW_BASELINE = False
WRITE_EMPTY_FEED_WHEN_NO_CHANGES = True

EMAIL_ENABLED = True
EMAIL_SEND_DAILY = False
EMAIL_SEND_CHANGES = True
FORCE_RESEND_CHANGE_EMAIL = False
FORCE_TEST_EMAIL = False

DISCORD_WEBHOOK_URL_DAILY = os.getenv("DISCORD_WEBHOOK_URL_DAILY", "").strip()
DISCORD_WEBHOOK_URL_CHANGES = os.getenv("DISCORD_WEBHOOK_URL_CHANGES", "").strip()

RESEND_API_KEY = os.getenv("RESEND_API_KEY", "").strip()
RESEND_FROM = os.getenv("RESEND_FROM", "").strip()
RESEND_TO_DAILY = os.getenv("RESEND_TO_DAILY", "").strip()
RESEND_TO_CHANGES = os.getenv("RESEND_TO_CHANGES", "").strip()

DYN_FEED_POST_URL = (
    os.getenv("FEED_PUSH_TARGET", "").strip()
    or os.getenv("DYN_FEED_POST_URL", "").strip()
    or "https://tcgdugdhwtbyeygdqdob.supabase.co/functions/v1/feed_dc_changes"
)

DYN_FEED_API_KEY = os.getenv("DYN_FEED_API_KEY", "").strip()
DYN_FEED_DRY_RUN = os.getenv("DYN_FEED_DRY_RUN", "0").strip() == "1"

URL = "https://www.dynacare.ca/find-a-location.aspx"

DATA_DIR = Path("dynacare_watch")
DATA_DIR.mkdir(parents=True, exist_ok=True)

SNAPSHOT_PATH = DATA_DIR / "latest_locations.json"
SUMMARY_PATH = DATA_DIR / "latest_summary.json"
PROVINCE_SNAPSHOT_PATH = DATA_DIR / "last_province_counts.json"
HISTORY_DIR = DATA_DIR / "history"
HISTORY_DIR.mkdir(parents=True, exist_ok=True)

OUT_RSS_PATH = DATA_DIR / "dynacare_locations.rss"
EMAIL_STATE_PATH = DATA_DIR / "last_email_event.json"

FEED_TITLE = "Dynacare locations"
FEED_LINK = URL
FEED_DESC = "Alerts for new, removed, changed locations, plus province totals deltas."
VERSION = "2026-01-28 dynacare all-in-one + lovable push v1"


@dataclass(frozen=True)
class Location:
    key: str
    title: str
    street: str
    city: str
    province: str
    postal: str
    phone: str
    lat: str
    lng: str
    store_num: str
    details_path: str


def clean_text(s: str) -> str:
    return re.sub(r"\s+", " ", (s or "").strip())


def strip_accents(s: str) -> str:
    return "".join(
        c for c in unicodedata.normalize("NFKD", s)
        if unicodedata.category(c) != "Mn"
    )


def normalize_city(city: str) -> str:
    city = clean_text(city)
    city = city.replace("(QC),", "(QC)")
    city = city.replace("(QC) ,", "(QC)")
    city = re.sub(r"\s+", " ", city).strip()
    return city


def normalize_province(prov: str) -> str:
    prov = clean_text(prov).upper()
    prov = re.sub(r"[^A-Z]", "", prov)
    return prov


def normalize_postal(postal: str) -> str:
    postal = clean_text(postal).upper()
    postal = postal.replace(" ", "")
    if len(postal) == 6:
        postal = f"{postal[:3]} {postal[3:]}"
    return postal


def safe_select_text(node, selector: str) -> str:
    el = node.select_one(selector)
    return clean_text(el.get_text(" ", strip=True)) if el else ""


def extract_store_num(node) -> str:
    el = node.select_one("span.storeNum")
    return clean_text(el.get_text(strip=True)) if el else ""


def extract_details_path(node) -> str:
    a = node.select_one("div.viewDetails a[href]")
    return clean_text(a["href"]) if a and a.has_attr("href") else ""


def derive_city_province(city_line: str) -> Tuple[str, str]:
    city_line = clean_text(city_line)
    parts = [p.strip() for p in city_line.split(",") if p.strip()]

    if len(parts) >= 2:
        city = parts[0]
        prov = parts[1]
        return city, prov

    m = re.search(r"\((..)\)", city_line)
    if m:
        prov = m.group(1)
        city = re.sub(r"\s*\(..\)\s*", "", city_line).strip()
        return city + " (QC)", prov

    return city_line, ""


def build_key(title: str, street: str, postal: str, store_num: str) -> str:
    if store_num:
        return f"store:{store_num}"
    base = "|".join(
        [clean_text(title).lower(), clean_text(street).lower(), clean_text(postal).lower()]
    )
    base = re.sub(r"\s+", " ", base).strip()
    return f"addr:{base}"


def fetch_html(url: str, timeout_sec: int = 30) -> str:
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) DynacareLocationWatcher/2.2",
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    }
    r = requests.get(url, headers=headers, timeout=timeout_sec)
    r.raise_for_status()
    return r.text


def parse_locations(html: str) -> List[Location]:
    soup = BeautifulSoup(html, "html.parser")
    items = soup.select("div.falDetailsItem")

    locs: List[Location] = []
    for item in items:
        lat = clean_text(item.get("data-lat", ""))
        lng = clean_text(item.get("data-lng", ""))

        title = safe_select_text(item, "div.falLocationTitle span.falListTitle")
        street = safe_select_text(item, "div.falStreet")
        city_line = safe_select_text(item, "div.falCity")
        postal = safe_select_text(item, "div.falPostalCode")
        phone = safe_select_text(item, "div.falPhone")

        city, province = derive_city_province(city_line)
        city = normalize_city(city)
        province = normalize_province(province)
        postal = normalize_postal(postal)

        store_num = extract_store_num(item)
        details_path = extract_details_path(item)

        key = build_key(title, street, postal, store_num)

        locs.append(
            Location(
                key=key,
                title=title,
                street=street,
                city=city,
                province=province,
                postal=postal,
                phone=phone,
                lat=lat,
                lng=lng,
                store_num=store_num,
                details_path=details_path,
            )
        )

    uniq: Dict[str, Location] = {}
    for loc in locs:
        uniq[loc.key] = loc
    return list(uniq.values())


def load_json(path: Path) -> dict:
    if path.exists() is False:
        return {}
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return {}


def save_json(path: Path, obj: dict) -> None:
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False), encoding="utf-8")


def save_snapshot(path: Path, locs: List[Location]) -> Dict[str, dict]:
    payload = {loc.key: asdict(loc) for loc in sorted(locs, key=lambda x: x.key)}
    save_json(path, payload)
    return payload


def diff_snapshots(old: Dict[str, dict], new: Dict[str, dict]):
    old_keys = set(old.keys())
    new_keys = set(new.keys())

    added = [new[k] for k in sorted(new_keys - old_keys)]
    removed = [old[k] for k in sorted(old_keys - new_keys)]

    changed = []
    for k in sorted(old_keys & new_keys):
        a = old[k]
        b = new[k]
        changes = {}
        for f in b.keys():
            if a.get(f, "") != b.get(f, ""):
                changes[f] = {"from": a.get(f, ""), "to": b.get(f, "")}
        if changes:
            changed.append(
                {
                    "key": k,
                    "title": b.get("title", ""),
                    "before": {
                        "street": a.get("street", ""),
                        "city": a.get("city", ""),
                        "province": a.get("province", ""),
                        "postal": a.get("postal", ""),
                    },
                    "after": {
                        "street": b.get("street", ""),
                        "city": b.get("city", ""),
                        "province": b.get("province", ""),
                        "postal": b.get("postal", ""),
                    },
                    "changes": changes,
                }
            )

    return added, removed, changed


def province_counts(snapshot: Dict[str, dict]) -> Dict[str, int]:
    counts: Dict[str, int] = {}
    for loc in snapshot.values():
        prov = clean_text(loc.get("province", "")).upper()
        if prov == "":
            prov = "NA"
        counts[prov] = counts.get(prov, 0) + 1
    return dict(sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])))


def diff_province_counts(old: dict, new: dict) -> list:
    changes = []
    keys = set(old.keys()) | set(new.keys())
    for prov in sorted(keys):
        before = int(old.get(prov, 0) or 0)
        after = int(new.get(prov, 0) or 0)
        if before != after:
            changes.append({"province": prov, "before": before, "after": after})
    return changes


def write_summary(snapshot: Dict[str, dict], added, removed, changed, baseline_run: bool) -> dict:
    summary = {
        "timestamp": datetime.now().isoformat(timespec="seconds"),
        "baseline_run": baseline_run,
        "total_locations": len(snapshot),
        "added_count": len(added),
        "removed_count": len(removed),
        "changed_count": len(changed),
        "added": [
            {
                "key": x.get("key"),
                "store_num": x.get("store_num"),
                "title": x.get("title"),
                "city": x.get("city"),
                "province": x.get("province"),
            }
            for x in added
        ],
        "removed": [
            {
                "key": x.get("key"),
                "store_num": x.get("store_num"),
                "title": x.get("title"),
                "city": x.get("city"),
                "province": x.get("province"),
            }
            for x in removed
        ],
        "changed": changed,
        "province_counts": province_counts(snapshot),
    }
    save_json(SUMMARY_PATH, summary)
    return summary


def rfc822(dt: datetime) -> str:
    return dt.astimezone(timezone.utc).strftime("%a, %d %b %Y %H:%M:%S GMT")


def rss_header(pub_date: str) -> list:
    xml = []
    xml.append('<?xml version="1.0" encoding="UTF-8"?>')
    xml.append('<rss version="2.0">')
    xml.append("<channel>")
    xml.append(f"<title>{escape(FEED_TITLE)}</title>")
    xml.append(f"<link>{escape(FEED_LINK)}</link>")
    xml.append(f"<description>{escape(FEED_DESC)}</description>")
    xml.append(f"<lastBuildDate>{escape(pub_date)}</lastBuildDate>")
    xml.append(f"<pubDate>{escape(pub_date)}</pubDate>")
    return xml


def rss_item(title: str, guid: str, pub_date: str, desc: str) -> list:
    xml = []
    xml.append("<item>")
    xml.append(f"<title>{escape(title)}</title>")
    xml.append(f"<link>{escape(FEED_LINK)}</link>")
    xml.append(f"<guid isPermaLink=\"false\">{escape(guid)}</guid>")
    xml.append(f"<pubDate>{escape(pub_date)}</pubDate>")
    xml.append(f"<description>{escape(desc)}</description>")
    xml.append("</item>")
    return xml


def addr_line(street: str, city: str, province: str, postal: str = "") -> str:
    street = clean_text(street)
    city = clean_text(city)
    province = clean_text(province)
    postal = clean_text(postal)

    parts = []
    if street:
        parts.append(street)

    cityprov = ", ".join([p for p in [city, province] if p])
    if cityprov:
        parts.append(cityprov)

    if postal:
        parts.append(postal)

    return ", ".join(parts).strip().strip(",")


def build_rss(summary: dict, locmap: dict) -> str:
    now = datetime.now(timezone.utc)
    pub_date = rfc822(now)
    ts = (summary.get("timestamp") or now.isoformat(timespec="seconds")).strip()

    added = summary.get("added", []) or []
    removed = summary.get("removed", []) or []
    changed = summary.get("changed", []) or []

    province_now = summary.get("province_counts", {}) or {}
    province_prev = load_json(PROVINCE_SNAPSHOT_PATH)
    province_changes = diff_province_counts(province_prev, province_now)

    items_xml = []

    if len(province_changes) > 0:
        lines = [f"PROVINCE CHANGE | {x['province']} | {x['before']} -> {x['after']}" for x in province_changes]
        items_xml += rss_item(
            title=f"Province totals changed: {len(province_changes)}",
            guid=f"prov-{ts}",
            pub_date=pub_date,
            desc="\n".join(lines),
        )

    if len(added) > 0:
        lines = []
        for x in added:
            k = clean_text(x.get("key", ""))
            full = locmap.get(k, {}) if k else {}
            title = clean_text(x.get("title", "")) or clean_text(full.get("title", ""))
            city = clean_text(x.get("city", "")) or clean_text(full.get("city", ""))
            prov = clean_text(x.get("province", "")) or clean_text(full.get("province", ""))
            store_num = clean_text(x.get("store_num", "")) or clean_text(full.get("store_num", ""))
            locid = store_num if store_num else k
            lines.append(f"NEW | {title} | {city}, {prov} | {locid}")
        items_xml += rss_item(
            title=f"New locations: {len(added)}",
            guid=f"new-{ts}",
            pub_date=pub_date,
            desc="\n".join(lines),
        )

    if len(removed) > 0:
        lines = []
        for x in removed:
            k = clean_text(x.get("key", ""))
            full = locmap.get(k, {}) if k else {}
            title = clean_text(x.get("title", "")) or clean_text(full.get("title", ""))
            street = clean_text(full.get("street", ""))
            city = clean_text(x.get("city", "")) or clean_text(full.get("city", ""))
            prov = clean_text(x.get("province", "")) or clean_text(full.get("province", ""))
            postal = clean_text(full.get("postal", ""))
            store_num = clean_text(x.get("store_num", "")) or clean_text(full.get("store_num", ""))
            locid = store_num if store_num else k
            lines.append(f"REMOVED | {title} | {addr_line(street, city, prov, postal)} | {locid}")
        items_xml += rss_item(
            title=f"Removed locations: {len(removed)}",
            guid=f"removed-{ts}",
            pub_date=pub_date,
            desc="\n".join(lines),
        )

    if len(changed) > 0:
        lines = []
        for c in changed:
            b = c.get("before", {}) or {}
            a = c.get("after", {}) or {}
            before_addr = addr_line(b.get("street", ""), b.get("city", ""), b.get("province", ""), b.get("postal", ""))
            after_addr = addr_line(a.get("street", ""), a.get("city", ""), a.get("province", ""), a.get("postal", ""))
            lines.append(
                f"CHANGED | {clean_text(c.get('title',''))} | {before_addr} -> {after_addr} | {clean_text(c.get('key',''))}"
            )
        items_xml += rss_item(
            title=f"Changed locations: {len(changed)}",
            guid=f"changed-{ts}",
            pub_date=pub_date,
            desc="\n".join(lines),
        )

    if isinstance(province_now, dict) and len(province_now) > 0:
        save_json(PROVINCE_SNAPSHOT_PATH, province_now)

    xml = rss_header(pub_date)
    xml += items_xml
    xml.append("</channel>")
    xml.append("</rss>")
    return "\n".join(xml)


def write_rss(rss_xml: str) -> bool:
    has_items = "<item>" in rss_xml

    if has_items:
        OUT_RSS_PATH.write_text(rss_xml, encoding="utf-8")
        print("Wrote RSS:", OUT_RSS_PATH)
        return True

    if WRITE_EMPTY_FEED_WHEN_NO_CHANGES:
        OUT_RSS_PATH.write_text(rss_xml, encoding="utf-8")
        print("Quiet run. Wrote empty RSS:", OUT_RSS_PATH)
        return False

    print("Quiet run. RSS skipped.")
    return False


def build_discord_message(summary: dict) -> Tuple[str, bool]:
    baseline_run = bool(summary.get("baseline_run", False))

    added = summary.get("added", []) or []
    removed = summary.get("removed", []) or []
    changed = summary.get("changed", []) or []

    province_now = summary.get("province_counts", {}) or {}
    province_prev = load_json(PROVINCE_SNAPSHOT_PATH)
    province_changes = diff_province_counts(province_prev, province_now)

    has_events = (len(added) + len(removed) + len(changed) + len(province_changes)) > 0

    ts = clean_text(summary.get("timestamp", ""))
    lines = []
    lines.append(f"Dynacare watcher | {ts}")

    if baseline_run:
        lines.append("Mode: baseline")

    lines.append(
        f"New: {len(added)} | Removed: {len(removed)} | Changed: {len(changed)} | Province deltas: {len(province_changes)}"
    )

    if len(province_changes) > 0:
        lines.append("")
        lines.append("Province totals")
        for x in province_changes:
            lines.append(f"- {x['province']}: {x['before']} -> {x['after']}")

    if len(added) > 0:
        lines.append("")
        lines.append("New locations")
        for x in added[:25]:
            title = clean_text(x.get("title", ""))
            city = clean_text(x.get("city", ""))
            prov = clean_text(x.get("province", ""))
            store_num = clean_text(x.get("store_num", ""))
            key = clean_text(x.get("key", ""))
            locid = store_num if store_num else key
            lines.append(f"- {title} | {city}, {prov} | {locid}")
        if len(added) > 25:
            lines.append(f"... plus {len(added) - 25} more")

    if len(removed) > 0:
        lines.append("")
        lines.append("Removed locations")
        for x in removed[:25]:
            title = clean_text(x.get("title", ""))
            city = clean_text(x.get("city", ""))
            prov = clean_text(x.get("province", ""))
            store_num = clean_text(x.get("store_num", ""))
            key = clean_text(x.get("key", ""))
            locid = store_num if store_num else key
            lines.append(f"- {title} | {city}, {prov} | {locid}")
        if len(removed) > 25:
            lines.append(f"... plus {len(removed) - 25} more")

    if len(changed) > 0:
        lines.append("")
        lines.append("Changed locations")
        for c in changed[:25]:
            title = clean_text(c.get("title", ""))
            b = c.get("before", {}) or {}
            a = c.get("after", {}) or {}
            before_addr = addr_line(b.get("street", ""), b.get("city", ""), b.get("province", ""), b.get("postal", ""))
            after_addr = addr_line(a.get("street", ""), a.get("city", ""), a.get("province", ""), a.get("postal", ""))
            lines.append(f"- {title} | {before_addr} -> {after_addr}")
        if len(changed) > 25:
            lines.append(f"... plus {len(changed) - 25} more")

    msg = "\n".join(lines).strip()
    return msg, has_events


def send_discord(webhook_url: str, text: str) -> bool:
    url = clean_text(webhook_url)
    if url == "":
        print("Discord webhook missing. Skip Discord push.")
        return False

    try:
        r = requests.post(url, json={"content": text[:1900]}, timeout=20)
        ok = (200 <= r.status_code < 300)
        if ok:
            print("Discord push: ok")
            return True
        print("Discord push status:", r.status_code, (r.text or "")[:200])
        return False
    except Exception as e:
        print("Discord push error:", repr(e))
        return False


def sha1_text(s: str) -> str:
    return hashlib.sha1((s or "").encode("utf-8")).hexdigest()


def parse_emails(s: str) -> List[str]:
    return [x.strip() for x in (s or "").split(",") if x.strip()]


def resend_send_email(subject: str, body: str, to_list: List[str]) -> bool:
    if EMAIL_ENABLED is False:
        print("Email disabled. Skip.")
        return False

    if clean_text(RESEND_API_KEY) == "":
        print("Resend API key missing. Skip email.")
        return False

    if clean_text(RESEND_FROM) == "":
        print("Resend FROM missing. Skip email.")
        return False

    if to_list is None or len(to_list) == 0:
        print("Resend TO missing. Skip email.")
        return False

    payload = {
        "from": RESEND_FROM,
        "to": to_list,
        "subject": subject,
        "text": body,
    }

    try:
        r = requests.post(
            "https://api.resend.com/emails",
            headers={
                "Authorization": f"Bearer {RESEND_API_KEY}",
                "Content-Type": "application/json",
            },
            json=payload,
            timeout=20,
        )
        if 200 <= r.status_code < 300:
            print("Resend email: ok")
            return True
        print("Resend email status:", r.status_code, (r.text or "")[:200])
        return False
    except Exception as e:
        print("Resend email error:", repr(e))
        return False


def send_daily_email(summary: dict, discord_text: str) -> None:
    if EMAIL_SEND_DAILY is False:
        return
    ts = clean_text(summary.get("timestamp", ""))
    subject = f"Dynacare daily | {ts}"
    to_list = parse_emails(RESEND_TO_DAILY)
    resend_send_email(subject, discord_text, to_list)


def send_change_email(summary: dict, discord_text: str, baseline_run: bool, has_events: bool) -> None:
    if EMAIL_SEND_CHANGES is False:
        return
    if baseline_run:
        print("Change email skip. Baseline run.")
        return
    if has_events is False:
        print("Change email skip. Zero events.")
        return

    ts = clean_text(summary.get("timestamp", ""))
    event_key = sha1_text(ts + "\n" + discord_text)

    state = load_json(EMAIL_STATE_PATH)
    last_key = clean_text(state.get("last_event_key", ""))

    if FORCE_RESEND_CHANGE_EMAIL or event_key != last_key:
        subject = f"Dynacare changes | {ts}"
        to_raw = RESEND_TO_CHANGES if clean_text(RESEND_TO_CHANGES) else RESEND_TO_DAILY
        to_list = parse_emails(to_raw)
        ok = resend_send_email(subject, discord_text, to_list)
        if ok:
            save_json(EMAIL_STATE_PATH, {"last_event_key": event_key, "timestamp": ts})
    else:
        print("Change email skip. Same event_key as last send.")


def send_test_email(summary: dict) -> None:
    if FORCE_TEST_EMAIL is False:
        return
    ts = clean_text(summary.get("timestamp", ""))
    subject = f"Dynacare Resend test | {ts}"
    body = "Resend test email from dynacare watcher."
    to_list = parse_emails(RESEND_TO_DAILY)
    resend_send_email(subject, body, to_list)


def _utc_now_z() -> str:
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def _sha256(s: str) -> str:
    return hashlib.sha256((s or "").encode("utf-8")).hexdigest()


def build_lovable_items(summary: dict, baseline_run: bool) -> List[Dict[str, str]]:
    if baseline_run:
        return []

    added = summary.get("added", []) or []
    removed = summary.get("removed", []) or []
    changed = summary.get("changed", []) or []

    province_now = summary.get("province_counts", {}) or {}
    province_prev = load_json(PROVINCE_SNAPSHOT_PATH)
    province_changes = diff_province_counts(province_prev, province_now)

    has_events = (len(added) + len(removed) + len(changed) + len(province_changes)) > 0
    if has_events is False:
        return []

    run_z = _utc_now_z()
    ts = clean_text(summary.get("timestamp", "")) or run_z

    items: List[Dict[str, str]] = []

    if len(province_changes) > 0:
        lines = [f"{x['province']}: {x['before']} -> {x['after']}" for x in province_changes]
        items.append({
            "id": _sha256(f"dynacare::prov::{ts}"),
            "title": f"Dynacare province totals changed ({len(province_changes)})",
            "content": "\n".join(lines)[:2000],
            "link": URL,
            "pubDate": run_z,
            "publishedDate": run_z,
            "collectedAt": run_z,
            "source": "Dynacare",
        })

    if len(added) > 0:
        lines = []
        for x in added[:80]:
            title = clean_text(x.get("title", ""))
            city = clean_text(x.get("city", ""))
            prov = clean_text(x.get("province", ""))
            store_num = clean_text(x.get("store_num", ""))
            key = clean_text(x.get("key", ""))
            locid = store_num if store_num else key
            lines.append(f"NEW | {title} | {city}, {prov} | {locid}")
        items.append({
            "id": _sha256(f"dynacare::added::{ts}"),
            "title": f"Dynacare new locations ({len(added)})",
            "content": "\n".join(lines)[:2000],
            "link": URL,
            "pubDate": run_z,
            "publishedDate": run_z,
            "collectedAt": run_z,
            "source": "Dynacare",
        })

    if len(removed) > 0:
        lines = []
        for x in removed[:80]:
            title = clean_text(x.get("title", ""))
            city = clean_text(x.get("city", ""))
            prov = clean_text(x.get("province", ""))
            store_num = clean_text(x.get("store_num", ""))
            key = clean_text(x.get("key", ""))
            locid = store_num if store_num else key
            lines.append(f"REMOVED | {title} | {city}, {prov} | {locid}")
        items.append({
            "id": _sha256(f"dynacare::removed::{ts}"),
            "title": f"Dynacare removed locations ({len(removed)})",
            "content": "\n".join(lines)[:2000],
            "link": URL,
            "pubDate": run_z,
            "publishedDate": run_z,
            "collectedAt": run_z,
            "source": "Dynacare",
        })

    if len(changed) > 0:
        lines = []
        for c in changed[:80]:
            b = c.get("before", {}) or {}
            a = c.get("after", {}) or {}
            before_addr = addr_line(b.get("street", ""), b.get("city", ""), b.get("province", ""), b.get("postal", ""))
            after_addr = addr_line(a.get("street", ""), a.get("city", ""), a.get("province", ""), a.get("postal", ""))
            lines.append(f"CHANGED | {clean_text(c.get('title',''))} | {before_addr} -> {after_addr}")
        items.append({
            "id": _sha256(f"dynacare::changed::{ts}"),
            "title": f"Dynacare changed locations ({len(changed)})",
            "content": "\n".join(lines)[:2000],
            "link": URL,
            "pubDate": run_z,
            "publishedDate": run_z,
            "collectedAt": run_z,
            "source": "Dynacare",
        })

    return items


def push_lovable(items: List[Dict[str, str]]) -> None:
    if items is None or len(items) == 0:
        print("Lovable push: zero items. Skip.")
        return

    if DYN_FEED_API_KEY == "":
        print("Missing DYN_FEED_API_KEY. Skip feed push.")
        return

    headers = {"x-api-key": DYN_FEED_API_KEY, "Content-Type": "application/json"}
    payload = {"items": items}

    if DYN_FEED_DRY_RUN:
        print("DYN_FEED_DRY_RUN=1. Skip POST.")
        print("DYN_FEED_POST_URL:", DYN_FEED_POST_URL)
        print("Payload preview:", json.dumps(payload, ensure_ascii=False)[:900])
        return

    r = requests.post(DYN_FEED_POST_URL, headers=headers, json=payload, timeout=30)
    print("Lovable feed POST:", r.status_code)
    print("Body preview:", (r.text or "")[:900])
    r.raise_for_status()


def main() -> int:
    print("dynacare all-in-one version:", VERSION)
    print("Feed push target:", DYN_FEED_POST_URL)

    baseline_missing = SNAPSHOT_PATH.exists() is False
    baseline_run = baseline_missing or FORCE_NEW_BASELINE

    if baseline_run:
        print("Baseline mode. Suppress change alerts and feed push.")
        if FORCE_NEW_BASELINE:
            print("FORCE_NEW_BASELINE True. Baseline reset on this run.")

    print(f"[{datetime.now().isoformat(timespec='seconds')}] Fetching: {URL}")
    html = fetch_html(URL)

    locs = parse_locations(html)
    if len(locs) == 0:
        print("Zero locations parsed.")
        return 2

    old_snapshot = load_json(SNAPSHOT_PATH) if baseline_run is False else {}
    new_snapshot = save_snapshot(SNAPSHOT_PATH, locs)

    dated = HISTORY_DIR / f"locations_{datetime.now().strftime('%Y%m%d_%H%M%S')}.json"
    save_json(dated, new_snapshot)

    if baseline_run:
        added, removed, changed = [], [], []
    else:
        added, removed, changed = diff_snapshots(old_snapshot, new_snapshot)

    summary = write_summary(new_snapshot, added, removed, changed, baseline_run=baseline_run)

    print("Parsed locations:", len(new_snapshot))
    print("Added:", len(added))
    print("Removed:", len(removed))
    print("Changed:", len(changed))

    rss_xml = build_rss(summary, new_snapshot)
    _ = write_rss(rss_xml)

    discord_text, has_events = build_discord_message(summary)

    send_discord(DISCORD_WEBHOOK_URL_DAILY, discord_text)
    send_daily_email(summary, discord_text)

    if baseline_run is False and has_events:
        send_discord(DISCORD_WEBHOOK_URL_CHANGES, discord_text)

    send_change_email(summary, discord_text, baseline_run, has_events)
    send_test_email(summary)

    lovable_items = build_lovable_items(summary, baseline_run=baseline_run)
    push_lovable(lovable_items)

    return 0


if __name__ == "__main__":
    code = main()
    if "ipykernel" in sys.modules:
        pass
    else:
        sys.exit(code)


# In[ ]:





# In[ ]:





# In[ ]:




