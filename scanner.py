#!/usr/bin/env python3
"""
BSE + NSE announcement scanner.

Runs once a night. Every run it:
  1. pulls all new equity announcements from BSE and NSE (catching up on any
     night that failed),
  2. opens preferential issue and board meeting documents and emails you only
     when a name on your allottee watchlist appears,
  3. does the same for SAST / takeover disclosures and your SAST watchlist,
  3b. reads the day's BSE and NSE bulk deals and emails you when a client name
      matches your bulk deal watchlist,
  4. sends one summary email at the end, so you know it ran and what it covered.

All settings come from environment variables (GitHub Secrets) - see SETUP.md.
"""
import hashlib
import io
import json
import os
import re
import smtplib
import sys
import tempfile
import time
from html.parser import HTMLParser
from datetime import datetime, timedelta, timezone
from email.message import EmailMessage

import requests

IST = timezone(timedelta(hours=5, minutes=30))
STATE_FILE = os.environ.get("STATE_FILE", "state.json")
DRY_RUN = os.environ.get("DRY_RUN") == "1"
TIME_BUDGET = int(os.environ.get("TIME_BUDGET_SECONDS", "210"))
MAX_DOCS = int(os.environ.get("MAX_DOCS_PER_RUN", "60"))
MAX_PDF_BYTES = 25 * 1024 * 1024
STALE_PAGE_LIMIT = int(os.environ.get("STALE_PAGE_LIMIT", "2"))
BSE_RETRIES = int(os.environ.get("BSE_RETRIES", "4"))
BSE_RETRY_WAIT = int(os.environ.get("BSE_RETRY_WAIT_SECONDS", "60"))
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36")

# --- what counts as what -----------------------------------------------------
PREF_META = re.compile(r"preferential", re.I)
PREF_TEXT = re.compile(
    r"preferential\s+(issue|allotment|basis|offer)|on\s+a?\s*preferential", re.I)
SAST_META = re.compile(r"\bSAST\b|substantial\s+acquisition|take\s?over", re.I)
SAST_SKIP = re.compile(r"trading\s+window", re.I)
# Announcements whose subject does not say "preferential" but whose document
# often does. These are opened and searched.
DEEP_META = re.compile(
    r"outcome\s+of\s+(the\s+)?board|board\s+meeting|allotment|issue\s+of\s+securities"
    r"|issuance\s+of|fund\s*rais|raising\s+of\s+funds|warrants"
    r"|extra.?ordinary\s+general|\bEGM\b|postal\s+ballot", re.I)


# --- settings ----------------------------------------------------------------
NUMBERED = {}


def name_list(var):
    """One name per line. Line numbers copied along with a list ("384<tab>Name",
    "12. Name", "7) Name") are dropped."""
    raw = os.environ.get(var, "")
    names, numbered = [], 0
    for n in re.split(r"[\n;]+", raw):
        n = n.strip()
        cut = re.sub(r"^\d+(\s*[.):-]\s*|\t\s*)", "", n)
        if cut != n and cut:
            numbered += 1
            n = cut.strip()
        if n and not n.startswith("#"):
            names.append(n)
    NUMBERED[var] = numbered
    return names


ALLOTTEE_NAMES = name_list("ALLOTTEE_NAMES")
SAST_NAMES = name_list("SAST_NAMES")
# bulk deals: their own list if set, otherwise the allottee list
BULK_NAMES = name_list("BULK_NAMES") or ALLOTTEE_NAMES
SAST_ALERT_ALL = os.environ.get("SAST_ALERT_ALL") == "1"
PREF_ALERT_ALL = os.environ.get("PREF_ALERT_ALL") == "1"
EMAIL_USER = os.environ.get("EMAIL_USER", "")
EMAIL_PASS = os.environ.get("EMAIL_APP_PASSWORD", "").replace(" ", "")
EMAIL_TO = [a.strip() for a in
            re.split(r"[,;\s]+", os.environ.get("EMAIL_TO", "") or EMAIL_USER)
            if a.strip()]
SMTP_HOST = os.environ.get("SMTP_HOST", "") or "smtp.gmail.com"
SMTP_PORT = int(os.environ.get("SMTP_PORT", "") or "465")


# --- name matching -----------------------------------------------------------
CANON = {"private": "pvt", "limited": "ltd", "&": "and"}
FILLER = {"pvt", "ltd", "llp", "llc", "inc", "mr", "mrs", "ms", "shri", "smt",
          "and", "the", "huf", "m", "s", "dr"}
# words that cannot sit in the middle of one person's name
BREAK = FILLER | {"of", "by", "for", "to", "with", "in", "on", "at", "or", "from",
                  "son", "wife", "daughter", "director", "name", "no"}


def norm(text):
    text = (text or "").lower().replace("&", " and ")
    words = re.sub(r"[^a-z0-9]+", " ", text).split()
    return " ".join(CANON.get(w, w) for w in words)


def match_names(names, text_norm):
    """Returns [(name, 'exact'|'possible', context)] for names found in text."""
    if not names or not text_norm:
        return []
    hay = " " + text_norm + " "
    words = text_norm.split()
    where = {}
    squashed = None
    hits = []
    for name in names:
        n = norm(name)
        if not n:
            continue
        pos = hay.find(" " + n + " ")
        if pos >= 0:
            ctx = hay[max(0, pos - 90): pos + len(n) + 90].strip()
            hits.append((name, "exact", ctx))
            continue
        # same letters with different spacing or hyphens ("Multi-Horizons")
        tight = n.replace(" ", "")
        if len(tight) >= 12:
            if squashed is None:
                squashed = text_norm.replace(" ", "")
            if tight in squashed:
                hits.append((name, "possible", "same letters, different spacing: " + name))
                continue
        # looser: the same words next to each other in any order, with at most one
        # extra word in between (surname first, a middle name, an initial spelt out)
        toks = [t for t in n.split() if t not in FILLER and len(t) > 1]
        if len(toks) < 2:
            continue
        if not where:
            for i, w in enumerate(words):
                where.setdefault(w, []).append(i)
        if any(t not in where for t in toks):
            continue
        rare = min(toks, key=lambda t: len(where[t]))
        for p in where[rare]:
            seg = near_match(toks, words, p)
            if seg:
                ctx = " ".join(words[max(0, p - 12): p + 12])
                hits.append((name, "possible", ctx))
                break
    return hits


def near_match(toks, words, p):
    """True if every word of the name sits in one short run of words around p."""
    n = len(toks)
    for start in range(max(0, p - n), p + 1):
        win = words[start: start + n + 1]
        idx = [i for i, w in enumerate(win) if w in toks]
        if not idx:
            continue
        seg = win[idx[0]: idx[-1] + 1]
        if any(t not in seg for t in toks):
            continue
        extra = [w for w in seg if w not in toks]
        if len(extra) <= 1 and all(w.isalpha() and w not in BREAK for w in extra):
            return True
    return False


# --- matching a bulk deal's client name ---------------------------------------
def name_tokens(text):
    return [t for t in norm(text).split() if t not in FILLER]


def tok_eq(a, b):
    """Same word, or an initial that fits the other word ("g" and "gandhi")."""
    if a == b:
        return True
    if len(a) == 1 and len(b) > 1:
        return b.startswith(a)
    if len(b) == 1 and len(a) > 1:
        return a.startswith(b)
    return False


def cover(small, big):
    """Pairs every word of `small` with a different word of `big`.
    Returns (whole-word pairs, positions used in big); -1 if a word has no partner."""
    used, whole = set(), 0
    for i in sorted(range(len(small)), key=lambda i: len(small[i]) == 1):
        a, best = small[i], None
        for j, b in enumerate(big):
            if j in used:
                continue
            if a == b:
                best = j
                break
            if best is None and tok_eq(a, b):
                best = j
        if best is None:
            return -1, used
        used.add(best)
        whole += a == big[best] and len(a) > 1
    return whole, used


def match_deal(names, client):
    """A bulk deal lists one client per row, so a name may match in any word order,
    with a middle name missing on either side, or with an initial for a word:
    "Khushboo Siddharth Nahar" matches "NAHAR KHUSHBOO" and "NAHAR SIDDHARTH KHUSHBOO"."""
    c = name_tokens(client)
    if not c:
        return []
    c_huf = "huf" in norm(client).split()
    hits, done = [], set()
    for name in names:
        w = name_tokens(name)
        is_huf = "huf" in norm(name).split()
        # the same name written in another word order counts once
        if not w or (tuple(sorted(w)), is_huf) in done:
            continue
        done.add((tuple(sorted(w)), is_huf))
        same_huf = is_huf == c_huf
        if sorted(w) == sorted(c):
            hits.append((name, "exact" if same_huf else "possible", client))
            continue
        if len(w) < 2:
            continue
        need = min(2, sum(1 for t in w if len(t) > 1))
        # the deal leaves a word out: it must still have the first and last word
        whole, used = cover(c, w)
        if len(c) >= 2 and whole >= need and 0 in used and len(w) - 1 in used:
            hits.append((name, "possible", client))
            continue
        # the deal adds a word (a middle name, "HUF", "Enterprises")
        whole, used = cover(w, c)
        if whole >= need:
            hits.append((name, "possible", client))
    return hits


# --- reading documents -------------------------------------------------------
def download(urls, referer):
    for url in urls:
        try:
            if url.startswith("file://"):
                with open(url[7:], "rb") as fh:
                    return fh.read()
            r = requests.get(url, timeout=40, stream=True,
                             headers={"User-Agent": UA, "Referer": referer})
            if r.status_code != 200:
                continue
            buf = io.BytesIO()
            for chunk in r.iter_content(65536):
                buf.write(chunk)
                if buf.tell() > MAX_PDF_BYTES:
                    break
            data = buf.getvalue()
            if data[:1024].lstrip().startswith(b"%PDF"):
                return data
        except Exception:
            continue
    return None


def ocr_pages(data, page_numbers):
    """OCR for scanned pages. Quietly returns {} if OCR is not installed."""
    out = {}
    try:
        import pypdfium2
        import pytesseract
        pdf = pypdfium2.PdfDocument(data)
        for i in page_numbers:
            image = pdf[i].render(scale=2).to_pil()
            out[i] = pytesseract.image_to_string(image)
    except Exception:
        pass
    return out


def read_document(item, deadline, ocr_limit=10):
    """Returns (text, readable). readable is False when we could not get text."""
    referer = ("https://www.bseindia.com/" if item["exch"] == "BSE"
               else "https://www.nseindia.com/")
    data = download(item.get("pdfs") or [], referer)
    if not data:
        return "", False
    pages, blank = [], []
    try:
        from pypdf import PdfReader
        reader = PdfReader(io.BytesIO(data))
        for i, page in enumerate(reader.pages[:40]):
            if time.time() > deadline:
                break
            try:
                t = page.extract_text() or ""
            except Exception:
                t = ""
            pages.append(t)
            if len(t.strip()) < 60:
                blank.append(i)
    except Exception:
        return "", False
    if blank and time.time() < deadline:
        for i, t in ocr_pages(data, blank[:ocr_limit]).items():
            pages[i] = t
    text = "\n".join(pages)
    return text, len(text.strip()) >= 300


# --- fetching announcements --------------------------------------------------
def short_id(prefix, raw):
    return prefix + hashlib.sha1(str(raw).encode()).hexdigest()[:12]


def bse_row(r, sid):
    att = (r.get("ATTACHMENTNAME") or "").strip()
    base = "https://www.bseindia.com/xml-data/corpfiling/"
    return {
        "id": sid, "exch": "BSE",
        "company": (r.get("SLONGNAME") or "").strip(),
        "code": str(r.get("SCRIP_CD") or ""),
        "subject": r.get("NEWSSUB") or "",
        "summary": " ".join(filter(None, [r.get("HEADLINE"), r.get("MORE")])),
        "category": " ".join(filter(None, [r.get("CATEGORYNAME"), r.get("SUBCATNAME")])),
        "time": str(r.get("DissemDT") or r.get("NEWS_DT") or "")[:19],
        "pdfs": [base + "AttachLive/" + att, base + "AttachHis/" + att] if att else [],
        "page": r.get("NSURL") or "",
    }


def fetch_bse_day(day, seen):
    """All equity announcements BSE lists for one date. Returns (new items, rows listed)."""
    from bse import BSE
    when = datetime(day.year, day.month, day.day)
    items, fetched, stale_pages = [], 0, 0
    with BSE(download_folder=tempfile.mkdtemp()) as api:
        for page in range(1, 301):
            data = None
            for attempt in range(3):
                try:
                    data = api.announcements(page_no=page, from_date=when, to_date=when)
                    break
                except Exception:
                    if attempt == 2:
                        raise
                    time.sleep(5)
            rows = data.get("Table") or []
            if not rows:
                break
            fetched += len(rows)
            fresh = 0
            for r in rows:
                sid = short_id("B", r.get("NEWSID"))
                if sid in seen:
                    continue
                fresh += 1
                items.append(bse_row(r, sid))
            stale_pages = 0 if fresh else stale_pages + 1
            total = ((data.get("Table1") or [{}])[0] or {}).get("ROWCNT") or 0
            if stale_pages >= STALE_PAGE_LIMIT or (total and fetched >= total):
                break
    return items, fetched


def fetch_bse(seen, days):
    """Each date is asked for separately. A past date that comes back empty is
    retried, because BSE sometimes answers a cloud server with nothing. The last
    date may honestly be empty (the run often starts just after midnight)."""
    items, counts = [], {}
    for n, day in enumerate(days):
        tries = BSE_RETRIES if n < len(days) - 1 else 1
        got, listed = [], 0
        for attempt in range(tries):
            got, listed = fetch_bse_day(day, seen)
            if listed:
                break
            if attempt < tries - 1:
                time.sleep(BSE_RETRY_WAIT)
        counts[day.strftime("%d-%b")] = listed
        known = {i["id"] for i in items}
        items += [i for i in got if i["id"] not in known]
    if not sum(counts.values()):
        raise RuntimeError("BSE returned no announcements at all: %s" % counts)
    return items, counts


def nse_open():
    """Opens NSE. If the site answers that it has moved to another nseindia
    address, every request is pointed at that address and it is tried again."""
    from nse import NSE
    try:
        return NSE(download_folder=tempfile.mkdtemp())
    except Exception as exc:
        resp = getattr(exc, "response", None)
        target = resp.headers.get("location", "") if resp is not None else ""
        host = re.match(r"https://(www\.nseindia\.[a-z.]{2,6})(/|$)", target)
        if not host or host.group(1) == "www.nseindia.com" or NSE_MOVED:
            raise
        NSE_MOVED.append(host.group(1))
        from nse import transport
        original = transport.Transport.request

        def request(self, url, params=None):
            return original(self, url.replace("//www.nseindia.com", "//" + NSE_MOVED[0]), params)
        transport.Transport.request = request
        print("NSE has moved to %s - using that address" % NSE_MOVED[0])
        return NSE(download_folder=tempfile.mkdtemp())


NSE_MOVED = []


def fetch_nse(seen, start, today):
    items, listed = [], {}
    with nse_open() as api:
        for index in ("equities", "sme"):
            rows = api.announcements(index=index, from_date=start, to_date=today)
            listed[index] = len(rows or [])
            for r in rows or []:
                raw = r.get("seq_id") or (r.get("symbol"), r.get("an_dt"), r.get("desc"))
                sid = short_id("N", raw)
                if sid in seen:
                    continue
                att = (r.get("attchmntFile") or "").strip()
                items.append({
                    "id": sid, "exch": "NSE",
                    "company": (r.get("sm_name") or r.get("symbol") or "").strip(),
                    "code": r.get("symbol") or "",
                    "subject": r.get("desc") or "",
                    "summary": r.get("attchmntText") or "",
                    "category": "",
                    "time": r.get("an_dt") or "",
                    "pdfs": [att] if att.lower().endswith(".pdf") else [],
                    "page": "",
                })
    return items, listed


def fetch_nse_sast(seen, start, today):
    """NSE keeps Regulation 29 (SAST) disclosures in their own list, with the
    acquirer's name as data, so names are matched without opening a document."""
    items, listed = [], 0
    with nse_open() as api:
        data = api._transport.request(
            api.base_url + "/corporate-sast-reg29",
            params={"index": "equities",
                    "from_date": start.strftime("%d-%m-%Y"),
                    "to_date": today.strftime("%d-%m-%Y")}).json()
    rows = data.get("data") if isinstance(data, dict) else data
    for r in rows or []:
        if not isinstance(r, dict):
            continue
        listed += 1
        values = [str(v) for v in r.values() if v not in (None, "")]
        sid = short_id("S", "|".join(sorted(values)))
        if sid in seen:
            continue
        pdfs = [v for v in values if v.lower().startswith("http") and ".pdf" in v.lower()]
        items.append({
            "id": sid, "exch": "NSE",
            "company": str(r.get("company") or r.get("sm_name") or r.get("symbol") or ""),
            "code": str(r.get("symbol") or ""),
            "subject": "Regulation 29 (SAST) disclosure",
            "summary": " | ".join(v for v in values if not v.lower().startswith("http"))[:900],
            "category": "SAST",
            "time": str(r.get("timestamp") or r.get("date") or r.get("acquirerDate") or ""),
            "pdfs": pdfs[:1], "page": "", "row": True,
        })
    return items, listed


# --- bulk deals ----------------------------------------------------------------
BSE_BULK_URL = "https://www.bseindia.com/markets/equity/EQReports/bulk_deals.aspx"
BSE_DEAL_PAGES = (
    ("bulk", [BSE_BULK_URL, BSE_BULK_URL + "?expandable=3"]),
    ("block", ["https://www.bseindia.com/markets/equity/EQReports/block_deals.aspx"]),
)


class TableRows(HTMLParser):
    """Collects the text of every table row on a page."""

    def __init__(self):
        super().__init__()
        self.rows, self.row, self.cell = [], None, None

    def handle_starttag(self, tag, attrs):
        if tag == "tr":
            self.row = []
        elif tag in ("td", "th") and self.row is not None:
            self.cell = []

    def handle_endtag(self, tag):
        if tag in ("td", "th") and self.cell is not None and self.row is not None:
            self.row.append(" ".join("".join(self.cell).split()))
            self.cell = None
        elif tag == "tr" and self.row is not None:
            self.rows.append(self.row)
            self.row = None

    def handle_data(self, data):
        if self.cell is not None:
            self.cell.append(data)


def deal_id(d):
    return short_id("D", "|".join(str(d.get(k, "")) for k in
                                  ("exch", "kind", "date", "code", "client", "side", "qty", "price")))


def page_hint(html):
    """A short description of a page, for the log when it is not what we expected."""
    title = re.search(r"<title[^>]*>(.*?)</title>", html or "", re.S | re.I)
    text = " ".join(re.sub(r"<[^>]+>", " ", html or "").split())
    return "title %r, %d bytes, text starts %r" % (
        " ".join(title.group(1).split())[:80] if title else "", len(html or ""), text[:160])


def parse_bse_deals(html, kind):
    """BSE's bulk and block deal pages list the latest trading day as a table:
    Deal Date | Security Code | Security Name | Client Name | Deal Type | Quantity | Price."""
    parser = TableRows()
    parser.feed(html)
    deals = []
    for r in parser.rows:
        if len(r) >= 7 and re.match(r"\d{2}/\d{2}/\d{4}$", r[0]):
            d = {"exch": "BSE", "kind": kind, "date": r[0], "code": r[1], "company": r[2],
                 "client": r[3], "side": {"B": "BUY", "S": "SELL"}.get(r[4], r[4]),
                 "qty": r[5], "price": r[6]}
            d["id"] = deal_id(d)
            deals.append(d)
    if not deals and not any("client" in " ".join(r).lower() for r in parser.rows):
        raise RuntimeError("no deals table on the BSE %s page (%s)" % (kind, page_hint(html)))
    as_on = re.search(r"As on\s*(\d{1,2}\s+\w{3}\s+\d{2,4})", html)
    return deals, as_on.group(1) if as_on else ""


BSE_API = "https://api.bseindia.com/BseIndiaAPI/api/"
# BulkDeal_Beta is what BSE's own bulk deals page loads (seen in Chrome, 26 Nov 2026).
# BlockDeal_Beta follows the same naming but has not been seen yet.
BSE_DEAL_APIS = (("bulk", BSE_API + "BulkDeal_Beta/w"), ("block", BSE_API + "BlockDeal_Beta/w"))
BSE_DEAL_APIS_OLD = (BSE_API + "BulkBlockDeal/w", BSE_API + "BulkDeals/w")


def json_records(data, label=""):
    """Every list of records in a JSON answer, with the key it sat under."""
    if isinstance(data, list):
        if data and all(isinstance(x, dict) for x in data):
            yield label, data
        return
    if isinstance(data, dict):
        for k, v in data.items():
            yield from json_records(v, str(k))


def pick(rec, *patterns, avoid=None):
    for pat in patterns:
        for k, v in rec.items():
            kl = k.lower()
            if re.search(pat, kl) and not (avoid and re.search(avoid, kl)) and v not in (None, ""):
                return str(v).strip()
    return ""


def deals_from_json(data, force_kind=None):
    """Reads deals from a BSE JSON answer without relying on exact field names."""
    deals = []
    for label, recs in json_records(data):
        kind_of_list = "block" if "block" in label.lower() else "bulk"
        for rec in recs:
            client = pick(rec, r"client", r"party", r"buyer|seller")
            if not client:
                continue
            kind = pick(rec, r"^deal_?cat|segment|bulk.?block|^type$").lower()
            d = {"exch": "BSE",
                 "kind": "block" if "block" in kind else ("bulk" if "bulk" in kind else kind_of_list),
                 "date": pick(rec, r"deal.?d(a)?te?$", r"date", r"_dt$|^dt"),
                 "code": pick(rec, r"scrip.?c(o)?de?$", r"security.?code", r"scrip_?cd"),
                 "company": pick(rec, r"scrip.?name|security.?name|company|long.?name",
                                 r"short.?name|scrip_?nm|symbol"),
                 "client": client,
                 "side": pick(rec, r"deal.?type|buy.?sell|transaction|b_?s$|^flag$", avoid=r"cat"),
                 "qty": pick(rec, r"qty|quantity"),
                 "price": pick(rec, r"price|rate|watp|value")}
            d["side"] = {"B": "BUY", "S": "SELL", "P": "BUY"}.get(d["side"].upper(), d["side"])
            if force_kind:
                d["kind"] = force_kind
            d["id"] = deal_id(d)
            deals.append(d)
    return deals


def json_shape(data):
    """Field names only, for the log."""
    parts = []
    for label, recs in json_records(data):
        parts.append("%s[%d]: %s" % (label or "list", len(recs), ", ".join(list(recs[0])[:14])))
    if not parts and isinstance(data, dict):
        parts.append("keys: " + ", ".join(list(data)[:14]))
    return "; ".join(parts)[:400] or type(data).__name__


def bse_api_deals(session, url, force_kind=None):
    """(deals, None) when BSE answered with readable deals (an empty list is fine on a
    day without deals), or (None, reason)."""
    name = url.split("/")[-2]
    reason = None
    for attempt in range(2):
        try:
            r = session.get(url, timeout=40)
            if r.status_code != 200:
                reason = "%s answered %d" % (name, r.status_code)
            else:
                try:
                    data = r.json()
                except ValueError:
                    reason = "%s sent no JSON (%s)" % (name, page_hint(r.text))
                    continue
                got = deals_from_json(data, force_kind)
                shape = json_shape(data)
                print("BSE %s: %d deals - %s" % (name, len(got), shape))
                has_records = any(recs for _, recs in json_records(data))
                if got or not has_records:
                    return got, None
                return None, "%s has no client names in it (%s)" % (name, shape)
        except Exception as exc:
            reason = "%s: %s" % (name, type(exc).__name__)
        time.sleep(int(os.environ.get("BSE_DEAL_RETRY_WAIT", "10")))
    return None, reason


def bse_try_all(session, label, found, notes):
    for kind, url in BSE_DEAL_APIS:
        if kind in found:
            continue
        got, reason = bse_api_deals(session, url, kind)
        if got is not None:
            found[kind] = got
        else:
            notes.append(label + reason)
    if "bulk" not in found:
        for url in BSE_DEAL_APIS_OLD:
            got, reason = bse_api_deals(session, url)
            if got is not None:
                found["bulk"] = got
                break
            notes.append(label + reason)


def fetch_bse_deals():
    """BSE's website loads deals from its data service. Asked first exactly the way the
    announcements check asks BSE (which BSE accepts), then as a browser would; the old
    report pages are the last resort. Returns (deals, note, {kind: error})."""
    deals, errors, notes, found = [], {}, [], {}
    # 1. the same session and settings as the working announcements check, no home page
    try:
        from bse import BSE
        with BSE(download_folder=tempfile.mkdtemp()) as api:
            bse_try_all(api.session, "direct: ", found, notes)
    except Exception as exc:
        notes.append("BSE library session: %s" % type(exc).__name__)
    with requests.Session() as session:
        session.headers.update({
            "User-Agent": UA, "Referer": "https://www.bseindia.com/",
            "Origin": "https://www.bseindia.com",
            "Accept": "application/json, text/plain, */*",
            "Accept-Language": "en-US,en;q=0.9",
            "Sec-Fetch-Site": "same-site"})
        # 2. as a browser would: home page first for cookies
        if "bulk" not in found or "block" not in found:
            try:
                session.get("https://www.bseindia.com/", timeout=30)
            except Exception as exc:
                print("BSE home page not reachable:", type(exc).__name__)
            bse_try_all(session, "after home page: ", found, notes)
        if notes:
            print("BSE data service:", " | ".join(n for n in notes if n)[:900])
        if "bulk" in found:
            deals = found["bulk"] + found.get("block", [])
            note = "" if "block" in found else "block deals address not confirmed, bulk only"
            return deals, note, {}

        # last resort: the old report pages
        session.headers["Accept"] = "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8"
        session.headers.pop("Origin", None)
        for kind, urls in BSE_DEAL_PAGES:
            last = None
            for attempt in range(2):
                for url in urls:
                    try:
                        r = session.get(url, timeout=40)
                        if r.status_code != 200:
                            raise RuntimeError("BSE %s page answered %d (%s)" % (
                                kind, r.status_code, page_hint(r.text)))
                        got, on = parse_bse_deals(r.text, kind)
                        deals += got
                        last = None
                        break
                    except Exception as exc:
                        last = exc
                if last is None:
                    break
                time.sleep(int(os.environ.get("BSE_DEAL_RETRY_WAIT", "10")))
            if last is not None:
                errors[kind] = last
    return deals, "", errors


def nse_deal(r, kind):
    d = {"exch": "NSE", "kind": kind,
         "date": str(r.get("BD_DT_DATE") or pick(r, r"^date$", r"date|dt")),
         "code": str(r.get("BD_SYMBOL") or pick(r, r"symbol", r"scrip")),
         "company": str(r.get("BD_SCRIP_NAME") or pick(
             r, r"scrip.?name|company|security.?name|^name$", avoid=r"client") or r.get("BD_SYMBOL") or ""),
         "client": str(r.get("BD_CLIENT_NAME") or pick(r, r"client", r"party")),
         "side": str(r.get("BD_BUY_SELL") or pick(r, r"buy.?sell|transaction|deal.?type")),
         "qty": r.get("BD_QTY_TRD") or pick(r, r"qty|quantity"),
         "price": r.get("BD_TP_WATP") or pick(r, r"watp|price|rate")}
    # the same deal can come from both NSE feeds with different formatting
    d["id"] = short_id("D", "|".join([
        "NSE", kind, d["date"].upper()[:11], d["code"].upper(), norm(d["client"]),
        d["side"].upper()[:1], re.sub(r"\D", "", str(d["qty"]))]))
    return d


def nse_day(text):
    try:
        return datetime.strptime(str(text).strip()[:11], "%d-%b-%Y").date()
    except ValueError:
        return None


def fetch_nse_deals(start, today, full_days, reported=()):
    """NSE bulk and block deals. The latest day comes from the Large Deals feed (the
    data behind nseindia.in/market-data/large-deals, complete). Earlier days come from
    the deals report, which NSE cuts off at 70 rows a request. A cut-off day is fine if
    an earlier run read it in full (full_days); otherwise it is reported.
    Returns (deals, {problem: error}, per-day counts text, days read in full now)."""
    deals, errors, seen_ids, capped = [], {}, set(), set()

    def add(d):
        if d["client"].strip() and d["id"] not in seen_ids:
            seen_ids.add(d["id"])
            deals.append(d)

    snap_day, snap_ok = None, set()
    with nse_open() as api:
        # 1. the complete latest day
        try:
            data = api._transport.request(api.base_url + "/snapshot-capital-market-largedeal").json()
            snap_day = nse_day(data.get("as_on_date", ""))
            for key, kind in (("BULK_DEALS_DATA", "bulk"), ("BLOCK_DEALS_DATA", "block")):
                rows = [r for r in (data.get(key) or []) if isinstance(r, dict)]
                if key in data:
                    snap_ok.add(kind)
                print("NSE large deals %s: %d rows (as on %s)%s" % (
                    kind, len(rows), data.get("as_on_date", "?"),
                    " - fields: " + ", ".join(list(rows[0])[:10]) if rows else ""))
                for r in rows:
                    add(nse_deal(r, kind))
        except Exception as exc:
            print("NSE large deals feed failed:", type(exc).__name__, str(exc)[:200])

        # 2. the report, a day at a time, for catching up
        for option, kind in (("bulk_deals", "bulk"), ("block_deals", "block")):
            day, failed = start, None
            while day <= today:
                try:
                    rows = api.bulk_deals(option, from_date=day, to_date=day)
                except RuntimeError as exc:
                    rows = []
                    if not str(exc).startswith("No "):   # "No ... data available" = none that day
                        failed = exc
                except Exception as exc:
                    rows, failed = [], exc
                rows = [r for r in rows or [] if isinstance(r, dict)]
                if len(rows) >= 70:
                    capped.add((kind, day))
                for r in rows:
                    add(nse_deal(r, kind))
                day += timedelta(days=1)
            if failed is not None and kind not in snap_ok:
                errors[kind] = failed

    full_now = set()
    if snap_day:
        full_now = {snap_day.isoformat()}
    complete = set(full_days) | full_now
    # a day already reported as incomplete is not reported again every night
    missing = sorted((k, d) for k, d in capped
                     if d.isoformat() not in complete and d.isoformat() not in set(reported))
    if missing:
        errors["cut-off"] = RuntimeError("only the first 70 %s deals could be read for %s" % (
            "/".join(sorted({k for k, _ in missing})),
            ", ".join(sorted({d.strftime("%d %b") for _, d in missing}))))

    # per-day counts, to compare with NSE's own page
    parts = []
    for kind in ("bulk", "block"):
        per = {}
        for d in deals:
            if d["kind"] == kind:
                day = nse_day(d["date"])
                per[day] = per.get(day, 0) + 1
        items = []
        for day in sorted(x for x in per if x):
            note = ""
            if (kind, day) in capped and day != snap_day:
                if day.isoformat() in complete:
                    note = " (cut off at 70; read in full on an earlier run)"
                elif day.isoformat() in set(reported):
                    note = " (cut off at 70; incomplete, already reported)"
                else:
                    note = " (cut off at 70 - NOT complete)"
            items.append("%s %d%s" % (day.strftime("%d %b"), per[day], note))
        parts.append("%s: %s" % (kind, ", ".join(items) or "none"))
    return deals, errors, " | ".join(parts), full_now, sorted({d.isoformat() for _, d in missing})


def fmt_qty(q):
    try:
        n = int(float(str(q).replace(",", "")))
    except ValueError:
        return str(q)
    # Indian grouping: 12,34,567
    s, head = str(n), ""
    if len(s) > 3:
        head, s = s[:-3], s[-3:]
        while len(head) > 2:
            s = head[-2:] + "," + s
            head = head[:-2]
        s = head + "," + s
    return s


def scan_bulk_deals(state, mailer, run, today, today_str, first_run):
    deals = []
    try:
        got, note, errors = fetch_bse_deals()
        deals += got
        counts = "%d bulk, %d block deals%s" % (
            sum(d["kind"] == "bulk" for d in got), sum(d["kind"] == "block" for d in got),
            " (%s)" % note if note else "")
        for kind, exc in errors.items():
            print("BSE %s deals failed:" % kind, type(exc).__name__, str(exc)[:300])
        if not errors:
            run["bulk_bse"] = "OK - " + counts
        elif len(errors) == 2:
            run["bulk_bse"] = "FAILED (%s) - today's BSE deals were NOT checked" % type(
                errors["bulk"]).__name__
        else:
            run["bulk_bse"] = "FAILED for %s deals - not checked today; %s" % (
                ", ".join(errors), counts)
    except Exception as exc:
        run["bulk_bse"] = "FAILED (%s) - today's BSE deals were NOT checked" % type(exc).__name__
        print("BSE deals failed:", type(exc).__name__, str(exc)[:300])
    days = catch_up_days(state.get("bulk_nse_ok"), today, first_run)
    try:
        if "nse_full_days" not in state:
            # the version before this one read 25 and 26 Nov 2026 in full but did not
            # record it; remember them once so they are not reported as incomplete
            state["nse_full_days"] = ["2026-11-25", "2026-11-26"]
        # NSE sometimes does not answer for a while: try up to three times, a few
        # minutes apart, before giving up on the complete latest day
        tries = int(os.environ.get("NSE_TRIES", "3"))
        for attempt in range(tries):
            try:
                got, errors, counts, full_now, new_cut = fetch_nse_deals(
                    days[0], today, state.get("nse_full_days", []),
                    state.get("nse_cut_reported", []))
                if full_now or attempt == tries - 1:
                    break
                print("NSE large deals feed not read - trying again")
            except Exception as exc:
                if attempt == tries - 1:
                    raise
                print("NSE deals not reachable (%s) - trying again" % type(exc).__name__)
            time.sleep(int(os.environ.get("NSE_RETRY_WAIT", "120")))
        deals += got
        keep_days = (today - timedelta(days=10)).isoformat()
        state["nse_full_days"] = sorted(
            d for d in set(state.get("nse_full_days", [])) | full_now if d >= keep_days)
        state["nse_cut_reported"] = sorted(
            d for d in set(state.get("nse_cut_reported", [])) | set(new_cut) if d >= keep_days)
        for kind, exc in errors.items():
            print("NSE %s deals failed:" % kind, type(exc).__name__, str(exc)[:200])
        fetch_errors = {k: v for k, v in errors.items() if k != "cut-off"}
        if not fetch_errors:
            # a cut-off day cannot be fetched again in full, so do not keep catching up on it
            state["bulk_nse_ok"] = today_str
        if not errors:
            run["bulk_nse"] = "OK - " + counts
        elif "bulk" in errors and "block" in errors:
            run["bulk_nse"] = "FAILED (%s) - the next run catches up" % type(
                errors["bulk"]).__name__
        else:
            run["bulk_nse"] = "FAILED for %s (%s) - some NSE deals were NOT checked; %s" % (
                ", ".join(errors), str(list(errors.values())[0])[:90], counts)
    except Exception as exc:
        run["bulk_nse"] = "FAILED (%s) - the next run catches up" % type(exc).__name__
        print("NSE bulk/block deals failed:", type(exc).__name__, str(exc)[:200])

    for exch in ("BSE", "NSE"):
        mine = [d for d in deals if d["exch"] == exch]
        if mine:
            dates = sorted({d["date"][:11] for d in mine})
            print("%s deals read: %d, without a client name: %d, dates: %s, first clients: %s" % (
                exch, len(mine), sum(1 for d in mine if not d["client"].strip()),
                ", ".join(dates[:4]), " | ".join(d["client"] for d in mine[:3])))
    # Every deal fetched is checked on every run (a few hundred at most), so names
    # added to the list are also checked against deals seen before. A deal is emailed
    # once per watch name.
    found, keys = [], []
    for d in deals:
        for h in match_deal(BULK_NAMES, d["client"]):
            key = short_id("A", d["id"] + "|" + norm(h[0]))
            if key in state["alerted"] or key in keys:
                continue
            found.append((h, d))
            keys.append(key)
    run["bulk_checked"] = len(deals)
    # near misses: two or more whole words shared with a watch name, but no match
    words = [(n, {t for t in name_tokens(n) if len(t) > 1}) for n in BULK_NAMES]
    near = []
    for d in deals:
        if match_deal(BULK_NAMES, d["client"]):
            continue
        ct = {t for t in name_tokens(d["client"]) if len(t) > 1}
        for n, ws in words:
            if len(ws & ct) >= 2:
                line = "%s %s %s - %s - %s %s: listed as %r, your list has %r" % (
                    d["exch"], d["kind"], d["date"][:11], d["company"], d["side"],
                    fmt_qty(d["qty"]), d["client"], n)
                if line not in near:
                    near.append(line)
    run["bulk_near"] = near
    odd = [n for n in BULK_NAMES if re.search(r"[0-9\t]|^\W|\W$", n.strip()) and not n.strip().endswith(")")]
    run["bulk_list"] = "%d names%s%s" % (len(BULK_NAMES), (
        "; line numbers removed from %d lines" % NUMBERED.get("BULK_NAMES", 0)
        if NUMBERED.get("BULK_NAMES") else ""), (
        "; %d have digits or stray characters, e.g. line %d" % (len(odd), BULK_NAMES.index(odd[0]) + 1)
        if odd else ", all look clean"))
    if found:
        names = []
        for h, _ in found:
            if h[0] not in names:
                names.append(h[0])
        lines = []
        for h, d in found:
            label = "MATCH" if h[1] == "exact" else "POSSIBLE MATCH"
            lines.append("%s: %s\n   listed as : %s\n   deal      : %s %s deal %s - %s (%s) - %s %s shares @ Rs %s\n" % (
                label, h[0], d["client"], d["exch"], d.get("kind", "bulk"), d["date"],
                d["company"], d["code"],
                d["side"], fmt_qty(d["qty"]), d["price"]))
        lines += ["BSE: " + BSE_BULK_URL + " (block deals: block_deals.aspx)",
                  "NSE: https://www.nseindia.in/market-data/large-deals"]
        sure = any(h[1] == "exact" for h, _ in found)
        kinds = sorted({d.get("kind", "bulk") for _, d in found}, reverse=True)
        subject = "%s DEAL %s: %s" % ("/".join(k.upper() for k in kinds),
                                      "MATCH" if sure else "POSSIBLE MATCH", ", ".join(names))
        if len(found) > 1:
            subject += " (%d deals)" % len(found)
        mailer.send(subject, "\n".join(lines))
        run["bulk_match"] = len(found)
    # remembered only once the alert has gone out
    for key in keys:
        state["alerted"][key] = "D"
        state["alerted_on"][key] = today_str


# --- email -------------------------------------------------------------------
class Mailer:
    def __init__(self):
        self.conn = None
        self.sent = 0

    def send(self, subject, body):
        if DRY_RUN:
            print("\n=== EMAIL ===\nSubject: " + subject + "\n" + body)
            self.sent += 1
            return
        if not (EMAIL_USER and EMAIL_PASS and EMAIL_TO):
            raise RuntimeError("Email secrets are missing - see SETUP.md")
        msg = EmailMessage()
        msg["From"] = EMAIL_USER
        msg["To"] = ", ".join(EMAIL_TO)
        msg["Subject"] = subject[:240]
        msg.set_content(body)
        for attempt in range(2):
            try:
                if self.conn is None:
                    self.conn = smtplib.SMTP_SSL(SMTP_HOST, SMTP_PORT, timeout=30)
                    self.conn.login(EMAIL_USER, EMAIL_PASS)
                self.conn.send_message(msg)
                self.sent += 1
                return
            except Exception:
                self.conn = None
                if attempt == 1:
                    raise

    def close(self):
        try:
            if self.conn:
                self.conn.quit()
        except Exception:
            pass


def describe(item):
    lines = [
        "Company : %s (%s %s)" % (item["company"], item["exch"], item["code"]),
        "Filed   : %s" % item["time"],
        "Subject : %s" % item["subject"],
    ]
    if item["summary"]:
        lines.append("Summary : %s" % item["summary"][:600])
    if item["pdfs"]:
        lines.append("Document: %s" % item["pdfs"][0])
    if item["page"]:
        lines.append("Company page: %s" % item["page"])
    return "\n".join(lines)


def hit_lines(hits):
    out = []
    for name, kind, ctx in hits:
        label = "MATCH" if kind == "exact" else "POSSIBLE MATCH (words found close together)"
        out.append("%s: %s\n   ...%s..." % (label, name, ctx))
    return "\n".join(out)


# --- deciding and alerting ---------------------------------------------------
def filed_on(item):
    stamp = item.get("time") or ""
    for fmt, size in (("%Y-%m-%d", 10), ("%d-%b-%Y", 11)):
        try:
            return datetime.strptime(stamp[:size], fmt).strftime("%Y-%m-%d")
        except ValueError:
            pass
    return datetime.now(IST).strftime("%Y-%m-%d")


def already_alerted(state, group, item, hits):
    """Stops the same match being emailed twice (both exchanges, or repeat filings)."""
    names = ",".join(sorted(h[0] for h in hits))
    raw = "|".join([EMAIL_PASS or "x", group, norm(item["company"]), filed_on(item), names])
    key = hashlib.sha1(raw.encode()).hexdigest()[:14]
    if key in state["alerted"]:
        return True
    state["alerted"][key] = item["exch"][0]
    state["alerted_on"][key] = datetime.now(IST).strftime("%Y-%m-%d")
    return False


def match_label(hits):
    sure = any(h[1] == "exact" for h in hits)
    return ("MATCH" if sure else "POSSIBLE MATCH") + ": " + ", ".join(h[0] for h in hits)


def link_of(item):
    return (item["pdfs"] or [item["page"]])[0]


def handle(job, state, mailer, deadline, run):
    """Returns True if a document was opened."""
    item, kind = job["item"], job["kind"]
    meta = " ".join([item["subject"], item["summary"], item["category"]])

    if kind == "sast" and item.get("row"):
        # NSE's SAST list: the names are in the data itself
        run["sast_checked"] += 1
        hits = match_names(SAST_NAMES, norm(meta))
        if (hits or SAST_ALERT_ALL) and not already_alerted(state, "sast", item, hits):
            mailer.send("SAST %s - %s" % (match_label(hits), item["company"]) if hits
                        else "SAST filing: %s" % item["company"],
                        (hit_lines(hits) + "\n\n" if hits else "") + describe(item))
            run["sast_match"] += bool(hits)
        return False

    # board-meeting documents are numerous, so only their first pages get OCR
    text, readable = read_document(item, deadline, 2 if kind == "pref_deep" else 10)
    run["opened" if readable else "unopened"] += 1
    everything = norm(meta + " " + text)

    if kind == "sast":
        run["sast_checked"] += 1
        hits = match_names(SAST_NAMES, everything)
        if (hits or SAST_ALERT_ALL) and not already_alerted(state, "sast", item, hits):
            mailer.send("SAST %s - %s" % (match_label(hits), item["company"]) if hits
                        else "SAST filing: %s" % item["company"],
                        (hit_lines(hits) + "\n\n" if hits else "") + describe(item))
            run["sast_match"] += bool(hits)
        if not hits and not readable:
            run["unread_sast"].append([item["company"], link_of(item)])
        return True

    note = ""
    if kind == "pref_deep":
        found = PREF_TEXT.search(text)
        if not found:
            return True
        snippet = " ".join(text[max(0, found.start() - 200): found.end() + 250].split())
        note = ("The subject line does not say 'preferential' - it was found inside "
                "the document, so this may be a passing reference:\n   ..."
                + snippet + "...\n\n")
    run["pref_found"] += 1

    hits = match_names(ALLOTTEE_NAMES, everything)
    if not hits and not readable:
        run["unread_pref"].append([item["company"], link_of(item)])
    if not (hits or PREF_ALERT_ALL) or already_alerted(state, "pref", item, hits):
        return True
    if hits:
        mailer.send("PREF %s - %s" % (match_label(hits), item["company"]),
                    hit_lines(hits) + "\n\n" + note + describe(item))
        run["pref_match"] += 1
    else:
        mailer.send("PREF ISSUE: %s (no watchlist name)" % item["company"],
                    note + describe(item))
    return True


def classify(item):
    meta = " ".join([item["subject"], item["summary"], item["category"]])
    kinds = []
    if PREF_META.search(meta):
        kinds.append("pref_meta")
    elif DEEP_META.search(meta) and item["pdfs"]:
        kinds.append("pref_deep")
    if (SAST_META.search(meta) and not SAST_SKIP.search(meta)
            and (SAST_NAMES or SAST_ALERT_ALL)):
        kinds.append("sast")
    return kinds


# --- state -------------------------------------------------------------------
def load_state():
    state = {}
    try:
        with open(STATE_FILE) as fh:
            state = json.load(fh)
    except Exception:
        pass
    state.setdefault("seen", {})
    state.setdefault("pending", [])
    state.setdefault("alerted", {})
    state.setdefault("alerted_on", {})
    return state


def send_summary(run, mailer, when):
    def feed(status, counts):
        if status == "OK":
            return "OK - %s" % ", ".join("%s: %d" % kv for kv in counts.items())
        return status
    matches = run["pref_match"] + run["sast_match"] + run["bulk_match"]
    lines = [
        "Scanner run of %s IST." % when.strftime("%d %b %Y, %H:%M"),
        "",
        "Name matches emailed  : %d (preferential %d, SAST %d, bulk/block deals %d)" % (
            matches, run["pref_match"], run["sast_match"], run["bulk_match"]),
        "New filings checked   : BSE %d, NSE %d" % (run["new_BSE"], run["new_NSE"]),
        "Preferential filings  : %d found and checked against your %d names" % (
            run["pref_found"], len(ALLOTTEE_NAMES)),
        "SAST filings          : %d checked against your %d names" % (
            run["sast_checked"], len(SAST_NAMES)),
        "Documents             : %d read, %d could not be read" % (
            run["opened"], run["unopened"]),
        "",
        "BSE feed              : %s" % feed(run["bse"], run["bse_counts"]),
        "NSE feed              : %s" % feed(run["nse"], run["nse_counts"]),
        "NSE SAST list         : %s" % run["nse_sast"],
        "",
        "Bulk + block deals    : %d deals checked against your %d names" % (
            run["bulk_checked"], len(BULK_NAMES)),
        "BSE bulk/block deals  : %s" % run["bulk_bse"],
        "NSE bulk/block deals  : %s" % run["bulk_nse"],
        "Bulk deal name list   : %s" % run.get("bulk_list", "not checked"),
    ]
    if run.get("bulk_near"):
        lines += ["", "Close but NOT matched (%d) - check these by eye:" % len(run["bulk_near"])]
        lines += ["  " + x for x in run["bulk_near"][:25]]
    if run["bse"] != "OK":
        lines += ["", "BSE filings were NOT checked in this run. The next run catches "
                      "up automatically; you can also press Run workflow now."]
    if run["left"]:
        lines += ["", "%d documents were left for the next run (time limit)." % run["left"]]
    for title, rows in (("Preferential issue filings", run["unread_pref"]),
                        ("SAST filings", run["unread_sast"])):
        if rows:
            lines += ["", "%s whose document could not be read (%d) - names were NOT "
                          "checked, open these yourself:" % (title, len(rows))]
            lines += ["  %s  %s" % (c, u) for c, u in rows[:150]]
    flag = "" if run["bse"] == "OK" else "BSE FAILED - "
    if run["bulk_bse"].startswith("FAILED") or run["bulk_nse"].startswith("FAILED"):
        flag += "BULK DEALS FAILED - "
    mailer.send("%sScanner summary %s: %d name match%s" % (
        flag, when.strftime("%d %b"), matches, "" if matches == 1 else "es"),
        "\n".join(lines))


# --- main --------------------------------------------------------------------
def catch_up_days(last_ok, today, first_run):
    """Dates to ask for: from the last night that worked (so a failed night is
    caught up automatically), at most 5 days back."""
    start = today if first_run else today - timedelta(days=1)
    if last_ok:
        try:
            start = min(start, datetime.strptime(last_ok, "%Y-%m-%d").date())
        except ValueError:
            pass
    start = max(start, today - timedelta(days=5))
    return [start + timedelta(days=n) for n in range((today - start).days + 1)]


def main():
    started = time.time()
    deadline = started + TIME_BUDGET
    now = datetime.now(IST)
    today = now.date()
    today_str = today.strftime("%Y-%m-%d")
    state = load_state()
    first_run = not state["seen"]
    mailer = Mailer()
    failed = False

    run = {"new_BSE": 0, "new_NSE": 0, "pref_found": 0, "pref_match": 0,
           "sast_checked": 0, "sast_match": 0, "opened": 0, "unopened": 0,
           "unread_pref": [], "unread_sast": [], "left": 0,
           "bse": "not run", "nse": "not run", "nse_sast": "not run",
           "bse_counts": {}, "nse_counts": {},
           "bulk_checked": 0, "bulk_match": 0,
           "bulk_bse": "not run", "bulk_nse": "not run"}
    state.pop("day", None)

    # 1. fetch
    items = []
    fixture = os.environ.get("SCANNER_FIXTURE")
    if fixture:
        with open(fixture) as fh:
            items = [i for i in json.load(fh) if i["id"] not in state["seen"]]
        run["bse"] = run["nse"] = "OK"
    else:
        try:
            days = catch_up_days(state.get("bse_ok"), today, first_run)
            got, run["bse_counts"] = fetch_bse(state["seen"], days)
            items += got
            state["bse_ok"] = today_str
            run["bse"] = "OK"
        except Exception as exc:
            failed = True
            run["bse"] = "FAILED"
            print("BSE fetch failed:", type(exc).__name__, str(exc)[:200])
        days = catch_up_days(state.get("nse_ok"), today, first_run)
        try:
            tries = int(os.environ.get("NSE_TRIES", "3"))
            for attempt in range(tries):
                try:
                    got, run["nse_counts"] = fetch_nse(state["seen"], days[0], today)
                    break
                except Exception as exc:
                    if attempt == tries - 1:
                        raise
                    print("NSE announcements not reachable (%s) - trying again" % type(exc).__name__)
                    time.sleep(int(os.environ.get("NSE_RETRY_WAIT", "120")))
            items += got
            if sum(run["nse_counts"].values()):
                state["nse_ok"] = today_str
                run["nse"] = "OK"
                if NSE_MOVED:
                    run["nse_counts"]["via " + NSE_MOVED[0]] = 1
            else:
                run["nse"] = "connected but returned no filings - coverage was BSE only"
        except Exception as exc:
            run["nse"] = "NOT reachable - coverage was BSE only"
            print("NSE not reachable this run:", type(exc).__name__, str(exc)[:200])
        if SAST_NAMES or SAST_ALERT_ALL:
            try:
                got, n = fetch_nse_sast(state["seen"], days[0], today)
                items += got
                run["nse_sast"] = "OK - %d listed" % n
            except Exception as exc:
                run["nse_sast"] = "not available (%s)" % type(exc).__name__
                print("NSE SAST list not available:", type(exc).__name__, str(exc)[:150])
        else:
            run["nse_sast"] = "skipped (no SAST names set)"
    for exch in ("BSE", "NSE"):
        run["new_" + exch] = sum(1 for i in items if i["exch"] == exch)
    print("Filings listed by each feed for the dates checked (including ones seen "
          "before) - BSE: %s | NSE: %s | NSE SAST list: %s" % (
              run["bse_counts"] or run["bse"], run["nse_counts"] or run["nse"],
              run["nse_sast"]))

    # 1b. bulk deals (quick, so they go out before the long document work)
    if BULK_NAMES and (not fixture or os.environ.get("BULK_TEST")):
        try:
            scan_bulk_deals(state, mailer, run, today, today_str, first_run)
        except Exception as exc:
            failed = True
            print("bulk deal alert failed, will retry:", type(exc).__name__, str(exc)[:200])
    elif not BULK_NAMES:
        run["bulk_bse"] = run["bulk_nse"] = "skipped (no names set)"

    # 2. queue the interesting ones
    jobs = state["pending"]
    for item in items:
        state["seen"][item["id"]] = today_str
        for kind in (["sast"] if item.get("row") else classify(item)):
            jobs.append({"item": item, "kind": kind, "queued": today_str})
    order = {"pref_meta": 0, "sast": 1, "pref_deep": 2}
    jobs.sort(key=lambda j: order.get(j["kind"], 9))

    # 3. work through the queue within the time budget
    remaining, opened = [], 0
    for idx, job in enumerate(jobs):
        if time.time() > deadline or opened >= MAX_DOCS:
            remaining = jobs[idx:]
            break
        try:
            if handle(job, state, mailer, deadline, run):
                opened += 1
        except Exception as exc:
            # most likely the email failed - keep the job and try again next run
            failed = True
            print("alert failed, will retry:", type(exc).__name__, str(exc)[:200])
            remaining = jobs[idx:]
            break
    cutoff = (today - timedelta(days=3)).strftime("%Y-%m-%d")
    state["pending"] = [j for j in remaining if j.get("queued", today_str) >= cutoff]

    run["left"] = len(state["pending"])

    # 4. summary of this run
    try:
        send_summary(run, mailer, now)
    except Exception as exc:
        failed = True
        print("summary email failed:", type(exc).__name__)

    # 5. tidy up and save
    keep = (today - timedelta(days=7)).strftime("%Y-%m-%d")
    state["seen"] = {k: v for k, v in state["seen"].items() if v >= keep}
    state["alerted_on"] = {k: v for k, v in state["alerted_on"].items() if v >= keep}
    state["alerted"] = {k: v for k, v in state["alerted"].items()
                        if k in state["alerted_on"]}
    with open(STATE_FILE, "w") as fh:
        json.dump(state, fh, separators=(",", ":"))
    mailer.close()
    print("new filings: %d | documents read: %d, unreadable: %d | name matches: %d | "
          "left for next run: %d | emails sent: %d | %.0fs" % (
              len(items), run["opened"], run["unopened"],
              run["pref_match"] + run["sast_match"] + run["bulk_match"], len(state["pending"]),
              mailer.sent, time.time() - started))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
