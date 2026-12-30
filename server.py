from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import copy
from datetime import datetime
import json
import os
import random
import re
import threading
import time
import unicodedata

from flask import Flask, jsonify, request, send_file, Response
import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry

app = Flask(__name__)
app.config["JSON_SORT_KEYS"] = False

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
STATE_FILE = os.environ.get("STATE_FILE", os.path.join(BASE_DIR, "state.json"))

STATE_VERSION = 2
DEFAULT_BATCH_SIZE = 100
MAX_BATCH_SIZE = 500
MAX_SCAN_FAILS = 4
MIN_MOQ = 5
MAX_MOQ = 200
DEFAULT_MAX_COMMENTS_SCAN = 100
MAX_COMMENTS_SCAN_CAP = 1000
PARK_SEC = 86400
APIFY_BATCH_SIZE = int(os.environ.get("APIFY_BATCH_SIZE", "30"))
MAX_WORKERS = int(os.environ.get("MAX_WORKERS", "6"))

CANCEL_STATES = ("cancel", "cancelled", "canceled", "fail", "failed", "error", "refund")
DONE_STATES = ("complete", "completed", "done", "finished", "success")
FUNDS_HINTS = (
    "not enough funds", "insufficient funds", "not enough balance", "insufficient balance",
    "low balance", "no funds", "not enough money", "balance is not enough", "no balance",
)

APIFY_ACTOR_ID = os.environ.get("APIFY_ACTOR_ID", "serpdata~tiktok-comments-scraper").strip().replace("/", "~")
APIFY_TOKEN = os.environ.get("APIFY_TOKEN", "").strip()

NUMERIC_KEYS = {
    "wait_before_check_sec", "recheck_interval_sec", "status_poll_sec", "max_wait_rounds",
    "panel_status_poll_sec", "max_check_window_sec", "batch_size", "moq", "likes_min", "likes_max",
    "delay_sec", "max_comments_scan", "like_verify_sec", "like_max_attempts",
}
BOOL_KEYS = {"auto_likes", "allow_dom_cid_likes", "auto_scan_when_done"}
LIST_KEYS = {"match_keywords", "titles", "authors", "comment_pool", "reply_pool"}
STR_KEYS = {"like_link_param", "like_username_param", "like_link_style"}

HOMOGLYPH_MAP = str.maketrans({
    "а": "a", "е": "e", "і": "i", "ï": "i", "î": "i", "í": "i",
    "о": "o", "р": "p", "с": "c", "х": "x", "у": "y", "к": "k",
    "м": "m", "т": "t", "н": "h", "в": "b", "г": "g", "ѕ": "s",
    "ј": "j", "Ӏ": "l", "ӏ": "l", "|": "l",
})

HTTP = requests.Session()
HTTP.headers.update({
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) Chrome/131.0.0.0 Safari/537.36",
    "Accept": "application/json, text/plain, */*",
})
_retry = Retry(
    total=2,
    backoff_factor=0.7,
    status_forcelist=(429, 500, 502, 503, 504),
    allowed_methods=frozenset(["GET", "POST"]),
    raise_on_status=False,
)
_adapter = HTTPAdapter(max_retries=_retry, pool_connections=20, pool_maxsize=20)
HTTP.mount("https://", _adapter)
HTTP.mount("http://", _adapter)

DEFAULT_STATE = {
    "version": STATE_VERSION,
    "paused": False,
    "alert": "",
    "alert_at": "",
    "stats": {"day": "", "done": 0, "failed": 0},
    "config": {
        "comment_panel": {"name": "Comment Panel", "api_url": "", "api_key": "", "service_id": ""},
        "like_panel": {"name": "Like Panel", "api_url": "", "api_key": "", "service_id": ""},
        "reply_panel": {"name": "Reply Panel", "api_url": "", "api_key": "", "service_id": ""},
        "auto_likes": True,
        "allow_dom_cid_likes": True,
        "auto_scan_when_done": False,
        "like_link_param": "comment_id",
        "like_username_param": "username",
        "like_link_style": "separate",
        "like_verify_sec": 15,
        "like_max_attempts": 3,
        "auto_replies": False,
        "wait_before_check_sec": 20,
        "recheck_interval_sec": 15,
        "status_poll_sec": 30,
        "max_wait_rounds": 6,
        "panel_status_poll_sec": 12,
        "max_check_window_sec": 600,
        "batch_size": DEFAULT_BATCH_SIZE,
        "moq": 5,
        "likes_min": 300,
        "likes_max": 1100,
        "delay_sec": 3,
        "max_comments_scan": DEFAULT_MAX_COMMENTS_SCAN,
        "match_keywords": [],
        "titles": [],
        "authors": [],
        "comment_pool": [],
        "reply_pool": [],
    },
    "balances": {
        "comment": {"balance": 0.0, "error": ""},
        "like": {"balance": 0.0, "error": ""},
        "reply": {"balance": 0.0, "error": ""},
    },
    "active_jobs": [],
    "pending_queue": [],
    "done_jobs": [],
    "failed_jobs": [],
    "logs": [],
}

lock = threading.RLock()
in_flight: set[str] = set()
scan_lock = threading.Lock()
executor = ThreadPoolExecutor(max_workers=MAX_WORKERS)


class PanelFundsError(RuntimeError):
    def __init__(self, msg: str, panel: str = "panel"):
        super().__init__(msg)
        self.panel = panel


class ApifyLimitError(RuntimeError):
    pass


def now_str() -> str:
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def _today() -> str:
    return datetime.now().strftime("%Y-%m-%d")


def _is_done(status: str) -> bool:
    low = (status or "").lower()
    return any(k in low for k in DONE_STATES) or "partial" in low


def _extract_video_id(url: str) -> str:
    m = re.search(r"/(?:video|photo)/(\d+)", url or "")
    if m:
        return m.group(1)
    if re.fullmatch(r"\d{6,25}", (url or "").strip()):
        return url.strip()
    return ""


def _norm_url(url: str) -> str:
    return (url or "").strip().split("?")[0].rstrip("/").lower()


def add_log(msg: str, persist: bool = False):
    line = f"[{datetime.now().strftime('%H:%M:%S')}] {msg}"
    with lock:
        state["logs"].append(line)
        state["logs"] = state["logs"][-250:]
        if persist:
            save_state_unlocked()
    print(line, flush=True)


def _atomic_write_json(path: str, payload: dict):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, ensure_ascii=False)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def _merge_panel(default_p: dict, loaded_p) -> dict:
    if not isinstance(loaded_p, dict):
        return copy.deepcopy(default_p)
    return {
        "name": str(loaded_p.get("name") or default_p["name"]),
        "api_url": str(loaded_p.get("api_url") or ""),
        "api_key": str(loaded_p.get("api_key") or ""),
        "service_id": str(loaded_p.get("service_id") or ""),
    }


def _fresh_stats() -> dict:
    return {"day": _today(), "done": 0, "failed": 0}


def load_state() -> dict:
    merged = copy.deepcopy(DEFAULT_STATE)
    loaded_version = 0
    if os.path.exists(STATE_FILE):
        try:
            with open(STATE_FILE, "r", encoding="utf-8") as f:
                loaded = json.load(f)
            if isinstance(loaded, dict):
                loaded_version = int(loaded.get("version") or 0)
                merged.update({k: v for k, v in loaded.items() if k not in ("config", "version")})
                lc = loaded.get("config") or {}
                merged["config"] = {**DEFAULT_STATE["config"], **lc}
                for pkey in ("comment_panel", "like_panel", "reply_panel"):
                    merged["config"][pkey] = _merge_panel(DEFAULT_STATE["config"][pkey], lc.get(pkey))
        except Exception as exc:
            print(f"[WARN] Could not load state.json: {exc}", flush=True)
    if loaded_version < 2:
        try:
            if int(merged["config"].get("batch_size") or 0) < DEFAULT_BATCH_SIZE:
                merged["config"]["batch_size"] = DEFAULT_BATCH_SIZE
        except (TypeError, ValueError):
            merged["config"]["batch_size"] = DEFAULT_BATCH_SIZE
    merged["version"] = STATE_VERSION
    for bucket in ("active_jobs", "pending_queue", "done_jobs", "failed_jobs", "logs"):
        if not isinstance(merged.get(bucket), list):
            merged[bucket] = []
    st = merged.get("stats")
    if not isinstance(st, dict) or st.get("day") != _today():
        merged["stats"] = _fresh_stats()
    return merged


def save_state_unlocked():
    try:
        _atomic_write_json(STATE_FILE, state)
    except Exception:
        pass


state = load_state()


def _bump_stat(key: str, n: int = 1):
    with lock:
        st = state.get("stats") or {}
        if st.get("day") != _today():
            st = _fresh_stats()
        st[key] = int(st.get(key) or 0) + n
        state["stats"] = st


def _set_alert(msg: str):
    with lock:
        state["alert"] = msg
        state["alert_at"] = now_str()
        save_state_unlocked()


def _looks_like_funds(msg: str) -> bool:
    low = (msg or "").lower()
    return any(h in low for h in FUNDS_HINTS)


def spin(text: str) -> str:
    pattern = re.compile(r"\{([^{}]+)\}")
    while True:
        m = pattern.search(text)
        if not m:
            break
        text = text[:m.start()] + random.choice(m.group(1).split("|")) + text[m.end():]
    return " ".join(text.split())


def build_comments_batch(count: int) -> tuple[list[str], str]:
    with lock:
        cfg = copy.deepcopy(state["config"])
    titles = [t.strip() for t in (cfg.get("titles") or []) if t.strip()]
    authors = [a.strip() for a in (cfg.get("authors") or []) if a.strip()]
    pool = [p.strip() for p in (cfg.get("comment_pool") or []) if p.strip()]
    title = random.choice(titles) if titles else ""
    author = random.choice(authors) if authors else ""
    target_n = max(MIN_MOQ, min(MAX_MOQ, int(count or MIN_MOQ)))
    if not pool:
        base = " ".join(x for x in [title, author] if x).strip() or "Great post"
        return [base for _ in range(target_n)], title
    out, seen, guard = [], set(), 0
    while len(out) < target_n and guard < target_n * 30:
        guard += 1
        tpl = random.choice(pool).replace("{TITLE}", title).replace("{AUTHOR}", author)
        txt = spin(tpl)
        if txt and txt not in seen:
            seen.add(txt)
            out.append(txt)
    while len(out) < target_n:
        out.append(spin(random.choice(pool).replace("{TITLE}", title).replace("{AUTHOR}", author)))
    return out[:target_n], title


def _norm_text(s: str) -> str:
    norm = unicodedata.normalize("NFKD", s or "")
    low = "".join(ch for ch in norm if not unicodedata.combining(ch)).lower().translate(HOMOGLYPH_MAP)
    return " ".join(re.sub(r"[^a-z0-9]+", " ", low).split()).strip()


def match_comments(all_comments: list[dict], title_var: str = "", sent_comments: list[str] | None = None) -> list[dict]:
    with lock:
        cfg = copy.deepcopy(state["config"])

    def collect(terms) -> set[str]:
        out = set()
        for t in terms:
            n = _norm_text(str(t))
            if len(n) >= 2:
                out.add(n)
        return out

    pools: list[set[str]] = []
    if cfg.get("match_keywords"):
        pools.append(collect(cfg.get("match_keywords")))
    else:
        extra = list(cfg.get("titles") or []) + list(cfg.get("authors") or [])
        if title_var:
            extra.append(title_var)
        pools.append(collect(extra))
    if sent_comments:
        pools.append({_norm_text(s)[:40] for s in sent_comments if len(_norm_text(s)) >= 10})

    has_phrases = any(pools)
    for phrases in pools:
        if not phrases:
            continue
        hits = [c for c in all_comments
                if c.get("cid") and any(p in _norm_text(c.get("text") or "") for p in phrases)]
        if hits:
            return hits
    if not has_phrases:
        # Bez ijedne fraze za match (npr. "just search" bez keywords) -> svi komentari su kandidati.
        return [c for c in all_comments if c.get("cid")]
    return []


def parse_count(val) -> int:
    if val is None:
        return 0
    if isinstance(val, (int, float)):
        return max(0, int(val))
    digits = re.findall(r"\d+", str(val).replace(",", ""))
    return int(digits[0]) if digits else 0


def compute_like_quantity(cfg: dict) -> tuple[int, str]:
    lo = max(10, int(cfg.get("likes_min") or 300))
    hi = max(lo, int(cfg.get("likes_max") or 1100))
    qty = random.randint(lo, hi)
    return qty, f"range={lo}-{hi}"


def _apify_input_value(url: str) -> str:
    """Actor prima link ili goli video ID; photo postove šaljemo kao ID."""
    if "/photo/" in (url or ""):
        vid = _extract_video_id(url)
        if vid:
            return vid
    return url


def fetch_comments_batch_via_apify(video_urls: list[str], max_comments: int = 100) -> dict[str, list[dict]]:
    """SerpData TikTok Comments Scraper (serpdata~tiktok-comments-scraper).

    Input:  videos[], maxCommentsPerVideo
    Output: 1 dataset item po videu, komentari u item["comments"]
    -> ovdje se flattenira i grupira po video ID-u i po URL-u.
    """
    token = os.environ.get("APIFY_TOKEN", APIFY_TOKEN).strip()
    if not token:
        raise RuntimeError("Missing APIFY_TOKEN env variable on Railway")
    actor = (
        os.environ.get("APIFY_ACTOR_ID", APIFY_ACTOR_ID)
        .strip()
        .replace("/", "~")
        or "serpdata~tiktok-comments-scraper"
    )
    limit = max(10, min(10000, int(max_comments or 100)))
    endpoint = (
        f"https://api.apify.com/v2/acts/{actor}/run-sync-get-dataset-items"
        f"?token={token}&unwind=comments&clean=true&format=json"
    )
    payload = {
        "videos": [_apify_input_value(u) for u in video_urls],
        "maxCommentsPerVideo": limit,
    }
    resp = HTTP.post(endpoint, json=payload, timeout=300)
    if resp.status_code in (402, 403):
        raise ApifyLimitError(f"Apify HTTP {resp.status_code}: {resp.text[:200]}")
    if resp.status_code >= 400:
        raise RuntimeError(f"Apify HTTP {resp.status_code}: {resp.text[:200]}")

    try:
        data = resp.json()
    except Exception:
        raise RuntimeError(f"Apify non-JSON ({resp.status_code}): {resp.text[:200]}")
    if isinstance(data, dict):
        err = data.get("error")
        msg = err.get("message") if isinstance(err, dict) else (str(err) if err else "")
        raise RuntimeError(f"Apify error: {(msg or str(data))[:200]}")
    if not isinstance(data, list):
        raise RuntimeError(f"Apify unexpected payload: {str(data)[:200]}")

    add_log(f"Apify raw items: {len(data)} (limit {limit}/video)")

    # mapa id/url -> originalni URL posla, da se rezultat vrati pravom jobu
    by_id: dict[str, str] = {}
    by_url: dict[str, str] = {}
    for u in video_urls:
        vid = _extract_video_id(u)
        if vid:
            by_id[vid] = u
        by_url[_norm_url(u)] = u

    grouped: dict[str, list[dict]] = {}
    err_items = 0
    for item in data:
        if not isinstance(item, dict):
            continue
        if item.get("errorCode"):
            err_items += 1
            continue
        wrapper_vid = str(item.get("videoId") or item.get("awemeId") or "").strip()
        wrapper_url = str(
            item.get("input")
            or item.get("videoWebUrl")
            or item.get("submittedVideoUrl")
            or item.get("videoUrl")
            or ""
        ).strip()
        inner = item.get("comments") if isinstance(item.get("comments"), list) else [item]

        for c in inner:
            if not isinstance(c, dict):
                continue
            cid = str(c.get("cid") or c.get("id") or c.get("commentId") or "").strip()
            if not cid:
                continue
            au = c.get("author") if isinstance(c.get("author"), dict) else {}
            uo = c.get("user") if isinstance(c.get("user"), dict) else {}
            comment = {
                "cid": cid,
                "text": str(c.get("text") or c.get("comment") or c.get("content") or ""),
                "likes": parse_count(c.get("likes") or c.get("diggCount") or c.get("likeCount")),
                "replies": parse_count(c.get("replies") or c.get("replyCommentTotal") or c.get("repliesCount")),
                "username": str(
                    au.get("username")
                    or uo.get("uniqueId")
                    or c.get("uniqueId")
                    or c.get("username")
                    or ""
                ).strip().lstrip("@"),
            }
            vid = str(c.get("videoId") or c.get("awemeId") or wrapper_vid or "").strip()
            vurl = wrapper_url or str(c.get("input") or "")

            keys = set()
            if vid:
                keys.add(f"id:{vid}")
                if vid in by_id:
                    keys.add(f"url:{_norm_url(by_id[vid])}")
            if vurl:
                digits = re.sub(r"\D", "", vurl)
                if digits:
                    keys.add(f"id:{digits}")
                if vurl.startswith("http"):
                    keys.add(f"url:{_norm_url(vurl)}")
            if not keys and len(video_urls) == 1:
                single_vid = _extract_video_id(video_urls[0])
                if single_vid:
                    keys.add(f"id:{single_vid}")
                keys.add(f"url:{_norm_url(video_urls[0])}")
            for k in keys:
                grouped.setdefault(k, []).append(comment)

    if err_items:
        add_log(f"Apify vratio {err_items} error item(a)")
    if not grouped:
        add_log("Apify nije vratio nijedan komentar (prazan dataset / photo post / limit)")
    return grouped


def panel_api(url: str, key: str, payload: dict, panel: str = "panel") -> dict:
    clean_url = (url or "").strip().rstrip("/")
    if not clean_url:
        raise RuntimeError("Missing Panel API URL")
    if not re.match(r"^https?://", clean_url, re.I):
        clean_url = "https://" + clean_url
    resp = HTTP.post(clean_url, data={"key": (key or "").strip(), **payload}, timeout=25)
    try:
        data = resp.json()
    except Exception:
        raise RuntimeError(f"Bad JSON from {panel} ({resp.status_code}): {resp.text[:120]}")
    if isinstance(data, dict) and data.get("error"):
        msg = str(data["error"])
        if _looks_like_funds(msg):
            raise PanelFundsError(msg, panel)
        raise RuntimeError(msg)
    return data


def refresh_order_status(job: dict, cfg: dict) -> str:
    order_id = str(job.get("order_id") or "").strip()
    cp = cfg.get("comment_panel") or {}
    if not order_id or not cp.get("api_url") or not cp.get("api_key"):
        return str(job.get("order_status") or "")
    res = panel_api(cp["api_url"], cp["api_key"], {"action": "status", "order": order_id}, "comment panel")
    status = str(res.get("status") or res.get("order_status") or "Unknown").strip()

    total = int(job.get("order_total") or len(job.get("sent_comments") or []) or 0)
    start = parse_count(res.get("start_count"))
    remains = parse_count(res.get("remains"))
    known = bool(start or remains)
    delivered = max(0, start - remains) if known else int(job.get("order_delivered") or 0)
    if total:
        delivered = min(delivered, total)

    with lock:
        job["order_status"] = status
        job["delivery_known"] = known
        job["order_delivered"] = delivered
        job["order_total"] = total
        job["updated_at"] = now_str()
        save_state_unlocked()
    return status


def fetch_panel_balance(panel_key: str, cfg: dict) -> dict:
    p = cfg.get(panel_key) or {}
    name = "comment" if panel_key == "comment_panel" else "like"
    if not p.get("api_url") or not p.get("api_key"):
        return {"balance": 0.0, "error": "not configured"}
    res = panel_api(p["api_url"], p["api_key"], {"action": "balance"}, f"{name} panel")
    raw = res.get("balance", res.get("funds", 0)) if isinstance(res, dict) else res
    try:
        bal = float(str(raw).replace(",", "."))
    except (TypeError, ValueError):
        bal = 0.0
    return {"balance": bal, "error": ""}


def build_like_payload(cfg: dict, video_url: str, cid: str, username: str) -> tuple[str, dict]:
    param = (cfg.get("like_link_param") or "comment_id").strip() or "comment_id"
    uparam = (cfg.get("like_username_param") or "username").strip()
    style = (cfg.get("like_link_style") or "separate").strip()
    username = (username or "").strip().lstrip("@")

    if style == "query":
        sep = "&" if "?" in video_url else "?"
        link = f"{video_url}{sep}{param}={cid}"
        if username and uparam:
            link += f"&{uparam}={username}"
        return link, {}

    payload = {param: cid}
    if username and uparam:
        payload[uparam] = username
        if uparam != "comment_username":
            payload["comment_username"] = username
        if uparam != "user":
            payload["user"] = username
    return video_url, payload


def wait_like_status(lp: dict, order_id: str, cfg: dict) -> tuple[str, bool]:
    deadline = time.time() + max(5, int(cfg.get("like_verify_sec") or 15))
    last = ""
    while time.time() < deadline:
        time.sleep(3)
        try:
            res = panel_api(lp["api_url"], lp["api_key"], {"action": "status", "order": order_id}, "like panel")
        except PanelFundsError as exc:
            return f"funds: {exc}", False
        except Exception as exc:
            last = f"status_error: {exc}"
            continue
        last = str(res.get("status") or res.get("order_status") or "").strip()
        low = last.lower()
        if "complete" in low or "partial" in low:
            return last, True
        if any(k in low for k in CANCEL_STATES):
            return last, False
    return last or "pending", True


def _move_job(job: dict, to_bucket: str, status: str, note: str):
    nonce = job.get("created_nonce")
    with lock:
        state["active_jobs"] = [j for j in state["active_jobs"] if j.get("created_nonce") != nonce]
        job["status"] = status
        job["note"] = note
        job["updated_at"] = now_str()
        job["next_check_at"] = 0
        state[to_bucket].insert(0, job)
        state[to_bucket] = state[to_bucket][:500]
        save_state_unlocked()
        _bump_stat("done" if status == "done" else "failed")


def _set_job(job: dict, **fields):
    with lock:
        job.update(fields)
        save_state_unlocked()


def _park(job: dict, status: str, note: str):
    with lock:
        job["status"] = status
        job["note"] = note
        job["next_check_at"] = time.time() + PARK_SEC
        job["updated_at"] = now_str()
        save_state_unlocked()


def _is_direct(job: dict) -> bool:
    return bool(job.get("skip_comments")) and not job.get("order_id")


def _process_matched_comments(job: dict, all_comments: list[dict], cfg: dict):
    url = job["url"]
    matched = match_comments(all_comments, job.get("title_variant", ""), job.get("sent_comments"))

    if not matched:
        note = f"No keyword comment found in {len(all_comments)} scanned."
        if _is_direct(job):
            _move_job(job, "failed_jobs", "failed", note)
        else:
            _park(job, "ready_to_scan",
                  note + " Buy/verify replies, then Search comments again.")
        add_log(f"NO MATCH on {url}: scanned {len(all_comments)} comments", True)
        return

    tried = set(job.get("tried_cids") or [])
    fresh = [c for c in matched if c.get("cid") not in tried]
    if not fresh:
        note = f"Matched {len(matched)} comment(s) but all were already tried."
        if _is_direct(job):
            _move_job(job, "failed_jobs", "failed", note)
        else:
            _park(job, "ready_to_scan", note + " Wait for new replies, then Search comments again.")
        add_log(f"All matched comments already tried on {url}", True)
        return

    fresh.sort(
        key=lambda c: (parse_count(c.get("replies")), parse_count(c.get("likes")), 1 if c.get("username") else 0),
        reverse=True,
    )
    attempts = max(1, int(cfg.get("like_max_attempts") or 3))
    candidates = fresh[:attempts]
    top = candidates[0]
    add_log(f"Match on {url}: cid={top.get('cid')} @{top.get('username') or '?'} "
            f"replies={top.get('replies', 0)} likes={top.get('likes', 0)}", True)

    if not cfg.get("auto_likes"):
        _move_job(job, "done_jobs", "done",
                  f"Matched cid={top.get('cid')} @{top.get('username') or '?'} "
                  f"replies={top.get('replies', 0)} likes={top.get('likes', 0)} "
                  f"text=\"{top.get('text', '')[:80]}\" (auto_likes off)")
        return

    qty, qty_reason = compute_like_quantity(cfg)
    lp = cfg["like_panel"]
    if not lp.get("api_url") or not lp.get("api_key") or not lp.get("service_id"):
        note = f"Found {len(fresh)} keyword comment(s), missing Like Panel config."
        if _is_direct(job):
            _move_job(job, "failed_jobs", "failed", note)
        else:
            _park(job, "ready_to_scan", note)
        return

    last_status = ""
    for cand in candidates:
        cid = cand.get("cid")
        uname = cand.get("username") or ""
        link, extra = build_like_payload(cfg, url, cid, uname)
        with lock:
            tried.add(cid)
            job["tried_cids"] = sorted(tried)
        _set_job(job, found_cid=cid, found_username=uname, found_text=(cand.get("text") or "")[:160],
                 like_quantity=qty, status="liking",
                 note=f"Like order for @{uname or '?'} cid={cid} replies={cand.get('replies', 0)} qty={qty} — verifying…")
        try:
            like_res = panel_api(lp["api_url"], lp["api_key"], {
                "action": "add",
                "service": job.get("like_service") or lp["service_id"],
                "link": link,
                "quantity": qty,
                **extra,
            }, "like panel")
        except PanelFundsError as exc:
            _move_job(job, "failed_jobs", "failed", f"NO FUNDS on like panel: {exc}")
            _set_alert(f"Like panel is out of funds ({exc}). Top up, then Resend Failed.")
            add_log(f"NO FUNDS on like panel for {url}: {exc}", True)
            return
        except Exception as exc:
            last_status = f"add_error: {exc}"
            add_log(f"Like add failed for {url} cid={cid}: {exc}", True)
            continue

        oid = str(like_res.get("order") or "")
        final, ok = wait_like_status(lp, oid, cfg)
        last_status = final
        add_log(f"Like order #{oid} for cid={cid} @{uname or '?'} -> {final}", True)

        if ok:
            with lock:
                job["like_order_id"] = oid
            _move_job(job, "done_jobs", "done",
                      f"Liked cid={cid} @{uname or '?'} replies={cand.get('replies', 0)} qty={qty} "
                      f"(order #{oid}, status {final}, {qty_reason})")
            return

        add_log(f"Canceled by panel for cid={cid} @{uname or '?'}, trying next comment", True)

    note = f"All {len(candidates)} like attempt(s) rejected (last: {last_status})."
    if _is_direct(job):
        _move_job(job, "failed_jobs", "failed", note)
    else:
        _park(job, "ready_to_scan", note + " Hit Search comments again for other candidates.")
    add_log(f"All like attempts rejected on {url}", True)


def process_scan_batch(jobs: list[dict]):
    """Skenira do 30 videa u jednom Apify pozivu, pa paralelno obrađuje rezultate."""
    nonces = [j.get("created_nonce") for j in jobs]
    handed_off = False
    try:
        with lock:
            cfg = copy.deepcopy(state["config"])
        urls = [j["url"] for j in jobs]
        for j in jobs:
            rounds = int(j.get("wait_rounds") or 0) + 1
            _set_job(j, wait_rounds=rounds, last_scan_at=now_str(),
                     note=f"Batch scanning {len(jobs)} video(s) via SerpData Apify (search {rounds})…")

        add_log(f"Apify batch scan started for {len(urls)} video(s)…", True)
        grouped = fetch_comments_batch_via_apify(urls, int(cfg.get("max_comments_scan") or 100))
        add_log(f"Apify batch scan finished for {len(urls)} video(s)", True)

        def _finish_one(job: dict):
            n = job.get("created_nonce")
            try:
                vid = _extract_video_id(job["url"])
                comments = (
                    grouped.get(f"id:{vid}")
                    or grouped.get(f"url:{_norm_url(job['url'])}")
                    or []
                )
                _process_matched_comments(job, comments, cfg)
            except Exception as exc:
                add_log(f"ERROR matching/liking {job['url']}: {exc}", True)
                if _is_direct(job):
                    _move_job(job, "failed_jobs", "failed", f"Error: {str(exc)[:150]}")
                else:
                    _park(job, "ready_to_scan", f"Error: {str(exc)[:120]} — hit Search comments to retry")
            finally:
                with lock:
                    in_flight.discard(n)

        for j in jobs:
            executor.submit(_finish_one, j)
        handed_off = True
        return
    except ApifyLimitError as exc:
        msg = "Apify limit dostignut (HTTP 403/402): povećaj limit ili zamijeni APIFY_TOKEN na Railwayu."
        _set_alert(msg)
        add_log(f"APIFY LIMIT: {exc}", True)
        for j in jobs:
            if _is_direct(j):
                _move_job(j, "failed_jobs", "failed", "Apify limit — dopuni Apify pa pokreni scan ponovo.")
            else:
                _park(j, "ready_to_scan", "Apify monthly limit exceeded — dopuni Apify pa klikni Search comments.")
    except Exception as exc:
        add_log(f"Apify batch ERROR: {exc}", True)
        for j in jobs:
            fails = int(j.get("scan_fails") or 0) + 1
            with lock:
                j["scan_fails"] = fails
            if fails >= MAX_SCAN_FAILS or _is_direct(j):
                _move_job(j, "failed_jobs", "failed", str(exc)[:180])
            else:
                _park(j, "ready_to_scan", f"Batch error ({fails}/{MAX_SCAN_FAILS}): {str(exc)[:100]}")
    finally:
        if not handed_off:
            with lock:
                for n in nonces:
                    in_flight.discard(n)


def process_non_scan_job(job: dict):
    nonce = job.get("created_nonce")
    try:
        with lock:
            cfg = copy.deepcopy(state["config"])
        url = job["url"]

        if _is_direct(job):
            # Direct scan: nema slanja komentara, ide ravno u Apify batch.
            _set_job(job, status="scanning", next_check_at=0, note="Queued for direct Apify scan…")
            return

        if not job.get("order_id"):
            cp = cfg["comment_panel"]
            if not cp.get("api_url") or not cp.get("api_key") or not cp.get("service_id"):
                _move_job(job, "failed_jobs", "failed", "Missing Comment Panel config")
                return
            comments, title = build_comments_batch(cfg.get("moq", 10))
            _set_job(job, status="sending_comments", note="Sending comments to panel…")
            try:
                res = panel_api(cp["api_url"], cp["api_key"], {
                    "action": "add",
                    "service": job.get("comment_service") or cp["service_id"],
                    "link": url,
                    "comments": "\n".join(comments),
                }, "comment panel")
            except PanelFundsError as exc:
                _move_job(job, "failed_jobs", "failed", f"NO FUNDS on comment panel: {exc}")
                _set_alert(f"Comment panel is out of funds ({exc}). Top up, then Resend Failed.")
                add_log(f"NO FUNDS on comment panel while sending to {url}: {exc}", True)
                return
            wait_sec = max(5, int(cfg.get("wait_before_check_sec") or 20))
            with lock:
                job["order_id"] = str(res.get("order") or "")
                job["order_status"] = "Pending"
                job["sent_comments"] = comments
                job["order_total"] = len(comments)
                job["order_delivered"] = 0
                job["delivery_known"] = False
                job["title_variant"] = title
                job["status"] = "waiting_for_order"
                job["note"] = (f"Comments sent (#{job['order_id']}). Watching status — "
                               "when completed, buy replies, then hit Search comments.")
                job["next_check_at"] = time.time() + wait_sec
                save_state_unlocked()
            add_log(f"Sent {len(comments)} comments to {url} (order #{job['order_id']})", True)
            return

        try:
            tops_status = refresh_order_status(job, cfg)
        except Exception as exc:
            tops_status = str(job.get("order_status") or "")
            add_log(f"Status check failed on {url}: {exc}")

        if _is_done(tops_status):
            delivered = f"{int(job.get('order_delivered') or 0)}/{int(job.get('order_total') or 0)}"
            if cfg.get("auto_scan_when_done"):
                _set_job(job, status="scanning", next_check_at=0,
                         note=f"Order done (Tops: {tops_status}) — queued for batch scan")
                add_log(f"Order done on {url}, queued for auto batch scan", True)
            else:
                _park(job, "ready_to_scan",
                      f"Order DONE (Tops: {tops_status}, delivered {delivered}). "
                      "Buy replies, then hit Search comments.")
                add_log(f"Order done on {url} ({delivered}) — waiting for Search comments", True)
        else:
            poll = max(10, int(cfg.get("status_poll_sec") or 30))
            with lock:
                job["status"] = "waiting_for_order"
                job["note"] = f"Waiting for order to finish (Tops: {tops_status or 'n/a'})"
                job["next_check_at"] = time.time() + poll
                save_state_unlocked()
    except Exception as exc:
        add_log(f"ERROR on {job.get('url')}: {exc}", True)
        _park(job, "ready_to_scan", f"Error: {str(exc)[:120]}")
    finally:
        with lock:
            in_flight.discard(nonce)


def worker_loop():
    while True:
        time.sleep(1.5)
        scan_batch = []
        non_scan_jobs = []
        with lock:
            if state.get("paused"):
                continue
            cfg = state["config"]
            batch_size = max(1, min(MAX_BATCH_SIZE, int(cfg.get("batch_size") or DEFAULT_BATCH_SIZE)))
            promoted = False
            while state["pending_queue"] and len(state["active_jobs"]) < batch_size:
                nxt = state["pending_queue"].pop(0)
                nxt["status"] = "queued"
                nxt["note"] = "Queued"
                nxt["next_check_at"] = 0
                state["active_jobs"].append(nxt)
                promoted = True
            if promoted:
                save_state_unlocked()

            now = time.time()
            for j in state["active_jobs"]:
                n = j.get("created_nonce")
                if n in in_flight:
                    continue
                if now < float(j.get("next_check_at") or 0):
                    continue
                if j.get("status") == "scanning":
                    if len(scan_batch) < APIFY_BATCH_SIZE:
                        scan_batch.append(j)
                else:
                    if len(non_scan_jobs) < MAX_WORKERS:
                        non_scan_jobs.append(j)

            if scan_batch and not scan_lock.locked():
                for j in scan_batch:
                    in_flight.add(j.get("created_nonce"))
            else:
                scan_batch = []

            for j in non_scan_jobs:
                in_flight.add(j.get("created_nonce"))

        if scan_batch:
            def _run_batch(batch):
                with scan_lock:
                    process_scan_batch(batch)
            threading.Thread(target=_run_batch, args=(scan_batch,), daemon=True).start()

        for j in non_scan_jobs:
            executor.submit(process_non_scan_job, j)


threading.Thread(target=worker_loop, daemon=True).start()


def _new_job(url: str, extra: dict, cfg: dict) -> dict:
    return {
        "url": url,
        "status": "queued",
        "order_id": "",
        "order_status": "",
        "like_order_id": "",
        "found_cid": "",
        "found_username": "",
        "found_text": "",
        "like_quantity": 0,
        "title_variant": "",
        "sent_comments": [],
        "order_total": 0,
        "order_delivered": 0,
        "delivery_known": False,
        "skip_comments": bool(extra.get("skip_comments")),
        "comment_service": str(extra.get("comment_service") or cfg["comment_panel"].get("service_id") or "").strip(),
        "like_service": str(extra.get("like_service") or cfg["like_panel"].get("service_id") or "").strip(),
        "created_nonce": f"{time.time():.6f}_{random.randint(100000, 999999)}",
        "next_check_at": 0,
        "wait_rounds": 0,
        "scan_fails": 0,
        "tried_cids": [],
        "note": "Queued",
        "updated_at": now_str(),
    }


def _enqueue_links(raw_links, extra: dict | None = None) -> int:
    if isinstance(raw_links, str):
        links = [l.strip() for l in raw_links.splitlines() if l.strip()]
    elif isinstance(raw_links, list):
        links = [str(l).strip() for l in raw_links if str(l).strip()]
    else:
        links = []
    extra = extra or {}
    added = 0
    with lock:
        cfg = state["config"]
        batch_size = max(1, min(MAX_BATCH_SIZE, int(cfg.get("batch_size") or DEFAULT_BATCH_SIZE)))
        for url in links:
            if not url.startswith("http"):
                continue
            job = _new_job(url, extra, cfg)
            if len(state["active_jobs"]) < batch_size:
                state["active_jobs"].append(job)
            else:
                job["status"] = "pending"
                job["note"] = "Queued in pending"
                state["pending_queue"].append(job)
            added += 1
        save_state_unlocked()
    add_log(f"Added {added} job(s)", True)
    return added


@app.after_request
def _no_cache(resp):
    if request.path in ("/", "/index.html"):
        resp.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
        resp.headers["Pragma"] = "no-cache"
    return resp


@app.route("/favicon.ico")
def favicon():
    return Response(status=204)


@app.route("/")
@app.route("/index.html")
def index():
    for candidate in (
        os.path.join(BASE_DIR, "index.html"),
        os.path.join(BASE_DIR, "templates", "index.html"),
    ):
        if os.path.exists(candidate):
            return send_file(candidate, mimetype="text/html")
    return jsonify({"ok": False, "error": "index.html not found next to app.py"}), 500


@app.route("/api/health")
def api_health():
    with lock:
        return jsonify({"ok": True, "paused": bool(state.get("paused")), "apify": bool(APIFY_TOKEN)})


@app.route("/api/state", methods=["GET"])
def api_state():
    with lock:
        st = state.get("stats") or {}
        if st.get("day") != _today():
            state["stats"] = _fresh_stats()
        payload = copy.deepcopy(state)
    payload["server_time"] = time.time()
    return jsonify(payload)


@app.route("/api/sessions", methods=["GET", "POST"])
def api_sessions():
    slots = [{"slot": 1, "active": True, "label": "Apify Cloud Scraper (Batch)", "note": "No local browser needed"}]
    return jsonify({"ok": True, "sessions": slots, "slots": slots})


@app.route("/api/balances", methods=["POST", "GET"])
def api_balances():
    with lock:
        cfg = copy.deepcopy(state["config"])
    out, errors = {}, []
    for key, pkey in (("comment", "comment_panel"), ("like", "like_panel")):
        try:
            info = fetch_panel_balance(pkey, cfg)
        except Exception as exc:
            info = {"balance": state["balances"].get(key, {}).get("balance", 0.0), "error": str(exc)}
            errors.append(f"{key}: {exc}")
        with lock:
            state["balances"][key] = info
            save_state_unlocked()
        out[key] = info
    low = [k for k, v in out.items() if not v.get("error") and float(v.get("balance") or 0) <= 0.5]
    if low:
        _set_alert("Low balance on: " + ", ".join(low) + " panel")
    return jsonify({"ok": True, "balances": out, "errors": errors})


@app.route("/api/clear_alert", methods=["POST"])
def api_clear_alert():
    with lock:
        state["alert"] = ""
        state["alert_at"] = ""
        save_state_unlocked()
    return jsonify({"ok": True})


@app.route("/api/config", methods=["POST"])
def api_config():
    data = request.get_json(silent=True) or {}
    with lock:
        cfg = state["config"]
        for pkey in ("comment_panel", "like_panel", "reply_panel"):
            incoming = data.get(pkey)
            if isinstance(incoming, dict):
                cur = cfg.get(pkey) or {}
                for field in ("name", "api_url", "api_key", "service_id"):
                    if field in incoming:
                        cur[field] = str(incoming.get(field) or "").strip()
                cfg[pkey] = cur
        for k in LIST_KEYS:
            if k in data:
                v = data[k]
                if isinstance(v, str):
                    v = [l.strip() for l in v.splitlines() if l.strip()]
                elif isinstance(v, list):
                    v = [str(x).strip() for x in v if str(x).strip()]
                else:
                    v = []
                cfg[k] = v
        for k in BOOL_KEYS:
            if k in data:
                v = data[k]
                cfg[k] = (v.lower() == "true") if isinstance(v, str) else bool(v)
        for k in STR_KEYS:
            if k in data:
                cfg[k] = str(data[k] or "").strip()
        for k in NUMERIC_KEYS:
            if k in data:
                try:
                    cfg[k] = int(float(data[k]))
                except (TypeError, ValueError):
                    pass
        cfg["like_link_param"] = cfg.get("like_link_param") or "comment_id"
        cfg["like_username_param"] = cfg.get("like_username_param") or "username"
        cfg["like_link_style"] = cfg.get("like_link_style") if cfg.get("like_link_style") in ("separate", "query") else "separate"
        cfg["like_verify_sec"] = max(5, min(120, int(cfg.get("like_verify_sec") or 15)))
        cfg["like_max_attempts"] = max(1, min(10, int(cfg.get("like_max_attempts") or 3)))
        cfg["moq"] = max(MIN_MOQ, min(MAX_MOQ, int(cfg.get("moq") or MIN_MOQ)))
        cfg["batch_size"] = max(1, min(MAX_BATCH_SIZE, int(cfg.get("batch_size") or DEFAULT_BATCH_SIZE)))
        cfg["likes_min"] = max(10, int(cfg.get("likes_min") or 300))
        cfg["likes_max"] = max(cfg["likes_min"], int(cfg.get("likes_max") or 1100))
        cfg["max_comments_scan"] = max(10, min(MAX_COMMENTS_SCAN_CAP, int(cfg.get("max_comments_scan") or 100)))
        cfg["max_wait_rounds"] = max(1, int(cfg.get("max_wait_rounds") or 6))
        cfg["status_poll_sec"] = max(10, int(cfg.get("status_poll_sec") or 30))
        cfg["recheck_interval_sec"] = max(5, int(cfg.get("recheck_interval_sec") or 15))
        cfg["wait_before_check_sec"] = max(5, int(cfg.get("wait_before_check_sec") or 20))
        save_state_unlocked()
    add_log("Config updated", True)
    return jsonify({"ok": True, "config": state["config"]})


@app.route("/api/add_jobs", methods=["POST"])
@app.route("/api/submit_jobs", methods=["POST"])
def api_submit_jobs():
    data = request.get_json(silent=True) or {}
    raw_links = data.get("links") or data.get("urls") or data.get("text") or []
    added = _enqueue_links(raw_links, data)
    return jsonify({"ok": True, "added": added})


@app.route("/api/scan_links", methods=["POST"])
@app.route("/api/search_only", methods=["POST"])
def api_scan_links():
    """Samo skeniraj komentare — bez slanja komentara preko comment panela.

    Body: {"links": "..."}  -> dodaje nove poslove u direct scan
    Body: {}                -> gura sve postojeće poslove bez ordera u scan
    """
    data = request.get_json(silent=True) or {}
    raw = data.get("links") or data.get("urls") or data.get("text") or []
    if isinstance(raw, str):
        links = [l.strip() for l in raw.splitlines() if l.strip()]
    else:
        links = [str(l).strip() for l in raw if str(l).strip()]

    if not links:
        n = 0
        with lock:
            for j in state["active_jobs"]:
                if j.get("status") in ("ready_to_scan", "queued", "pending") and not j.get("order_id"):
                    j["status"] = "scanning"
                    j["scan_fails"] = 0
                    j["next_check_at"] = 0
                    j["note"] = "Direct scan queued…"
                    n += 1
            save_state_unlocked()
        add_log(f"Direct scan queued for {n} existing job(s)", True)
        return jsonify({"ok": True, "queued": n})

    added = 0
    with lock:
        cfg = state["config"]
        for url in links:
            if not url.startswith("http"):
                continue
            job = _new_job(url, {"skip_comments": True}, cfg)
            job["status"] = "scanning"
            job["note"] = "Direct scan (no comments sent)…"
            state["active_jobs"].append(job)
            added += 1
        save_state_unlocked()
    add_log(f"Direct scan queued for {added} link(s)", True)
    return jsonify({"ok": True, "added": added})


@app.route("/api/check_orders", methods=["POST"])
@app.route("/api/check_comments", methods=["POST"])
def api_check_orders():
    with lock:
        cfg = copy.deepcopy(state["config"])
        targets = [j for j in state["active_jobs"]
                   if str(j.get("order_id") or "").strip() and j.get("status") != "scanning"]

    if not targets:
        add_log("Check status: no active orders")
        return jsonify({"ok": True, "checked": {}, "progress": {}, "errors": []})

    checked, progress, errors = {}, {}, []
    for job in targets:
        oid = str(job.get("order_id") or "").strip()
        try:
            st = refresh_order_status(job, cfg)
            checked[oid] = st
            total = int(job.get("order_total") or 0)
            progress[oid] = f"{int(job.get('order_delivered') or 0)}/{total or '?'}"
            if _is_done(st):
                _park(job, "ready_to_scan",
                      f"Order DONE (Tops: {st}). Buy replies, then hit Search comments.")
        except Exception as exc:
            errors.append(f"#{oid}: {exc}")

    add_log(f"Check status: {len(checked)} order(s)", True)
    return jsonify({"ok": True, "checked": checked, "progress": progress, "errors": errors})


@app.route("/api/scan_now", methods=["POST"])
@app.route("/api/search_comments", methods=["POST"])
def api_scan_now():
    with lock:
        count = 0
        for j in state["active_jobs"]:
            if not j.get("order_id") and not j.get("skip_comments"):
                continue
            if j.get("status") in ("scanning", "liking", "sending_comments"):
                continue
            j["scan_fails"] = 0
            j["next_check_at"] = 0
            j["status"] = "scanning"
            j["note"] = "Queued for batch Apify scan…"
            count += 1
        save_state_unlocked()
    add_log(f"Search comments triggered for {count} job(s)", True)
    return jsonify({"ok": True, "triggered": count})


@app.route("/api/pause", methods=["POST"])
def api_pause():
    with lock:
        state["paused"] = not bool(state.get("paused"))
        paused = state["paused"]
        save_state_unlocked()
    return jsonify({"ok": True, "paused": paused})


@app.route("/api/clear_jobs", methods=["POST"])
@app.route("/api/clear_active", methods=["POST"])
@app.route("/api/kill_active", methods=["POST"])
@app.route("/api/kill_jobs", methods=["POST"])
def api_clear_jobs():
    data = request.get_json(silent=True) or {}
    mode = str(data.get("mode") or "all").lower()
    with lock:
        if mode == "unsent":
            keep = [j for j in state["active_jobs"] if j.get("order_id") or j.get("skip_comments")]
            killed = len(state["active_jobs"]) - len(keep) + len(state["pending_queue"])
            state["active_jobs"] = keep
        else:
            killed = len(state["active_jobs"]) + len(state["pending_queue"])
            state["active_jobs"] = []
        state["pending_queue"] = []
        save_state_unlocked()
    add_log(f"Cleared {killed} job(s) (mode={mode})", True)
    return jsonify({"ok": True, "cleared": killed, "mode": mode})


@app.route("/api/kill_job", methods=["POST"])
def api_kill_job():
    data = request.get_json(silent=True) or {}
    nonce = str(data.get("nonce") or "")
    with lock:
        before = len(state["active_jobs"]) + len(state["pending_queue"])
        state["active_jobs"] = [j for j in state["active_jobs"] if j.get("created_nonce") != nonce]
        state["pending_queue"] = [j for j in state["pending_queue"] if j.get("created_nonce") != nonce]
        killed = before - (len(state["active_jobs"]) + len(state["pending_queue"]))
        save_state_unlocked()
    if killed:
        add_log("Killed 1 job", True)
    return jsonify({"ok": True, "killed": killed})


@app.route("/api/clear_done", methods=["POST"])
def api_clear_done():
    with lock:
        state["done_jobs"] = []
        save_state_unlocked()
    return jsonify({"ok": True})


@app.route("/api/clear_failed", methods=["POST"])
def api_clear_failed():
    with lock:
        state["failed_jobs"] = []
        save_state_unlocked()
    return jsonify({"ok": True})


@app.route("/api/resend_failed", methods=["POST"])
@app.route("/api/resend_all", methods=["POST"])
def api_resend_failed():
    with lock:
        failed = list(state.get("failed_jobs") or [])
        state["failed_jobs"] = []
        requeued = 0
        for j in failed:
            if j.get("skip_comments"):
                j["status"] = "scanning"
                j["scan_fails"] = 0
                j["next_check_at"] = 0
                j["note"] = "Requeued direct scan."
                j["updated_at"] = now_str()
                state["active_jobs"].append(j)
                requeued += 1
            elif j.get("order_id"):
                j["status"] = "ready_to_scan"
                j["scan_fails"] = 0
                j["next_check_at"] = time.time() + PARK_SEC
                j["note"] = "Requeued — comments already sent, hit Search comments."
                j["updated_at"] = now_str()
                state["active_jobs"].append(j)
                requeued += 1
            else:
                state["pending_queue"].append(_new_job(j.get("url") or "", {}, state["config"]))
                requeued += 1
        save_state_unlocked()
    add_log(f"Requeued {requeued} failed job(s)", True)
    return jsonify({"ok": True, "requeued": requeued})


@app.errorhandler(Exception)
def handle_any_error(exc):
    code = getattr(exc, "code", 500)
    return jsonify({"ok": False, "error": str(exc)}), code if isinstance(code, int) else 500


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5050))
    app.run(host="0.0.0.0", port=port, debug=False, threaded=True)
