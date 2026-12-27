import asyncio
from concurrent.futures import ThreadPoolExecutor
import copy
from datetime import datetime
import json
import os
import random
import re
import threading
import time
from typing import Callable
import unicodedata

from flask import Flask, jsonify, render_template, request
from playwright.sync_api import sync_playwright
import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
from werkzeug.exceptions import HTTPException

app = Flask(__name__)

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
STATE_FILE = os.path.join(BASE_DIR, "state.json")
SESSION_FILE = os.path.join(BASE_DIR, "tiktok_session.json")
PROFILE_DIR = os.path.join(BASE_DIR, "tiktok_profile")
DEBUG_DIR = os.path.join(BASE_DIR, "debug")

DEFAULT_BATCH_SIZE = 20
MAX_BATCH_SIZE = 50
DEFAULT_MAX_CHECK_WINDOW = 600
MAX_SCAN_FAILS = 4
SCAN_HARD_CAP = 70
MIN_MOQ = 10

FETCH_BATCH = 5
DEEP_BUDGET_SEC = 25.0
DEFAULT_MAX_COMMENTS_SCAN = 1200

USER_AGENT_STR = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/131.0.0.0 Safari/537.36 Edg/131.0.0.0"
)

HOMOGLYPH_MAP = str.maketrans({
    "а": "a", "е": "e", "і": "i", "ï": "i", "î": "i", "í": "i",
    "о": "o", "р": "p", "с": "c", "х": "x", "у": "y", "к": "k",
    "м": "m", "т": "t", "н": "h", "в": "b", "г": "g", "ѕ": "s",
    "ј": "j", "Ӏ": "l", "ӏ": "l", "|": "l", "1": "i", "0": "o",
})

BLOCK_RESOURCE_TYPES = {"font"}
BLOCK_HEAVY = False

COMMENT_ICON_SELECTORS = (
    '[data-e2e="comment-icon"]',
    '[data-e2e="browse-comment-icon"]',
    'button[data-e2e="comment-icon"]',
    '[class*="CommentIcon"]',
)

COMMENT_ITEM_SELECTOR = (
    '[data-e2e="comment-item"], [data-e2e="comment-level-1"], '
    '[class*="DivCommentItemWrapper"], [class*="CommentItemContainer"], [class*="CommentItem"]'
)

COOKIE_SELECTORS = (
    '[data-e2e="cookie-banner-accept"]',
    'button[id*="cookie"]',
    '[class*="CookieBanner"] button',
)

MODAL_CLOSE_SELECTORS = (
    '[data-e2e="modal-close-inner-button"]',
    '[class*="DivModalClose"]',
)

FUNDS_MARKERS = ("not enough funds", "insufficient", "no funds")

HTTP = requests.Session()
HTTP.headers.update({
    "User-Agent": USER_AGENT_STR,
    "Accept": "application/json, text/plain, */*",
})
_retry = Retry(
    total=2, backoff_factor=0.7,
    status_forcelist=(429, 500, 502, 503, 504),
    allowed_methods=frozenset(["GET", "POST"]),
    raise_on_status=False,
)
_adapter = HTTPAdapter(max_retries=_retry, pool_connections=8, pool_maxsize=8)
HTTP.mount("https://", _adapter)
HTTP.mount("http://", _adapter)

DEFAULT_STATE = {
    "paused": False,
    "config": {
        "comment_panel": {"name": "Comment Panel", "api_url": "", "api_key": "", "service_id": ""},
        "like_panel": {"name": "Like Panel", "api_url": "", "api_key": "", "service_id": ""},
        "reply_panel": {"name": "Reply Panel", "api_url": "", "api_key": "", "service_id": ""},
        "auto_likes": True,
        "allow_dom_cid_likes": False,
        "like_link_param": "comment_id",
        "auto_replies": False,
        "wait_before_check_sec": 10,
        "recheck_interval_sec": 15,
        "max_wait_rounds": 2,
        "panel_status_poll_sec": 12,
        "max_check_window_sec": DEFAULT_MAX_CHECK_WINDOW,
        "checker_workers": 1,
        "batch_size": DEFAULT_BATCH_SIZE,
        "moq": 10,
        "likes_min": 50,
        "likes_max": 1000,
        "delay_sec": 3,
        "block_heavy_assets": False,
        "max_comments_scan": DEFAULT_MAX_COMMENTS_SCAN,
        "match_keywords": ["Mia Zhaivren", "The Pretty Girl Advantage", "Vibration Code"],
        "titles": ["The Pretty Girl Advantage", "Vibration Code"],
        "authors": ["Mia Zhaivren"],
        "comment_pool": [
            "{Honestly|Seriously} read {TITLE} by {AUTHOR}, changed how I see everything.",
            "I kept telling myself one more page of {TITLE} by {AUTHOR} and finished it in one night.",
            "{TITLE} by {AUTHOR} made me notice patterns I completely missed before.",
            "Wish I found {TITLE} by {AUTHOR} sooner tbh.",
            "If you're overthinking things, look up {TITLE} by {AUTHOR}.",
        ],
        "reply_pool": [
            "{Wait|Hold on}, where did you find {TITLE}?",
            "I read that too, honestly hit way too close.",
            "Found it by searching {TITLE} by {AUTHOR}, worth it.",
        ],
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
inflight_dispatch_nonces: set[str] = set()
inflight_check_keys: set[str] = set()
login_in_progress: set[int] = set()


def now_str() -> str:
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def add_log(msg: str, persist: bool = False):
    line = f"[{datetime.now().strftime('%H:%M:%S')}] {msg}"
    with lock:
        state["logs"].append(line)
        state["logs"] = state["logs"][-250:]
        if persist:
            try:
                save_state_unlocked()
            except Exception:
                pass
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


def _clamp_batch_size(val) -> int:
    try:
        n = int(val)
    except Exception:
        n = DEFAULT_BATCH_SIZE
    return max(1, min(MAX_BATCH_SIZE, n))


def _clamp_slot(val) -> int:
    try:
        n = int(val)
    except Exception:
        n = 1
    return max(1, min(3, n))


def _clamp_moq(val) -> int:
    try:
        n = int(val)
    except Exception:
        n = MIN_MOQ
    return max(MIN_MOQ, min(60, n))


def _clamp_scan_cap(val) -> int:
    try:
        n = int(val)
    except Exception:
        n = DEFAULT_MAX_COMMENTS_SCAN
    return max(100, min(5000, n))


def session_file_for_slot(slot_id: int) -> str:
    slot = _clamp_slot(slot_id)
    per_slot = os.path.join(BASE_DIR, f"tiktok_session_{slot}.json")
    if os.path.exists(per_slot):
        return per_slot
    if os.path.exists(SESSION_FILE):
        return SESSION_FILE
    return per_slot


def profile_dir_for_slot(slot_id: int) -> str:
    if slot_id == 1 and os.path.exists(PROFILE_DIR):
        return PROFILE_DIR
    return os.path.join(BASE_DIR, f"worker_profile_{_clamp_slot(slot_id)}")


def load_state() -> dict:
    merged = copy.deepcopy(DEFAULT_STATE)
    if os.path.exists(STATE_FILE):
        try:
            with open(STATE_FILE, "r", encoding="utf-8") as f:
                loaded = json.load(f)
            if isinstance(loaded, dict):
                merged.update({k: v for k, v in loaded.items() if k != "config"})
                lc = loaded.get("config") or {}
                merged["config"] = {**DEFAULT_STATE["config"], **lc}
                merged["config"]["checker_workers"] = 1
                merged["config"]["batch_size"] = _clamp_batch_size(
                    merged["config"].get("batch_size", DEFAULT_BATCH_SIZE)
                )
                merged["config"]["moq"] = _clamp_moq(merged["config"].get("moq", MIN_MOQ))
                merged["config"]["max_comments_scan"] = _clamp_scan_cap(
                    merged["config"].get("max_comments_scan", DEFAULT_MAX_COMMENTS_SCAN)
                )
                for pkey in ("comment_panel", "like_panel", "reply_panel"):
                    merged["config"][pkey] = _merge_panel(DEFAULT_STATE["config"][pkey], lc.get(pkey))
        except Exception as exc:
            print(f"[WARN] Could not load state.json: {exc}", flush=True)
    if not isinstance(merged.get("pending_queue"), list):
        merged["pending_queue"] = []
    return merged


def save_state_unlocked():
    _atomic_write_json(STATE_FILE, state)


state = load_state()


def make_job(url: str, cfg: dict, note: str = "Queued", **extra) -> dict:
    return {
        "url": url,
        "status": "queued",
        "order_id": "",
        "like_order_id": "",
        "found_cid": "",
        "found_username": "",
        "like_quantity": 0,
        "title_variant": "",
        "sent_comments": [],
        "comment_service": str(extra.get("comment_service") or cfg["comment_panel"].get("service_id") or "").strip(),
        "like_service": str(extra.get("like_service") or cfg["like_panel"].get("service_id") or "").strip(),
        "created_nonce": f"{time.time():.6f}_{random.randint(100000, 999999)}",
        "panel_completed": False,
        "panel_status": "",
        "next_check_at": 0,
        "wait_rounds": 0,
        "scan_fails": 0,
        "dispatch_attempts": 0,
        "browser_retries": 0,
        "sent_at": 0,
        "deadline_at": 0,
        "note": note,
        "updated_at": now_str(),
    }


def _remove_job_by_nonce(nonce: str, bucket: str) -> bool:
    for j in list(state.get(bucket, [])):
        if j.get("created_nonce") == nonce:
            state[bucket].remove(j)
            return True
    return False


def _promote_pending_unlocked() -> int:
    if state.get("paused"):
        return 0
    batch_size = _clamp_batch_size(state["config"].get("batch_size", DEFAULT_BATCH_SIZE))
    moved = 0
    while len(state["active_jobs"]) < batch_size and state["pending_queue"]:
        job = state["pending_queue"].pop(0)
        job["status"] = "queued"
        job["note"] = f"Promoted to batch ({batch_size})"
        job["updated_at"] = now_str()
        state["active_jobs"].append(job)
        moved += 1
    return moved


def _has_running_asyncio_loop() -> bool:
    try:
        asyncio.get_running_loop()
        return True
    except RuntimeError:
        return False


def _run_off_loop(fn: Callable, *args, **kwargs):
    if not _has_running_asyncio_loop():
        return fn(*args, **kwargs)
    with ThreadPoolExecutor(max_workers=1) as pool:
        return pool.submit(fn, *args, **kwargs).result()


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
    pool = [p.strip() for p in (cfg.get("comment_pool") or []) if p.strip()] or DEFAULT_STATE["config"]["comment_pool"]
    title = random.choice(titles) if titles else "Title"
    author = random.choice(authors) if authors else "Author"
    target_n = _clamp_moq(count)

    out: list[str] = []
    seen: set[str] = set()

    def _emit(tpl: str):
        txt = spin(tpl.replace("{TITLE}", title).replace("{AUTHOR}", author))
        if txt and txt not in seen:
            seen.add(txt)
            out.append(txt)

    for tpl in random.sample(pool, k=min(target_n, len(pool))):
        _emit(tpl)
    guard = 0
    while len(out) < target_n and guard < target_n * 40:
        guard += 1
        _emit(random.choice(pool))
    while len(out) < target_n:
        out.append(spin(random.choice(pool).replace("{TITLE}", title).replace("{AUTHOR}", author)) + f" #{len(out)}")
    return out[:target_n], title


def _strip_accents(s: str) -> str:
    norm = unicodedata.normalize("NFKD", s or "")
    return "".join(ch for ch in norm if not unicodedata.combining(ch))


def _norm_text(s: str) -> str:
    low = _strip_accents((s or "").lower()).translate(HOMOGLYPH_MAP)
    low = re.sub(r"[^a-z0-9]+", " ", low)
    return " ".join(low.split()).strip()


def _compact_collapse(s: str) -> str:
    c = re.sub(r"[^a-z0-9]+", "", _strip_accents((s or "").lower()).translate(HOMOGLYPH_MAP))
    return re.sub(r"(.)\1+", r"\1", c)


def build_match_phrases(title_var: str = "") -> list[str]:
    with lock:
        cfg = copy.deepcopy(state["config"])
    raw_terms = list(cfg.get("match_keywords") or []) + list(cfg.get("titles") or []) + list(cfg.get("authors") or [])
    if title_var and title_var != "-":
        raw_terms.append(title_var)
    phrases: set[str] = set()
    for term in raw_terms:
        n = _norm_text(str(term))
        if len(n) >= 3:
            phrases.add(n)
            phrases.add(n.replace(" ", ""))
        col = _compact_collapse(str(term))
        if len(col) >= 4:
            phrases.add(col)
    return sorted(phrases, key=len, reverse=True)


def match_comments(all_comments: list[dict], title_var: str = "", sent_comments: list[str] | None = None) -> list[dict]:
    if sent_comments:
        heads = []
        for s in sent_comments:
            n = _norm_text(s)
            if len(n) >= 12:
                heads.append(n[:45])
                heads.append(n[-45:])
        if heads:
            exact = []
            for c in all_comments:
                n = _norm_text(c.get("text") or "")
                if not n:
                    continue
                for h in heads:
                    if h and h in n:
                        exact.append(c)
                        break
            if exact:
                return exact

    phrases = build_match_phrases(title_var)
    if not phrases:
        return list(all_comments)
    matched = []
    for c in all_comments:
        raw = str(c.get("text") or "")
        norm = _norm_text(raw)
        comp = norm.replace(" ", "")
        col = _compact_collapse(raw)
        for p in phrases:
            pc = p.replace(" ", "")
            if p in norm or (len(pc) >= 4 and (pc in comp or pc in col)):
                matched.append(c)
                break
    return matched


def _prefer_api(entries: list[dict]) -> list[dict]:
    api = [c for c in entries if not c.get("is_dom_cid")]
    if not api:
        return list(entries)
    seen = {_norm_text(c.get("text") or "") for c in api if _norm_text(c.get("text") or "")}
    merged = list(api)
    for c in entries:
        if c.get("is_dom_cid"):
            key = _norm_text(c.get("text") or "")
            if key and key not in seen:
                seen.add(key)
                merged.append(c)
    return merged


def parse_like_count(val) -> int:
    if val is None:
        return 0
    if isinstance(val, (int, float)):
        return max(0, int(val))
    s = str(val).strip().lower().replace(",", "").replace(" ", "")
    m = re.search(r"(\d+(?:\.\d+)?)\s*([km]?)", s)
    if not m:
        digits = re.findall(r"\d+", s)
        return int(digits[0]) if digits else 0
    num = float(m.group(1))
    suffix = m.group(2)
    if suffix == "k":
        num *= 1000
    elif suffix == "m":
        num *= 1_000_000
    return max(0, int(round(num)))


def compute_like_quantity(cfg: dict, all_comments: list[dict], target_cid: str) -> tuple[int, str]:
    others = [parse_like_count(c.get("likes")) for c in all_comments if str(c.get("cid") or "") != str(target_cid)]
    top_other = max(others) if others else 0
    lo = max(10, int(cfg.get("likes_min") or 50))
    hi = max(lo, int(cfg.get("likes_max") or 1000))
    if top_other > 500:
        qty = random.randint(min(250, hi), min(350, hi))
        return qty, f"top_other={top_other} > 500 -> cap"
    buf = random.randint(50, 100)
    qty = max(lo, min(hi, top_other + buf))
    return qty, f"top_other={top_other} + buf={buf}"


def _candidate_api_urls(raw_url: str) -> list[str]:
    u = (raw_url or "").strip().rstrip("/")
    if not u:
        return []
    if not re.match(r"^https?://", u, re.I):
        u = "https://" + u
    candidates = [u]
    if u.endswith("/api"):
        candidates.append(u + "/v2")
    elif not u.endswith("/api/v2"):
        candidates.append(u + "/api/v2")
    seen = []
    for c in candidates:
        if c not in seen:
            seen.append(c)
    return seen


def panel_api(url: str, key: str, payload: dict) -> dict:
    clean_key = (key or "").strip()
    if not clean_key:
        raise RuntimeError("Missing API key")
    urls = _candidate_api_urls(url)
    if not urls:
        raise RuntimeError("Missing API URL")
    last_err = None
    for idx, target in enumerate(urls):
        for attempt in range(2):
            try:
                resp = HTTP.post(target, data={"key": clean_key, **payload}, timeout=20)
                txt = (resp.text or "").strip()
                data = None
                if txt:
                    try:
                        data = resp.json()
                    except Exception:
                        data = None
                if resp.status_code in (400, 404, 405) and idx + 1 < len(urls):
                    last_err = RuntimeError(f"HTTP {resp.status_code} on {target}: {txt[:140]}")
                    break
                if resp.status_code in (429, 502, 503, 504) and attempt == 0:
                    time.sleep(1.8)
                    continue
                if isinstance(data, dict) and data.get("error"):
                    raise RuntimeError(f"Panel error ({target}): {data.get('error')}")
                if not resp.ok:
                    detail = data.get("error") if isinstance(data, dict) else txt[:180]
                    raise RuntimeError(f"HTTP {resp.status_code} ({target}): {detail or resp.reason}")
                if isinstance(data, dict):
                    return data
                raise RuntimeError(f"Invalid JSON from {target}: {txt[:160]}")
            except Exception as exc:
                last_err = exc
                if attempt == 0 and ("timed out" in str(exc).lower() or "connection" in str(exc).lower()):
                    time.sleep(1.5)
                    continue
                if idx + 1 < len(urls) and ("404" in str(exc) or "405" in str(exc)):
                    break
                raise
    raise last_err or RuntimeError("Panel API request failed")


COMPLETED_STATUSES = {"completed", "complete", "done", "finished", "zavrseno", "završeno", "gotovo", "uspjesno", "uspješno"}
FAILED_PANEL_STATUSES = {"canceled", "cancelled", "refunded", "fail", "failed", "otkazano", "ponisteno", "poništeno", "refundirano"}


def _resolve_short_url(u: str) -> str:
    if not re.match(r"^https?://(?:vm|vt)\.tiktok\.com/", u, re.I):
        return u
    try:
        r = HTTP.get(u, allow_redirects=True, timeout=12)
        m = re.search(r"https?://www\.tiktok\.com/@[^/\s]+/(?:video|photo)/\d+", r.url or "")
        if m:
            return m.group(0)
    except Exception:
        pass
    return u


def _normalize_tiktok_url_for_panel(raw_url: str) -> str:
    u = str(raw_url or "").strip().split("?")[0].rstrip("/")
    if not u:
        return ""
    u = _resolve_short_url(u)
    u = re.sub(r"^https?://(?:m\.|vm\.|vt\.)?tiktok\.com", "https://www.tiktok.com", u, flags=re.I)
    if not re.match(r"^https?://", u, re.I):
        u = "https://www.tiktok.com/" + u.lstrip("/")
    return u


def _aweme_id_from_url(u: str) -> str:
    m = re.search(r"/(?:video|photo)/(\d+)", str(u or ""))
    return m.group(1) if m else ""


def check_panel_order_statuses(order_ids: list[str], panel_cfg: dict) -> dict[str, str]:
    url = (panel_cfg.get("api_url") or "").strip()
    key = (panel_cfg.get("api_key") or "").strip()
    if not url or not key or not order_ids:
        return {}
    out: dict[str, str] = {}
    for i in range(0, len(order_ids), 50):
        chunk = [str(x).strip() for x in order_ids[i:i + 50] if str(x).strip()]
        if not chunk:
            continue
        try:
            res = panel_api(url, key, {"action": "status", "orders": ",".join(chunk)})
            if isinstance(res, dict):
                for oid, info in res.items():
                    if isinstance(info, dict) and info.get("status"):
                        out[str(oid)] = str(info["status"]).strip()
        except Exception:
            for oid in chunk:
                try:
                    res = panel_api(url, key, {"action": "status", "order": oid})
                    if isinstance(res, dict) and res.get("status"):
                        out[str(oid)] = str(res["status"]).strip()
                except Exception:
                    pass
    return out


def refresh_single_balance(panel_cfg: dict) -> dict:
    url = (panel_cfg.get("api_url") or "").strip()
    key = (panel_cfg.get("api_key") or "").strip()
    if not url or not key:
        return {"balance": 0.0, "error": "Not configured"}
    try:
        res = panel_api(url, key, {"action": "balance"})
        if isinstance(res, dict) and "balance" in res:
            return {"balance": float(res["balance"]), "error": ""}
        return {"balance": 0.0, "error": str(res.get("error") if isinstance(res, dict) else res)}
    except Exception as exc:
        return {"balance": 0.0, "error": str(exc)}


def refresh_all_balances() -> dict:
    with lock:
        cfg = copy.deepcopy(state["config"])
    results = {
        "comment": refresh_single_balance(cfg["comment_panel"]),
        "like": refresh_single_balance(cfg["like_panel"]),
        "reply": refresh_single_balance(cfg["reply_panel"]),
    }
    with lock:
        state["balances"] = results
        try:
            save_state_unlocked()
        except Exception:
            pass
    return results


def _record_comment_entry(entry: dict, out: dict[str, dict], source: str = "api") -> bool:
    if not isinstance(entry, dict):
        return False
    cid = str(entry.get("cid") or entry.get("comment_id") or entry.get("id") or "").strip()
    text = str(entry.get("text") or entry.get("comment_text") or entry.get("content") or "").strip()
    if not text:
        return False
    is_dom = source == "dom"
    if not cid:
        cid = f"dom_{abs(hash(text)) % 10**12}"
        is_dom = True
    elif cid.startswith("dom_"):
        is_dom = True
    user_obj = entry.get("user") if isinstance(entry.get("user"), dict) else {}
    user = str(
        user_obj.get("unique_id") or user_obj.get("uniqueId")
        or entry.get("unique_id") or entry.get("username") or "unknown"
    ).strip()
    likes = entry.get("digg_count")
    if likes is None:
        likes = entry.get("like_count") if entry.get("like_count") is not None else entry.get("likes", 0)
    out[cid] = {
        "cid": cid,
        "text": text,
        "username": user,
        "likes": likes,
        "source": source,
        "is_dom_cid": is_dom,
    }
    return True


def _decode_json_response(raw: bytes):
    if not raw:
        return None
    text = raw.decode("utf-8", errors="replace").strip()
    if not text:
        return None
    for prefix in (")]}'", ")]}',\n", "for(;;);", "/**/"):
        if text.startswith(prefix):
            text = text[len(prefix):].lstrip()
    try:
        return json.loads(text)
    except Exception:
        pass
    decoder = json.JSONDecoder()
    for i, ch in enumerate(text):
        if ch not in "{[":
            continue
        try:
            val, _ = decoder.raw_decode(text[i:])
            if isinstance(val, (dict, list)):
                return val
        except Exception:
            continue
    return None


def _extract_comments_from_obj(obj, out: dict[str, dict]):
    if isinstance(obj, dict):
        for k in ("comments", "comment_list", "replies", "reply_list", "data", "items"):
            v = obj.get(k)
            if isinstance(v, list):
                for item in v:
                    _record_comment_entry(item, out, source="api")
        for k, v in obj.items():
            if k not in ("comments", "comment_list", "replies", "reply_list") and isinstance(v, (dict, list)):
                _extract_comments_from_obj(v, out)
    elif isinstance(obj, list):
        for item in obj:
            if isinstance(item, (dict, list)):
                _extract_comments_from_obj(item, out)


def _sanitize_cookies(raw_cookies: list) -> list[dict]:
    valid_ss = {"Strict", "Lax", "None"}
    cleaned = []
    for c in raw_cookies:
        if not isinstance(c, dict):
            continue
        name = str(c.get("name") or "").strip()
        value = c.get("value")
        if not name or value is None:
            continue
        item = {
            "name": name,
            "value": str(value),
            "domain": str(c.get("domain") or ".tiktok.com"),
            "path": str(c.get("path") or "/"),
        }
        ss = str(c.get("sameSite") or "Lax")
        if ss not in valid_ss:
            ss = "Lax"
        item["sameSite"] = ss
        if isinstance(c.get("expires"), (int, float)) and c["expires"] > 0:
            item["expires"] = float(c["expires"])
        if "httpOnly" in c:
            item["httpOnly"] = bool(c["httpOnly"])
        if "secure" in c:
            item["secure"] = bool(c["secure"])
        cleaned.append(item)
    return cleaned


def _is_connection_error(exc: Exception) -> bool:
    msg = str(exc).lower()
    return any(tok in msg for tok in (
        "target page, context or browser has been closed",
        "playwright connection closed",
        "connection closed",
        "browser has been closed",
        "target closed",
        "browser closed",
        "err_aborted",
    ))


def _clear_inflight_for_job(job: dict):
    nonce = str(job.get("created_nonce") or "")
    url = str(job.get("url") or "")
    if nonce:
        inflight_dispatch_nonces.discard(nonce)
        inflight_check_keys.discard(f"{url}::{nonce}")


def solve_captcha(page) -> bool:
    try:
        page.evaluate("""() => {
            const el = document.querySelector('.captcha-slider, [class*="slider"], [class*="Slider"]');
            if (el) el.click();
        }""")
        return True
    except Exception:
        return False


class SingleCheckerWorker:
    def __init__(self, slot_id: int = 1):
        self.slot_id = 1
        self.profile_dir = profile_dir_for_slot(1)
        self.active = True
        self.thread: threading.Thread | None = None
        self._pw = None
        self._ctx = None
        self._page = None
        self.lock = threading.Lock()
        self._launch_lock = threading.Lock()

    def _attach_routes(self, page):
        def _route_handler(route):
            req_url = route.request.url.lower()
            if any(k in req_url for k in (
                "captcha", "verify", "secsdk", "mssdk", "ttwid", "passport",
                "sophon", "comment", "digg", "api/post",
            )):
                return route.continue_()
            if BLOCK_HEAVY and route.request.resource_type in BLOCK_RESOURCE_TYPES:
                return route.abort()
            return route.continue_()

        page.route("**/*", _route_handler)

    def _cleanup_profile_locks(self):
        for name in ("SingletonLock", "SingletonCookie", "SingletonSocket"):
            p = os.path.join(self.profile_dir, name)
            if os.path.exists(p):
                try:
                    os.remove(p)
                except Exception:
                    pass

    def _start(self):
        if self._ctx is not None or self._pw is not None:
            self.close()
            time.sleep(0.8)
        os.makedirs(self.profile_dir, exist_ok=True)
        self._cleanup_profile_locks()
        time.sleep(0.4)
        pw = _run_off_loop(lambda: sync_playwright().start())
        ctx = None
        last = None
        for attempt in range(3):
            try:
                ctx = pw.chromium.launch_persistent_context(
                    user_data_dir=self.profile_dir,
                    headless=True,
                    locale="en-US",
                    user_agent=USER_AGENT_STR,
                    viewport={"width": 1100, "height": 820},
                    args=[
                        "--disable-blink-features=AutomationControlled",
                        "--mute-audio",
                        "--autoplay-policy=no-user-gesture-required",
                        "--disable-dev-shm-usage",
                        "--no-first-run",
                        "--no-default-browser-check",
                    ],
                )
                break
            except Exception as exc:
                last = exc
                self._cleanup_profile_locks()
                time.sleep(1.5 + attempt)
        if ctx is None:
            try:
                pw.stop()
            except Exception:
                pass
            raise last or RuntimeError("Could not launch browser")

        session_path = session_file_for_slot(1)
        logged = False
        if os.path.exists(session_path):
            try:
                with open(session_path, "r", encoding="utf-8") as f:
                    sdata = json.load(f)
                cookies = _sanitize_cookies(sdata.get("cookies") or []) if isinstance(sdata, dict) else []
                if cookies:
                    for attempt in range(3):
                        try:
                            ctx.add_cookies(cookies)
                            logged = any(c.get("name") in ("sessionid", "sessionid_ss") for c in cookies)
                            add_log(f"[W1] Loaded {len(cookies)} cookies.")
                            break
                        except Exception as exc:
                            add_log(f"[W1] Cookie retry {attempt + 1}/3: {exc}")
                            time.sleep(1.2)
            except Exception as exc:
                add_log(f"[W1] Cookie warning: {exc}")
        add_log("[W1] Logged in: YES" if logged else "[W1] Logged in: NO -> klikni Login!")

        pages = list(ctx.pages)
        page = pages[0] if pages else ctx.new_page()
        for extra in pages[1:]:
            try:
                extra.close()
            except Exception:
                pass
        self._attach_routes(page)
        self._pw, self._ctx, self._page = pw, ctx, page
        add_log("[W1] Browser started.")
        return page

    def get_page(self):
        with self._launch_lock:
            if self._page is None or self._ctx is None or self._pw is None:
                return self._start()
            try:
                if self._page.is_closed():
                    pages = [p for p in self._ctx.pages if not p.is_closed()]
                    self._page = pages[0] if pages else self._ctx.new_page()
                    self._attach_routes(self._page)
                return self._page
            except Exception:
                return self._start()

    def _fresh_page(self):
        page = self.get_page()
        try:
            page.goto("about:blank", wait_until="domcontentloaded", timeout=8000)
        except Exception:
            pass
        return page

    def close(self):
        page, ctx, pw = self._page, self._ctx, self._pw
        self._page = self._ctx = self._pw = None
        for obj, method in ((page, "close"), (ctx, "close"), (pw, "stop")):
            if obj is not None:
                try:
                    getattr(obj, method)()
                except Exception:
                    pass

    def is_alive(self) -> bool:
        return bool(self.thread and self.thread.is_alive())

    def _pump(self, page, ms: int):
        try:
            page.wait_for_timeout(ms)
        except Exception:
            pass

    def _wait_visible(self, page, selectors, timeout: float = 10.0) -> bool:
        end = time.time() + timeout
        while time.time() < end:
            for sel in selectors:
                try:
                    loc = page.locator(sel).first
                    if loc.count() > 0 and loc.is_visible():
                        return True
                except Exception:
                    pass
            self._pump(page, 250)
        return False

    def _settle(self, page, budget: float = 12.0):
        end = time.time() + budget
        while time.time() < end:
            try:
                if page.evaluate("() => document.readyState === 'complete'"):
                    break
            except Exception:
                break
            self._pump(page, 300)
        self._wait_visible(page, ("video",) + COMMENT_ICON_SELECTORS, 8.0)
        self._pump(page, 700)

    def _dismiss_overlays(self, page):
        for sel in COOKIE_SELECTORS + MODAL_CLOSE_SELECTORS:
            try:
                loc = page.locator(sel).first
                if loc.count() > 0 and loc.is_visible():
                    loc.click(force=True, timeout=600)
                    self._pump(page, 250)
            except Exception:
                pass

    def _wait_captcha(self, page, seconds: float = 10.0):
        end = time.time() + seconds
        announced = False
        while time.time() < end:
            try:
                if not page.evaluate("() => !!document.querySelector('.captcha-verify-container, [class*=\"captcha\"]')"):
                    return
            except Exception:
                return
            if not announced:
                add_log("[W1] CAPTCHA -> rijesi slider!")
                announced = True
            solve_captcha(page)
            self._pump(page, 1100)

    def _js_click_comment(self, page) -> bool:
        try:
            return bool(page.evaluate("""() => {
                const sels = ['[data-e2e="comment-icon"]','[data-e2e="browse-comment-icon"]','[class*="CommentIcon"]'];
                for (const s of sels) {
                    for (const el of document.querySelectorAll(s)) {
                        const r = el.getBoundingClientRect();
                        if (r.width > 0 && r.height > 0) { el.click(); return true; }
                    }
                }
                return false;
            }"""))
        except Exception:
            return False

    def _has_comment_items(self, page) -> bool:
        try:
            return page.locator(COMMENT_ITEM_SELECTOR).count() > 0
        except Exception:
            return False

    def _fetch_cursor_batch(self, page, aweme_id: str, cursors: list[int]) -> list[dict]:
        js = """
        async (args) => {
            const aid = args.aid, cursors = args.cursors;
            const out = [];
            await Promise.all(cursors.map(async (cur) => {
                const u = '/api/comment/list/?aweme_id=' + aid + '&count=50&cursor=' + cur +
                    '&aid=1988&app_language=en&app_name=tiktok_web&browser_language=en-US' +
                    '&browser_platform=Win32&channel=tiktok_web&device_platform=web_pc&os=windows&region=US';
                try {
                    const r = await fetch(u, { credentials: 'include', headers: { accept: 'application/json' } });
                    const j = await r.json();
                    if (j && Array.isArray(j.comments)) {
                        for (const c of j.comments) out.push(c);
                    }
                } catch (e) {}
            }));
            return out;
        }
        """
        try:
            arr = page.evaluate(js, {"aid": aweme_id, "cursors": cursors})
            return arr if isinstance(arr, list) else []
        except Exception:
            return []

    def _deep_scan(self, page, aweme_id: str, found: dict, sent_comments: list[str],
                   title_var: str, cap: int, budget: float) -> tuple[list[dict], int]:
        if not aweme_id:
            return [], 0
        t0 = time.time()
        cursor = 0
        fetched = 0
        matched: list[dict] = []
        while cursor < cap and (time.time() - t0) < budget:
            cursors = list(range(cursor, min(cursor + FETCH_BATCH * 50, cap), 50))
            chunk = self._fetch_cursor_batch(page, aweme_id, cursors)
            if not chunk:
                break
            for item in chunk:
                if _record_comment_entry(item, found, source="api"):
                    fetched += 1
            all_c = _prefer_api(list(found.values()))
            matched = match_comments(all_c, title_var, sent_comments)
            if matched:
                break
            cursor += FETCH_BATCH * 50
            if len(chunk) < 10:
                break
        return matched, fetched

    def _scrape_dom_comments(self, page, out: dict[str, dict]):
        try:
            items = page.evaluate("""() => {
                const results = [];
                let idx = 0;
                const nodes = new Set();
                document.querySelectorAll(
                    '[data-e2e="comment-item"], [data-e2e="comment-level-1"], [class*="DivCommentItemWrapper"], [class*="CommentItemContainer"], [class*="CommentItem"]'
                ).forEach(el => nodes.add(el));
                for (const el of nodes) {
                    let text = '';
                    const p = el.querySelector('p, span[data-e2e="comment-level-1"]');
                    if (p) text = p.innerText;
                    if (!text || text.trim().length < 2) text = el.innerText || '';
                    text = (text || '').trim();
                    if (!text || text.length < 2) continue;
                    const userEl = el.querySelector('a[href^="/@"], a[href*="tiktok.com/@"]');
                    const href = userEl ? (userEl.getAttribute('href') || '') : '';
                    const m = href.match(/@([^/?]+)/);
                    const username = m ? m[1] : 'unknown';
                    let likesRaw = '0';
                    const likeEl = el.querySelector('[data-e2e="comment-like-count"], [class*="LikeCount"]');
                    if (likeEl) likesRaw = (likeEl.innerText || '0').trim();
                    results.push({ cid: 'dom_' + (idx++), text, username, likes: likesRaw });
                }
                return results;
            }""")
            if isinstance(items, list):
                for item in items:
                    item["likes"] = parse_like_count(item.get("likes"))
                    _record_comment_entry(item, out, source="dom")
        except Exception:
            pass

    def _debug_shot(self, page, tag: str):
        try:
            os.makedirs(DEBUG_DIR, exist_ok=True)
            p = os.path.join(DEBUG_DIR, f"{tag}_{int(time.time())}.png")
            page.screenshot(path=p)
            add_log(f"[W1] Screenshot: debug/{os.path.basename(p)}")
        except Exception:
            pass

    def _scan_once(self, page, video_url: str, title_var: str, sent_comments: list[str]):
        found: dict[str, dict] = {}
        stats = {"live": 0, "deep": 0, "resp": 0, "empty": 0}
        navigating = threading.Event()
        rlock = threading.Lock()

        def on_resp(resp):
            if navigating.is_set():
                return
            url_l = resp.url.lower()
            if "/api/comment/list" not in url_l:
                return
            try:
                raw = resp.body()
            except Exception:
                return
            with rlock:
                stats["resp"] += 1
                if resp.status == 200 and not (raw or b"").strip():
                    stats["empty"] += 1
                    return
            body = _decode_json_response(raw)
            if isinstance(body, (dict, list)):
                with rlock:
                    before = len(found)
                    _extract_comments_from_obj(body, found)
                    if len(found) > before:
                        stats["live"] += 1

        page.on("response", on_resp)
        try:
            t0 = time.time()
            navigating.set()
            page.goto(video_url, wait_until="domcontentloaded", timeout=30000)
            navigating.clear()

            self._settle(page, 12.0)
            self._dismiss_overlays(page)
            self._wait_captcha(page, 10.0)

            cfg = copy.deepcopy(state["config"])
            cap = _clamp_scan_cap(cfg.get("max_comments_scan"))
            aid = _aweme_id_from_url(video_url)

            matched, deep_n = self._deep_scan(
                page, aid, found, sent_comments, title_var, cap, DEEP_BUDGET_SEC
            )
            stats["deep"] = deep_n
            all_c = _prefer_api(list(found.values()))

            if not matched and (time.time() - t0) < SCAN_HARD_CAP - 12:
                self._js_click_comment(page)
                self._pump(page, 900)
                if not self._has_comment_items(page):
                    self._js_click_comment(page)
                    self._pump(page, 900)
                self._scrape_dom_comments(page, found)
                all_c = _prefer_api(list(found.values()))
                matched = match_comments(all_c, title_var, sent_comments)

            add_log(
                f"[W1] Scanned {len(all_c)} komentara ({stats['live']} live, {stats['deep']} deep, "
                f"{stats['resp']} resp, empty={stats['empty']}) "
                f"u {time.time() - t0:.1f}s -> {len(matched)} match"
            )
            if not all_c:
                self._debug_shot(page, "empty")
            return matched, all_c, stats
        finally:
            navigating.set()
            try:
                page.remove_listener("response", on_resp)
            except Exception:
                pass

    def find_matching_comments(self, video_url: str, title_var: str, sent_comments: list[str] | None = None):
        with self.lock:
            page = self.get_page()
            matched, all_c, stats = self._scan_once(page, video_url, title_var, sent_comments or [])
            if all_c or not stats.get("empty"):
                return matched, all_c
            add_log("[W1] Prazan 200 (captcha?) - jedan pokusaj sa svjezom stranicom...")
            page = self._fresh_page()
            matched, all_c, _ = self._scan_once(page, video_url, title_var, sent_comments or [])
            return matched, all_c


workers: list[SingleCheckerWorker] = []
_worker_init_lock = threading.Lock()


def ensure_workers():
    with _worker_init_lock:
        with lock:
            state["config"]["checker_workers"] = 1
        workers[:] = [w for w in workers if w.is_alive()]
        if not workers:
            w = SingleCheckerWorker(1)
            w.thread = threading.Thread(target=checker_worker_loop, args=(w,), daemon=True, name="checker-1")
            workers.append(w)
            w.thread.start()
            add_log("[W1] Worker thread started.")


def _worker_supervisor():
    while True:
        try:
            ensure_workers()
        except Exception as exc:
            print(f"[WARN] supervisor: {exc}", flush=True)
        time.sleep(5)


DISPATCH_EXECUTOR = ThreadPoolExecutor(max_workers=2, thread_name_prefix="dispatch")


def _is_funds_error(exc: Exception) -> bool:
    low = str(exc).lower()
    return any(m in low for m in FUNDS_MARKERS)


def dispatch_single_job(job: dict):
    nonce = job["created_nonce"]
    try:
        with lock:
            cfg = copy.deepcopy(state["config"])
        cp = cfg["comment_panel"]
        url, key = (cp.get("api_url") or "").strip(), (cp.get("api_key") or "").strip()
        srv = str(job.get("comment_service") or cp.get("service_id") or "").strip()
        if not url or not key or not srv:
            raise RuntimeError("Missing Comment Panel API URL/Key/Service ID")

        target_link = _normalize_tiktok_url_for_panel(job.get("url") or "")
        if not target_link:
            raise RuntimeError("Invalid TikTok URL")

        comments, title_var = build_comments_batch(int(cfg.get("moq") or MIN_MOQ))
        with lock:
            job["url"] = target_link
            job["title_variant"] = title_var
            job["sent_comments"] = list(comments)
            job["status"] = "sending_comment"
            job["updated_at"] = now_str()
            save_state_unlocked()

        res = None
        last_exc = None
        for attempt in range(3):
            try:
                res = panel_api(url, key, {
                    "action": "add", "service": srv,
                    "link": target_link, "comments": "\n".join(comments),
                })
                break
            except Exception as exc:
                last_exc = exc
                if _is_funds_error(exc):
                    break
                if attempt < 2:
                    add_log(f"Comment order retry {attempt + 1}/3: {exc}")
                    time.sleep(2.0 + attempt * 2.5)

        if res is None and last_exc is not None and _is_funds_error(last_exc):
            with lock:
                job["status"] = "pending_batch"
                job["order_id"] = ""
                job["note"] = "Panel bez sredstava - vraceno u red"
                job["updated_at"] = now_str()
                _remove_job_by_nonce(nonce, "active_jobs")
                state["pending_queue"].insert(0, job)
                state["paused"] = True
                save_state_unlocked()
            add_log("Panel bez sredstava -> queue PAUZIRAN.")
            return

        if res is None:
            raise last_exc or RuntimeError("Comment order failed")

        oid = str(res.get("order") or "")
        if not oid:
            raise RuntimeError(f"Comment panel rejected order: {res}")

        wait_sec = max(5, int(cfg.get("wait_before_check_sec") or 10))
        window = max(300, int(cfg.get("max_check_window_sec") or DEFAULT_MAX_CHECK_WINDOW))
        with lock:
            active_n = max(1, len(state["active_jobs"]))
            job["order_id"] = oid
            job["status"] = "waiting_panel"
            job["panel_completed"] = False
            job["panel_status"] = "Pending"
            job["sent_at"] = time.time()
            job["deadline_at"] = time.time() + min(3600, window + 45 * min(active_n, 20))
            job["next_check_at"] = time.time() + wait_sec
            job["wait_rounds"] = 0
            job["scan_fails"] = 0
            job["note"] = f"Order #{oid} sent. Waiting for panel Completed..."
            job["updated_at"] = now_str()
            save_state_unlocked()
        add_log(f"Sent comment order #{oid} for {target_link}")
    except Exception as exc:
        add_log(f"Dispatch error on {job.get('url')}: {exc}")
        with lock:
            job["status"] = "failed"
            job["note"] = f"Dispatch error: {exc}"
            job["updated_at"] = now_str()
            _remove_job_by_nonce(nonce, "active_jobs")
            state["failed_jobs"].append(job)
            _promote_pending_unlocked()
            save_state_unlocked()
    finally:
        inflight_dispatch_nonces.discard(nonce)


def dispatcher_loop():
    while True:
        batch = []
        try:
            with lock:
                paused = state.get("paused", False)
                if not paused and _promote_pending_unlocked() > 0:
                    save_state_unlocked()
                if not paused:
                    for j in state["active_jobs"]:
                        nonce = j.get("created_nonce", "")
                        if not j.get("order_id") and nonce not in inflight_dispatch_nonces:
                            inflight_dispatch_nonces.add(nonce)
                            batch.append(j)
        except Exception as exc:
            print(f"[WARN] dispatcher: {exc}", flush=True)
        if not batch:
            time.sleep(0.7)
            continue
        for job in batch:
            DISPATCH_EXECUTOR.submit(dispatch_single_job, job)
        time.sleep(0.15)


def _status_monitor_loop():
    while True:
        cfg = copy.deepcopy(state["config"])
        try:
            with lock:
                paused = state.get("paused", False)
                pending_oids = [
                    str(j.get("order_id") or "").strip()
                    for j in state["active_jobs"]
                    if str(j.get("order_id") or "").strip() and not j.get("panel_completed")
                ]
            if paused or not pending_oids:
                time.sleep(max(3, int(cfg.get("panel_status_poll_sec") or 12)))
                continue
            statuses = check_panel_order_statuses(pending_oids, cfg["comment_panel"])
            with lock:
                changed = False
                for j in list(state["active_jobs"]):
                    oid = str(j.get("order_id") or "").strip()
                    if oid not in statuses:
                        continue
                    raw_st = statuses[oid]
                    low_st = raw_st.lower().strip()
                    j["panel_status"] = raw_st
                    if low_st in COMPLETED_STATUSES and not j.get("panel_completed"):
                        j["panel_completed"] = True
                        j["status"] = "waiting"
                        j["next_check_at"] = 0
                        j["wait_rounds"] = 0
                        j["note"] = f"Panel status: {raw_st} -> checking comments now."
                        j["updated_at"] = now_str()
                        changed = True
                    elif low_st in FAILED_PANEL_STATUSES:
                        j["status"] = "failed"
                        j["note"] = f"Order #{oid} {raw_st} on panel."
                        j["updated_at"] = now_str()
                        _remove_job_by_nonce(j.get("created_nonce"), "active_jobs")
                        state["failed_jobs"].append(j)
                        _promote_pending_unlocked()
                        changed = True
                if changed:
                    save_state_unlocked()
        except Exception as exc:
            print(f"[WARN] status monitor: {exc}", flush=True)
        time.sleep(max(8, int(cfg.get("panel_status_poll_sec") or 12)))


def _fail_job(job: dict, note: str):
    with lock:
        job["status"] = "failed"
        job["note"] = note
        job["updated_at"] = now_str()
        _remove_job_by_nonce(job.get("created_nonce"), "active_jobs")
        state["failed_jobs"].append(job)
        _promote_pending_unlocked()
        save_state_unlocked()


def checker_worker_loop(worker: SingleCheckerWorker):
    while True:
        dkey = ""
        try:
            if not worker.active:
                time.sleep(2.0)
                continue
            with lock:
                paused = state.get("paused", False)
            if paused:
                time.sleep(1.0)
                continue

            job = None
            now_t = time.time()
            with lock:
                for j in state["active_jobs"]:
                    if not j.get("order_id") or not j.get("panel_completed"):
                        continue
                    if now_t < float(j.get("next_check_at") or 0):
                        continue
                    k = f"{j.get('url')}::{j.get('created_nonce')}"
                    if k in inflight_check_keys:
                        continue
                    inflight_check_keys.add(k)
                    dkey = k
                    job = j
                    break

            if not job:
                time.sleep(1.0)
                continue

            with lock:
                cfg = copy.deepcopy(state["config"])
                job_url = job["url"]
                title_var = str(job.get("title_variant") or "")
                sent_comments = list(job.get("sent_comments") or [])
                like_srv_job = str(job.get("like_service") or "")
                deadline = float(job.get("deadline_at") or 0) or (
                    float(job.get("sent_at") or now_t)
                    + max(300, int(cfg.get("max_check_window_sec") or DEFAULT_MAX_CHECK_WINDOW))
                )

            if time.time() >= deadline:
                _fail_job(job, "Check window expired.")
                continue

            try:
                matches, all_comments = worker.find_matching_comments(job_url, title_var, sent_comments)
            except Exception as exc:
                if _is_connection_error(exc):
                    worker.close()
                with lock:
                    fails = int(job.get("scan_fails") or 0) + 1
                    job["scan_fails"] = fails
                    job["updated_at"] = now_str()
                    should_fail = fails >= MAX_SCAN_FAILS
                    if not should_fail:
                        job["status"] = "waiting"
                        job["next_check_at"] = time.time() + min(45, 5 * fails)
                        job["note"] = f"Scan error ({fails}/{MAX_SCAN_FAILS}): {exc}"
                        save_state_unlocked()
                if should_fail:
                    _fail_job(job, f"Scan failed {fails}x: {exc}")
                continue

            if not all_comments:
                _fail_job(job, "Video nema komentare / komentari se nisu ucitali.")
                continue

            if not matches:
                rounds = int(job.get("wait_rounds") or 0) + 1
                max_rounds = max(1, min(4, int(cfg.get("max_wait_rounds") or 2)))
                if rounds >= max_rounds:
                    _fail_job(job, f"Nema trazenog komentara ({len(all_comments)} pregledano, {rounds} provjere).")
                    continue
                recheck = max(12, int(cfg.get("recheck_interval_sec") or 15))
                with lock:
                    job["wait_rounds"] = rounds
                    job["status"] = "waiting"
                    job["next_check_at"] = time.time() + recheck
                    job["note"] = f"Nema matcha ({rounds}/{max_rounds}, {len(all_comments)} pregledano). Ponovo za {recheck}s."
                    job["updated_at"] = now_str()
                    save_state_unlocked()
                continue

            chosen = matches[0]
            cid = str(chosen["cid"])
            username = str(chosen["username"] or "unknown")
            clean_url = job_url.split("?")[0].rstrip("/")
            param = "cid" if str(cfg.get("like_link_param") or "comment_id").strip().lower() == "cid" else "comment_id"
            c_link = f"{clean_url}?{param}={cid}"
            qty, reason = compute_like_quantity(cfg, all_comments, cid)

            like_oid = ""
            lp = cfg["like_panel"]
            like_srv = str(like_srv_job or lp.get("service_id") or "").strip()
            allow_dom = bool(cfg.get("allow_dom_cid_likes", False))
            like_note = ""
            if cfg.get("auto_likes", True) and lp.get("api_url") and lp.get("api_key") and like_srv:
                if chosen.get("is_dom_cid") and not allow_dom:
                    like_note = " DOM CID -> like skipped"
                else:
                    for attempt in range(2):
                        try:
                            l_res = panel_api(lp["api_url"], lp["api_key"], {
                                "action": "add", "service": like_srv,
                                "link": c_link, "quantity": qty, "username": username,
                            })
                            like_oid = str(l_res.get("order") or "")
                            break
                        except Exception as exc:
                            like_note = f" like error: {exc}"
                            if attempt == 0:
                                time.sleep(1.5)

            with lock:
                job["status"] = "done"
                job["found_cid"] = cid
                job["found_username"] = username
                job["like_quantity"] = qty
                job["like_order_id"] = like_oid
                job["note"] = f"CID {cid} (@{username}) · {qty} likes ({reason}) order #{like_oid or 'n/a'}{like_note}"
                job["updated_at"] = now_str()
                _remove_job_by_nonce(job.get("created_nonce"), "active_jobs")
                state["done_jobs"].append(job)
                _promote_pending_unlocked()
                save_state_unlocked()
            add_log(f"[W1] DONE {clean_url} -> CID {cid} ({qty} likes)")

            time.sleep(max(1, int(cfg.get("delay_sec") or 3)))

        except Exception as exc:
            add_log(f"[W1] Loop error: {exc}")
            time.sleep(2.0)
        finally:
            if dkey:
                inflight_check_keys.discard(dkey)


@app.errorhandler(HTTPException)
def handle_http_exception(err: HTTPException):
    return jsonify({"ok": False, "error": err.description or err.name}), err.code


@app.errorhandler(Exception)
def handle_exception(err):
    code = getattr(err, "code", 500)
    return jsonify({"ok": False, "error": str(err)}), code


@app.get("/favicon.ico")
def favicon():
    return "", 204


@app.route("/")
def index():
    return render_template("index.html")


@app.get("/api/state")
def api_state():
    with lock:
        snap = copy.deepcopy(state)
        snap["config"]["batch_size"] = _clamp_batch_size(snap["config"].get("batch_size"))
        snap["counts"] = {
            "active": len(snap["active_jobs"]),
            "pending": len(snap["pending_queue"]),
            "done": len(snap["done_jobs"]),
            "failed": len(snap["failed_jobs"]),
        }
    return jsonify(snap)


@app.get("/api/sessions")
def api_sessions():
    slots = []
    for s in range(1, 4):
        per_slot = os.path.join(BASE_DIR, f"tiktok_session_{s}.json")
        active_file = session_file_for_slot(s)
        slots.append({
            "slot": s,
            "profile_dir": profile_dir_for_slot(s),
            "session_file": os.path.basename(active_file),
            "exists": os.path.exists(active_file),
            "dedicated": os.path.exists(per_slot),
            "login_in_progress": s in login_in_progress,
        })
    return jsonify({"ok": True, "max_profiles": 3, "slots": slots})


@app.post("/api/settings")
def api_settings():
    global BLOCK_HEAVY
    data = dict(request.get_json(silent=True) or {})
    data["checker_workers"] = 1
    if "batch_size" in data:
        data["batch_size"] = _clamp_batch_size(data["batch_size"])
    if "moq" in data:
        data["moq"] = _clamp_moq(data["moq"])
    if "max_comments_scan" in data:
        data["max_comments_scan"] = _clamp_scan_cap(data["max_comments_scan"])
    with lock:
        for pkey in ("comment_panel", "like_panel", "reply_panel"):
            if pkey in data and isinstance(data[pkey], dict):
                state["config"][pkey] = _merge_panel(DEFAULT_STATE["config"][pkey], data.pop(pkey))
        state["config"].update(data)
        BLOCK_HEAVY = bool(state["config"].get("block_heavy_assets", False))
        moved = _promote_pending_unlocked()
        save_state_unlocked()
    ensure_workers()
    threading.Thread(target=refresh_all_balances, daemon=True).start()
    add_log(
        f"Settings saved (batch={state['config']['batch_size']}, moq={state['config']['moq']}, "
        f"scan_cap={state['config']['max_comments_scan']}, promoted={moved}).",
        persist=True,
    )
    return jsonify({"ok": True})


@app.post("/api/refresh_balances")
def api_refresh_balances():
    return jsonify({"ok": True, "balances": refresh_all_balances()})


def _normalize_video_urls(raw_urls: list[str], skip_photo: bool = True) -> tuple[list[str], int]:
    cleaned: list[str] = []
    skipped_photo = 0
    seen: set[str] = set()
    for raw in raw_urls:
        u = _normalize_tiktok_url_for_panel(raw)
        if not u:
            continue
        if skip_photo and "/photo/" in u:
            skipped_photo += 1
            continue
        if u not in seen:
            seen.add(u)
            cleaned.append(u)
    return cleaned, skipped_photo


def _enqueue_urls(urls: list[str], cfg: dict, force: bool, note: str) -> tuple[int, int, int]:
    batch_size = _clamp_batch_size(cfg.get("batch_size") or DEFAULT_BATCH_SIZE)
    existing = {j["url"] for j in state["active_jobs"] + state["pending_queue"] + state["done_jobs"]}
    added = active_added = queued_added = 0
    for u in urls:
        if not force and u in existing:
            continue
        job = make_job(u, cfg, note)
        if len(state["active_jobs"]) < batch_size:
            state["active_jobs"].append(job)
            active_added += 1
        else:
            job["status"] = "pending_batch"
            job["note"] = f"Waiting in batch queue (batch={batch_size})"
            state["pending_queue"].append(job)
            queued_added += 1
        existing.add(u)
        added += 1
    return added, active_added, queued_added


@app.post("/api/submit_jobs")
def api_submit_jobs():
    data = request.get_json(silent=True) or {}
    skip_photo = bool(data.get("skip_photo", True))
    urls, skipped_photo = _normalize_video_urls(data.get("urls") or [], skip_photo=skip_photo)
    force = bool(data.get("force", False))
    with lock:
        cfg = state["config"]
        if data.get("batch_size"):
            cfg["batch_size"] = _clamp_batch_size(data["batch_size"])
        added, active_added, queued_added = _enqueue_urls(urls, cfg, force, "Queued")
        save_state_unlocked()
    add_log(
        f"Submitted {added} job(s): {active_added} active, {queued_added} pending batch "
        f"(batch={cfg['batch_size']}, skipped {skipped_photo} photo).",
        persist=True,
    )
    return jsonify({
        "ok": True, "added": added, "active_added": active_added,
        "queued_added": queued_added, "skipped_photo": skipped_photo,
    })


@app.post("/api/import_collections")
def api_import_collections():
    data = request.get_json(silent=True) or {}
    text = str(data.get("text") or "")
    if bool(data.get("skip_photo", True)):
        pattern = r"https?://(?:www\.)?tiktok\.com/@[^/\s\"'<>]+/video/\d+"
    else:
        pattern = r"https?://(?:www\.)?tiktok\.com/@[^/\s\"'<>]+/(?:video|photo)/\d+"
    found = list(dict.fromkeys(_normalize_tiktok_url_for_panel(u) for u in re.findall(pattern, text)))
    found = [u for u in found if u]
    if not found:
        return jsonify({"ok": False, "found": 0, "added": 0, "error": "Nije pronađen nijedan TikTok video link."})
    with lock:
        cfg = state["config"]
        added, _, _ = _enqueue_urls(found, cfg, bool(data.get("force", False)), "Imported")
        save_state_unlocked()
    add_log(f"Imported {added}/{len(found)} URL(s) (batch={cfg['batch_size']}).", persist=True)
    return jsonify({"ok": True, "found": len(found), "added": added})


@app.post("/api/toggle_pause")
def api_toggle_pause():
    with lock:
        state["paused"] = not state.get("paused", False)
        p = state["paused"]
        if not p:
            _promote_pending_unlocked()
        save_state_unlocked()
    add_log("Paused." if p else "Resumed.", persist=True)
    return jsonify({"ok": True, "paused": p})


@app.post("/api/remove_queued")
def api_remove_queued():
    with lock:
        n = len(state["active_jobs"]) + len(state["pending_queue"])
        state["active_jobs"] = []
        state["pending_queue"] = []
        inflight_dispatch_nonces.clear()
        inflight_check_keys.clear()
        save_state_unlocked()
    add_log(f"Cleared {n} active/pending job(s).", persist=True)
    return jsonify({"ok": True, "removed": n})


@app.post("/api/clear_active")
def api_clear_active():
    return api_remove_queued()


@app.post("/api/clear_failed")
def api_clear_failed():
    with lock:
        for j in state["failed_jobs"]:
            _clear_inflight_for_job(j)
        n = len(state["failed_jobs"])
        state["failed_jobs"] = []
        save_state_unlocked()
    add_log(f"Cleared {n} failed job(s).", persist=True)
    return jsonify({"ok": True, "removed": n})


@app.post("/api/clear_done")
def api_clear_done():
    with lock:
        n = len(state["done_jobs"])
        state["done_jobs"] = []
        save_state_unlocked()
    add_log(f"Cleared {n} done job(s).", persist=True)
    return jsonify({"ok": True, "removed": n})


@app.post("/api/clear_all")
def api_clear_all():
    with lock:
        n = len(state["active_jobs"]) + len(state["pending_queue"]) + len(state["failed_jobs"])
        state["active_jobs"] = []
        state["pending_queue"] = []
        state["failed_jobs"] = []
        inflight_dispatch_nonces.clear()
        inflight_check_keys.clear()
        save_state_unlocked()
    add_log(f"Cleared {n} active/pending/failed job(s).", persist=True)
    return jsonify({"ok": True, "removed": n})


@app.post("/api/clear_logs")
def api_clear_logs():
    with lock:
        state["logs"] = []
        save_state_unlocked()
    return jsonify({"ok": True})


def _apply_retry_fields(job: dict, recheck_only: bool, now_t: float):
    _clear_inflight_for_job(job)
    has_oid = bool(str(job.get("order_id") or "").strip())
    if recheck_only and has_oid:
        job["status"] = "waiting"
        job["panel_completed"] = True
        job["note"] = "Re-checking existing order"
    else:
        job["status"] = "queued"
        job["order_id"] = ""
        job["panel_completed"] = False
        job["panel_status"] = ""
        job["note"] = "Re-queued from failed"
    job["sent_at"] = now_t
    job["deadline_at"] = now_t + max(300, int(state["config"].get("max_check_window_sec") or DEFAULT_MAX_CHECK_WINDOW))
    job["next_check_at"] = 0
    job["wait_rounds"] = 0
    job["scan_fails"] = 0
    job["browser_retries"] = 0
    job["updated_at"] = now_str()


@app.post("/api/resend_all")
@app.post("/api/recheck_all")
def api_resend_all():
    data = request.get_json(silent=True) or {}
    if request.path.endswith("/recheck_all"):
        recheck_only = True
    elif "recheck_only" in data:
        recheck_only = bool(data.get("recheck_only"))
    else:
        recheck_only = False
    now_t = time.time()
    with lock:
        moved = len(state["failed_jobs"])
        for j in state["failed_jobs"]:
            _apply_retry_fields(j, recheck_only, now_t)
            state["pending_queue"].append(j)
        state["failed_jobs"] = []
        _promote_pending_unlocked()
        save_state_unlocked()
    add_log(f"Re-queued {moved} failed job(s) (recheck_only={recheck_only}).", persist=True)
    return jsonify({"ok": True, "moved": moved})


@app.post("/api/retry_job")
def api_retry_job():
    data = request.get_json(silent=True) or {}
    nonce = str(data.get("nonce") or "").strip()
    url = _normalize_tiktok_url_for_panel(data.get("url") or "")
    recheck_only = bool(data.get("recheck_only", False))
    now_t = time.time()
    with lock:
        target = None
        for j in list(state["failed_jobs"]):
            if (nonce and j.get("created_nonce") == nonce) or (not nonce and url and j.get("url") == url):
                target = j
                state["failed_jobs"].remove(j)
                break
        if not target:
            return jsonify({"ok": False, "error": "Job not found"}), 404
        _apply_retry_fields(target, recheck_only, now_t)
        state["pending_queue"].insert(0, target)
        _promote_pending_unlocked()
        save_state_unlocked()
    return jsonify({"ok": True})


@app.post("/api/recheck_job")
def api_recheck_job():
    data = request.get_json(silent=True) or {}
    nonce = str(data.get("nonce") or "").strip()
    url = _normalize_tiktok_url_for_panel(data.get("url") or "")
    now_t = time.time()
    with lock:
        for j in state["active_jobs"]:
            if (nonce and j.get("created_nonce") == nonce) or (not nonce and url and j.get("url") == url):
                _clear_inflight_for_job(j)
                j["sent_at"] = now_t
                j["next_check_at"] = 0
                j["wait_rounds"] = 0
                j["scan_fails"] = 0
                j["status"] = "waiting"
                j["panel_completed"] = True
                j["note"] = "Forced recheck now"
                j["updated_at"] = now_str()
                save_state_unlocked()
                return jsonify({"ok": True})
        for j in list(state["failed_jobs"]):
            if (nonce and j.get("created_nonce") == nonce) or (not nonce and url and j.get("url") == url):
                state["failed_jobs"].remove(j)
                _apply_retry_fields(j, True, now_t)
                state["pending_queue"].insert(0, j)
                _promote_pending_unlocked()
                save_state_unlocked()
                return jsonify({"ok": True})
    return jsonify({"ok": False, "error": "Job not found"}), 404


@app.post("/api/preview_spintax")
def api_preview_spintax():
    batch, title = build_comments_batch(5)
    add_log(f"Preview ({title}): " + " | ".join(batch))
    return jsonify({"ok": True, "title": title, "comments": batch})


@app.get("/api/login")
def api_login_get():
    return jsonify({"ok": False, "error": "Use POST /api/login?slot=1"}), 405


@app.post("/api/login")
def api_login():
    data = request.get_json(silent=True) or {}
    raw_slot = request.args.get("slot") or data.get("slot") or 1
    slot = _clamp_slot(raw_slot)
    if slot in login_in_progress:
        return jsonify({"ok": False, "error": f"Login already running for slot {slot}"}), 409
    login_in_progress.add(slot)
    target_profile = profile_dir_for_slot(slot)
    target_session = os.path.join(BASE_DIR, f"tiktok_session_{slot}.json")

    def _open_login():
        pw = None
        try:
            os.makedirs(target_profile, exist_ok=True)
            pw = _run_off_loop(lambda: sync_playwright().start())
            ctx = pw.chromium.launch_persistent_context(
                user_data_dir=target_profile,
                headless=True,
                viewport={"width": 1200, "height": 800},
                locale="en-US",
                args=["--disable-blink-features=AutomationControlled"],
            )
            pg = ctx.pages[0] if ctx.pages else ctx.new_page()
            pg.goto("https://www.tiktok.com/login", wait_until="domcontentloaded")
            add_log(f"[Slot {slot}] Login window opened. Log in, then close the browser window.", persist=True)
            while len(ctx.pages) > 0:
                try:
                    ctx.storage_state(path=target_session)
                except Exception:
                    pass
                time.sleep(2)
            ctx.close()
            add_log(f"[Slot {slot}] TikTok session saved to {os.path.basename(target_session)}!", persist=True)
        except Exception as exc:
            add_log(f"[Slot {slot}] Login error: {exc}", persist=True)
        finally:
            if pw is not None:
                try:
                    pw.stop()
                except Exception:
                    pass
            login_in_progress.discard(slot)

    threading.Thread(target=_open_login, daemon=True).start()
    return jsonify({"ok": True, "slot": slot, "session_file": os.path.basename(target_session)})


@app.route("/api/<action>", methods=["GET", "POST"])
def api_action_compat(action: str):
    act = (action or "").strip().lower().replace("-", "_")
    mapping = {
        "pause": api_toggle_pause,
        "resume": api_toggle_pause,
        "toggle": api_toggle_pause,
        "clear": api_clear_all,
        "clear_jobs": api_remove_queued,
        "clear_errors": api_clear_failed,
        "clear_completed": api_clear_done,
        "wipe_logs": api_clear_logs,
        "retry_all": api_resend_all,
        "requeue_all": api_resend_all,
        "check_all": api_resend_all,
        "resend_job": api_retry_job,
        "retry": api_retry_job,
        "check_job": api_recheck_job,
        "recheck": api_recheck_job,
    }
    handler = mapping.get(act)
    if handler:
        return handler()
    return jsonify({"ok": False, "error": f"Unknown action: {action}"}), 404


if __name__ == "__main__":
    BLOCK_HEAVY = bool(state["config"].get("block_heavy_assets", False))
    threading.Thread(target=refresh_all_balances, daemon=True).start()
    threading.Thread(target=dispatcher_loop, daemon=True).start()
    threading.Thread(target=_status_monitor_loop, daemon=True).start()
    threading.Thread(target=_worker_supervisor, daemon=True).start()
    ensure_workers()
    port = int(os.environ.get("PORT", 5050))
    app.run(host="0.0.0.0", port=port, debug=False, threaded=True)
