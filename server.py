from __future__ import annotations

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

DEFAULT_BATCH_SIZE = 20
MAX_BATCH_SIZE = 50
MAX_SCAN_FAILS = 4
MIN_MOQ = 10
DEFAULT_MAX_COMMENTS_SCAN = 100

APIFY_ACTOR_ID = os.environ.get("APIFY_ACTOR_ID", "clockworks~tiktok-comments-scraper").strip()
APIFY_TOKEN = os.environ.get("APIFY_TOKEN", "").strip()

NUMERIC_KEYS = {
    "wait_before_check_sec", "recheck_interval_sec", "max_wait_rounds", "panel_status_poll_sec",
    "max_check_window_sec", "batch_size", "moq", "likes_min", "likes_max", "delay_sec",
    "max_comments_scan",
}
BOOL_KEYS = {"auto_likes", "allow_dom_cid_likes", "auto_replies"}
LIST_KEYS = {"match_keywords", "titles", "authors", "comment_pool", "reply_pool"}

HOMOGLYPH_MAP = str.maketrans({
    "а": "a", "е": "e", "і": "i", "ï": "i", "î": "i", "í": "i",
    "о": "o", "р": "p", "с": "c", "х": "x", "у": "y", "к": "k",
    "м": "m", "т": "t", "н": "h", "в": "b", "г": "g", "ѕ": "s",
    "ј": "j", "Ӏ": "l", "ӏ": "l", "|": "l", "1": "i", "0": "o",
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
        "allow_dom_cid_likes": True,
        "like_link_param": "comment_id",
        "auto_replies": False,
        "wait_before_check_sec": 300,
        "recheck_interval_sec": 30,
        "max_wait_rounds": 3,
        "panel_status_poll_sec": 12,
        "max_check_window_sec": 600,
        "batch_size": DEFAULT_BATCH_SIZE,
        "moq": 10,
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


def now_str() -> str:
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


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
                for pkey in ("comment_panel", "like_panel", "reply_panel"):
                    merged["config"][pkey] = _merge_panel(DEFAULT_STATE["config"][pkey], lc.get(pkey))
        except Exception as exc:
            print(f"[WARN] Could not load state.json: {exc}", flush=True)
    for bucket in ("active_jobs", "pending_queue", "done_jobs", "failed_jobs", "logs"):
        if not isinstance(merged.get(bucket), list):
            merged[bucket] = []
    return merged


def save_state_unlocked():
    try:
        _atomic_write_json(STATE_FILE, state)
    except Exception:
        pass


state = load_state()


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
    target_n = max(MIN_MOQ, min(60, int(count or MIN_MOQ)))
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
    raw_terms = list(cfg.get("match_keywords") or []) + list(cfg.get("titles") or []) + list(cfg.get("authors") or [])
    if title_var:
        raw_terms.append(title_var)
    phrases = {_norm_text(str(t)) for t in raw_terms if len(_norm_text(str(t))) >= 3}

    if phrases:
        matched = [c for c in all_comments if any(p in _norm_text(c.get("text") or "") for p in phrases)]
        if matched:
            return matched

    if sent_comments:
        heads = [_norm_text(s)[:40] for s in sent_comments if len(_norm_text(s)) >= 10]
        return [c for c in all_comments if any(h in _norm_text(c.get("text") or "") for h in heads)]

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


def fetch_comments_via_apify(video_url: str, max_comments: int = 100) -> list[dict]:
    token = os.environ.get("APIFY_TOKEN", APIFY_TOKEN).strip()
    if not token:
        raise RuntimeError("Missing APIFY_TOKEN env variable on Railway")
    actor = os.environ.get("APIFY_ACTOR_ID", APIFY_ACTOR_ID).strip()
    endpoint = f"https://api.apify.com/v2/acts/{actor}/run-sync-get-dataset-items?token={token}"
    payload = {
        "postURLs": [video_url],
        "commentsPerPost": max(10, min(500, int(max_comments or 100))),
        "maxRepliesPerComment": 0,
    }
    resp = HTTP.post(endpoint, json=payload, timeout=180)
    if resp.status_code >= 400:
        raise RuntimeError(f"Apify HTTP {resp.status_code}: {resp.text[:200]}")
    data = resp.json()
    if not isinstance(data, list):
        return []
    results = []
    for item in data:
        if not isinstance(item, dict) or item.get("errorCode"):
            continue
        results.append({
            "cid": str(item.get("cid") or ""),
            "text": str(item.get("text") or ""),
            "likes": parse_count(item.get("diggCount")),
            "replies": parse_count(item.get("replyCommentTotal")),
            "username": str(item.get("uniqueId") or ""),
        })
    return results


def panel_api(url: str, key: str, payload: dict) -> dict:
    clean_url = (url or "").strip().rstrip("/")
    if not clean_url:
        raise RuntimeError("Missing Panel API URL")
    if not re.match(r"^https?://", clean_url, re.I):
        clean_url = "https://" + clean_url
    resp = HTTP.post(clean_url, data={"key": (key or "").strip(), **payload}, timeout=25)
    data = resp.json()
    if isinstance(data, dict) and data.get("error"):
        raise RuntimeError(str(data["error"]))
    return data


def refresh_order_status(job: dict, cfg: dict) -> str:
    """Mrežni poziv se radi VAN locka; lock se drži samo za upis rezultata."""
    order_id = str(job.get("order_id") or "").strip()
    cp = cfg.get("comment_panel") or {}
    if not order_id or not cp.get("api_url") or not cp.get("api_key"):
        return str(job.get("order_status") or "")
    res = panel_api(cp["api_url"], cp["api_key"], {"action": "status", "order": order_id})
    status = str(res.get("status") or res.get("order_status") or "Unknown").strip()
    with lock:
        job["order_status"] = status
        job["updated_at"] = now_str()
        save_state_unlocked()
    return status


def _move_job(job: dict, to_bucket: str, status: str, note: str):
    nonce = job.get("created_nonce")
    with lock:
        state["active_jobs"] = [j for j in state["active_jobs"] if j.get("created_nonce") != nonce]
        job["status"] = status
        job["note"] = note
        job["updated_at"] = now_str()
        state[to_bucket].insert(0, job)
        state[to_bucket] = state[to_bucket][:200]
        save_state_unlocked()


def process_job(job: dict):
    with lock:
        cfg = copy.deepcopy(state["config"])
    url = job["url"]
    try:
        if not job.get("order_id"):
            cp = cfg["comment_panel"]
            if not cp.get("api_url") or not cp.get("api_key") or not cp.get("service_id"):
                _move_job(job, "failed_jobs", "failed", "Missing Comment Panel config")
                return
            comments, title = build_comments_batch(cfg.get("moq", 10))
            res = panel_api(cp["api_url"], cp["api_key"], {
                "action": "add",
                "service": job.get("comment_service") or cp["service_id"],
                "link": url,
                "comments": "\n".join(comments),
            })
            wait_sec = max(10, int(cfg.get("wait_before_check_sec") or 300))
            with lock:
                job["order_id"] = str(res.get("order") or "")
                job["order_status"] = "Pending"
                job["sent_comments"] = comments
                job["title_variant"] = title
                job["status"] = "waiting_manual_reply"
                job["note"] = f"Comments sent (#{job['order_id']}). Waiting for replies ({wait_sec}s) or Scan comments for keyword"
                job["next_check_at"] = time.time() + wait_sec
                save_state_unlocked()
            add_log(f"Sent comments to {url} (order #{job['order_id']}), waiting for replies", True)
            return

        try:
            tops_status = refresh_order_status(job, cfg)
        except Exception:
            tops_status = str(job.get("order_status") or "")

        all_comments = fetch_comments_via_apify(url, int(cfg.get("max_comments_scan") or 100))
        add_log(f"Apify scanned {len(all_comments)} comments on {url} (Tops: {tops_status or 'n/a'})")
        matched = match_comments(all_comments, job.get("title_variant", ""), job.get("sent_comments"))
        if not matched:
            rounds = int(job.get("wait_rounds") or 0) + 1
            if rounds >= int(cfg.get("max_wait_rounds") or 3):
                with lock:
                    job["wait_rounds"] = rounds
                _move_job(job, "failed_jobs", "failed", f"No keyword comment found after {rounds} Apify checks")
            else:
                with lock:
                    job["wait_rounds"] = rounds
                    job["next_check_at"] = time.time() + int(cfg.get("recheck_interval_sec") or 30)
                    job["note"] = f"No keyword match yet (round {rounds})"
                    save_state_unlocked()
            return

        with_replies = [c for c in matched if parse_count(c.get("replies")) > 0]
        if with_replies:
            best = max(with_replies, key=lambda c: (parse_count(c.get("replies")), parse_count(c.get("likes"))))
            pick_reason = f"most_replies={best.get('replies', 0)}"
        else:
            best = max(matched, key=lambda c: parse_count(c.get("likes")))
            pick_reason = "fallback_keyword_match (0 replies)"

        cid = best.get("cid", "")
        if not cfg.get("auto_likes") or not cid:
            _move_job(job, "done_jobs", "done", f"Matched cid={cid} ({pick_reason}, auto_likes off)")
            return

        qty, qty_reason = compute_like_quantity(cfg)
        lp = cfg["like_panel"]
        if not lp.get("api_url") or not lp.get("api_key") or not lp.get("service_id"):
            _move_job(job, "failed_jobs", "failed", f"Found cid={cid}, missing Like Panel config")
            return

        param = cfg.get("like_link_param") or "comment_id"
        like_res = panel_api(lp["api_url"], lp["api_key"], {
            "action": "add",
            "service": job.get("like_service") or lp["service_id"],
            "link": url,
            param: cid,
            "quantity": qty,
        })
        with lock:
            job["found_cid"] = cid
            job["found_username"] = best.get("username", "")
            job["like_quantity"] = qty
            job["like_order_id"] = str(like_res.get("order") or "")
        _move_job(job, "done_jobs", "done", f"Liked cid={cid} qty={qty} ({pick_reason}, {qty_reason}) order=#{job['like_order_id']}")
        add_log(f"LIKED {url} cid={cid} qty={qty} ({pick_reason})", True)
    except Exception as exc:
        add_log(f"ERROR on {url}: {exc}", True)
        fails = int(job.get("scan_fails") or 0) + 1
        with lock:
            job["scan_fails"] = fails
        if fails >= MAX_SCAN_FAILS:
            _move_job(job, "failed_jobs", "failed", str(exc)[:180])
        else:
            with lock:
                job["next_check_at"] = time.time() + 20
                save_state_unlocked()


def worker_loop():
    while True:
        time.sleep(3)
        with lock:
            if state.get("paused"):
                continue
            now = time.time()
            due = [j for j in state["active_jobs"] if now >= float(j.get("next_check_at") or 0)]
            job = due[0] if due else None
        if job:
            try:
                process_job(job)
            except Exception as exc:
                add_log(f"Worker crash: {exc}", True)


threading.Thread(target=worker_loop, daemon=True).start()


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
            job = {
                "url": url,
                "status": "queued",
                "order_id": "",
                "order_status": "",
                "like_order_id": "",
                "found_cid": "",
                "found_username": "",
                "like_quantity": 0,
                "title_variant": "",
                "sent_comments": [],
                "comment_service": str(extra.get("comment_service") or cfg["comment_panel"].get("service_id") or "").strip(),
                "like_service": str(extra.get("like_service") or cfg["like_panel"].get("service_id") or "").strip(),
                "created_nonce": f"{time.time():.6f}_{random.randint(100000, 999999)}",
                "next_check_at": 0,
                "wait_rounds": 0,
                "scan_fails": 0,
                "note": "Queued",
                "updated_at": now_str(),
            }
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
        return jsonify(state)


@app.route("/api/sessions", methods=["GET", "POST"])
def api_sessions():
    slots = [
        {"slot": 1, "active": True, "label": "Apify Cloud Scraper", "note": "No local browser needed"},
    ]
    return jsonify({"ok": True, "sessions": slots, "slots": slots})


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
        for k in NUMERIC_KEYS:
            if k in data:
                try:
                    cfg[k] = int(float(data[k]))
                except (TypeError, ValueError):
                    pass
        cfg["moq"] = max(MIN_MOQ, min(200, int(cfg.get("moq") or MIN_MOQ)))
        cfg["batch_size"] = max(1, min(MAX_BATCH_SIZE, int(cfg.get("batch_size") or DEFAULT_BATCH_SIZE)))
        cfg["likes_min"] = max(10, int(cfg.get("likes_min") or 300))
        cfg["likes_max"] = max(cfg["likes_min"], int(cfg.get("likes_max") or 1100))
        cfg["max_comments_scan"] = max(10, min(500, int(cfg.get("max_comments_scan") or 100)))
        cfg["max_wait_rounds"] = max(1, int(cfg.get("max_wait_rounds") or 3))
        cfg["recheck_interval_sec"] = max(10, int(cfg.get("recheck_interval_sec") or 30))
        cfg["wait_before_check_sec"] = max(10, int(cfg.get("wait_before_check_sec") or 300))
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


@app.route("/api/check_orders", methods=["POST"])
def api_check_orders():
    with lock:
        cfg = copy.deepcopy(state["config"])
        targets = [j for j in state["active_jobs"] if str(j.get("order_id") or "").strip()]

    checked, errors = {}, []
    for job in targets:
        oid = str(job.get("order_id") or "").strip()
        try:
            checked[oid] = refresh_order_status(job, cfg)
        except Exception as exc:
            errors.append(f"#{oid}: {exc}")

    add_log(f"Checked Tops status for {len(checked)} order(s)", True)
    return jsonify({"ok": True, "checked": checked, "errors": errors})


@app.route("/api/scan_now", methods=["POST"])
def api_scan_now():
    with lock:
        count = 0
        for j in state["active_jobs"]:
            if j.get("order_id"):
                j["next_check_at"] = 0
                j["note"] = "Manual keyword scan triggered"
                count += 1
        save_state_unlocked()
    add_log(f"Triggered Scan comments for keyword on {count} job(s)", True)
    return jsonify({"ok": True, "triggered": count})


@app.route("/api/pause", methods=["POST"])
def api_pause():
    with lock:
        state["paused"] = not bool(state.get("paused"))
        paused = state["paused"]
        save_state_unlocked()
    return jsonify({"ok": True, "paused": paused})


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
        save_state_unlocked()
        links = [j.get("url") for j in failed if j.get("url")]
    added = _enqueue_links(links)
    return jsonify({"ok": True, "requeued": added})


@app.errorhandler(Exception)
def handle_any_error(exc):
    code = getattr(exc, "code", 500)
    return jsonify({"ok": False, "error": str(exc)}), code if isinstance(code, int) else 500


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5050))
    app.run(host="0.0.0.0", port=port, debug=False, threaded=True)
