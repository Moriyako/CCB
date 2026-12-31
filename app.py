#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""拾光吧 · 一个类百度贴吧的轻量讨论板。

只使用 Python 标准库，数据保存在 data/forum.db，上传图片保存在 data/uploads/，
后台制作的贴图保存在 data/uploads/stickers/。
运行：py -3 app.py
"""
from __future__ import annotations

import base64
import hashlib
import hmac
import http.client
import json
import mimetypes
import os
import platform
import re
import secrets
import select
import shutil
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import urllib.error
import urllib.request
import webbrowser
from collections import deque
from datetime import datetime, timedelta, timezone
from email.utils import formatdate
from http import cookies
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, unquote, urlencode, urlparse

BASE_DIR = Path(__file__).resolve().parent
STATIC_DIR = BASE_DIR / "static"
DATA_DIR = Path(os.environ.get("TIEBA_DATA", BASE_DIR / "data")).resolve()
UPLOAD_DIR = DATA_DIR / "uploads"
PDF_DIR = DATA_DIR / "pdfs"
STICKER_DIR = UPLOAD_DIR / "stickers"
DB_PATH = DATA_DIR / "forum.db"
HOST = os.environ.get("TIEBA_HOST", "127.0.0.1")
PORT = int(os.environ.get("TIEBA_PORT", "8092"))
SECURE_COOKIE = os.environ.get("TIEBA_SECURE_COOKIE", "0") == "1"
MAX_JSON_BYTES = 512 * 1024
MAX_UPLOAD_BYTES = 6 * 1024 * 1024
MAX_PDF_BYTES = 15 * 1024 * 1024
SESSION_DAYS = 30
COOKIE_NAME = "shiguang_session"
DIRECT_BASE = os.environ.get(
    "TIEBA_PUBLIC_URL", "https://www.u4177576.nyat.app:58416"
).rstrip("/")
REMOTE_LOGIN_TOKENS = {}
DEFAULT_ADMIN_PASSWORD = os.environ.get("TIEBA_ADMIN_PASSWORD", "admin123")
DEFAULT_MEMBER_PASSWORD = os.environ.get("TIEBA_BULK_PASSWORD", "123456")
DEFAULT_SITE_NAME = "拾光吧"
BULK_USER_START = 20260101
BULK_USER_COUNT = 60
CHECKIN_BASE_XP = 3
CHECKIN_STREAK_XP = 5
POST_XP = 5
REPLY_XP = 3
# 每人每天通过发帖/评论获得的内容经验合计上限；帖子 XP 每天只奖励一次。
DAILY_XP_CAP = 15
MESSAGE_RECALL_SECONDS = 120
SIGNATURE_MAX = 60
CUSTOM_TITLE_MAX = 20
DEFAULT_STORAGE_MB = max(
    0, min(10240, int(os.environ.get("TIEBA_DEFAULT_STORAGE_MB", "50")))
)
MAX_STORAGE_MB = 10240
# LY 云盘开放 API：由论坛后端代理，浏览器不直接携带云盘密码。
CLOUD_API_BASE = os.environ.get(
    "TIEBA_CLOUD_API", "https://www.u2708048.nyat.app:49022/cloudapi"
).rstrip("/")
CLOUD_AUTH_TTL = 30 * 60
CLOUD_API_TIMEOUT = 20
CLOUD_IMAGE_EXTS = {"jpg", "jpeg", "png", "gif", "webp"}
DEFAULT_STICKER_PACK_NAME = "默认贴图"
STICKER_PACK_NAME_MAX = 20
STICKER_NAME_MAX = 40
STICKER_SOURCE_LIMIT = 200
STICKER_MAX_SIDE = 320
STICKER_WEBP_QUALITY = 80
STICKER_COMPRESSION_PRESETS = {
    "small": (256, 70),
    "standard": (STICKER_MAX_SIDE, STICKER_WEBP_QUALITY),
    "hd": (512, 88),
    "none": None,
}
FFMPEG_BIN = os.environ.get("TIEBA_FFMPEG") or shutil.which("ffmpeg") or ""
STICKER_TOKEN_RE = re.compile(r"^\[\[sticker:(\d+)\]\]$")
STAFF_BASE_PERMISSIONS = ("content",)
STAFF_EXTRA_PERMISSIONS = (
    "accounts",
    "boards",
    "titles",
    "activities",
    "stickers",
    "server",
    "site",
)
STAFF_ALL_PERMISSIONS = STAFF_BASE_PERMISSIONS + STAFF_EXTRA_PERMISSIONS
REMARK_MAX = 20
ACTIVITY_TITLE_MAX = 30
ACTIVITY_DESC_MAX = 200
SERVER_STARTED_AT = time.time()

# 百度贴吧公开的 1-18 级累计经验门槛（吧内头衔）。
LEVEL_THRESHOLDS = [
    0, 5, 15, 30, 50, 100, 200, 500, 1000, 2000,
    3000, 6000, 10000, 18000, 30000, 60000, 100000, 300000,
]

DEFAULT_LEVEL_TITLES = [
    "初级粉丝", "中级粉丝", "高级粉丝", "入门会员", "正式会员",
    "核心会员", "核心会员", "铁杆会员", "铁杆会员", "知名人士",
    "知名人士", "人气楷模", "人气楷模", "意见领袖", "意见领袖",
    "进阶元老", "资深元老", "荣耀元老",
]

BOARD_SEED = [
    ("daily", "日常碎片", "今天也有认真生活"),
    ("photo", "光影记录", "用镜头留住一点什么"),
    ("books", "书影音", "最近在看什么"),
    ("help", "互助问答", "有问题，一起想办法"),
    ("chat", "吧友闲聊", "不用有主题，来坐坐"),
]

# --------------------------------------------------------------------------
# 基础工具
# --------------------------------------------------------------------------


def utc_now() -> datetime:
    return datetime.now(timezone.utc).replace(microsecond=0)


def iso(dt: datetime) -> str:
    return dt.astimezone(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def hash_password(password: str) -> str:
    iterations = 220_000
    salt = secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), bytes.fromhex(salt), iterations)
    return "pbkdf2_sha256${}${}${}".format(iterations, salt, digest.hex())


def verify_password(password: str, stored: str) -> bool:
    try:
        algo, iterations, salt, digest = stored.split("$")
        if algo != "pbkdf2_sha256":
            return False
        got = hashlib.pbkdf2_hmac(
            "sha256", password.encode("utf-8"), bytes.fromhex(salt), int(iterations)
        )
        return hmac.compare_digest(got.hex(), digest)
    except (ValueError, TypeError):
        return False


def clean_control(text: str) -> str:
    return re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]", "", text)


# 表情万国码：支持 &#x1F621;、&#128545;、U+1F621 三种常见写法。
_EMOJI_CODE_RANGES = (
    (0x1F000, 0x1FAFF),  # 表情、符号、旗帜、肤色等
    (0x2600, 0x27BF),    # 杂项符号与装饰符号
    (0x2300, 0x23FF),    # 技术符号（⌚ ⌛ ⏩ 等）
    (0x2B00, 0x2BFF),    # 星形与箭头符号
)
_EMOJI_SINGLE_CODEPOINTS = {
    0x00A9, 0x00AE, 0x203C, 0x2049, 0x2122, 0x2139,
    0x2194, 0x2195, 0x2196, 0x2197, 0x2198, 0x2199,
    0x21A9, 0x21AA, 0x24C2, 0x25AA, 0x25AB, 0x25B6,
    0x25C0, 0x25FB, 0x25FC, 0x25FD, 0x25FE, 0x2934, 0x2935,
    0x3030, 0x303D, 0x3297, 0x3299,
    0x200D, 0x20E3, 0xFE0F,  # ZWJ 组合、键帽组合、变体选择符
}
_EMOJI_ENTITY_RE = re.compile(
    r"&#[xX]([0-9A-Fa-f]{1,6});|&#([0-9]{1,7});|(?<![0-9A-Za-z])[Uu]\+([0-9A-Fa-f]{4,6})(?![0-9A-Za-z])"
)


def is_emoji_codepoint(cp: int) -> bool:
    if cp in _EMOJI_SINGLE_CODEPOINTS:
        return True
    return any(start <= cp <= end for start, end in _EMOJI_CODE_RANGES)


def decode_emoji_entities(text: str) -> str:
    """把万国码表情写法（如 &#x1F621;）转成真正的 Unicode 表情字符。"""
    if not text or ("&#" not in text and "U+" not in text and "u+" not in text):
        return text

    def replace(match):
        hex_code = match.group(1) or match.group(3)
        digits = hex_code or match.group(2)
        try:
            cp = int(digits, 16 if hex_code else 10)
        except (TypeError, ValueError):
            return match.group(0)
        if not is_emoji_codepoint(cp):
            return match.group(0)
        try:
            return chr(cp)
        except (ValueError, OverflowError):
            return match.group(0)

    return _EMOJI_ENTITY_RE.sub(replace, text)


def excerpt(markdown: str, limit: int = 112) -> str:
    text = re.sub(r"```.*?```", " ", markdown, flags=re.S)
    text = re.sub(r"!\[[^\]]*\]\([^)]+\)", " [图片] ", text)
    text = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", text)
    text = re.sub(r"<[^>]+>", " ", text)
    text = re.sub(r"[#>*_~`|\-]{1,}", " ", text)
    text = re.sub(r"\s+", " ", text).strip()
    if len(text) > limit:
        text = text[:limit].rstrip() + "…"
    return text or "（图片帖）"


def has_image(markdown: str) -> bool:
    return bool(re.search(r"!\[[^\]]*\]\((?:/uploads/|/static/)[^)]+\)", markdown))


def first_image(markdown: str) -> str:
    match = re.search(r"!\[[^\]]*\]\(((?:/uploads/|/static/)[^)\s]+)\)", markdown)
    return match.group(1) if match else ""


def valid_image_url(url: str) -> bool:
    if not url:
        return True
    if ".." in url or "//" in url[1:]:
        return False
    return bool(re.fullmatch(
        r"/(?:uploads|static)/[A-Za-z0-9_\-]+(?:/[A-Za-z0-9_\-]+)*\.(?:jpg|jpeg|png|gif|webp|svg)",
        url,
    ))


def level_details(experience: int) -> dict:
    xp = max(0, int(experience or 0))
    level = 1
    for index, threshold in enumerate(LEVEL_THRESHOLDS):
        if xp >= threshold:
            level = index + 1
    current = LEVEL_THRESHOLDS[level - 1]
    is_max = level >= len(LEVEL_THRESHOLDS)
    next_xp = None if is_max else LEVEL_THRESHOLDS[level]
    if is_max:
        progress = 100
        to_next = 0
    else:
        span = max(1, next_xp - current)
        progress = max(0, min(100, int(((xp - current) / span) * 100)))
        to_next = next_xp - xp
    return {
        "level": level,
        "experience": xp,
        "level_start": current,
        "next_level_xp": next_xp,
        "level_progress": progress,
        "xp_to_next": to_next,
        "is_max_level": is_max,
    }


def level_for(experience: int) -> int:
    return level_details(experience)["level"]


def valid_hex_color(value: str) -> bool:
    return bool(re.fullmatch(r"#[0-9a-fA-F]{6}", value or ""))


def describe_user_agent(user_agent: str) -> dict:
    ua = str(user_agent or "")
    if not ua.strip():
        return {"device": "未知设备", "browser": "未知浏览器", "os": "未知系统", "type": "unknown"}
    browser = "其他浏览器"
    if re.search(r"MicroMessenger", ua, re.I):
        browser = "微信"
    elif re.search(r"QQ/", ua, re.I):
        browser = "QQ"
    elif re.search(r"Edg(?:e|A|iOS)?/", ua, re.I):
        browser = "Edge"
    elif re.search(r"OPR/|Opera", ua, re.I):
        browser = "Opera"
    elif re.search(r"Firefox/|FxiOS/", ua, re.I):
        browser = "Firefox"
    elif re.search(r"Chrome/|CriOS/", ua, re.I):
        browser = "Chrome"
    elif re.search(r"Safari/", ua, re.I):
        browser = "Safari"
    if re.search(r"iPad|Tablet", ua, re.I):
        os_name, device_type = "iPadOS", "tablet"
    elif re.search(r"iPhone|iPod", ua, re.I):
        os_name, device_type = "iOS", "phone"
    elif re.search(r"Android", ua, re.I):
        os_name, device_type = "Android", "phone"
    elif re.search(r"Windows NT", ua, re.I):
        os_name, device_type = "Windows", "desktop"
    elif re.search(r"Macintosh|Mac OS X", ua, re.I):
        os_name, device_type = "macOS", "desktop"
    elif re.search(r"Linux", ua, re.I):
        os_name, device_type = "Linux", "desktop"
    else:
        os_name, device_type = "未知系统", "unknown"
    return {
        "device": "{} · {}".format(browser, os_name),
        "browser": browser,
        "os": os_name,
        "type": device_type,
    }


def storage_details(quota_mb: int, used_bytes: int, used_files: int = 0) -> dict:
    quota = max(0, min(MAX_STORAGE_MB, int(quota_mb or 0)))
    used = max(0, int(used_bytes or 0))
    quota_bytes = quota * 1024 * 1024
    if quota_bytes > 0:
        percent = min(100, int((used / quota_bytes) * 100))
    else:
        percent = 100 if used > 0 else 0
    return {
        "quota_mb": quota,
        "quota_bytes": quota_bytes,
        "used_bytes": used,
        "used_files": max(0, int(used_files or 0)),
        "remaining_bytes": max(0, quota_bytes - used),
        "used_percent": percent,
        "is_full": used >= quota_bytes if quota_bytes else used > 0,
    }


def local_date_str() -> str:
    """使用服务器本地日期，保证每天只能签到一次。"""
    return datetime.now().astimezone().date().isoformat()


def friend_pair(first: int, second: int):
    return (first, second) if first < second else (second, first)


def parse_cookie(header: str) -> dict:
    jar = cookies.SimpleCookie()
    try:
        jar.load(header or "")
    except cookies.CookieError:
        return {}
    return {key: morsel.value for key, morsel in jar.items()}


# --------------------------------------------------------------------------
# 数据库
# --------------------------------------------------------------------------


SCHEMA = """
PRAGMA journal_mode=WAL;
PRAGMA foreign_keys=ON;

CREATE TABLE IF NOT EXISTS users (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    username TEXT UNIQUE NOT NULL,
    display_name TEXT NOT NULL,
    password_hash TEXT NOT NULL,
    bio TEXT NOT NULL DEFAULT '',
    avatar_url TEXT NOT NULL DEFAULT '',
    role TEXT NOT NULL DEFAULT 'member' CHECK(role IN ('admin', 'moderator', 'member')),
    banned INTEGER NOT NULL DEFAULT 0,
    experience INTEGER NOT NULL DEFAULT 0,
    signature TEXT NOT NULL DEFAULT '',
    signature_color TEXT NOT NULL DEFAULT '',
    custom_title TEXT NOT NULL DEFAULT '',
    storage_quota_mb INTEGER NOT NULL DEFAULT 50,
    theme_topbar TEXT NOT NULL DEFAULT '',
    theme_bg TEXT NOT NULL DEFAULT '',
    theme_bg_image TEXT NOT NULL DEFAULT '',
    created_at TEXT NOT NULL,
    last_login_at TEXT
);

CREATE TABLE IF NOT EXISTS level_titles (
    level INTEGER PRIMARY KEY,
    title TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS uploads (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    stored_name TEXT UNIQUE NOT NULL,
    original_name TEXT NOT NULL DEFAULT '',
    mime TEXT NOT NULL DEFAULT '',
    size INTEGER NOT NULL DEFAULT 0,
    created_at TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS settings (
    key TEXT PRIMARY KEY,
    value TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS checkins (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    checkin_date TEXT NOT NULL,
    xp_awarded INTEGER NOT NULL DEFAULT 0,
    created_at TEXT NOT NULL,
    UNIQUE (user_id, checkin_date)
);

CREATE TABLE IF NOT EXISTS boards (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    slug TEXT UNIQUE NOT NULL,
    name TEXT NOT NULL,
    description TEXT NOT NULL DEFAULT '',
    sort_order INTEGER NOT NULL DEFAULT 0
);

CREATE TABLE IF NOT EXISTS posts (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    board_id INTEGER NOT NULL REFERENCES boards(id),
    user_id INTEGER NOT NULL REFERENCES users(id),
    title TEXT NOT NULL,
    body TEXT NOT NULL,
    created_at TEXT NOT NULL,
    updated_at TEXT,
    last_reply_at TEXT,
    pinned INTEGER NOT NULL DEFAULT 0,
    featured INTEGER NOT NULL DEFAULT 0,
    locked INTEGER NOT NULL DEFAULT 0,
    deleted INTEGER NOT NULL DEFAULT 0,
    is_private INTEGER NOT NULL DEFAULT 0,
    views INTEGER NOT NULL DEFAULT 0
);

CREATE TABLE IF NOT EXISTS replies (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    post_id INTEGER NOT NULL REFERENCES posts(id) ON DELETE CASCADE,
    user_id INTEGER NOT NULL REFERENCES users(id),
    parent_id INTEGER REFERENCES replies(id) ON DELETE SET NULL,
    body TEXT NOT NULL,
    created_at TEXT NOT NULL,
    updated_at TEXT,
    deleted INTEGER NOT NULL DEFAULT 0
);

CREATE TABLE IF NOT EXISTS reply_likes (
    reply_id INTEGER NOT NULL REFERENCES replies(id) ON DELETE CASCADE,
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    created_at TEXT NOT NULL,
    PRIMARY KEY (reply_id, user_id)
);

CREATE TABLE IF NOT EXISTS notifications (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    actor_id INTEGER REFERENCES users(id) ON DELETE SET NULL,
    kind TEXT NOT NULL,
    post_id INTEGER REFERENCES posts(id) ON DELETE CASCADE,
    reply_id INTEGER REFERENCES replies(id) ON DELETE CASCADE,
    created_at TEXT NOT NULL,
    read_at TEXT
);

CREATE TABLE IF NOT EXISTS post_likes (
    post_id INTEGER NOT NULL REFERENCES posts(id) ON DELETE CASCADE,
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    created_at TEXT NOT NULL,
    PRIMARY KEY (post_id, user_id)
);

CREATE TABLE IF NOT EXISTS favorites (
    post_id INTEGER NOT NULL REFERENCES posts(id) ON DELETE CASCADE,
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    created_at TEXT NOT NULL,
    PRIMARY KEY (post_id, user_id)
);

CREATE TABLE IF NOT EXISTS friendships (
    user_a INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    user_b INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    created_at TEXT NOT NULL,
    PRIMARY KEY (user_a, user_b),
    CHECK (user_a < user_b)
);

CREATE TABLE IF NOT EXISTS friend_requests (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    requester_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    addressee_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    created_at TEXT NOT NULL,
    UNIQUE (requester_id, addressee_id)
);

CREATE TABLE IF NOT EXISTS user_remarks (
    owner_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    target_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    remark TEXT NOT NULL DEFAULT '',
    updated_at TEXT NOT NULL,
    PRIMARY KEY (owner_id, target_id)
);

CREATE TABLE IF NOT EXISTS messages (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    sender_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    receiver_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    body TEXT NOT NULL,
    created_at TEXT NOT NULL,
    read_at TEXT,
    recalled_at TEXT,
    forwarded_from TEXT NOT NULL DEFAULT ''
);

CREATE TABLE IF NOT EXISTS post_collaborators (
    post_id INTEGER NOT NULL REFERENCES posts(id) ON DELETE CASCADE,
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    created_at TEXT NOT NULL,
    PRIMARY KEY (post_id, user_id)
);

CREATE TABLE IF NOT EXISTS post_drafts (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    post_id INTEGER REFERENCES posts(id) ON DELETE SET NULL,
    title TEXT NOT NULL DEFAULT '',
    body TEXT NOT NULL DEFAULT '',
    board_slug TEXT NOT NULL DEFAULT '',
    is_private INTEGER NOT NULL DEFAULT 0,
    created_at TEXT NOT NULL,
    updated_at TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS activities (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    title TEXT NOT NULL,
    description TEXT NOT NULL DEFAULT '',
    created_by INTEGER REFERENCES users(id) ON DELETE SET NULL,
    created_at TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS post_activities (
    post_id INTEGER PRIMARY KEY REFERENCES posts(id) ON DELETE CASCADE,
    activity_id INTEGER NOT NULL REFERENCES activities(id) ON DELETE CASCADE,
    created_at TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS xp_awards (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    award_day TEXT NOT NULL,
    source TEXT NOT NULL,
    amount INTEGER NOT NULL DEFAULT 0,
    created_at TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS chat_groups (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL,
    owner_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    created_at TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS chat_group_members (
    group_id INTEGER NOT NULL REFERENCES chat_groups(id) ON DELETE CASCADE,
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    joined_at TEXT NOT NULL,
    last_read_id INTEGER NOT NULL DEFAULT 0,
    PRIMARY KEY (group_id, user_id)
);

CREATE TABLE IF NOT EXISTS group_messages (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    group_id INTEGER NOT NULL REFERENCES chat_groups(id) ON DELETE CASCADE,
    sender_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    body TEXT NOT NULL,
    created_at TEXT NOT NULL,
    recalled_at TEXT,
    forwarded_from TEXT NOT NULL DEFAULT ''
);

CREATE TABLE IF NOT EXISTS sticker_packs (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    owner_id INTEGER REFERENCES users(id) ON DELETE CASCADE,
    name TEXT NOT NULL COLLATE NOCASE,
    is_default INTEGER NOT NULL DEFAULT 0,
    sort_order INTEGER NOT NULL DEFAULT 0,
    created_at TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS stickers (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    pack_id INTEGER NOT NULL REFERENCES sticker_packs(id) ON DELETE CASCADE,
    name TEXT NOT NULL,
    image_url TEXT NOT NULL,
    size_bytes INTEGER NOT NULL DEFAULT 0,
    created_at TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS moderator_permissions (
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    permission TEXT NOT NULL,
    PRIMARY KEY (user_id, permission)
);

CREATE TABLE IF NOT EXISTS sessions (
    token_hash TEXT PRIMARY KEY,
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    csrf TEXT NOT NULL,
    user_agent TEXT NOT NULL DEFAULT '',
    ip TEXT NOT NULL DEFAULT '',
    created_at TEXT NOT NULL,
    last_seen_at TEXT,
    expires_at TEXT NOT NULL
);

CREATE INDEX IF NOT EXISTS idx_posts_board ON posts(board_id, deleted, pinned, id);
CREATE INDEX IF NOT EXISTS idx_posts_activity ON posts(deleted, last_reply_at, id);
CREATE INDEX IF NOT EXISTS idx_replies_post ON replies(post_id, deleted, id);
CREATE INDEX IF NOT EXISTS idx_notifications_user ON notifications(user_id, read_at, id);
CREATE INDEX IF NOT EXISTS idx_sessions_expiry ON sessions(expires_at);
CREATE INDEX IF NOT EXISTS idx_friend_requests_addressee ON friend_requests(addressee_id, id);
CREATE INDEX IF NOT EXISTS idx_messages_pair ON messages(sender_id, receiver_id, id);
CREATE INDEX IF NOT EXISTS idx_messages_receiver_unread ON messages(receiver_id, read_at, id);
CREATE INDEX IF NOT EXISTS idx_checkins_user_date ON checkins(user_id, checkin_date);
CREATE INDEX IF NOT EXISTS idx_uploads_user ON uploads(user_id, id);
CREATE INDEX IF NOT EXISTS idx_collaborators_user ON post_collaborators(user_id, post_id);
CREATE INDEX IF NOT EXISTS idx_drafts_user ON post_drafts(user_id, updated_at);
CREATE INDEX IF NOT EXISTS idx_xp_awards_user_day ON xp_awards(user_id, award_day, source);
CREATE INDEX IF NOT EXISTS idx_group_members_user ON chat_group_members(user_id, group_id);
CREATE INDEX IF NOT EXISTS idx_group_messages_group ON group_messages(group_id, id);
CREATE INDEX IF NOT EXISTS idx_stickers_pack ON stickers(pack_id, id);
CREATE INDEX IF NOT EXISTS idx_post_activities_activity ON post_activities(activity_id, post_id);
"""


def connect_db() -> sqlite3.Connection:
    conn = sqlite3.connect(str(DB_PATH), timeout=12)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys=ON")
    conn.execute("PRAGMA busy_timeout=12000")
    return conn


def seed_database(conn: sqlite3.Connection) -> bool:
    existing = conn.execute("SELECT COUNT(*) FROM users").fetchone()[0]
    for order, (slug, name, desc) in enumerate(BOARD_SEED):
        conn.execute(
            "INSERT OR IGNORE INTO boards(slug, name, description, sort_order) VALUES (?,?,?,?)",
            (slug, name, desc, order),
        )
    conn.execute(
        "INSERT OR IGNORE INTO settings(key, value) VALUES ('site_name', ?)",
        (DEFAULT_SITE_NAME,),
    )
    for level, title in enumerate(DEFAULT_LEVEL_TITLES, 1):
        conn.execute(
            "INSERT OR IGNORE INTO level_titles(level, title) VALUES (?,?)",
            (level, title),
        )
    if existing:
        conn.commit()
        return False

    now = iso(utc_now())
    admin_created = now
    conn.execute(
        "INSERT INTO users(username, display_name, password_hash, bio, role, experience, "
        "storage_quota_mb, created_at) VALUES (?,?,?,?,?,?,?,?)",
        (
            "admin",
            "吧主",
            hash_password(DEFAULT_ADMIN_PASSWORD),
            "本吧管理员。",
            "admin",
            0,
            DEFAULT_STORAGE_MB,
            admin_created,
        ),
    )

    # 按需创建固定编号的吧友账号。默认口令可通过环境变量覆盖。
    for number in range(BULK_USER_START, BULK_USER_START + BULK_USER_COUNT):
        username = str(number)
        conn.execute(
            "INSERT INTO users(username, display_name, password_hash, bio, role, experience, "
            "storage_quota_mb, created_at) VALUES (?,?,?,?,?,?,?,?)",
            (
                username,
                username,
                hash_password(DEFAULT_MEMBER_PASSWORD),
                "",
                "member",
                0,
                DEFAULT_STORAGE_MB,
                now,
            ),
        )
    conn.commit()
    return True


def backfill_uploads(conn: sqlite3.Connection) -> None:
    """给旧版本已经存在的上传文件补登记，便于计算每个账号的存储用量。"""
    files = [path for path in UPLOAD_DIR.iterdir() if path.is_file()] if UPLOAD_DIR.exists() else []
    if not files:
        return
    known = {
        row["stored_name"]
        for row in conn.execute("SELECT stored_name FROM uploads").fetchall()
    }
    owners = {}
    for row in conn.execute("SELECT id, avatar_url FROM users").fetchall():
        name = (row["avatar_url"] or "").rsplit("/", 1)[-1]
        if name and "/uploads/" in (row["avatar_url"] or ""):
            owners.setdefault(name, row["id"])
    for table in ("posts", "replies"):
        for row in conn.execute(
            "SELECT user_id, body FROM " + table + " WHERE deleted=0"
        ).fetchall():
            for name in re.findall(r"/uploads/([A-Za-z0-9_.-]+)", row["body"] or ""):
                owners.setdefault(name, row["user_id"])
    admin = conn.execute(
        "SELECT id FROM users WHERE role='admin' ORDER BY id LIMIT 1"
    ).fetchone()
    fallback = admin["id"] if admin else (
        conn.execute("SELECT id FROM users ORDER BY id LIMIT 1").fetchone() or {"id": None}
    )["id"]
    for path in files:
        if path.name in known or not re.fullmatch(
            r"[a-f0-9]{16,40}\.(?:jpg|jpeg|png|gif|webp)", path.name
        ):
            continue
        owner = owners.get(path.name, fallback)
        if not owner:
            continue
        conn.execute(
            "INSERT OR IGNORE INTO uploads(user_id, stored_name, original_name, mime, size, created_at) "
            "VALUES (?,?,?,?,?,?)",
            (
                owner,
                path.name,
                path.name,
                mimetypes.guess_type(path.name)[0] or "application/octet-stream",
                path.stat().st_size,
                iso(utc_now()),
            ),
        )
    conn.commit()


def migrate_user_role_schema(conn: sqlite3.Connection) -> None:
    """SQLite cannot drop a CHECK constraint in place; rebuild users once."""
    row = conn.execute(
        "SELECT sql FROM sqlite_master WHERE type='table' AND name='users'"
    ).fetchone()
    if not row or "moderator" in (row["sql"] or ""):
        return
    conn.commit()
    conn.execute("PRAGMA foreign_keys=OFF")
    conn.execute("DROP TABLE IF EXISTS users_new")
    conn.executescript(
        """
        CREATE TABLE users_new (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            username TEXT UNIQUE NOT NULL,
            display_name TEXT NOT NULL,
            password_hash TEXT NOT NULL,
            bio TEXT NOT NULL DEFAULT '',
            avatar_url TEXT NOT NULL DEFAULT '',
            role TEXT NOT NULL DEFAULT 'member' CHECK(role IN ('admin', 'moderator', 'member')),
            banned INTEGER NOT NULL DEFAULT 0,
            experience INTEGER NOT NULL DEFAULT 0,
            signature TEXT NOT NULL DEFAULT '',
            signature_color TEXT NOT NULL DEFAULT '',
            custom_title TEXT NOT NULL DEFAULT '',
            storage_quota_mb INTEGER NOT NULL DEFAULT 50,
            theme_topbar TEXT NOT NULL DEFAULT '',
            theme_bg TEXT NOT NULL DEFAULT '',
            theme_bg_image TEXT NOT NULL DEFAULT '',
            created_at TEXT NOT NULL,
            last_login_at TEXT
        );
        """
    )
    columns = [
        "id", "username", "display_name", "password_hash", "bio", "avatar_url",
        "role", "banned", "experience", "signature", "signature_color",
        "custom_title", "storage_quota_mb", "theme_topbar", "theme_bg",
        "theme_bg_image", "created_at", "last_login_at",
    ]
    column_sql = ", ".join(columns)
    conn.execute(
        "INSERT INTO users_new (" + column_sql + ") SELECT " + column_sql + " FROM users"
    )
    conn.execute("DROP TABLE users")
    conn.execute("ALTER TABLE users_new RENAME TO users")
    conn.execute(
        "INSERT OR REPLACE INTO sqlite_sequence(name, seq) "
        "SELECT 'users', COALESCE(MAX(id), 0) FROM users"
    )
    conn.commit()
    conn.execute("PRAGMA foreign_keys=ON")
    conn.execute("PRAGMA foreign_key_check")


def init_db() -> bool:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    UPLOAD_DIR.mkdir(parents=True, exist_ok=True)
    PDF_DIR.mkdir(parents=True, exist_ok=True)
    STICKER_DIR.mkdir(parents=True, exist_ok=True)
    conn = connect_db()
    try:
        conn.executescript(SCHEMA)
        # 2026-12-26：贴图分类支持普通用户个人分类，名称改为按 owner 唯一。
        pack_columns = {
            row["name"] for row in conn.execute("PRAGMA table_info(sticker_packs)").fetchall()
        }
        if "owner_id" not in pack_columns:
            conn.commit()
            conn.execute("PRAGMA foreign_keys=OFF")
            conn.executescript(
                """
                DROP TABLE IF EXISTS sticker_packs_new;
                CREATE TABLE sticker_packs_new (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    owner_id INTEGER REFERENCES users(id) ON DELETE CASCADE,
                    name TEXT NOT NULL COLLATE NOCASE,
                    is_default INTEGER NOT NULL DEFAULT 0,
                    sort_order INTEGER NOT NULL DEFAULT 0,
                    created_at TEXT NOT NULL
                );
                INSERT INTO sticker_packs_new(id, owner_id, name, is_default, sort_order, created_at)
                    SELECT id, NULL, name, is_default, sort_order, created_at FROM sticker_packs;
                DROP TABLE sticker_packs;
                ALTER TABLE sticker_packs_new RENAME TO sticker_packs;
                DELETE FROM sqlite_sequence WHERE name='sticker_packs';
                INSERT INTO sqlite_sequence(name, seq)
                    SELECT 'sticker_packs', COALESCE(MAX(id), 0) FROM sticker_packs;
                """
            )
            conn.execute("PRAGMA foreign_keys=ON")
        conn.execute(
            "CREATE UNIQUE INDEX IF NOT EXISTS idx_sticker_packs_owner_name "
            "ON sticker_packs(COALESCE(owner_id, 0), name COLLATE NOCASE)"
        )
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_sticker_packs_owner "
            "ON sticker_packs(owner_id, sort_order, id)"
        )
        sticker_columns = {
            row["name"] for row in conn.execute("PRAGMA table_info(stickers)").fetchall()
        }
        if "size_bytes" not in sticker_columns:
            conn.execute("ALTER TABLE stickers ADD COLUMN size_bytes INTEGER NOT NULL DEFAULT 0")
        default_pack = conn.execute(
            "SELECT id FROM sticker_packs WHERE owner_id IS NULL AND is_default=1 ORDER BY id LIMIT 1"
        ).fetchone()
        if not default_pack:
            existing_default = conn.execute(
                "SELECT id FROM sticker_packs WHERE owner_id IS NULL AND name=?",
                (DEFAULT_STICKER_PACK_NAME,),
            ).fetchone()
            if existing_default:
                conn.execute(
                    "UPDATE sticker_packs SET is_default=1 WHERE id=?",
                    (existing_default["id"],),
                )
            else:
                conn.execute(
                    "INSERT INTO sticker_packs(owner_id, name, is_default, sort_order, created_at) "
                    "VALUES (NULL,?,?,?,?)",
                    (DEFAULT_STICKER_PACK_NAME, 1, 0, iso(utc_now())),
                )
        conn.execute(
            "DELETE FROM sqlite_sequence WHERE name='sticker_packs' AND rowid NOT IN "
            "(SELECT MIN(rowid) FROM sqlite_sequence WHERE name='sticker_packs')"
        )
        conn.execute(
            "UPDATE sqlite_sequence SET seq=COALESCE((SELECT MAX(id) FROM sticker_packs), 0) "
            "WHERE name='sticker_packs'"
        )
        # 兼容旧版本数据库：补充新增字段。
        reply_columns = {row["name"] for row in conn.execute("PRAGMA table_info(replies)").fetchall()}
        if "parent_id" not in reply_columns:
            conn.execute("ALTER TABLE replies ADD COLUMN parent_id INTEGER")
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_replies_parent ON replies(parent_id, deleted, id)"
        )
        post_columns = {row["name"] for row in conn.execute("PRAGMA table_info(posts)").fetchall()}
        if "is_private" not in post_columns:
            conn.execute(
                "ALTER TABLE posts ADD COLUMN is_private INTEGER NOT NULL DEFAULT 0"
            )
        draft_columns = {
            row["name"] for row in conn.execute("PRAGMA table_info(post_drafts)").fetchall()
        }
        if "is_private" not in draft_columns:
            conn.execute(
                "ALTER TABLE post_drafts ADD COLUMN is_private INTEGER NOT NULL DEFAULT 0"
            )
        user_columns = {row["name"] for row in conn.execute("PRAGMA table_info(users)").fetchall()}
        if "experience" not in user_columns:
            conn.execute("ALTER TABLE users ADD COLUMN experience INTEGER NOT NULL DEFAULT 0")
        if "signature" not in user_columns:
            conn.execute("ALTER TABLE users ADD COLUMN signature TEXT NOT NULL DEFAULT ''")
        if "storage_quota_mb" not in user_columns:
            conn.execute(
                "ALTER TABLE users ADD COLUMN storage_quota_mb INTEGER NOT NULL DEFAULT {}".format(
                    int(DEFAULT_STORAGE_MB)
                )
            )
        if "signature_color" not in user_columns:
            conn.execute("ALTER TABLE users ADD COLUMN signature_color TEXT NOT NULL DEFAULT ''")
        if "custom_title" not in user_columns:
            conn.execute("ALTER TABLE users ADD COLUMN custom_title TEXT NOT NULL DEFAULT ''")
        if "theme_topbar" not in user_columns:
            conn.execute("ALTER TABLE users ADD COLUMN theme_topbar TEXT NOT NULL DEFAULT ''")
        if "theme_bg" not in user_columns:
            conn.execute("ALTER TABLE users ADD COLUMN theme_bg TEXT NOT NULL DEFAULT ''")
        if "theme_bg_image" not in user_columns:
            conn.execute("ALTER TABLE users ADD COLUMN theme_bg_image TEXT NOT NULL DEFAULT ''")
        migrate_user_role_schema(conn)
        session_columns = {
            row["name"] for row in conn.execute("PRAGMA table_info(sessions)").fetchall()
        }
        if "user_agent" not in session_columns:
            conn.execute("ALTER TABLE sessions ADD COLUMN user_agent TEXT NOT NULL DEFAULT ''")
        if "ip" not in session_columns:
            conn.execute("ALTER TABLE sessions ADD COLUMN ip TEXT NOT NULL DEFAULT ''")
        if "last_seen_at" not in session_columns:
            conn.execute("ALTER TABLE sessions ADD COLUMN last_seen_at TEXT")
        conn.execute(
            "UPDATE sessions SET last_seen_at=COALESCE(last_seen_at, created_at)"
        )
        message_columns = {
            row["name"] for row in conn.execute("PRAGMA table_info(messages)").fetchall()
        }
        if "recalled_at" not in message_columns:
            conn.execute("ALTER TABLE messages ADD COLUMN recalled_at TEXT")
        if "forwarded_from" not in message_columns:
            conn.execute("ALTER TABLE messages ADD COLUMN forwarded_from TEXT NOT NULL DEFAULT ''")
        conn.execute(
            "UPDATE boards SET name=TRIM(name), description=TRIM(description)"
        )
        conn.execute(
            "INSERT OR IGNORE INTO settings(key, value) VALUES ('site_name', ?)",
            (DEFAULT_SITE_NAME,),
        )
        demotion = conn.execute(
            "SELECT value FROM settings WHERE key='moderator_demotion_202612'"
        ).fetchone()
        if not demotion:
            conn.execute(
                "UPDATE users SET role='moderator' WHERE role='admin' AND username<>'admin'"
            )
            conn.execute(
                "INSERT OR REPLACE INTO settings(key, value) VALUES ('moderator_demotion_202612', '1')"
            )
        conn.commit()
        backfill_uploads(conn)
        seeded = seed_database(conn)
    finally:
        conn.close()
    return seeded


# --------------------------------------------------------------------------
# HTTP 服务
# --------------------------------------------------------------------------


class ApiError(Exception):
    def __init__(self, status: int, message: str, code: str = ""):
        super().__init__(message)
        self.status = status
        self.message = message
        self.code = code


class CloudApiError(Exception):
    def __init__(self, status: int, message: str):
        super().__init__(message)
        self.status = status
        self.message = message


_rate_lock = threading.Lock()
_rate_events = {}

# VNC-over-HTTP bridge for proxies that cannot carry a WebSocket upgrade.
_vnc_bridge_lock = threading.Lock()
_vnc_bridge_sessions = {}
VNC_BRIDGE_TTL = 180
VNC_BRIDGE_MAX = 8

# 每个论坛登录会话可临时记住一个 LY 云盘账号，凭据只放在进程内存中。
_cloud_auth_lock = threading.Lock()
_cloud_auth_sessions = {}


def allow_rate(key: str, limit: int, window_seconds: int) -> bool:
    now = time.time()
    with _rate_lock:
        bucket = _rate_events.setdefault(key, deque())
        while bucket and now - bucket[0] > window_seconds:
            bucket.popleft()
        if len(bucket) >= limit:
            return False
        bucket.append(now)
        return True


def json_bytes(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def _read_proc_text(path, limit=262144):
    try:
        with open(path, "r", encoding="utf-8", errors="ignore") as fh:
            return fh.read(limit)
    except (OSError, ValueError):
        return ""


def system_uptime_seconds():
    text = _read_proc_text("/proc/uptime", 128)
    if not text:
        return None
    try:
        return float(text.split()[0])
    except (IndexError, ValueError):
        return None


def system_memory_stats():
    text = _read_proc_text("/proc/meminfo")
    if not text:
        return None
    values = {}
    for line in text.splitlines():
        if ":" not in line:
            continue
        key, rest = line.split(":", 1)
        try:
            values[key] = int(rest.strip().split()[0]) * 1024
        except (ValueError, IndexError):
            continue
    total = values.get("MemTotal", 0)
    if not total:
        return None
    available = values.get("MemAvailable")
    if available is None:
        available = (
            values.get("MemFree", 0)
            + values.get("Buffers", 0)
            + values.get("Cached", 0)
        )
    used = max(0, total - available)
    swap_total = values.get("SwapTotal", 0)
    swap_used = max(0, swap_total - values.get("SwapFree", 0))
    return {
        "total": total,
        "used": used,
        "available": max(0, available),
        "percent": round(used / total * 100, 1),
        "swap_total": swap_total,
        "swap_used": swap_used,
        "swap_percent": round(swap_used / swap_total * 100, 1) if swap_total else 0.0,
    }


def cpu_times():
    text = _read_proc_text("/proc/stat", 4096)
    for line in text.splitlines():
        if not line.startswith("cpu "):
            continue
        try:
            values = [int(part) for part in line.split()[1:]]
        except ValueError:
            return None
        if len(values) < 4:
            return None
        idle = values[3] + (values[4] if len(values) > 4 else 0)
        total = sum(values[:8]) if len(values) >= 8 else sum(values)
        return total, idle
    return None


def cpu_usage_percent(sample_seconds=0.15):
    first = cpu_times()
    if not first:
        return None
    time.sleep(sample_seconds)
    second = cpu_times()
    if not second:
        return None
    delta_total = second[0] - first[0]
    delta_idle = second[1] - first[1]
    if delta_total <= 0:
        return None
    percent = (1 - delta_idle / delta_total) * 100
    return round(max(0.0, min(100.0, percent)), 1)


def cpu_temperature_c():
    for zone in range(4):
        text = _read_proc_text(
            "/sys/class/thermal/thermal_zone{}/temp".format(zone), 64
        ).strip()
        if not text:
            continue
        try:
            value = float(text)
        except ValueError:
            continue
        if value > 1000:
            value /= 1000.0
        if 0 < value < 150:
            return round(value, 1)
    return None


def process_rss_bytes():
    text = _read_proc_text("/proc/self/status", 65536)
    for line in text.splitlines():
        if not line.startswith("VmRSS:"):
            continue
        try:
            return int(line.split()[1]) * 1024
        except (IndexError, ValueError):
            return None
    return None


class Handler(BaseHTTPRequestHandler):
    server_version = "Shiguang/1.0"
    protocol_version = "HTTP/1.1"

    # ---- lifecycle -------------------------------------------------------

    def log_message(self, fmt, *args):
        if os.environ.get("TIEBA_QUIET") == "1":
            return
        stamp = time.strftime("%H:%M:%S")
        sys.stdout.write("[{}] {} {}\n".format(stamp, self.address_string(), fmt % args))
        sys.stdout.flush()

    def do_GET(self):
        self._run("GET")

    def do_HEAD(self):
        self._run("HEAD")

    def do_POST(self):
        self._run("POST")

    def do_PATCH(self):
        self._run("PATCH")

    def do_DELETE(self):
        self._run("DELETE")

    def do_OPTIONS(self):
        self._send_json({"ok": True})

    def _run(self, method):
        self.method = method
        self._db = None
        self._response_sent = False
        try:
            parsed = urlparse(self.path)
            self.path_only = unquote(parsed.path)
            self.query = parse_qs(parsed.query, keep_blank_values=True)
            if self.path_only.startswith("/api/"):
                # Some reverse proxies (notably ClassPortal's iframe proxy)
                # only allow GET/POST/OPTIONS. The browser wraps PATCH/DELETE
                # as POST and advertises the real method here.
                if method == "POST":
                    override = (self.headers.get("X-HTTP-Method-Override") or "").strip().upper()
                    if override not in {"PATCH", "PUT", "DELETE"}:
                        override = (self.query.get("_method", [""])[0] or "").strip().upper()
                    if override in {"PATCH", "PUT", "DELETE"}:
                        method = override
                        self.method = override
                        self.query.pop("_method", None)
                self._check_origin()
                self._route_api(parsed.path)
            elif method in ("GET", "HEAD"):
                self._serve_public(parsed.path)
            else:
                self._send_error(404, "页面不存在")
        except ApiError as exc:
            if not self._response_sent:
                payload = {"error": exc.message}
                if exc.code:
                    payload["code"] = exc.code
                self._send_json(payload, exc.status)
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception:
            traceback.print_exc()
            if not self._response_sent:
                self._send_json({"error": "服务器开小差了，请稍后再试"}, 500)
        finally:
            if self._db is not None:
                self._db.close()
                self._db = None

    @property
    def db(self) -> sqlite3.Connection:
        if self._db is None:
            self._db = connect_db()
        return self._db

    # ---- response helpers ------------------------------------------------

    def _common_headers(self, csp=True, frameable=False):
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header(
            "X-Frame-Options", "SAMEORIGIN" if frameable else "DENY"
        )
        self.send_header("Referrer-Policy", "same-origin")
        self.send_header("Permissions-Policy", "camera=(), microphone=(), geolocation=()")
        if csp:
            self.send_header(
                "Content-Security-Policy",
                "default-src 'self'; img-src 'self' data: blob:; style-src 'self' 'unsafe-inline'; "
                "script-src 'self'; object-src 'none'; base-uri 'none'; form-action 'self'; "
                "frame-ancestors " + ("'self'" if frameable else "'none'"),
            )

    def _send_json(self, payload, status=200, cookies_=None):
        body = json_bytes(payload)
        self.send_response(status)
        self._common_headers()
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        # 错误响应可能在读取请求体之前就返回。主动关闭连接，避免未读的
        # multipart/JSON 数据被 HTTP/1.1 keep-alive 误当作下一个请求。
        if status >= 400:
            self.send_header("Connection", "close")
            self.close_connection = True
        if cookies_:
            for value in cookies_:
                self.send_header("Set-Cookie", value)
        self.end_headers()
        if self.method != "HEAD":
            self.wfile.write(body)
        self._response_sent = True

    def _send_error(self, status, message):
        self._send_json({"error": message}, status)

    def _send_file(
        self, path: Path, cache="no-cache", download_name=None, csp=True, frameable=False
    ):
        if not path.is_file():
            raise ApiError(404, "文件不存在")
        size = path.stat().st_size
        ctype = mimetypes.guess_type(str(path))[0] or "application/octet-stream"
        if path.suffix.lower() == ".svg":
            ctype = "image/svg+xml"
        etag = '"' + hashlib.sha1(
            (str(path) + str(size) + str(path.stat().st_mtime_ns)).encode()
        ).hexdigest() + '"'
        if self.headers.get("If-None-Match") == etag:
            self.send_response(304)
            self._common_headers(csp=csp, frameable=frameable)
            self.send_header("ETag", etag)
            self.send_header("Cache-Control", cache)
            self.end_headers()
            self._response_sent = True
            return
        self.send_response(200)
        self._common_headers(csp=csp, frameable=frameable)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(size))
        self.send_header("Cache-Control", cache)
        self.send_header("ETag", etag)
        self.send_header("Last-Modified", formatdate(path.stat().st_mtime, usegmt=True))
        if download_name:
            self.send_header("Content-Disposition", 'inline; filename="{}"'.format(download_name))
        self.end_headers()
        if self.method != "HEAD":
            with path.open("rb") as fh:
                shutil.copyfileobj(fh, self.wfile)
        self._response_sent = True

    def _redirect(self, location):
        self.send_response(302)
        self._common_headers()
        self.send_header("Location", location)
        self.send_header("Content-Length", "0")
        self.end_headers()
        self._response_sent = True

    # ---- static ----------------------------------------------------------

    def _serve_public(self, raw_path):
        path = unquote(raw_path)
        if path in ("/", "/index.html"):
            self._send_file(STATIC_DIR / "index.html", cache="no-cache")
            return
        if path in (
            "/vnc/vnc.html",
            "/vnc/remote.html",
            "/vnc/vnc-http.html",
            "/static/novnc/remote.html",
            "/static/novnc/vnc.html",
        ):
            self._redirect("/api/remote-link?kind=pc")
            return
        if path.startswith("/static/"):
            rel = path[len("/static/"):]
            target = (STATIC_DIR / rel).resolve()
            if STATIC_DIR not in target.parents or not target.is_file():
                raise ApiError(404, "文件不存在")
            if target.suffix.lower() not in {
                ".html", ".css", ".js", ".svg", ".png", ".jpg", ".jpeg",
                ".gif", ".webp", ".ico", ".json", ".woff", ".woff2",
                ".ttf", ".oga", ".mp3",
            }:
                raise ApiError(404, "文件不存在")
            cache = "public, max-age=86400" if "/seed/" in path else "no-cache"
            # noVNC's page contains a small inline module bootstrap. It is a
            # trusted static page under /static/novnc-http/, so do not apply
            # the forum's script-src CSP to it (assets keep the normal headers).
            is_novnc = rel.startswith("novnc-http/")
            self._send_file(
                target,
                cache=cache,
                csp=not is_novnc,
                frameable=is_novnc,
            )
            return
        if path.startswith("/uploads/"):
            name = path[len("/uploads/"):]
            if name.startswith("stickers/"):
                sticker_name = name[len("stickers/"):]
                if not re.fullmatch(r"[a-f0-9]{16,40}\.(?:jpg|jpeg|png|gif|webp)", sticker_name):
                    raise ApiError(404, "文件不存在")
                self._send_file(
                    STICKER_DIR / sticker_name,
                    cache="public, max-age=31536000, immutable",
                )
                return
            if not re.fullmatch(r"[a-f0-9]{16,40}\.(?:jpg|jpeg|png|gif|webp)", name):
                raise ApiError(404, "文件不存在")
            self._send_file(UPLOAD_DIR / name, cache="public, max-age=31536000, immutable")
            return
        if path.startswith("/pdfs/"):
            name = path[len("/pdfs/"):]
            if not re.fullmatch(r"[a-f0-9]{32}\.pdf", name):
                raise ApiError(404, "文件不存在")
            self._send_file(PDF_DIR / name, cache="public, max-age=31536000, immutable")
            return
        if path == "/favicon.ico":
            self._send_file(STATIC_DIR / "favicon.svg", cache="public, max-age=86400")
            return
        raise ApiError(404, "页面不存在")

    # ---- request parsing / auth ------------------------------------------

    def _check_origin(self):
        origin = self.headers.get("Origin")
        if not origin:
            return
        host = (self.headers.get("X-Forwarded-Host") or self.headers.get("Host") or "").split(",")[0].strip()
        if not host:
            return
        allowed = {"http://" + host, "https://" + host}
        proto = (self.headers.get("X-Forwarded-Proto") or "").split(",")[0].strip().lower()
        if proto in ("http", "https"):
            allowed.add(proto + "://" + host)
        if origin.rstrip("/") not in allowed:
            raise ApiError(403, "请求来源不合法")

    def _body(self, limit=MAX_JSON_BYTES) -> bytes:
        try:
            length = int(self.headers.get("Content-Length") or "0")
        except ValueError:
            raise ApiError(400, "请求格式不正确")
        if length < 0 or length > limit:
            raise ApiError(413, "内容太大了")
        if length == 0:
            return b""
        return self.rfile.read(length)

    def _json_body(self) -> dict:
        raw = self._body()
        try:
            data = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError):
            raise ApiError(400, "请求格式不正确")
        if not isinstance(data, dict):
            raise ApiError(400, "请求格式不正确")
        return data

    def _session(self):
        token = parse_cookie(self.headers.get("Cookie", "")).get(COOKIE_NAME)
        if not token or len(token) < 20:
            return None
        token_hash = hashlib.sha256(token.encode()).hexdigest()
        now = utc_now()
        row = self.db.execute(
            "SELECT * FROM sessions WHERE token_hash=? AND expires_at>?",
            (token_hash, iso(now)),
        ).fetchone()
        if not row:
            return None
        user = self.db.execute(
            "SELECT * FROM users WHERE id=? AND banned=0", (row["user_id"],)
        ).fetchone()
        if not user:
            return None
        # 记录当前设备的浏览器信息；最后活跃时间每五分钟更新一次，避免聊天轮询频繁写库。
        ua = clean_control(self.headers.get("User-Agent", ""))[:400]
        ip = self._client_key()[:64]
        updates = {}
        if ua and not row["user_agent"]:
            updates["user_agent"] = ua
        if ip and not row["ip"]:
            updates["ip"] = ip
        last_seen = row["last_seen_at"] or row["created_at"]
        try:
            last_seen_at = datetime.fromisoformat(last_seen.replace("Z", "+00:00"))
            stale = (now - last_seen_at).total_seconds() >= 300
        except (ValueError, TypeError, AttributeError):
            stale = True
        if stale:
            updates["last_seen_at"] = iso(now)
        if updates:
            assignments = ", ".join("{} = ?".format(key) for key in updates)
            try:
                self.db.execute(
                    "UPDATE sessions SET " + assignments + " WHERE token_hash=?",
                    list(updates.values()) + [token_hash],
                )
                self.db.commit()
            except sqlite3.Error:
                self.db.rollback()
        return {"session": row, "user": user, "token_hash": token_hash}

    def _staff_extra_permissions(self, user_id):
        rows = self.db.execute(
            "SELECT permission FROM moderator_permissions WHERE user_id=?",
            (user_id,),
        ).fetchall()
        valid = set(STAFF_EXTRA_PERMISSIONS)
        return [row["permission"] for row in rows if row["permission"] in valid]

    def _staff_permissions(self, user_row):
        role = user_row["role"]
        if role == "admin":
            return list(STAFF_ALL_PERMISSIONS)
        if role != "moderator":
            return []
        return list(STAFF_BASE_PERMISSIONS) + self._staff_extra_permissions(user_row["id"])

    def _has_staff_permission(self, user_row, permission):
        role = user_row["role"]
        if role == "admin":
            return True
        if role != "moderator":
            return False
        if permission in STAFF_BASE_PERMISSIONS:
            return True
        return permission in self._staff_extra_permissions(user_row["id"])

    def _require_manageable_account(self, actor, target):
        if actor["role"] == "admin":
            return
        if target["role"] != "member":
            raise ApiError(403, "小吧主的账号管理权限只能管理普通吧友账号")

    def _auth(self, admin=False, staff=False, permission=None):
        info = self._session()
        if not info:
            raise ApiError(401, "请先登录")
        user = info["user"]
        if admin and user["role"] != "admin":
            raise ApiError(403, "需要吧主权限")
        if staff and user["role"] not in ("admin", "moderator"):
            raise ApiError(403, "需要吧务权限")
        if permission and not self._has_staff_permission(user, permission):
            raise ApiError(403, "当前账号没有这项吧务管理权限")
        return info

    def _mutation_auth(self, admin=False, staff=False, permission=None):
        info = self._auth(admin=admin, staff=staff, permission=permission)
        token = self.headers.get("X-CSRF-Token", "")
        if not token or not hmac.compare_digest(token, info["session"]["csrf"]):
            raise ApiError(403, "请求校验失败，请刷新页面后重试")
        return info

    def _check_rate_or_raise(self, key, limit, window, message):
        if not allow_rate(key, limit, window):
            raise ApiError(429, message)

    def _client_key(self):
        peer = self.client_address[0] if self.client_address else "unknown"
        # 反向代理场景只信任本机代理写入的客户端地址。
        if peer in ("127.0.0.1", "::1"):
            forwarded = (self.headers.get("X-Real-IP") or "").strip()
            if not forwarded:
                forwarded = (self.headers.get("X-Forwarded-For") or "").split(",")[0].strip()
            if forwarded:
                return forwarded[:64]
        return peer

    # ---- serialization ---------------------------------------------------

    def _storage_payload(self, user_id, quota_mb=None):
        upload_row = self.db.execute(
            "SELECT COALESCE(SUM(size), 0) AS used_bytes, COUNT(*) AS used_files "
            "FROM uploads WHERE user_id=?",
            (user_id,),
        ).fetchone()
        sticker_row = self.db.execute(
            "SELECT COALESCE(SUM(s.size_bytes), 0) AS used_bytes, COUNT(*) AS used_files "
            "FROM stickers s JOIN sticker_packs p ON p.id=s.pack_id "
            "WHERE p.owner_id=?",
            (user_id,),
        ).fetchone()
        if quota_mb is None:
            user = self.db.execute(
                "SELECT storage_quota_mb FROM users WHERE id=?", (user_id,)
            ).fetchone()
            quota_mb = user["storage_quota_mb"] if user else 0
        used_bytes = int(upload_row["used_bytes"] or 0) + int(sticker_row["used_bytes"] or 0)
        used_files = int(upload_row["used_files"] or 0) + int(sticker_row["used_files"] or 0)
        return storage_details(quota_mb, used_bytes, used_files)

    @staticmethod
    def _storage_full_message(storage):
        remaining_mb = storage["remaining_bytes"] / (1024 * 1024)
        if storage["quota_bytes"] == 0:
            return "这个账号还没有分配云存储空间，请联系吧主"
        if remaining_mb < 1:
            return "云存储空间不足（剩余不足 1MB），请联系吧主扩容"
        return "云存储空间不足（剩余 {:.0f}MB），请联系吧主扩容".format(remaining_mb)

    def _public_user(self, row, include_counts=False):
        if not row:
            return None
        data = {
            "id": row["id"],
            "username": row["username"],
            "display_name": row["display_name"],
            "bio": row["bio"],
            "avatar_url": row["avatar_url"],
            "role": row["role"],
            "signature": row["signature"] if "signature" in row.keys() else "",
            "signature_color": row["signature_color"] if "signature_color" in row.keys() else "",
            "custom_title": row["custom_title"] if "custom_title" in row.keys() else "",
            "created_at": row["created_at"],
            "level": level_for(row["experience"] if "experience" in row.keys() else 0),
            "experience": int(row["experience"] or 0) if "experience" in row.keys() else 0,
        }
        if include_counts:
            data["post_count"] = row["post_count"]
            data["reply_count"] = row["reply_count"]
        return data

    def _checkin_status(self, user_id):
        today = datetime.now().astimezone().date()
        rows = self.db.execute(
            "SELECT checkin_date FROM checkins WHERE user_id=? ORDER BY checkin_date DESC LIMIT 400",
            (user_id,),
        ).fetchall()
        dates = {row["checkin_date"] for row in rows}
        today_key = today.isoformat()
        checked_today = today_key in dates
        cursor = today if checked_today else today - timedelta(days=1)
        streak = 0
        while cursor.isoformat() in dates:
            streak += 1
            cursor -= timedelta(days=1)
        total = self.db.execute(
            "SELECT COUNT(*) FROM checkins WHERE user_id=?", (user_id,)
        ).fetchone()[0]
        yesterday = (today - timedelta(days=1)).isoformat()
        next_xp = CHECKIN_STREAK_XP if yesterday in dates else CHECKIN_BASE_XP
        return {
            "checked_in_today": checked_today,
            "streak": streak,
            "total_days": total,
            "xp_per_checkin": next_xp,
            "base_xp": CHECKIN_BASE_XP,
            "streak_xp": CHECKIN_STREAK_XP,
        }

    def _me_payload(self, user_row):
        counts = self.db.execute(
            "SELECT "
            "(SELECT COUNT(*) FROM posts WHERE user_id=? AND deleted=0) AS post_count, "
            "(SELECT COUNT(*) FROM replies WHERE user_id=? AND deleted=0) AS reply_count",
            (user_row["id"], user_row["id"]),
        ).fetchone()
        experience = int(user_row["experience"] or 0)
        level = level_details(experience)
        item = {
            "id": user_row["id"],
            "username": user_row["username"],
            "display_name": user_row["display_name"],
            "bio": user_row["bio"],
            "avatar_url": user_row["avatar_url"],
            "role": user_row["role"],
            "signature": user_row["signature"],
            "signature_color": user_row["signature_color"],
            "custom_title": user_row["custom_title"],
            "theme": {
                "topbar_color": user_row["theme_topbar"],
                "background_color": user_row["theme_bg"],
                "background_image": user_row["theme_bg_image"],
            },
            "created_at": user_row["created_at"],
            "post_count": counts["post_count"],
            "reply_count": counts["reply_count"],
            "storage": self._storage_payload(user_row["id"], user_row["storage_quota_mb"]),
            "experience": experience,
            "level": level["level"],
            "level_start": level["level_start"],
            "next_level_xp": level["next_level_xp"],
            "level_progress": level["level_progress"],
            "xp_to_next": level["xp_to_next"],
            "is_max_level": level["is_max_level"],
            "checkin": self._checkin_status(user_row["id"]),
            "staff_permissions": self._staff_permissions(user_row),
        }
        return item

    def _user_from_post_row(self, row, prefix="author_"):
        keys = (prefix + "id", prefix + "username", prefix + "display_name", prefix + "bio",
                prefix + "avatar_url", prefix + "role", prefix + "created_at", prefix + "activity",
                prefix + "experience", prefix + "signature", prefix + "custom_title",
                prefix + "signature_color")
        data = dict(row)
        if keys[0] not in data:
            return None
        experience = data.get(keys[8], 0) or 0
        return {
            "id": data[keys[0]],
            "username": data[keys[1]],
            "display_name": data[keys[2]],
            "bio": data[keys[3]],
            "avatar_url": data[keys[4]],
            "role": data[keys[5]],
            "created_at": data[keys[6]],
            "level": level_for(experience),
            "experience": int(experience),
            "signature": data.get(keys[9], "") or "",
            "custom_title": data.get(keys[10], "") or "",
            "signature_color": data.get(keys[11], "") or "",
        }

    def _post_payload(self, row, with_body=False):
        data = dict(row)
        post = {
            "id": data["id"],
            "title": data["title"],
            "excerpt": excerpt(data["body"]),
            "has_image": has_image(data["body"]),
            "cover": first_image(data["body"]),
            "board": {
                "slug": data["board_slug"],
                "name": data["board_name"],
            },
            "author": self._user_from_post_row(row),
            "created_at": data["created_at"],
            "updated_at": data["updated_at"],
            "last_reply_at": data["last_reply_at"],
            "pinned": bool(data["pinned"]),
            "featured": bool(data["featured"]),
            "locked": bool(data["locked"]),
            "is_private": bool(data.get("is_private")),
            "views": data["views"],
            "reply_count": data["reply_count"],
            "like_count": data["like_count"],
            "favorite_count": data["favorite_count"],
            "last_replier": data.get("last_replier"),
            "activity": self._post_activity(data["id"]),
            "can_edit": False,
        }

        if with_body:
            post["body"] = data["body"]
            post["liked"] = bool(data.get("liked"))
            post["favorited"] = bool(data.get("favorited"))
        return post

    # ---- social helpers --------------------------------------------------

    def _post_activity(self, post_id):
        row = self.db.execute(
            "SELECT a.id, a.title FROM post_activities pa "
            "JOIN activities a ON a.id=pa.activity_id WHERE pa.post_id=?",
            (post_id,),
        ).fetchone()
        return {"id": row["id"], "title": row["title"]} if row else None

    def _remarks_map(self, owner_id):
        rows = self.db.execute(
            "SELECT u.username, r.remark FROM user_remarks r "
            "JOIN users u ON u.id=r.target_id WHERE r.owner_id=?",
            (owner_id,),
        ).fetchall()
        return {row["username"]: row["remark"] for row in rows if row["remark"]}

    def _is_friend(self, first_id, second_id):
        a, b = friend_pair(first_id, second_id)
        return bool(
            self.db.execute(
                "SELECT 1 FROM friendships WHERE user_a=? AND user_b=?", (a, b)
            ).fetchone()
        )

    def _relationship(self, viewer_id, target_id):
        if not viewer_id:
            return {"status": "guest", "request_id": None}
        if viewer_id == target_id:
            return {"status": "self", "request_id": None}
        if self._is_friend(viewer_id, target_id):
            return {"status": "friends", "request_id": None}
        incoming = self.db.execute(
            "SELECT id FROM friend_requests WHERE requester_id=? AND addressee_id=?",
            (target_id, viewer_id),
        ).fetchone()
        if incoming:
            return {"status": "incoming", "request_id": incoming["id"]}
        outgoing = self.db.execute(
            "SELECT id FROM friend_requests WHERE requester_id=? AND addressee_id=?",
            (viewer_id, target_id),
        ).fetchone()
        if outgoing:
            return {"status": "outgoing", "request_id": outgoing["id"]}
        return {"status": "none", "request_id": None}

    def _social_summary(self, user_id):
        row = self.db.execute(
            "SELECT "
            "(SELECT COUNT(*) FROM messages m WHERE m.receiver_id=? AND m.read_at IS NULL "
            " AND m.recalled_at IS NULL "
            " AND EXISTS (SELECT 1 FROM friendships f WHERE "
            "  (f.user_a=m.sender_id AND f.user_b=m.receiver_id) OR "
            "  (f.user_b=m.sender_id AND f.user_a=m.receiver_id))) + "
            "(SELECT COUNT(*) FROM group_messages gm JOIN chat_group_members cm "
            " ON cm.group_id=gm.group_id AND cm.user_id=? "
            " WHERE gm.sender_id<>? AND gm.id>cm.last_read_id AND gm.recalled_at IS NULL) "
            " AS unread_messages, "
            "(SELECT COUNT(*) FROM friend_requests r JOIN users u ON u.id=r.requester_id "
            " WHERE r.addressee_id=? AND u.banned=0) AS friend_requests, "
            "(SELECT COUNT(*) FROM notifications n LEFT JOIN posts np ON np.id=n.post_id "
            " WHERE n.user_id=? AND n.read_at IS NULL AND (n.post_id IS NULL OR "
            "(np.deleted=0 AND (np.is_private=0 OR np.user_id=n.user_id OR "
            "n.user_id IN (SELECT id FROM users WHERE role='admin'))))) "
            "AS unread_notifications, "
            "(SELECT COUNT(*) FROM friendships WHERE user_a=? OR user_b=?) AS friend_count",
            (user_id, user_id, user_id, user_id, user_id, user_id, user_id),
        ).fetchone()
        return {
            "unread_messages": row["unread_messages"],
            "friend_requests": row["friend_requests"],
            "unread_notifications": row["unread_notifications"],
            "friend_count": row["friend_count"],
        }

    def _create_notifications(self, entries, actor_id, post_id=None, reply_id=None):
        """Create one notification per recipient, keeping the first (strongest) reason."""
        now = iso(utc_now())
        seen = set()
        for user_id, kind in entries:
            if not user_id or user_id == actor_id or user_id in seen:
                continue
            seen.add(user_id)
            target = self.db.execute(
                "SELECT 1 FROM users WHERE id=? AND banned=0", (user_id,)
            ).fetchone()
            if not target:
                continue
            self.db.execute(
                "INSERT INTO notifications(user_id, actor_id, kind, post_id, reply_id, created_at) "
                "VALUES (?,?,?,?,?,?)",
                (user_id, actor_id, kind, post_id, reply_id, now),
            )

    def _notification_items(self, user_id, limit=60):
        rows = self.db.execute(
            "SELECT n.*, "
            "u.username AS actor_username, u.display_name AS actor_display_name, "
            "u.avatar_url AS actor_avatar_url, u.role AS actor_role, "
            "u.signature AS actor_signature, u.signature_color AS actor_signature_color, "
            "u.custom_title AS actor_custom_title, u.experience AS actor_experience, "
            "u.created_at AS actor_created_at, "
            "p.title AS post_title, b.slug AS board_slug, b.name AS board_name, "
            "r.body AS reply_body, r.parent_id AS reply_parent_id, r.deleted AS reply_deleted "
            "FROM notifications n "
            "LEFT JOIN users u ON u.id=n.actor_id "
            "LEFT JOIN posts p ON p.id=n.post_id "
            "LEFT JOIN boards b ON b.id=p.board_id "
            "LEFT JOIN replies r ON r.id=n.reply_id "
            "WHERE n.user_id=? AND (p.id IS NULL OR (p.deleted=0 AND "
            "(p.is_private=0 OR p.user_id=n.user_id OR "
            "n.user_id IN (SELECT id FROM users WHERE role='admin')))) "
            "ORDER BY n.id DESC LIMIT ?",
            (user_id, limit),
        ).fetchall()
        items = []
        for row in rows:
            level = level_details(row["actor_experience"] or 0)
            actor = None
            if row["actor_id"] and row["actor_username"]:
                actor = {
                    "id": row["actor_id"],
                    "username": row["actor_username"],
                    "display_name": row["actor_display_name"] or "已注销用户",
                    "avatar_url": row["actor_avatar_url"] or "",
                    "role": row["actor_role"] or "member",
                    "level": level["level"],
                    "experience": int(row["actor_experience"] or 0),
                    "signature": row["actor_signature"] or "",
                    "signature_color": row["actor_signature_color"] or "",
                    "custom_title": row["actor_custom_title"] or "",
                    "created_at": row["actor_created_at"],
                }
            reply_deleted = bool(row["reply_id"]) and (
                bool(row["reply_deleted"]) or not row["reply_body"]
            )
            items.append(
                {
                    "id": row["id"],
                    "kind": row["kind"],
                    "created_at": row["created_at"],
                    "read": bool(row["read_at"]),
                    "read_at": row["read_at"],
                    "post_id": row["post_id"],
                    "post_title": row["post_title"] or "帖子已删除",
                    "board_slug": row["board_slug"] or "",
                    "board_name": row["board_name"] or "",
                    "reply_id": None if reply_deleted else row["reply_id"],
                    "reply_excerpt": (
                        "回复/评论已删除"
                        if reply_deleted
                        else excerpt(row["reply_body"] or "", 90)
                    ),
                    "reply_deleted": reply_deleted,
                    "actor": actor,
                }
            )
        return items

    def _api_notifications(self):
        info = self._auth()
        uid = info["user"]["id"]
        items = self._notification_items(uid)
        unread = self.db.execute(
            "SELECT COUNT(*) FROM notifications n LEFT JOIN posts p ON p.id=n.post_id "
            "WHERE n.user_id=? AND n.read_at IS NULL AND (n.post_id IS NULL OR "
            "(p.deleted=0 AND (p.is_private=0 OR p.user_id=n.user_id OR "
            "n.user_id IN (SELECT id FROM users WHERE role='admin'))))",
            (uid,),
        ).fetchone()[0]
        self._send_json({"items": items, "unread": unread})

    def _api_notifications_read(self):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        data = self._json_body()
        ids = data.get("ids")
        now = iso(utc_now())
        if isinstance(ids, list) and ids:
            clean_ids = []
            for value in ids[:200]:
                try:
                    clean_ids.append(int(value))
                except (TypeError, ValueError):
                    continue
            if clean_ids:
                placeholders = ",".join("?" for _ in clean_ids)
                self.db.execute(
                    "UPDATE notifications SET read_at=? WHERE user_id=? AND read_at IS NULL "
                    "AND id IN (" + placeholders + ")",
                    [now, uid] + clean_ids,
                )
        else:
            self.db.execute(
                "UPDATE notifications SET read_at=? WHERE user_id=? AND read_at IS NULL",
                (now, uid),
            )
        self.db.commit()
        self._send_json({"ok": True, "summary": self._social_summary(uid)})

    def _social_user(self, row, viewer_id=None):
        if not row:
            return None
        experience = row["experience"] if "experience" in row.keys() else 0
        level = level_details(experience)
        user = {
            "id": row["id"],
            "username": row["username"],
            "display_name": row["display_name"],
            "bio": row["bio"],
            "avatar_url": row["avatar_url"],
            "role": row["role"],
            "signature": row["signature"] if "signature" in row.keys() else "",
            "signature_color": row["signature_color"] if "signature_color" in row.keys() else "",
            "custom_title": row["custom_title"] if "custom_title" in row.keys() else "",
            "created_at": row["created_at"],
            "level": level["level"],
            "experience": int(experience or 0),
            "level_progress": level["level_progress"],
            "next_level_xp": level["next_level_xp"],
        }
        if viewer_id is not None:
            user["relationship"] = self._relationship(viewer_id, row["id"])
        return user

    def _find_user(self, username, include_banned=False):
        where = "username=?" if include_banned else "username=? AND banned=0"
        return self.db.execute(
            "SELECT * FROM users WHERE " + where, (username,)
        ).fetchone()

    def _is_collaborator(self, post_id, user_id):
        if not user_id:
            return False
        return bool(
            self.db.execute(
                "SELECT 1 FROM post_collaborators WHERE post_id=? AND user_id=?",
                (post_id, user_id),
            ).fetchone()
        )

    @staticmethod
    def _is_staff(user):
        return bool(user and user["role"] in ("admin", "moderator"))

    def _can_edit_post(self, post, user):
        if not user:
            return False
        return bool(
            user["role"] == "admin"
            or user["id"] == post["user_id"]
            or self._is_collaborator(post["id"], user["id"])
        )

    def _friend_user_ids(self, user_id):
        rows = self.db.execute(
            "SELECT CASE WHEN user_a=? THEN user_b ELSE user_a END AS friend_id "
            "FROM friendships WHERE user_a=? OR user_b=?",
            (user_id, user_id, user_id),
        ).fetchall()
        return [r["friend_id"] for r in rows]

    def _post_rows_for_user(self, user_id, limit=6, include_private=False):
        private_sql = "" if include_private else " AND p.is_private=0"
        return self.db.execute(
            "SELECT p.*, b.slug AS board_slug, b.name AS board_name, "
            "u.id AS author_id, u.username AS author_username, u.display_name AS author_display_name, "
            "u.bio AS author_bio, u.avatar_url AS author_avatar_url, u.role AS author_role, "
            "u.created_at AS author_created_at, u.experience AS author_experience, "
            "u.signature AS author_signature, "
            "u.signature_color AS author_signature_color, "
            "u.custom_title AS author_custom_title, "
            "(SELECT COUNT(*) FROM posts p2 WHERE p2.user_id=u.id AND p2.deleted=0 AND p2.is_private=0) + "
            "(SELECT COUNT(*) FROM replies r2 JOIN posts p3 ON p3.id=r2.post_id "
            " WHERE r2.user_id=u.id AND r2.deleted=0 AND p3.deleted=0 AND p3.is_private=0) AS author_activity, "
            "(SELECT COUNT(*) FROM replies r WHERE r.post_id=p.id AND r.deleted=0) AS reply_count, "
            "(SELECT COUNT(*) FROM post_likes l WHERE l.post_id=p.id) AS like_count, "
            "(SELECT COUNT(*) FROM favorites f WHERE f.post_id=p.id) AS favorite_count, "
            "NULL AS last_replier "
            "FROM posts p JOIN boards b ON b.id=p.board_id JOIN users u ON u.id=p.user_id "
            "WHERE p.deleted=0 AND p.user_id=?" + private_sql + " ORDER BY p.created_at DESC LIMIT ?",
            (user_id, limit),
        ).fetchall()

    # ---- router ----------------------------------------------------------

    def _route_api(self, path):
        method = self.method
        if path == "/api/health" and method in ("GET", "HEAD"):
            self._send_json({"ok": True, "app": self._site_name()})
            return
        if path == "/api/boards" and method in ("GET", "HEAD"):
            self._api_boards()
            return
        if path == "/api/me" and method in ("GET", "HEAD"):
            self._api_me()
            return
        if path == "/api/login" and method == "POST":
            self._api_login()
            return
        if path == "/api/remote-link" and method in ("GET", "HEAD"):
            self._api_remote_link()
            return
        if path == "/api/remote-login" and method == "GET":
            self._api_remote_login()
            return
        if path == "/api/logout" and method == "POST":
            self._api_logout()
            return
        if path == "/api/posts":
            if method in ("GET", "HEAD"):
                self._api_posts()
                return
            if method == "POST":
                self._api_create_post()
                return
        if path == "/api/drafts":
            if method in ("GET", "HEAD"):
                self._api_drafts()
                return
            if method == "POST":
                self._api_save_draft()
                return
        match = re.fullmatch(r"/api/drafts/(\d+)", path)
        if match and method == "DELETE":
            self._api_delete_draft(int(match.group(1)))
            return
        if path == "/api/me/profile" and method == "PATCH":
            self._api_update_profile()
            return
        if path == "/api/me/appearance" and method == "PATCH":
            self._api_update_appearance()
            return
        if path == "/api/me/password" and method == "POST":
            self._api_change_password()
            return
        if path == "/api/me/activity" and method in ("GET", "HEAD"):
            self._api_my_activity()
            return
        if path == "/api/me/sessions" and method in ("GET", "HEAD"):
            self._api_my_sessions()
            return
        if path == "/api/me/uploads" and method in ("GET", "HEAD"):
            self._api_my_uploads()
            return
        match = re.fullmatch(r"/api/me/uploads/(\d+)", path)
        if match and method == "DELETE":
            self._api_delete_my_upload(int(match.group(1)))
            return
        if path == "/api/me/stickers" and method in ("GET", "HEAD"):
            self._api_my_stickers()
            return
        if path == "/api/me/sticker-packs" and method == "POST":
            self._api_create_my_sticker_pack()
            return
        match = re.fullmatch(r"/api/me/sticker-packs/(\d+)", path)
        if match and method == "DELETE":
            self._api_delete_my_sticker_pack(int(match.group(1)))
            return
        if path == "/api/me/stickers/upload" and method == "POST":
            self._api_upload_my_sticker()
            return
        match = re.fullmatch(r"/api/me/stickers/(\d+)", path)
        if match and method == "DELETE":
            self._api_delete_my_sticker(int(match.group(1)))
            return
        if path == "/api/vnc-auth" and method in ("GET", "HEAD"):
            # 供 nginx auth_request 调用: 吧主和小吧主可以访问远程桌面路径
            self._auth(staff=True)
            self._send_json({"ok": True})
            return
        if path == "/api/vnc-bridge/session" and method == "POST":
            self._api_vnc_bridge_create()
            return

        match = re.fullmatch(r"/api/vnc-bridge/session/([A-Za-z0-9_-]+)/recv", path)
        if match and method in ("GET", "HEAD"):
            self._api_vnc_bridge_recv(match.group(1))
            return

        match = re.fullmatch(r"/api/vnc-bridge/session/([A-Za-z0-9_-]+)/send", path)
        if match and method == "POST":
            self._api_vnc_bridge_send(match.group(1))
            return

        match = re.fullmatch(r"/api/vnc-bridge/session/([A-Za-z0-9_-]+)/close", path)
        if match and method == "POST":
            self._api_vnc_bridge_close(match.group(1))
            return

        if path == "/api/pc-vnc-bridge/session" and method == "POST":
            self._api_pc_vnc_bridge_create()
            return

        match = re.fullmatch(r"/api/pc-vnc-bridge/session/([A-Za-z0-9_-]+)/recv", path)
        if match and method in ("GET", "HEAD"):
            self._api_pc_vnc_bridge_recv(match.group(1))
            return

        match = re.fullmatch(r"/api/pc-vnc-bridge/session/([A-Za-z0-9_-]+)/send", path)
        if match and method == "POST":
            self._api_pc_vnc_bridge_send(match.group(1))
            return

        match = re.fullmatch(r"/api/pc-vnc-bridge/session/([A-Za-z0-9_-]+)/close", path)
        if match and method == "POST":
            self._api_pc_vnc_bridge_close(match.group(1))
            return

        if path == "/api/checkin" and method == "POST":
            self._api_checkin()
            return
        if path == "/api/cloud/login" and method == "POST":
            self._api_cloud_login()
            return
        if path == "/api/cloud/logout" and method == "POST":
            self._api_cloud_logout()
            return
        if path == "/api/cloud/list" and method in ("GET", "HEAD"):
            self._api_cloud_list()
            return
        if path == "/api/cloud/file" and method in ("GET", "HEAD"):
            self._api_cloud_file()
            return
        if path == "/api/cloud/import" and method == "POST":
            self._api_cloud_import()
            return
        if path == "/api/cloud/save" and method == "POST":
            self._api_cloud_save()
            return
        if path == "/api/upload" and method == "POST":
            self._api_upload()
            return
        if path == "/api/pdf/import" and method == "POST":
            self._api_pdf_import()
            return
        if path == "/api/notifications" and method in ("GET", "HEAD"):
            self._api_notifications()
            return
        if path == "/api/notifications/read" and method == "POST":
            self._api_notifications_read()
            return
        if path == "/api/social/summary" and method in ("GET", "HEAD"):
            self._api_social_summary()
            return
        if path == "/api/stickers" and method in ("GET", "HEAD"):
            self._api_stickers()
            return
        match = re.fullmatch(r"/api/stickers/pack/(\d+)", path)
        if match and method in ("GET", "HEAD"):
            self._api_sticker_pack(int(match.group(1)))
            return
        if path == "/api/messages" and method in ("GET", "HEAD"):
            self._api_messages_overview()
            return
        if path == "/api/messages/forward" and method == "POST":
            self._api_forward_message()
            return
        if path == "/api/messages/forward-batch" and method == "POST":
            self._api_forward_messages()
            return
        match = re.fullmatch(r"/api/messages/(\d+)/recall", path)
        if match and method == "POST":
            self._api_recall_direct_message(int(match.group(1)))
            return
        if path == "/api/groups" and method in ("GET", "HEAD"):
            self._api_groups()
            return
        if path == "/api/groups" and method == "POST":
            self._api_create_group()
            return
        match = re.fullmatch(r"/api/groups/(\d+)", path)
        if match and method == "DELETE":
            self._api_delete_group(int(match.group(1)))
            return
        match = re.fullmatch(r"/api/groups/(\d+)/messages", path)
        if match:
            if method in ("GET", "HEAD"):
                self._api_group_messages(int(match.group(1)))
                return
            if method == "POST":
                self._api_send_group_message(int(match.group(1)))
                return
        match = re.fullmatch(r"/api/groups/(\d+)/messages/(\d+)/recall", path)
        if match and method == "POST":
            self._api_recall_group_message(int(match.group(1)), int(match.group(2)))
            return
        match = re.fullmatch(r"/api/groups/(\d+)/members", path)
        if match and method == "POST":
            self._api_group_add_members(int(match.group(1)))
            return
        match = re.fullmatch(r"/api/groups/(\d+)/members/(\d+)", path)
        if match and method == "DELETE":
            self._api_group_remove_member(int(match.group(1)), int(match.group(2)))
            return
        if path == "/api/friends/request" and method == "POST":
            self._api_send_friend_request()
            return
        if path == "/api/friends/respond" and method == "POST":
            self._api_respond_friend_request()
            return
        if path == "/api/friends/cancel" and method == "POST":
            self._api_cancel_friend_request()
            return
        if path == "/api/users/search" and method in ("GET", "HEAD"):
            self._api_search_users()
            return
        match = re.fullmatch(r"/api/users/([a-z0-9_]{3,20})/remark", path)
        if match and method == "PATCH":
            self._api_set_user_remark(match.group(1))
            return
        if path == "/api/admin/users" and method in ("GET", "HEAD"):
            self._api_admin_users()
            return
        if path == "/api/admin/users" and method == "POST":
            self._api_admin_create_user()
            return
        if path == "/api/admin/overview" and method in ("GET", "HEAD"):
            self._api_admin_overview()
            return
        if path == "/api/admin/server" and method in ("GET", "HEAD"):
            self._api_admin_server()
            return
        if path == "/api/admin/stickers" and method in ("GET", "HEAD"):
            self._api_admin_stickers()
            return
        if path == "/api/admin/sticker-sources" and method in ("GET", "HEAD"):
            self._api_admin_sticker_sources()
            return
        if path == "/api/admin/sticker-packs" and method == "POST":
            self._api_admin_create_sticker_pack()
            return
        match = re.fullmatch(r"/api/admin/sticker-packs/(\d+)", path)
        if match and method == "DELETE":
            self._api_admin_delete_sticker_pack(int(match.group(1)))
            return
        if path == "/api/admin/stickers/upload" and method == "POST":
            self._api_admin_upload_sticker()
            return
        if path == "/api/admin/stickers/from-images" and method == "POST":
            self._api_admin_stickers_from_images()
            return
        match = re.fullmatch(r"/api/admin/stickers/(\d+)", path)
        if match and method == "DELETE":
            self._api_admin_delete_sticker(int(match.group(1)))
            return
        if path == "/api/admin/activities" and method in ("GET", "HEAD"):
            self._api_admin_activities()
            return
        if path == "/api/admin/activities" and method == "POST":
            self._api_admin_create_activity()
            return
        match = re.fullmatch(r"/api/admin/activities/(\d+)", path)
        if match and method == "DELETE":
            self._api_admin_delete_activity(int(match.group(1)))
            return
        match = re.fullmatch(r"/api/admin/posts/(\d+)/activity", path)
        if match and method == "PATCH":
            self._api_admin_set_post_activity(int(match.group(1)))
            return
        if path == "/api/admin/site" and method == "PATCH":
            self._api_update_site()
            return
        if path == "/api/admin/site/avatar" and method == "PATCH":
            self._api_update_site_avatar()
            return
        if path == "/api/admin/announcement" and method == "PATCH":
            self._api_update_announcement()
            return
        if path == "/api/admin/level-titles" and method == "PATCH":
            self._api_admin_level_titles()
            return
        if path == "/api/admin/boards" and method == "POST":
            self._api_admin_create_board()
            return

        match = re.fullmatch(r"/api/admin/boards/(\d+)", path)
        if match:
            if method == "PATCH":
                self._api_admin_update_board(int(match.group(1)))
                return
            if method == "DELETE":
                self._api_admin_delete_board(int(match.group(1)))
                return

        match = re.fullmatch(r"/api/posts/(\d+)", path)
        if match:
            post_id = int(match.group(1))
            if method in ("GET", "HEAD"):
                self._api_post_detail(post_id)
                return
            if method == "PATCH":
                self._api_update_post(post_id)
                return
            if method == "DELETE":
                self._api_delete_post(post_id)
                return

        match = re.fullmatch(r"/api/posts/(\d+)/replies", path)
        if match and method == "POST":
            self._api_create_reply(int(match.group(1)))
            return

        match = re.fullmatch(r"/api/posts/(\d+)/collaborators", path)
        if match:
            post_id = int(match.group(1))
            if method in ("GET", "HEAD"):
                self._api_post_collaborators(post_id)
                return
            if method == "POST":
                self._api_add_collaborator(post_id)
                return

        match = re.fullmatch(r"/api/posts/(\d+)/collaborators/(\d+)", path)
        if match and method == "DELETE":
            self._api_remove_collaborator(int(match.group(1)), int(match.group(2)))
            return

        match = re.fullmatch(r"/api/posts/(\d+)/like", path)
        if match and method == "POST":
            self._api_toggle_like(int(match.group(1)))
            return

        match = re.fullmatch(r"/api/posts/(\d+)/favorite", path)
        if match and method == "POST":
            self._api_toggle_favorite(int(match.group(1)))
            return

        match = re.fullmatch(r"/api/replies/(\d+)", path)
        if match:
            reply_id = int(match.group(1))
            if method == "PATCH":
                self._api_update_reply(reply_id)
                return
            if method == "DELETE":
                self._api_delete_reply(reply_id)
                return

        match = re.fullmatch(r"/api/replies/(\d+)/like", path)
        if match and method == "POST":
            self._api_toggle_reply_like(int(match.group(1)))
            return

        if path == "/api/admin/users/storage/bulk" and method == "PATCH":
            self._api_admin_bulk_storage()
            return

        match = re.fullmatch(r"/api/admin/users/(\d+)/permissions", path)
        if match and method == "PATCH":
            self._api_admin_set_permissions(int(match.group(1)))
            return

        match = re.fullmatch(r"/api/admin/users/(\d+)/storage", path)
        if match and method == "PATCH":
            self._api_admin_set_storage(int(match.group(1)))
            return

        match = re.fullmatch(r"/api/admin/users/(\d+)/title", path)
        if match and method == "PATCH":
            self._api_admin_set_title(int(match.group(1)))
            return

        match = re.fullmatch(r"/api/admin/users/(\d+)", path)
        if match and method == "PATCH":
            self._api_admin_update_user(int(match.group(1)))
            return

        match = re.fullmatch(r"/api/users/([a-z0-9_]{3,20})", path)
        if match and method in ("GET", "HEAD"):
            self._api_user_profile(match.group(1))
            return

        match = re.fullmatch(r"/api/friends/([a-z0-9_]{3,20})", path)
        if match and method == "DELETE":
            self._api_remove_friend(match.group(1))
            return

        match = re.fullmatch(r"/api/messages/([a-z0-9_]{3,20})", path)
        if match:
            if method in ("GET", "HEAD"):
                self._api_conversation(match.group(1))
                return
            if method == "POST":
                self._api_send_message(match.group(1))
                return

        raise ApiError(404, "接口不存在")

    # ---- public API ------------------------------------------------------

    def _site_name(self):
        row = self.db.execute(
            "SELECT value FROM settings WHERE key='site_name'"
        ).fetchone()
        return row["value"] if row else DEFAULT_SITE_NAME

    def _site_avatar_url(self):
        row = self.db.execute(
            "SELECT value FROM settings WHERE key='site_avatar'"
        ).fetchone()
        return (row["value"] if row else "") or ""

    def _site_payload(self):
        return {
            "name": self._site_name(),
            "avatar_url": self._site_avatar_url(),
        }

    def _level_titles(self):
        rows = self.db.execute(
            "SELECT level, title FROM level_titles ORDER BY level"
        ).fetchall()
        by_level = {row["level"]: row["title"] for row in rows}
        return [
            by_level.get(level, DEFAULT_LEVEL_TITLES[level - 1])
            for level in range(1, len(LEVEL_THRESHOLDS) + 1)
        ]

    def _boards_payload(self):
        rows = self.db.execute(
            "SELECT b.*, "
            "(SELECT COUNT(*) FROM posts p WHERE p.board_id=b.id AND p.deleted=0 AND p.is_private=0) AS post_count "
            "FROM boards b ORDER BY b.sort_order, b.id"
        ).fetchall()
        return [
            {
                "id": r["id"],
                "slug": r["slug"],
                "name": r["name"],
                "description": r["description"],
                "sort_order": r["sort_order"],
                "post_count": r["post_count"],
            }
            for r in rows
        ]

    def _announcement_payload(self):
        settings = {
            row["key"]: row["value"]
            for row in self.db.execute(
                "SELECT key, value FROM settings WHERE key IN "
                "('announcement_title','announcement_body','announcement_post_id','announcement_updated_at')"
            ).fetchall()
        }
        title = (settings.get("announcement_title") or "").strip()
        body = (settings.get("announcement_body") or "").strip()
        if title or body:
            try:
                post_id = int(settings.get("announcement_post_id") or 0) or None
            except (TypeError, ValueError):
                post_id = None
            return {
                "id": post_id,
                "title": title or "吧务公告",
                "body": body,
                "created_at": settings.get("announcement_updated_at") or "",
                "display_name": "吧务组",
                "custom": True,
            }
        row = self.db.execute(
            "SELECT p.id, p.title, p.body, p.created_at, u.display_name FROM posts p "
            "JOIN users u ON u.id=p.user_id WHERE p.deleted=0 AND p.pinned=1 AND p.is_private=0 "
            "ORDER BY p.id DESC LIMIT 1"
        ).fetchone()
        if not row:
            return None
        return {
            "id": row["id"],
            "title": row["title"],
            "body": excerpt(row["body"] or "", 160),
            "created_at": row["created_at"],
            "display_name": row["display_name"],
            "custom": False,
        }

    def _api_boards(self):
        boards = self._boards_payload()
        stats = self.db.execute(
            "SELECT "
            "(SELECT COUNT(*) FROM users WHERE banned=0) AS users, "
            "(SELECT COUNT(*) FROM posts WHERE deleted=0 AND is_private=0) AS posts, "
            "(SELECT COUNT(*) FROM replies r JOIN posts p ON p.id=r.post_id "
            " WHERE r.deleted=0 AND p.deleted=0 AND p.is_private=0) AS replies"
        ).fetchone()
        active = self.db.execute(
            "SELECT u.id, u.username, u.display_name, u.avatar_url, u.experience, u.custom_title "
            "FROM users u WHERE u.banned=0 AND u.experience>0 "
            "ORDER BY u.experience DESC, u.id ASC LIMIT 5"
        ).fetchall()
        announcement = self._announcement_payload()
        self._send_json(
            {
                "site": self._site_payload(),
                "level_titles": self._level_titles(),
                "boards": boards,
                "stats": {
                    "users": stats["users"],
                    "posts": stats["posts"],
                    "replies": stats["replies"],
                },
                "active_users": [
                    {
                        "id": a["id"],
                        "username": a["username"],
                        "display_name": a["display_name"],
                        "avatar_url": a["avatar_url"],
                        "level": level_for(a["experience"]),
                        "experience": int(a["experience"] or 0),
                        "custom_title": a["custom_title"],
                    }
                    for a in active
                ],
                "announcement": announcement,
            }
        )

    def _api_me(self):
        info = self._session()
        if not info:
            self._send_json({"user": None, "remarks": {}})
            return
        self._send_json(
            {
                "user": self._me_payload(info["user"]),
                "csrf": info["session"]["csrf"],
                "social": self._social_summary(info["user"]["id"]),
                "remarks": self._remarks_map(info["user"]["id"]),
            }
        )

    def _api_my_sessions(self):
        info = self._auth()
        rows = self.db.execute(
            "SELECT token_hash, user_agent, ip, created_at, last_seen_at, expires_at "
            "FROM sessions WHERE user_id=? AND expires_at>? "
            "ORDER BY CASE WHEN token_hash=? THEN 0 ELSE 1 END, "
            "COALESCE(last_seen_at, created_at) DESC",
            (info["user"]["id"], iso(utc_now()), info["token_hash"]),
        ).fetchall()
        sessions = []
        for row in rows:
            device = describe_user_agent(row["user_agent"])
            current = row["token_hash"] == info["token_hash"]
            sessions.append(
                {
                    "current": current,
                    "device": device["device"],
                    "browser": device["browser"],
                    "os": device["os"],
                    "type": device["type"],
                    "ip": row["ip"] or "",
                    "created_at": row["created_at"],
                    "last_seen_at": row["last_seen_at"] or row["created_at"],
                    "expires_at": row["expires_at"],
                }
            )
        self._send_json({"sessions": sessions})

    def _api_checkin(self):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        today = local_date_str()
        already = self.db.execute(
            "SELECT 1 FROM checkins WHERE user_id=? AND checkin_date=?",
            (uid, today),
        ).fetchone()
        yesterday = (
            datetime.strptime(today, "%Y-%m-%d").date() - timedelta(days=1)
        ).isoformat()
        consecutive = self.db.execute(
            "SELECT 1 FROM checkins WHERE user_id=? AND checkin_date=?",
            (uid, yesterday),
        ).fetchone()
        reward = CHECKIN_STREAK_XP if consecutive else CHECKIN_BASE_XP
        xp_awarded = 0
        if not already:
            try:
                self.db.execute(
                    "INSERT INTO checkins(user_id, checkin_date, xp_awarded, created_at) "
                    "VALUES (?,?,?,?)",
                    (uid, today, reward, iso(utc_now())),
                )
                self.db.execute(
                    "UPDATE users SET experience=experience+? WHERE id=?",
                    (reward, uid),
                )
                xp_awarded = reward
                self.db.commit()
            except sqlite3.IntegrityError:
                self.db.rollback()
        fresh = self.db.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()
        payload = self._me_payload(fresh)
        self._send_json(
            {
                "ok": True,
                "already": bool(already) or xp_awarded == 0,
                "xp_awarded": xp_awarded,
                "user": payload,
                "checkin": payload["checkin"],
            }
        )

    def _api_login(self):
        data = self._json_body()
        username = str(data.get("username") or "").strip().lower()
        password = str(data.get("password") or "")
        if not username or not password:
            raise ApiError(400, "请输入用户名和密码")
        # 反向代理后可能共享来源 IP，因此同时按账号和来源地址限速。
        if not allow_rate("login-ip:" + self._client_key(), 120, 600):
            raise ApiError(429, "登录尝试过多，请十分钟后再试")
        if not allow_rate("login-user:" + username[:40], 15, 600):
            raise ApiError(429, "这个账号尝试登录次数过多，请十分钟后再试")
        user = self.db.execute("SELECT * FROM users WHERE username=?", (username,)).fetchone()
        if not user or not verify_password(password, user["password_hash"]):
            time.sleep(0.35)
            raise ApiError(401, "用户名或密码不正确")
        if user["banned"]:
            raise ApiError(403, "这个账号已被停用，请联系吧主")
        token = secrets.token_urlsafe(32)
        token_hash = hashlib.sha256(token.encode()).hexdigest()
        csrf = secrets.token_urlsafe(24)
        now = utc_now()
        expires = now + timedelta(days=SESSION_DAYS)
        user_agent = clean_control(self.headers.get("User-Agent", ""))[:400]
        self.db.execute("DELETE FROM sessions WHERE expires_at<=?", (iso(now),))
        self.db.execute(
            "INSERT INTO sessions(token_hash, user_id, csrf, user_agent, ip, created_at, "
            "last_seen_at, expires_at) VALUES (?,?,?,?,?,?,?,?)",
            (
                token_hash,
                user["id"],
                csrf,
                user_agent,
                self._client_key()[:64],
                iso(now),
                iso(now),
                iso(expires),
            ),
        )
        self.db.execute(
            "UPDATE users SET last_login_at=? WHERE id=?", (iso(now), user["id"])
        )
        self.db.commit()
        cookie = "{}={}; Path=/; HttpOnly; SameSite=Lax; Max-Age={}".format(
            COOKIE_NAME, token, SESSION_DAYS * 24 * 3600
        )
        if SECURE_COOKIE:
            cookie += "; Secure"
        self._send_json(
            {
                "user": self._me_payload(user),
                "csrf": csrf,
                "social": self._social_summary(user["id"]),
                "remarks": self._remarks_map(user["id"]),
            },
            cookies_=[cookie],
        )

    def _api_remote_link(self):
        info = self._auth()
        kind = str((self.query.get("kind") or ["pc"])[0]).strip().lower()
        if kind not in ("pc", "server"):
            raise ApiError(400, "未知的远程桌面")
        if kind == "pc" and info["user"]["role"] != "admin":
            raise ApiError(403, "只有吧主能打开这台电脑")
        if kind == "server" and info["user"]["role"] not in ("admin", "moderator"):
            raise ApiError(403, "需要吧务权限")
        now = time.time()
        for key, value in list(REMOTE_LOGIN_TOKENS.items()):
            if value[2] <= now:
                REMOTE_LOGIN_TOKENS.pop(key, None)
        token = secrets.token_urlsafe(24)
        REMOTE_LOGIN_TOKENS[token] = (info["user"]["id"], kind, now + 120)
        url = f"{DIRECT_BASE}/api/remote-login?t={token}&kind={kind}"
        accepts_html = "text/html" in (self.headers.get("Accept") or "").lower()
        if accepts_html and self.method == "GET":
            self.send_response(302)
            self._common_headers(csp=False)
            self.send_header("Cache-Control", "no-store")
            self.send_header("Location", url)
            self.send_header("Content-Length", "0")
            self.end_headers()
            self._response_sent = True
            return
        self._send_json({"ok": True, "url": url, "expires": 120})

    def _api_remote_login(self):
        token = str((self.query.get("t") or [""])[0]).strip()
        kind = str((self.query.get("kind") or ["pc"])[0]).strip().lower()
        item = REMOTE_LOGIN_TOKENS.pop(token, None)
        if not item or item[0] is None or item[2] <= time.time() or item[1] != kind:
            raise ApiError(403, "远程桌面登录已过期，请返回论坛重新打开")
        user = self.db.execute("SELECT * FROM users WHERE id=?", (item[0],)).fetchone()
        if not user or user["banned"]:
            raise ApiError(403, "账号不可用")
        if kind == "pc" and user["role"] != "admin":
            raise ApiError(403, "只有吧主能打开这台电脑")
        if kind == "server" and user["role"] not in ("admin", "moderator"):
            raise ApiError(403, "需要吧务权限")
        session_token = secrets.token_urlsafe(32)
        token_hash = hashlib.sha256(session_token.encode()).hexdigest()
        csrf = secrets.token_urlsafe(24)
        now = datetime.now(timezone.utc)
        expires = now + timedelta(days=SESSION_DAYS)
        self.db.execute("DELETE FROM sessions WHERE expires_at<=?", (iso(now),))
        self.db.execute(
            "INSERT INTO sessions(token_hash, user_id, csrf, user_agent, ip, created_at, "
            "last_seen_at, expires_at) VALUES (?,?,?,?,?,?,?,?)",
            (
                token_hash,
                user["id"],
                csrf,
                clean_control(self.headers.get("User-Agent", ""))[:400],
                self._client_key()[:64],
                iso(now),
                iso(now),
                iso(expires),
            ),
        )
        self.db.commit()
        cookie = "{}={}; Path=/; HttpOnly; SameSite=Lax; Max-Age={}".format(
            COOKIE_NAME, session_token, SESSION_DAYS * 24 * 3600
        )
        if SECURE_COOKIE:
            cookie += "; Secure"
        if kind == "pc":
            target = f"{DIRECT_BASE}/static/novnc-http/remote.html"
        else:
            target = (
                f"{DIRECT_BASE}/static/novnc-http/vnc-http.html"
                "?autoconnect=1&resize=scale&quality=3&compression=9&reconnect=1&v=20261213-39"
            )
        self.send_response(302)
        self._common_headers(csp=False)
        self.send_header("Cache-Control", "no-store")
        self.send_header("Location", target)
        self.send_header("Set-Cookie", cookie)
        self.send_header("Content-Length", "0")
        self.end_headers()
        self._response_sent = True

    def _api_logout(self):
        info = self._mutation_auth()
        self._cloud_auth_clear(info)
        self.db.execute("DELETE FROM sessions WHERE token_hash=?", (info["token_hash"],))
        self.db.commit()
        cookie = "{}={}; Path=/; HttpOnly; SameSite=Lax; Max-Age=0".format(COOKIE_NAME, "")
        self._send_json({"ok": True}, cookies_=[cookie])

    def _api_posts(self):
        try:
            page = max(1, int(self.query.get("page", ["1"])[0]))
        except ValueError:
            page = 1
        try:
            limit = min(30, max(1, int(self.query.get("limit", ["10"])[0])))
        except ValueError:
            limit = 10
        sort = self.query.get("sort", ["active"])[0]
        if sort not in ("active", "new", "hot"):
            sort = "active"
        board_slug = self.query.get("board", [""])[0].strip()
        keyword = self.query.get("q", [""])[0].strip()[:60]
        featured_only = self.query.get("featured", [""])[0] == "1"

        info = self._session()
        current_user = info["user"] if info else None
        where = ["p.deleted=0"]
        params = []
        if not current_user:
            where.append("p.is_private=0")
        elif current_user["role"] != "admin":
            # 仅自己可见：作者本人和吧主可见，其他吧友的列表 / 搜索不显示。
            where.append("(p.is_private=0 OR p.user_id=?)")
            params.append(current_user["id"])
        if featured_only:
            where.append("p.featured=1")
        if board_slug:
            where.append("b.slug=?")
            params.append(board_slug)
        if keyword:
            escaped = keyword.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")
            like = "%" + escaped + "%"
            where.append("(p.title LIKE ? ESCAPE '\\' OR p.body LIKE ? ESCAPE '\\')")
            params.extend([like, like])
        where_sql = " AND ".join(where)
        total = self.db.execute(
            "SELECT COUNT(*) FROM posts p JOIN boards b ON b.id=p.board_id WHERE " + where_sql,
            params,
        ).fetchone()[0]

        if sort == "new":
            order = "p.created_at DESC, p.id DESC"
        elif sort == "hot":
            order = "(like_count * 4 + reply_count * 3 + p.views / 20) DESC, p.id DESC"
        else:
            order = "COALESCE(p.last_reply_at, p.created_at) DESC, p.id DESC"

        sql = """
        SELECT p.*, b.slug AS board_slug, b.name AS board_name,
               u.id AS author_id, u.username AS author_username, u.display_name AS author_display_name,
               u.bio AS author_bio, u.avatar_url AS author_avatar_url, u.role AS author_role,
               u.created_at AS author_created_at, u.experience AS author_experience,
               u.signature AS author_signature,
               u.signature_color AS author_signature_color,
               u.custom_title AS author_custom_title,
               (SELECT COUNT(*) FROM posts p2 WHERE p2.user_id=u.id AND p2.deleted=0 AND p2.is_private=0) +
               (SELECT COUNT(*) FROM replies r2 JOIN posts p4 ON p4.id=r2.post_id
                  WHERE r2.user_id=u.id AND r2.deleted=0 AND p4.deleted=0 AND p4.is_private=0) AS author_activity,
               (SELECT COUNT(*) FROM replies r WHERE r.post_id=p.id AND r.deleted=0) AS reply_count,
               (SELECT COUNT(*) FROM post_likes l WHERE l.post_id=p.id) AS like_count,
               (SELECT COUNT(*) FROM favorites f WHERE f.post_id=p.id) AS favorite_count,
               (SELECT u3.display_name FROM replies r3 JOIN users u3 ON u3.id=r3.user_id
                  WHERE r3.post_id=p.id AND r3.deleted=0 ORDER BY r3.id DESC LIMIT 1) AS last_replier
        FROM posts p
        JOIN boards b ON b.id=p.board_id
        JOIN users u ON u.id=p.user_id
        WHERE %s
        ORDER BY p.pinned DESC, %s
        LIMIT ? OFFSET ?
        """ % (where_sql, order)
        rows = self.db.execute(sql, params + [limit, (page - 1) * limit]).fetchall()
        collaborator_post_ids = set()
        if current_user:
            collaborator_post_ids = {
                r["post_id"]
                for r in self.db.execute(
                    "SELECT post_id FROM post_collaborators WHERE user_id=?",
                    (current_user["id"],),
                ).fetchall()
            }
        posts = []
        for row in rows:
            item = self._post_payload(row)
            if current_user:
                item["can_edit"] = (
                    current_user["role"] == "admin"
                    or current_user["id"] == row["user_id"]
                    or row["id"] in collaborator_post_ids
                )
                item["can_moderate"] = self._is_staff(current_user)
            posts.append(item)
        pages = max(1, (total + limit - 1) // limit)
        self._send_json(
            {
                "posts": posts,
                "total": total,
                "page": page,
                "pages": pages,
                "sort": sort,
                "query": keyword,
                "board": board_slug,
            }
        )

    def _load_post_row(self, post_id, include_deleted=False):
        where = "p.id=?" if include_deleted else "p.id=? AND p.deleted=0"
        row = self.db.execute(
            "SELECT p.*, b.slug AS board_slug, b.name AS board_name, "
            "u.username, u.banned AS author_banned FROM posts p "
            "JOIN boards b ON b.id=p.board_id JOIN users u ON u.id=p.user_id WHERE " + where,
            (post_id,),
        ).fetchone()
        if not row:
            raise ApiError(404, "帖子不存在或已被删除")
        if row["is_private"]:
            # 仅自己可见：只有作者本人和吧主可以访问，其他吧友与小吧主都按不存在处理。
            info = self._session()
            viewer = info["user"] if info else None
            if not viewer or (viewer["id"] != row["user_id"] and viewer["role"] != "admin"):
                raise ApiError(404, "帖子不存在或已被删除")
        return row

    def _api_post_detail(self, post_id):
        row = self._load_post_row(post_id)
        info = self._session()
        user_id = info["user"]["id"] if info else None
        self.db.execute("UPDATE posts SET views=views+1 WHERE id=?", (post_id,))
        self.db.commit()

        author = self.db.execute(
            "SELECT u.*, "
            "(SELECT COUNT(*) FROM posts p WHERE p.user_id=u.id AND p.deleted=0 AND p.is_private=0) + "
            "(SELECT COUNT(*) FROM replies r JOIN posts pr ON pr.id=r.post_id "
            " WHERE r.user_id=u.id AND r.deleted=0 AND pr.deleted=0 AND pr.is_private=0) AS activity "
            "FROM users u WHERE u.id=?",
            (row["user_id"],),
        ).fetchone()
        like_count = self.db.execute(
            "SELECT COUNT(*) FROM post_likes WHERE post_id=?", (post_id,)
        ).fetchone()[0]
        favorite_count = self.db.execute(
            "SELECT COUNT(*) FROM favorites WHERE post_id=?", (post_id,)
        ).fetchone()[0]
        reply_count = self.db.execute(
            "SELECT COUNT(*) FROM replies WHERE post_id=? AND deleted=0", (post_id,)
        ).fetchone()[0]
        payload = dict(row)
        payload.update(
            {
                "author_id": author["id"],
                "author_username": author["username"],
                "author_display_name": author["display_name"],
                "author_bio": author["bio"],
                "author_avatar_url": author["avatar_url"],
                "author_role": author["role"],
                "author_created_at": author["created_at"],
                "author_activity": author["activity"],
                "author_experience": author["experience"],
                "author_signature": author["signature"],
                "reply_count": reply_count,
                "like_count": like_count,
                "favorite_count": favorite_count,
                "liked": bool(user_id and self.db.execute(
                    "SELECT 1 FROM post_likes WHERE post_id=? AND user_id=?", (post_id, user_id)
                ).fetchone()),
                "favorited": bool(user_id and self.db.execute(
                    "SELECT 1 FROM favorites WHERE post_id=? AND user_id=?", (post_id, user_id)
                ).fetchone()),
            }
        )
        post = {
            "id": payload["id"],
            "title": payload["title"],
            "body": payload["body"],
            "excerpt": excerpt(payload["body"]),
            "has_image": has_image(payload["body"]),
            "cover": first_image(payload["body"]),
            "board": {"slug": payload["board_slug"], "name": payload["board_name"]},
            "author": {
                "id": author["id"],
                "username": author["username"],
                "display_name": author["display_name"],
                "bio": author["bio"],
                "avatar_url": author["avatar_url"],
                "role": author["role"],
                "created_at": author["created_at"],
                "level": level_for(author["experience"]),
                "experience": author["experience"],
                "signature": author["signature"],
                "signature_color": author["signature_color"],
                "custom_title": author["custom_title"],
            },
            "created_at": payload["created_at"],
            "updated_at": payload["updated_at"],
            "last_reply_at": payload["last_reply_at"],
            "pinned": bool(payload["pinned"]),
            "featured": bool(payload["featured"]),
            "locked": bool(payload["locked"]),
            "is_private": bool(payload.get("is_private")),
            "views": payload["views"] + 1,
            "reply_count": reply_count,
            "like_count": like_count,
            "favorite_count": favorite_count,
            "liked": payload["liked"],
            "favorited": payload["favorited"],
            "can_edit": bool(
                info
                and (
                    info["user"]["role"] == "admin"
                    or info["user"]["id"] == payload["user_id"]
                    or self._is_collaborator(post_id, info["user"]["id"])
                )
            ),
            "can_moderate": bool(info and self._is_staff(info["user"])),
            "collaborators": [
                {
                    "id": c["id"],
                    "username": c["username"],
                    "display_name": c["display_name"],
                    "avatar_url": c["avatar_url"],
                }
                for c in self.db.execute(
                    "SELECT u.id, u.username, u.display_name, u.avatar_url "
                    "FROM post_collaborators pc JOIN users u ON u.id=pc.user_id "
                    "WHERE pc.post_id=? ORDER BY pc.created_at ASC, u.id ASC",
                    (post_id,),
                ).fetchall()
            ],
        }

        reply_rows = self.db.execute(
            "SELECT r.*, u.username, u.display_name, u.avatar_url, u.bio, u.role, "
            "u.created_at AS user_created_at, u.experience, u.signature, u.signature_color, u.custom_title, "
            "(SELECT COUNT(*) FROM posts p2 WHERE p2.user_id=u.id AND p2.deleted=0 AND p2.is_private=0) + "
            "(SELECT COUNT(*) FROM replies r2 JOIN posts p4 ON p4.id=r2.post_id WHERE r2.user_id=u.id AND r2.deleted=0 AND p4.deleted=0 AND p4.is_private=0) AS activity, "
            "(SELECT COUNT(*) FROM reply_likes rl WHERE rl.reply_id=r.id) AS like_count, "
            "EXISTS(SELECT 1 FROM reply_likes rl WHERE rl.reply_id=r.id AND rl.user_id=?) AS liked "
            "FROM replies r JOIN users u ON u.id=r.user_id "
            "WHERE r.post_id=? AND r.deleted=0 ORDER BY r.id ASC",
            (user_id or 0, post_id),
        ).fetchall()
        replies = []
        top_floor = 2
        for reply in reply_rows:
            parent_id = reply["parent_id"]
            floor = None
            if parent_id is None:
                floor = top_floor
                top_floor += 1
            replies.append(
                {
                    "id": reply["id"],
                    "parent_id": parent_id,
                    "floor": floor,
                    "like_count": reply["like_count"],
                    "liked": bool(reply["liked"]),
                    "body": reply["body"],
                    "created_at": reply["created_at"],
                    "updated_at": reply["updated_at"],
                    "author": {
                        "id": reply["user_id"],
                        "username": reply["username"],
                        "display_name": reply["display_name"],
                        "avatar_url": reply["avatar_url"],
                        "bio": reply["bio"],
                        "role": reply["role"],
                        "created_at": reply["user_created_at"],
                        "level": level_for(reply["experience"]),
                        "experience": reply["experience"],
                        "signature": reply["signature"],
                        "signature_color": reply["signature_color"],
                        "custom_title": reply["custom_title"],
                    },
                    "can_edit": bool(
                        info and (
                            info["user"]["role"] == "admin" or info["user"]["id"] == reply["user_id"]
                        )
                    ),
                    "can_delete": bool(
                        info and (
                            self._is_staff(info["user"]) or info["user"]["id"] == reply["user_id"]
                        )
                    ),
                }
            )
        post["activity"] = self._post_activity(post_id)
        self._send_json({"post": post, "replies": replies})

    def _collaborator_rows(self, post_id):
        return self.db.execute(
            "SELECT u.id, u.username, u.display_name, u.avatar_url "
            "FROM post_collaborators pc JOIN users u ON u.id=pc.user_id "
            "WHERE pc.post_id=? ORDER BY pc.created_at ASC, u.id ASC",
            (post_id,),
        ).fetchall()

    def _collaborator_payload(self, post_id, info):
        post = self._load_post_row(post_id)
        can_manage = bool(info and info["user"]["id"] == post["user_id"])
        return {
            "collaborators": [
                {
                    "id": row["id"],
                    "username": row["username"],
                    "display_name": row["display_name"],
                    "avatar_url": row["avatar_url"],
                }
                for row in self._collaborator_rows(post_id)
            ],
            "can_manage": can_manage,
        }

    def _api_post_collaborators(self, post_id):
        info = self._session()
        self._send_json(self._collaborator_payload(post_id, info))

    def _api_add_collaborator(self, post_id):
        info = self._mutation_auth()
        post = self._load_post_row(post_id)
        if info["user"]["id"] != post["user_id"]:
            raise ApiError(403, "只有发布者可以添加协作者")
        if post["is_private"]:
            raise ApiError(400, "仅自己可见的帖子不能添加协作者")
        data = self._json_body()
        username = str(data.get("username") or "").strip().lower()
        target = self._find_user(username)
        if not target:
            raise ApiError(404, "吧友不存在")
        if target["id"] == post["user_id"]:
            raise ApiError(400, "发布者不需要添加自己")
        count = self.db.execute(
            "SELECT COUNT(*) FROM post_collaborators WHERE post_id=?", (post_id,)
        ).fetchone()[0]
        if count >= 20:
            raise ApiError(400, "一个帖子最多添加 20 位协作者")
        try:
            self.db.execute(
                "INSERT INTO post_collaborators(post_id, user_id, created_at) VALUES (?,?,?)",
                (post_id, target["id"], iso(utc_now())),
            )
            self.db.commit()
        except sqlite3.IntegrityError:
            raise ApiError(409, "这个吧友已经是协作者")
        self._send_json(self._collaborator_payload(post_id, info), 201)

    def _api_remove_collaborator(self, post_id, user_id):
        info = self._mutation_auth()
        post = self._load_post_row(post_id)
        if info["user"]["id"] != post["user_id"]:
            raise ApiError(403, "只有发布者可以删除协作者")
        cur = self.db.execute(
            "DELETE FROM post_collaborators WHERE post_id=? AND user_id=?",
            (post_id, user_id),
        )
        if cur.rowcount == 0:
            raise ApiError(404, "协作者不存在")
        self.db.commit()
        self._send_json(self._collaborator_payload(post_id, info))

    def _draft_payload(self, row):
        return {
            "id": row["id"],
            "post_id": row["post_id"],
            "title": row["title"],
            "body": row["body"],
            "board_slug": row["board_slug"],
            "is_private": bool(row["is_private"]),
            "created_at": row["created_at"],
            "updated_at": row["updated_at"],
        }

    def _api_drafts(self):
        info = self._auth()
        rows = self.db.execute(
            "SELECT * FROM post_drafts WHERE user_id=? ORDER BY updated_at DESC, id DESC",
            (info["user"]["id"],),
        ).fetchall()
        self._send_json({"drafts": [self._draft_payload(row) for row in rows]})

    def _api_save_draft(self):
        info = self._mutation_auth()
        data = self._json_body()
        title = re.sub(r"\s+", " ", clean_control(str(data.get("title") or ""))).strip()
        body = clean_control(str(data.get("body") or "")).strip()
        if not title and not body:
            raise ApiError(400, "草稿标题和正文不能都为空")
        if len(title) > 80:
            raise ApiError(400, "标题最多 80 个字")
        if len(body) > 50000:
            raise ApiError(400, "正文最多 50000 个字符")
        board_slug = str(data.get("board") or "").strip()
        is_private = 1 if (data.get("private") or data.get("is_private")) else 0
        if board_slug:
            board = self.db.execute(
                "SELECT 1 FROM boards WHERE slug=?", (board_slug,)
            ).fetchone()
            if not board:
                raise ApiError(400, "分区不存在")
        post_id = data.get("post_id")
        if post_id in (None, "", 0, "0"):
            post_id = None
        else:
            try:
                post_id = int(post_id)
            except (TypeError, ValueError):
                raise ApiError(400, "帖子参数不正确")
            post = self._load_post_row(post_id)
            if not self._can_edit_post(post, info["user"]):
                raise ApiError(403, "没有编辑这个帖子的权限")
        raw_id = data.get("id")
        draft_id = None
        if raw_id not in (None, "", 0, "0"):
            try:
                draft_id = int(raw_id)
            except (TypeError, ValueError):
                raise ApiError(400, "草稿参数不正确")
            existing = self.db.execute(
                "SELECT * FROM post_drafts WHERE id=? AND user_id=?",
                (draft_id, info["user"]["id"]),
            ).fetchone()
            if not existing:
                raise ApiError(404, "草稿不存在")
        else:
            count = self.db.execute(
                "SELECT COUNT(*) FROM post_drafts WHERE user_id=?", (info["user"]["id"],)
            ).fetchone()[0]
            if count >= 40:
                raise ApiError(400, "草稿最多保留 40 篇，请先删除旧草稿")
        now = iso(utc_now())
        if draft_id:
            self.db.execute(
                "UPDATE post_drafts SET post_id=?, title=?, body=?, board_slug=?, is_private=?, updated_at=? "
                "WHERE id=? AND user_id=?",
                (post_id, title, body, board_slug, is_private, now, draft_id, info["user"]["id"]),
            )
        else:
            cur = self.db.execute(
                "INSERT INTO post_drafts(user_id, post_id, title, body, board_slug, is_private, created_at, updated_at) "
                "VALUES (?,?,?,?,?,?,?,?)",
                (info["user"]["id"], post_id, title, body, board_slug, is_private, now, now),
            )
            draft_id = cur.lastrowid
        self.db.commit()
        row = self.db.execute(
            "SELECT * FROM post_drafts WHERE id=? AND user_id=?",
            (draft_id, info["user"]["id"]),
        ).fetchone()
        self._send_json({"ok": True, "draft": self._draft_payload(row)}, 201)

    def _api_delete_draft(self, draft_id):
        info = self._mutation_auth()
        cur = self.db.execute(
            "DELETE FROM post_drafts WHERE id=? AND user_id=?",
            (draft_id, info["user"]["id"]),
        )
        if cur.rowcount == 0:
            raise ApiError(404, "草稿不存在")
        self.db.commit()
        self._send_json({"ok": True})

    def _api_create_post(self):
        info = self._mutation_auth()
        user = info["user"]
        if user["banned"]:
            raise ApiError(403, "账号已被停用")
        self._check_rate_or_raise("post:" + str(user["id"]), 12, 600, "发帖太频繁了，休息一下再发吧")
        data = self._json_body()
        title = re.sub(
            r"\s+", " ", decode_emoji_entities(clean_control(str(data.get("title") or "")))
        ).strip()
        body = decode_emoji_entities(clean_control(str(data.get("body") or ""))).strip()
        is_private = 1 if (data.get("private") or data.get("is_private")) else 0
        board_slug = str(data.get("board") or "").strip()
        if len(title) < 2:
            raise ApiError(400, "标题至少需要 2 个字")
        if len(title) > 80:
            raise ApiError(400, "标题最多 80 个字")
        if not body:
            raise ApiError(400, "正文不能为空")
        if len(body) > 50000:
            raise ApiError(400, "正文最多 50000 个字符")
        board = self.db.execute("SELECT * FROM boards WHERE slug=?", (board_slug,)).fetchone()
        if not board:
            raise ApiError(400, "请选择一个有效的分区")
        now = iso(utc_now())
        cur = self.db.execute(
            "INSERT INTO posts(board_id, user_id, title, body, created_at, last_reply_at, is_private) "
            "VALUES (?,?,?,?,?,?,?)",
            (board["id"], user["id"], title, body, now, now, is_private),
        )
        post_id = cur.lastrowid
        xp_awarded, xp_today, _award_day = self._award_content_xp(
            user["id"], "post", POST_XP, once_per_day=True
        )
        fresh = self.db.execute("SELECT * FROM users WHERE id=?", (user["id"],)).fetchone()
        self.db.commit()
        self._send_json(
            {
                "id": post_id,
                "is_private": bool(is_private),
                "xp_awarded": xp_awarded,
                "xp_today": xp_today,
                "xp_daily_cap": DAILY_XP_CAP,
                "xp_capped": xp_awarded < POST_XP,
                "user": self._me_payload(fresh),
            },
            201,
        )

    def _api_update_post(self, post_id):
        info = self._mutation_auth()
        row = self._load_post_row(post_id, include_deleted=True)
        is_admin = info["user"]["role"] == "admin"
        is_owner = info["user"]["id"] == row["user_id"]
        is_collaborator = self._is_collaborator(post_id, info["user"]["id"])
        is_staff = self._is_staff(info["user"])
        can_edit_content = is_admin or is_owner or is_collaborator
        if not (can_edit_content or is_staff):
            raise ApiError(403, "只能编辑自己的帖子")
        if row["deleted"]:
            raise ApiError(404, "帖子不存在或已被删除")
        data = self._json_body()
        updates = {}

        if "title" in data or "body" in data or "board" in data:
            if not can_edit_content:
                raise ApiError(403, "小吧主不能编辑他人发布的内容")
            if can_edit_content:
                title = row["title"]
                body = row["body"]
                board_id = row["board_id"]
                if "title" in data:
                    title = re.sub(
                        r"\s+", " ", decode_emoji_entities(clean_control(str(data.get("title") or "")))
                    ).strip()
                    if len(title) < 2 or len(title) > 80:
                        raise ApiError(400, "标题需要 2 到 80 个字")
                if "body" in data:
                    body = decode_emoji_entities(clean_control(str(data.get("body") or ""))).strip()
                    if not body or len(body) > 50000:
                        raise ApiError(400, "正文不能为空，且最多 50000 个字符")
                if "board" in data:
                    board = self.db.execute(
                        "SELECT * FROM boards WHERE slug=?", (str(data.get("board") or ""),)
                    ).fetchone()
                    if not board:
                        raise ApiError(400, "分区不存在")
                    board_id = board["id"]
                updates.update({"title": title, "body": body, "board_id": board_id})

        admin_fields = ("pinned", "featured", "locked")
        for field in admin_fields:
            if field in data:
                if not is_staff:
                    raise ApiError(403, "只有吧主或小吧主可以执行这个操作")
                updates[field] = 1 if data.get(field) else 0

        if "private" in data or "is_private" in data:
            raw_private = data.get("private") if "private" in data else data.get("is_private")
            new_private = 1 if raw_private else 0
            if new_private != row["is_private"]:
                if not is_owner:
                    raise ApiError(403, "只有发布者可以修改可见范围")
                updates["is_private"] = new_private
                if new_private:
                    # 仅自己可见后，协作者将无法再访问这篇帖子。
                    self.db.execute(
                        "DELETE FROM post_collaborators WHERE post_id=?", (post_id,)
                    )

        if not updates:
            raise ApiError(400, "没有需要修改的内容")
        updates["updated_at"] = iso(utc_now())
        assignments = ", ".join("{} = ?".format(key) for key in updates)
        self.db.execute(
            "UPDATE posts SET " + assignments + " WHERE id=?",
            list(updates.values()) + [post_id],
        )
        self.db.commit()
        self._send_json({"ok": True, "is_private": bool(updates.get("is_private", row["is_private"]))})

    def _api_delete_post(self, post_id):
        info = self._mutation_auth()
        row = self._load_post_row(post_id)
        if not (self._is_staff(info["user"]) or info["user"]["id"] == row["user_id"]):
            raise ApiError(403, "只能删除自己的帖子")
        self.db.execute("UPDATE posts SET deleted=1 WHERE id=?", (post_id,))
        self.db.commit()
        self._send_json({"ok": True})

    def _award_content_xp(self, user_id, source, amount, once_per_day=False):
        day = datetime.now().date().isoformat()
        rows = self.db.execute(
            "SELECT source, COALESCE(SUM(amount), 0) AS total FROM xp_awards "
            "WHERE user_id=? AND award_day=? AND source IN ('post', 'reply') "
            "GROUP BY source",
            (user_id, day),
        ).fetchall()
        totals = {row["source"]: int(row["total"] or 0) for row in rows}
        earned = sum(totals.values())
        if once_per_day and totals.get(source, 0) > 0:
            return 0, earned, day
        remaining = max(0, DAILY_XP_CAP - earned)
        awarded = min(amount, remaining)
        if awarded > 0:
            self.db.execute(
                "UPDATE users SET experience=experience+? WHERE id=?",
                (awarded, user_id),
            )
            self.db.execute(
                "INSERT INTO xp_awards(user_id, award_day, source, amount, created_at) "
                "VALUES (?,?,?,?,?)",
                (user_id, day, source, awarded, iso(utc_now())),
            )
        return awarded, earned + awarded, day

    def _api_create_reply(self, post_id):
        info = self._mutation_auth()
        post = self._load_post_row(post_id)
        if post["locked"]:
            raise ApiError(423, "帖子已被锁定，暂时不能回复")
        self._check_rate_or_raise(
            "reply:" + str(info["user"]["id"]), 30, 600, "回复太频繁了，休息一下再来吧"
        )
        data = self._json_body()
        body = decode_emoji_entities(clean_control(str(data.get("body") or ""))).strip()
        if not body:
            raise ApiError(400, "回复内容不能为空")
        if len(body) > 10000:
            raise ApiError(400, "回复最多 10000 个字符")

        parent_id = None
        reply_to = None
        raw_parent = data.get("parent_id")
        if raw_parent not in (None, "", 0, "0"):
            try:
                requested_parent = int(raw_parent)
            except (TypeError, ValueError):
                raise ApiError(400, "回复目标不正确")
            reply_to = self.db.execute(
                "SELECT * FROM replies WHERE id=? AND post_id=? AND deleted=0",
                (requested_parent, post_id),
            ).fetchone()
            if not reply_to:
                raise ApiError(404, "要回复的评论不存在")
            # 只保留一层楼中楼：回复子评论时仍挂到该子评论所属的主楼下面。
            parent_id = reply_to["parent_id"] or reply_to["id"]

        now = iso(utc_now())
        cur = self.db.execute(
            "INSERT INTO replies(post_id, user_id, parent_id, body, created_at) VALUES (?,?,?,?,?)",
            (post_id, info["user"]["id"], parent_id, body, now),
        )
        reply_id = cur.lastrowid
        self.db.execute("UPDATE posts SET last_reply_at=? WHERE id=?", (now, post_id))
        xp_awarded, xp_today, _award_day = self._award_content_xp(
            info["user"]["id"], "reply", REPLY_XP
        )

        # 通知优先级：楼主 > 被回复的人 > 点赞/收藏过本帖的人。
        actor_id = info["user"]["id"]
        entries = [(post["user_id"], "post_reply")]
        if reply_to:
            entries.append((reply_to["user_id"], "comment_reply"))
        watchers = self.db.execute(
            "SELECT user_id FROM post_likes WHERE post_id=? "
            "UNION SELECT user_id FROM favorites WHERE post_id=?",
            (post_id, post_id),
        ).fetchall()
        entries.extend((row["user_id"], "watched_reply") for row in watchers)
        self._create_notifications(entries, actor_id, post_id, reply_id)

        floor = None
        if parent_id is None:
            top_count = self.db.execute(
                "SELECT COUNT(*) FROM replies WHERE post_id=? AND parent_id IS NULL AND deleted=0",
                (post_id,),
            ).fetchone()[0]
            floor = top_count + 1

        fresh = self.db.execute(
            "SELECT * FROM users WHERE id=?", (info["user"]["id"],)
        ).fetchone()
        self.db.commit()
        self._send_json(
            {
                "id": reply_id,
                "parent_id": parent_id,
                "floor": floor,
                "like_count": 0,
                "liked": False,
                "xp_awarded": xp_awarded,
                "xp_today": xp_today,
                "xp_daily_cap": DAILY_XP_CAP,
                "xp_capped": xp_awarded < REPLY_XP,
                "user": self._me_payload(fresh),
            },
            201,
        )

    def _api_update_reply(self, reply_id):
        info = self._mutation_auth()
        reply = self.db.execute(
            "SELECT r.*, p.deleted AS post_deleted, p.is_private AS post_is_private, "
            "p.user_id AS post_user_id FROM replies r JOIN posts p ON p.id=r.post_id "
            "WHERE r.id=? AND r.deleted=0",
            (reply_id,),
        ).fetchone()
        if (
            not reply
            or reply["post_deleted"]
            or (reply["post_is_private"] and info["user"]["id"] != reply["post_user_id"])
        ):
            raise ApiError(404, "回复不存在")
        if info["user"]["role"] != "admin" and info["user"]["id"] != reply["user_id"]:
            raise ApiError(403, "只能编辑自己的回复")
        data = self._json_body()
        body = decode_emoji_entities(clean_control(str(data.get("body") or ""))).strip()
        if not body:
            raise ApiError(400, "回复内容不能为空")
        if len(body) > 10000:
            raise ApiError(400, "回复最多 10000 个字符")
        self.db.execute(
            "UPDATE replies SET body=?, updated_at=? WHERE id=?",
            (body, iso(utc_now()), reply_id),
        )
        self.db.commit()
        self._send_json({"ok": True})

    def _api_delete_reply(self, reply_id):
        info = self._mutation_auth()
        reply = self.db.execute(
            "SELECT r.*, p.deleted AS post_deleted, p.is_private AS post_is_private, "
            "p.user_id AS post_user_id FROM replies r JOIN posts p ON p.id=r.post_id "
            "WHERE r.id=? AND r.deleted=0",
            (reply_id,),
        ).fetchone()
        if (
            not reply
            or reply["post_deleted"]
            or (reply["post_is_private"] and info["user"]["id"] != reply["post_user_id"])
        ):
            raise ApiError(404, "回复不存在")
        if not (self._is_staff(info["user"]) or info["user"]["id"] == reply["user_id"]):
            raise ApiError(403, "只能删除自己的回复")
        if reply["parent_id"] is None:
            child_count = self.db.execute(
                "SELECT COUNT(*) FROM replies WHERE parent_id=? AND deleted=0",
                (reply_id,),
            ).fetchone()[0]
            self.db.execute(
                "UPDATE replies SET deleted=1 WHERE id=? OR parent_id=?", (reply_id, reply_id)
            )
            removed = 1 + child_count
        else:
            self.db.execute("UPDATE replies SET deleted=1 WHERE id=?", (reply_id,))
            removed = 1
        self.db.commit()
        self._send_json({"ok": True, "removed": removed})

    def _api_toggle_like(self, post_id):
        info = self._mutation_auth()
        post = self._load_post_row(post_id)
        exists = self.db.execute(
            "SELECT 1 FROM post_likes WHERE post_id=? AND user_id=?",
            (post_id, info["user"]["id"]),
        ).fetchone()
        if exists:
            self.db.execute(
                "DELETE FROM post_likes WHERE post_id=? AND user_id=?",
                (post_id, info["user"]["id"]),
            )
            liked = False
        else:
            self.db.execute(
                "INSERT INTO post_likes(post_id, user_id, created_at) VALUES (?,?,?)",
                (post_id, info["user"]["id"], iso(utc_now())),
            )
            liked = True
            self._create_notifications(
                [(post["user_id"], "post_like")], info["user"]["id"], post_id, None
            )
        self.db.commit()
        count = self.db.execute(
            "SELECT COUNT(*) FROM post_likes WHERE post_id=?", (post_id,)
        ).fetchone()[0]
        self._send_json({"liked": liked, "like_count": count})

    def _api_toggle_favorite(self, post_id):
        info = self._mutation_auth()
        self._load_post_row(post_id)
        exists = self.db.execute(
            "SELECT 1 FROM favorites WHERE post_id=? AND user_id=?",
            (post_id, info["user"]["id"]),
        ).fetchone()
        if exists:
            self.db.execute(
                "DELETE FROM favorites WHERE post_id=? AND user_id=?",
                (post_id, info["user"]["id"]),
            )
            favorited = False
        else:
            self.db.execute(
                "INSERT INTO favorites(post_id, user_id, created_at) VALUES (?,?,?)",
                (post_id, info["user"]["id"], iso(utc_now())),
            )
            favorited = True
        self.db.commit()
        count = self.db.execute(
            "SELECT COUNT(*) FROM favorites WHERE post_id=?", (post_id,)
        ).fetchone()[0]
        self._send_json({"favorited": favorited, "favorite_count": count})

    def _api_toggle_reply_like(self, reply_id):
        info = self._mutation_auth()
        reply = self.db.execute(
            "SELECT r.*, p.deleted AS post_deleted, p.is_private AS post_is_private, "
            "p.user_id AS post_user_id FROM replies r "
            "JOIN posts p ON p.id=r.post_id WHERE r.id=? AND r.deleted=0",
            (reply_id,),
        ).fetchone()
        if (
            not reply
            or reply["post_deleted"]
            or (reply["post_is_private"] and info["user"]["id"] != reply["post_user_id"])
        ):
            raise ApiError(404, "回复不存在")
        exists = self.db.execute(
            "SELECT 1 FROM reply_likes WHERE reply_id=? AND user_id=?",
            (reply_id, info["user"]["id"]),
        ).fetchone()
        if exists:
            self.db.execute(
                "DELETE FROM reply_likes WHERE reply_id=? AND user_id=?",
                (reply_id, info["user"]["id"]),
            )
            liked = False
        else:
            self.db.execute(
                "INSERT INTO reply_likes(reply_id, user_id, created_at) VALUES (?,?,?)",
                (reply_id, info["user"]["id"], iso(utc_now())),
            )
            liked = True
            self._create_notifications(
                [(reply["user_id"], "reply_like")],
                info["user"]["id"],
                reply["post_id"],
                reply_id,
            )
        self.db.commit()
        count = self.db.execute(
            "SELECT COUNT(*) FROM reply_likes WHERE reply_id=?", (reply_id,)
        ).fetchone()[0]
        self._send_json({"liked": liked, "like_count": count})

    def _api_update_profile(self):
        info = self._mutation_auth()
        data = self._json_body()
        display_name = re.sub(
            r"\s+", " ", clean_control(str(data.get("display_name") or ""))
        ).strip()
        bio = clean_control(str(data.get("bio") or "")).strip()
        signature = re.sub(
            r"\s+", " ", clean_control(str(data.get("signature") or ""))
        ).strip()
        if "signature_color" in data:
            signature_color = str(data.get("signature_color") or "").strip()
        else:
            signature_color = info["user"]["signature_color"] or ""
        avatar_url = str(data.get("avatar_url") or "").strip()
        if not display_name:
            raise ApiError(400, "昵称不能为空")
        if len(display_name) > 20:
            raise ApiError(400, "昵称最多 20 个字")
        if len(bio) > 120:
            raise ApiError(400, "简介最多 120 个字")
        if len(signature) > SIGNATURE_MAX:
            raise ApiError(400, "消息小尾巴最多 {} 个字".format(SIGNATURE_MAX))
        if signature_color and not valid_hex_color(signature_color):
            raise ApiError(400, "小尾巴颜色格式不正确")
        if not valid_image_url(avatar_url):
            raise ApiError(400, "头像地址不合法")
        if avatar_url.startswith("/uploads/"):
            file_name = avatar_url.rsplit("/", 1)[-1]
            if not (UPLOAD_DIR / file_name).is_file():
                raise ApiError(400, "头像文件不存在")
        self.db.execute(
            "UPDATE users SET display_name=?, bio=?, signature=?, signature_color=?, avatar_url=? WHERE id=?",
            (display_name, bio, signature, signature_color, avatar_url, info["user"]["id"]),
        )
        self.db.commit()
        fresh = self.db.execute("SELECT * FROM users WHERE id=?", (info["user"]["id"],)).fetchone()
        self._send_json({"user": self._me_payload(fresh)})

    def _api_update_appearance(self):
        info = self._mutation_auth()
        data = self._json_body()
        topbar = str(data.get("topbar_color") or "").strip()
        background = str(data.get("background_color") or "").strip()
        background_image = str(data.get("background_image") or "").strip()
        if topbar and not valid_hex_color(topbar):
            raise ApiError(400, "顶栏颜色格式不正确")
        if background and not valid_hex_color(background):
            raise ApiError(400, "背景颜色格式不正确")
        if background_image:
            if not background_image.startswith("/uploads/") or not valid_image_url(background_image):
                raise ApiError(400, "背景图片地址不合法")
            file_name = background_image.rsplit("/", 1)[-1]
            if not (UPLOAD_DIR / file_name).is_file():
                raise ApiError(400, "背景图片不存在")
        self.db.execute(
            "UPDATE users SET theme_topbar=?, theme_bg=?, theme_bg_image=? WHERE id=?",
            (topbar, background, background_image, info["user"]["id"]),
        )
        self.db.commit()
        fresh = self.db.execute("SELECT * FROM users WHERE id=?", (info["user"]["id"],)).fetchone()
        self._send_json({"user": self._me_payload(fresh)})

    def _api_change_password(self):
        info = self._mutation_auth()
        data = self._json_body()
        old = str(data.get("old_password") or "")
        new = str(data.get("new_password") or "")
        if not verify_password(old, info["user"]["password_hash"]):
            raise ApiError(400, "原密码不正确")
        if len(new) < 8:
            raise ApiError(400, "新密码至少需要 8 位")
        if len(new) > 128:
            raise ApiError(400, "新密码太长了")
        if new == old:
            raise ApiError(400, "新密码不能和原密码相同")
        self.db.execute(
            "UPDATE users SET password_hash=? WHERE id=?",
            (hash_password(new), info["user"]["id"]),
        )
        self.db.execute(
            "DELETE FROM sessions WHERE user_id=? AND token_hash<>?",
            (info["user"]["id"], info["token_hash"]),
        )
        self.db.commit()
        self._send_json({"ok": True})

    def _api_my_activity(self):
        info = self._auth()
        uid = info["user"]["id"]
        post_rows = self.db.execute(
            "SELECT p.*, b.slug AS board_slug, b.name AS board_name, "
            "u.id AS author_id, u.username AS author_username, u.display_name AS author_display_name, "
            "u.bio AS author_bio, u.avatar_url AS author_avatar_url, u.role AS author_role, "
            "u.created_at AS author_created_at, u.experience AS author_experience, "
            "u.signature AS author_signature, "
            "u.signature_color AS author_signature_color, "
            "u.custom_title AS author_custom_title, "
            "(SELECT COUNT(*) FROM posts p2 WHERE p2.user_id=u.id AND p2.deleted=0 AND p2.is_private=0) + "
            "(SELECT COUNT(*) FROM replies r2 JOIN posts p4 ON p4.id=r2.post_id WHERE r2.user_id=u.id AND r2.deleted=0 AND p4.deleted=0 AND p4.is_private=0) AS author_activity, "
            "(SELECT COUNT(*) FROM replies r WHERE r.post_id=p.id AND r.deleted=0) AS reply_count, "
            "(SELECT COUNT(*) FROM post_likes l WHERE l.post_id=p.id) AS like_count, "
            "(SELECT COUNT(*) FROM favorites f WHERE f.post_id=p.id) AS favorite_count, "
            "NULL AS last_replier "
            "FROM posts p JOIN boards b ON b.id=p.board_id JOIN users u ON u.id=p.user_id "
            "WHERE p.deleted=0 AND p.user_id=? ORDER BY p.created_at DESC LIMIT 6",
            (uid,),
        ).fetchall()
        fav_rows = self.db.execute(
            "SELECT p.*, b.slug AS board_slug, b.name AS board_name, "
            "u.id AS author_id, u.username AS author_username, u.display_name AS author_display_name, "
            "u.bio AS author_bio, u.avatar_url AS author_avatar_url, u.role AS author_role, "
            "u.created_at AS author_created_at, u.experience AS author_experience, "
            "u.signature AS author_signature, "
            "u.signature_color AS author_signature_color, "
            "u.custom_title AS author_custom_title, "
            "(SELECT COUNT(*) FROM posts p2 WHERE p2.user_id=u.id AND p2.deleted=0 AND p2.is_private=0) + "
            "(SELECT COUNT(*) FROM replies r2 JOIN posts p4 ON p4.id=r2.post_id WHERE r2.user_id=u.id AND r2.deleted=0 AND p4.deleted=0 AND p4.is_private=0) AS author_activity, "
            "(SELECT COUNT(*) FROM replies r WHERE r.post_id=p.id AND r.deleted=0) AS reply_count, "
            "(SELECT COUNT(*) FROM post_likes l WHERE l.post_id=p.id) AS like_count, "
            "(SELECT COUNT(*) FROM favorites f2 WHERE f2.post_id=p.id) AS favorite_count, "
            "NULL AS last_replier "
            "FROM favorites f JOIN posts p ON p.id=f.post_id JOIN boards b ON b.id=p.board_id "
            "JOIN users u ON u.id=p.user_id "
            "WHERE p.deleted=0 AND (p.is_private=0 OR p.user_id=?) AND f.user_id=? ORDER BY f.created_at DESC LIMIT 6",
            (uid, uid),
        ).fetchall()
        received = self.db.execute(
            "SELECT "
            "(SELECT COUNT(*) FROM post_likes l JOIN posts p ON p.id=l.post_id WHERE p.user_id=? AND p.deleted=0 AND p.is_private=0) AS likes, "
            "(SELECT COUNT(*) FROM favorites f JOIN posts p ON p.id=f.post_id WHERE p.user_id=? AND p.deleted=0 AND p.is_private=0) AS favorites",
            (uid, uid),
        ).fetchone()
        self._send_json(
            {
                "posts": [self._post_payload(r) for r in post_rows],
                "favorites": [self._post_payload(r) for r in fav_rows],
                "received": {
                    "likes": received["likes"],
                    "favorites": received["favorites"],
                },
            }
        )

    # ---- stickers --------------------------------------------------------

    @staticmethod
    def _sticker_token(sticker_id):
        return "[[sticker:{}]]".format(int(sticker_id))

    @staticmethod
    def _sticker_payload(row):
        return {
            "id": row["id"],
            "pack_id": row["pack_id"],
            "name": row["name"],
            "image_url": row["image_url"],
            "size_bytes": int(row["size_bytes"] or 0) if "size_bytes" in row.keys() else 0,
            "created_at": row["created_at"],
        }

    @staticmethod
    def _sticker_pack_payload(row, sticker_count=None):
        if sticker_count is None:
            sticker_count = int(row["sticker_count"] if "sticker_count" in row.keys() else 0)
        return {
            "id": row["id"],
            "owner_id": row["owner_id"],
            "name": row["name"],
            "is_default": bool(row["is_default"]),
            "sort_order": row["sort_order"],
            "sticker_count": int(sticker_count or 0),
            "created_at": row["created_at"],
        }

    def _sticker_by_id(self, sticker_id):
        row = self.db.execute(
            "SELECT * FROM stickers WHERE id=?", (sticker_id,)
        ).fetchone()
        return self._sticker_payload(row) if row else None

    def _sticker_map(self):
        rows = self.db.execute("SELECT * FROM stickers ORDER BY id ASC").fetchall()
        return {row["id"]: self._sticker_payload(row) for row in rows}

    def _sticker_for_body(self, body, stickers=None):
        if not isinstance(body, str):
            return None
        match = STICKER_TOKEN_RE.match(body)
        if not match:
            return None
        sticker_id = int(match.group(1))
        if stickers is not None:
            return stickers.get(sticker_id)
        return self._sticker_by_id(sticker_id)

    def _sticker_visible_to_user(self, sticker_id, user_id):
        row = self.db.execute(
            "SELECT s.* FROM stickers s JOIN sticker_packs p ON p.id=s.pack_id "
            "WHERE s.id=? AND (p.owner_id IS NULL OR p.owner_id=?)",
            (sticker_id, user_id),
        ).fetchone()
        return self._sticker_payload(row) if row else None

    def _image_reference_locations(self, url):
        locations = []
        pattern = "%" + url + "%"
        for row in self.db.execute(
            "SELECT id, title, is_private FROM posts WHERE deleted=0 AND body LIKE ? "
            "ORDER BY id DESC LIMIT 3",
            (pattern,),
        ).fetchall():
            if row["is_private"]:
                locations.append("帖子 #{}（仅自己可见）".format(row["id"]))
                continue
            title = clean_control(str(row["title"] or "")).strip()[:24]
            locations.append(
                "帖子 #{}（{}）".format(row["id"], title)
                if title
                else "帖子 #{}".format(row["id"])
            )
        for row in self.db.execute(
            "SELECT r.id, r.post_id FROM replies r JOIN posts p ON p.id=r.post_id "
            "WHERE r.deleted=0 AND p.deleted=0 AND r.body LIKE ? "
            "ORDER BY r.id DESC LIMIT 3",
            (pattern,),
        ).fetchall():
            locations.append("评论 #{}（帖子 #{}）".format(row["id"], row["post_id"]))
        for row in self.db.execute(
            "SELECT username, avatar_url=?, theme_bg_image=? FROM users "
            "WHERE avatar_url=? OR theme_bg_image=? ORDER BY id LIMIT 3",
            (url, url, url, url),
        ).fetchall():
            is_avatar = bool(row[1])
            is_theme = bool(row[2])
            kind = (
                "头像/主题背景"
                if is_avatar and is_theme
                else "头像"
                if is_avatar
                else "主题背景"
            )
            locations.append("@{} 的{}".format(row["username"], kind))
        if self.db.execute(
            "SELECT 1 FROM settings WHERE key='site_avatar' AND value=? LIMIT 1",
            (url,),
        ).fetchone():
            locations.append("吧头像")
        return locations

    def _image_url_in_use(self, url):
        return bool(self._image_reference_locations(url))

    @staticmethod
    def _image_reference_detail(locations):
        detail = "、".join(locations[:5])
        if len(locations) > 5:
            detail += " 等"
        return detail

    @staticmethod
    def _sticker_file_path(image_url):
        if not isinstance(image_url, str) or not image_url.startswith("/uploads/stickers/"):
            return None
        name = image_url[len("/uploads/stickers/"):]
        if not re.fullmatch(r"[a-f0-9]{16,40}\.(?:jpg|jpeg|png|gif|webp)", name):
            return None
        return STICKER_DIR / name

    def _compress_sticker_image(self, file_data, ext, max_side, quality):
        if not FFMPEG_BIN or not file_data:
            return file_data, ext
        with tempfile.TemporaryDirectory(prefix="tieba-sticker-") as tmp:
            source = Path(tmp) / ("source" + ext)
            target = Path(tmp) / "sticker.webp"
            try:
                source.write_bytes(file_data)
            except OSError:
                return file_data, ext
            scale = (
                f"scale='min({max_side},iw)':"
                f"'min({max_side},ih)':force_original_aspect_ratio=decrease"
            )
            command = [
                FFMPEG_BIN,
                "-hide_banner",
                "-loglevel",
                "error",
                "-nostdin",
                "-y",
                "-i",
                str(source),
                "-an",
                "-map_metadata",
                "-1",
                "-vf",
                scale,
                "-c:v",
                "libwebp_anim",
                "-lossless",
                "0",
                "-q:v",
                str(quality),
                "-loop",
                "0",
                str(target),
            ]
            try:
                result = subprocess.run(
                    command,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    timeout=20,
                )
            except (OSError, subprocess.TimeoutExpired):
                return file_data, ext
            if result.returncode != 0 or not target.is_file():
                return file_data, ext
            try:
                compressed = target.read_bytes()
            except OSError:
                return file_data, ext
            if not compressed or len(compressed) >= len(file_data):
                return file_data, ext
            compressed_ext = self._sniff_image(compressed)
            if compressed_ext != ".webp":
                return file_data, ext
            return compressed, compressed_ext

    def _prepare_sticker_image(self, file_data, compression="standard"):
        if not file_data or len(file_data) < 32:
            raise ApiError(400, "图片文件太小或已损坏")
        if len(file_data) > MAX_UPLOAD_BYTES:
            raise ApiError(413, "单张贴图原图不能超过 6MB")
        ext = self._sniff_image(file_data)
        if not ext:
            raise ApiError(400, "只支持 JPG、PNG、GIF、WebP 图片")
        if compression not in STICKER_COMPRESSION_PRESETS:
            raise ApiError(400, "压缩程度参数不正确")
        preset = STICKER_COMPRESSION_PRESETS[compression]
        if preset is None:
            return file_data, ext
        max_side, quality = preset
        return self._compress_sticker_image(file_data, ext, max_side, quality)

    def _store_sticker(self, pack_id, file_data, ext, raw_name):
        pack = self.db.execute(
            "SELECT * FROM sticker_packs WHERE id=?", (pack_id,)
        ).fetchone()
        if not pack:
            raise ApiError(404, "表情包分类不存在")
        out_name = secrets.token_hex(16) + ext
        STICKER_DIR.mkdir(parents=True, exist_ok=True)
        out_path = STICKER_DIR / out_name
        try:
            with out_path.open("xb") as fh:
                fh.write(file_data)
        except OSError:
            raise ApiError(500, "保存贴图失败，请稍后再试")
        name = self._sticker_name(raw_name)
        now = iso(utc_now())
        image_url = "/uploads/stickers/" + out_name
        try:
            cur = self.db.execute(
                "INSERT INTO stickers(pack_id, name, image_url, size_bytes, created_at) "
                "VALUES (?,?,?,?,?)",
                (pack_id, name, image_url, len(file_data), now),
            )
            self.db.commit()
        except Exception:
            self.db.rollback()
            out_path.unlink(missing_ok=True)
            raise
        return {
            "id": cur.lastrowid,
            "pack_id": pack_id,
            "name": name,
            "image_url": image_url,
            "size_bytes": len(file_data),
            "created_at": now,
        }

    @staticmethod
    def _sticker_name(raw_name, fallback="贴图"):
        name = clean_control(str(raw_name or "")).strip()
        name = name.replace("\\", "/").rsplit("/", 1)[-1]
        if "." in name:
            name = name.rsplit(".", 1)[0]
        name = re.sub(r"\s+", " ", name).strip(" .")
        if not name:
            name = fallback
        name = name[:STICKER_NAME_MAX].rstrip(" .")
        return name or fallback

    def _create_sticker(self, pack_id, file_data, raw_name):
        prepared, ext = self._prepare_sticker_image(file_data)
        return self._store_sticker(pack_id, prepared, ext, raw_name)

    def _api_stickers(self):
        info = self._auth()
        uid = info["user"]["id"]
        rows = self.db.execute(
            "SELECT p.*, (SELECT COUNT(*) FROM stickers s WHERE s.pack_id=p.id) AS sticker_count "
            "FROM sticker_packs p "
            "WHERE p.owner_id IS NULL OR p.owner_id=? "
            "ORDER BY CASE WHEN p.owner_id IS NULL THEN 0 ELSE 1 END, "
            "p.sort_order ASC, p.id ASC",
            (uid,),
        ).fetchall()
        self._send_json(
            {
                "packs": [
                    self._sticker_pack_payload(row, row["sticker_count"])
                    for row in rows
                ]
            }
        )

    def _api_sticker_pack(self, pack_id):
        info = self._auth()
        uid = info["user"]["id"]
        pack = self.db.execute(
            "SELECT p.*, (SELECT COUNT(*) FROM stickers s WHERE s.pack_id=p.id) AS sticker_count "
            "FROM sticker_packs p "
            "WHERE p.id=? AND (p.owner_id IS NULL OR p.owner_id=?)",
            (pack_id, uid),
        ).fetchone()
        if not pack:
            raise ApiError(404, "表情包分类不存在")
        stickers = self.db.execute(
            "SELECT * FROM stickers WHERE pack_id=? ORDER BY id ASC", (pack_id,)
        ).fetchall()
        self._send_json(
            {
                "pack": self._sticker_pack_payload(pack, pack["sticker_count"]),
                "stickers": [self._sticker_payload(row) for row in stickers],
            }
        )

    def _api_my_stickers(self):
        info = self._auth()
        uid = info["user"]["id"]
        packs = self.db.execute(
            "SELECT p.*, (SELECT COUNT(*) FROM stickers s WHERE s.pack_id=p.id) AS sticker_count "
            "FROM sticker_packs p WHERE p.owner_id=? ORDER BY p.sort_order ASC, p.id ASC",
            (uid,),
        ).fetchall()
        sticker_rows = self.db.execute(
            "SELECT s.* FROM stickers s JOIN sticker_packs p ON p.id=s.pack_id "
            "WHERE p.owner_id=? ORDER BY s.id ASC",
            (uid,),
        ).fetchall()
        grouped = {}
        for row in sticker_rows:
            grouped.setdefault(row["pack_id"], []).append(self._sticker_payload(row))
        pack_payloads = []
        for pack in packs:
            payload = self._sticker_pack_payload(pack, pack["sticker_count"])
            payload["stickers"] = grouped.get(pack["id"], [])
            pack_payloads.append(payload)
        self._send_json(
            {
                "packs": pack_payloads,
                "storage": self._storage_payload(uid),
            }
        )

    def _api_create_my_sticker_pack(self):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        self._check_rate_or_raise(
            "my-sticker-pack-create:" + str(uid),
            30,
            600,
            "创建表情包分类太频繁了，请稍后再试",
        )
        data = self._json_body()
        name = re.sub(r"\s+", " ", clean_control(str(data.get("name") or ""))).strip()
        if not name or len(name) > STICKER_PACK_NAME_MAX:
            raise ApiError(400, "分类名称需要 1–{} 个字".format(STICKER_PACK_NAME_MAX))
        existing = self.db.execute(
            "SELECT id FROM sticker_packs WHERE owner_id=? AND name=?",
            (uid, name),
        ).fetchone()
        if existing:
            raise ApiError(409, "你已经有一个同名表情包分类")
        next_order = self.db.execute(
            "SELECT COALESCE(MAX(sort_order), 0) + 1 FROM sticker_packs WHERE owner_id=?",
            (uid,),
        ).fetchone()[0]
        try:
            cur = self.db.execute(
                "INSERT INTO sticker_packs(owner_id, name, is_default, sort_order, created_at) "
                "VALUES (?,?,?,?,?)",
                (uid, name, 0, next_order, iso(utc_now())),
            )
            self.db.commit()
        except sqlite3.IntegrityError:
            self.db.rollback()
            raise ApiError(409, "你已经有一个同名表情包分类")
        pack = self.db.execute(
            "SELECT * FROM sticker_packs WHERE id=?", (cur.lastrowid,)
        ).fetchone()
        self._send_json({"ok": True, "pack": self._sticker_pack_payload(pack, 0)}, 201)

    def _api_delete_my_sticker_pack(self, pack_id):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        self._check_rate_or_raise(
            "my-sticker-pack-delete:" + str(uid),
            60,
            600,
            "删除表情包分类太频繁了，请稍后再试",
        )
        pack = self.db.execute(
            "SELECT * FROM sticker_packs WHERE id=? AND owner_id=?",
            (pack_id, uid),
        ).fetchone()
        if not pack:
            raise ApiError(404, "表情包分类不存在")
        stickers = self.db.execute(
            "SELECT * FROM stickers WHERE pack_id=?", (pack_id,)
        ).fetchall()
        for sticker in stickers:
            locations = self._image_reference_locations(sticker["image_url"])
            if locations:
                raise ApiError(
                    409,
                    "分类中的贴图「{}」仍被引用：{}。请先移除引用".format(
                        sticker["name"], self._image_reference_detail(locations)
                    ),
                )
        paths = []
        for sticker in stickers:
            path = self._sticker_file_path(sticker["image_url"])
            if path:
                paths.append(path)
        self.db.execute("DELETE FROM sticker_packs WHERE id=?", (pack_id,))
        self.db.commit()
        for path in paths:
            path.unlink(missing_ok=True)
        self._send_json({"ok": True, "storage": self._storage_payload(uid)})

    def _api_upload_my_sticker(self):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        self._check_rate_or_raise(
            "my-sticker-upload:" + str(uid),
            120,
            600,
            "制作贴图太频繁了，请稍后再试",
        )
        try:
            pack_id = int(self.query.get("pack_id", [""])[0])
        except (TypeError, ValueError):
            raise ApiError(400, "请选择表情包分类")
        pack = self.db.execute(
            "SELECT * FROM sticker_packs WHERE id=? AND owner_id=?",
            (pack_id, uid),
        ).fetchone()
        if not pack:
            raise ApiError(404, "表情包分类不存在")
        compression = str(self.query.get("compression", ["standard"])[0] or "standard")
        if compression not in STICKER_COMPRESSION_PRESETS:
            raise ApiError(400, "压缩程度参数不正确")
        file_data, filename = self._multipart_image()
        prepared, ext = self._prepare_sticker_image(file_data, compression)
        storage = self._storage_payload(uid)
        if len(prepared) > storage["remaining_bytes"]:
            raise ApiError(413, self._storage_full_message(storage))
        sticker = self._store_sticker(pack_id, prepared, ext, filename)
        self._send_json(
            {
                "ok": True,
                "sticker": sticker,
                "storage": self._storage_payload(uid),
            },
            201,
        )

    def _api_delete_my_sticker(self, sticker_id):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        self._check_rate_or_raise(
            "my-sticker-delete:" + str(uid),
            120,
            600,
            "删除贴图太频繁了，请稍后再试",
        )
        row = self.db.execute(
            "SELECT s.* FROM stickers s JOIN sticker_packs p ON p.id=s.pack_id "
            "WHERE s.id=? AND p.owner_id=?",
            (sticker_id, uid),
        ).fetchone()
        if not row:
            raise ApiError(404, "贴图不存在")
        locations = self._image_reference_locations(row["image_url"])
        if locations:
            raise ApiError(
                409,
                "这张贴图仍被引用：{}。请先移除引用".format(
                    self._image_reference_detail(locations)
                ),
            )
        path = self._sticker_file_path(row["image_url"])
        self.db.execute("DELETE FROM stickers WHERE id=?", (sticker_id,))
        self.db.commit()
        if path:
            path.unlink(missing_ok=True)
        self._send_json({"ok": True, "storage": self._storage_payload(uid)})

    # ---- friends / messages ---------------------------------------------

    def _api_social_summary(self):
        info = self._auth()
        self._send_json({"summary": self._social_summary(info["user"]["id"])})

    def _api_user_profile(self, username):
        row = self.db.execute(
            "SELECT * FROM users WHERE username=? AND banned=0", (username,)
        ).fetchone()
        if not row:
            raise ApiError(404, "吧友不存在")
        info = self._session()
        viewer = info["user"] if info else None
        viewer_id = viewer["id"] if viewer else None
        own = viewer_id == row["id"]
        privileged = own or bool(viewer and viewer["role"] == "admin")
        if privileged:
            post_count = self.db.execute(
                "SELECT COUNT(*) FROM posts WHERE user_id=? AND deleted=0", (row["id"],)
            ).fetchone()[0]
            reply_count = self.db.execute(
                "SELECT COUNT(*) FROM replies WHERE user_id=? AND deleted=0", (row["id"],)
            ).fetchone()[0]
        else:
            post_count = self.db.execute(
                "SELECT COUNT(*) FROM posts WHERE user_id=? AND deleted=0 AND is_private=0",
                (row["id"],),
            ).fetchone()[0]
            reply_count = self.db.execute(
                "SELECT COUNT(*) FROM replies r JOIN posts p ON p.id=r.post_id "
                "WHERE r.user_id=? AND r.deleted=0 AND p.deleted=0 AND p.is_private=0",
                (row["id"],),
            ).fetchone()[0]
        friend_count = self.db.execute(
            "SELECT COUNT(*) FROM friendships WHERE user_a=? OR user_b=?",
            (row["id"], row["id"]),
        ).fetchone()[0]
        level = level_details(row["experience"])
        user = {
            "id": row["id"],
            "username": row["username"],
            "display_name": row["display_name"],
            "bio": row["bio"],
            "avatar_url": row["avatar_url"],
            "role": row["role"],
            "signature": row["signature"],
            "signature_color": row["signature_color"],
            "custom_title": row["custom_title"],
            "created_at": row["created_at"],
            "post_count": post_count,
            "reply_count": reply_count,
            "friend_count": friend_count,
            "level": level["level"],
            "experience": level["experience"],
            "level_progress": level["level_progress"],
            "next_level_xp": level["next_level_xp"],
            "xp_to_next": level["xp_to_next"],
            "is_max_level": level["is_max_level"],
        }
        posts = [
            self._post_payload(r)
            for r in self._post_rows_for_user(row["id"], 8, include_private=privileged)
        ]
        self._send_json(
            {
                "user": user,
                "relationship": self._relationship(viewer_id, row["id"]),
                "posts": posts,
            }
        )

    def _api_set_user_remark(self, username):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        target = self._find_user(username)
        if not target:
            raise ApiError(404, "吧友不存在")
        if target["id"] == uid:
            raise ApiError(400, "不能给自己设置备注")
        self._check_rate_or_raise(
            "remark:" + str(uid), 60, 600, "操作太频繁了，请稍后再试"
        )
        data = self._json_body()
        remark = re.sub(
            r"\s+", " ", clean_control(str(data.get("remark") or ""))
        ).strip()
        if len(remark) > REMARK_MAX:
            raise ApiError(400, "备注最多 {} 个字".format(REMARK_MAX))
        if remark:
            self.db.execute(
                "INSERT INTO user_remarks(owner_id, target_id, remark, updated_at) "
                "VALUES (?,?,?,?) "
                "ON CONFLICT(owner_id, target_id) DO UPDATE SET "
                "remark=excluded.remark, updated_at=excluded.updated_at",
                (uid, target["id"], remark, iso(utc_now())),
            )
        else:
            self.db.execute(
                "DELETE FROM user_remarks WHERE owner_id=? AND target_id=?",
                (uid, target["id"]),
            )
        self.db.commit()
        self._send_json(
            {"ok": True, "username": target["username"], "remark": remark}
        )

    def _api_search_users(self):
        info = self._auth()
        uid = info["user"]["id"]
        q = str(self.query.get("q", [""])[0]).strip()[:40]
        where = "u.banned=0 AND u.id<>?"
        params = [uid]
        if q:
            escaped = q.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")
            like = "%" + escaped + "%"
            where += " AND (u.username LIKE ? ESCAPE '\\' OR u.display_name LIKE ? ESCAPE '\\')"
            params.extend([like, like])
        rows = self.db.execute(
            "SELECT u.*, "
            "(SELECT COUNT(*) FROM posts p WHERE p.user_id=u.id AND p.deleted=0 AND p.is_private=0) AS post_count, "
            "(SELECT COUNT(*) FROM replies r JOIN posts pr ON pr.id=r.post_id WHERE r.user_id=u.id AND r.deleted=0 AND pr.deleted=0 AND pr.is_private=0) AS reply_count, "
            "(SELECT COUNT(*) FROM posts p2 WHERE p2.user_id=u.id AND p2.deleted=0 AND p2.is_private=0) + "
            "(SELECT COUNT(*) FROM replies r2 JOIN posts p4 ON p4.id=r2.post_id WHERE r2.user_id=u.id AND r2.deleted=0 AND p4.deleted=0 AND p4.is_private=0) AS activity "
            "FROM users u WHERE " + where + " ORDER BY activity DESC, u.id ASC LIMIT 16",
            params,
        ).fetchall()
        self._send_json(
            {
                "users": [self._social_user(row, viewer_id=uid) for row in rows],
                "query": q,
            }
        )

    def _within_recall_window(self, created_at):
        try:
            created = datetime.fromisoformat(str(created_at).replace("Z", "+00:00"))
        except (ValueError, TypeError):
            return False
        return (utc_now() - created).total_seconds() <= MESSAGE_RECALL_SECONDS

    def _group_for_user(self, group_id, user_id):
        return self.db.execute(
            "SELECT g.*, cm.last_read_id FROM chat_groups g "
            "JOIN chat_group_members cm ON cm.group_id=g.id "
            "WHERE g.id=? AND cm.user_id=?",
            (group_id, user_id),
        ).fetchone()

    def _group_members_payload(self, group_id):
        return [
            {
                "id": row["id"],
                "username": row["username"],
                "display_name": row["display_name"],
                "avatar_url": row["avatar_url"],
            }
            for row in self.db.execute(
                "SELECT u.id, u.username, u.display_name, u.avatar_url "
                "FROM chat_group_members cm JOIN users u ON u.id=cm.user_id "
                "WHERE cm.group_id=? ORDER BY cm.joined_at ASC, u.id ASC",
                (group_id,),
            ).fetchall()
        ]

    def _group_message_payload(self, row, viewer_id, stickers=None):
        recalled = bool(row["recalled_at"])
        body = "" if recalled else row["body"]
        return {
            "id": row["id"],
            "body": body,
            "sticker": None if recalled else self._sticker_for_body(body, stickers),
            "sender_id": row["sender_id"],
            "sender": {
                "id": row["sender_id"],
                "username": row["sender_username"],
                "display_name": row["sender_display_name"],
                "avatar_url": row["sender_avatar_url"],
            },
            "created_at": row["created_at"],
            "mine": row["sender_id"] == viewer_id,
            "recalled": recalled,
            "forwarded_from": row["forwarded_from"] or "",
        }

    def _group_basic_payload(self, group, viewer_id):
        last = self.db.execute(
            "SELECT gm.*, u.username AS sender_username, u.display_name AS sender_display_name, "
            "u.avatar_url AS sender_avatar_url FROM group_messages gm "
            "JOIN users u ON u.id=gm.sender_id WHERE gm.group_id=? "
            "ORDER BY gm.id DESC LIMIT 1",
            (group["id"],),
        ).fetchone()
        unread = self.db.execute(
            "SELECT COUNT(*) FROM group_messages WHERE group_id=? AND id>? "
            "AND sender_id<>? AND recalled_at IS NULL",
            (group["id"], group["last_read_id"], viewer_id),
        ).fetchone()[0]
        return {
            "id": group["id"],
            "name": group["name"],
            "owner_id": group["owner_id"],
            "created_at": group["created_at"],
            "members": self._group_members_payload(group["id"]),
            "member_count": self.db.execute(
                "SELECT COUNT(*) FROM chat_group_members WHERE group_id=?",
                (group["id"],),
            ).fetchone()[0],
            "last_message": self._group_message_payload(last, viewer_id) if last else None,
            "unread": unread,
        }

    def _api_groups(self):
        info = self._auth()
        uid = info["user"]["id"]
        rows = self.db.execute(
            "SELECT g.*, cm.last_read_id FROM chat_groups g "
            "JOIN chat_group_members cm ON cm.group_id=g.id WHERE cm.user_id=? "
            "ORDER BY g.id DESC",
            (uid,),
        ).fetchall()
        self._send_json({"groups": [self._group_basic_payload(row, uid) for row in rows]})

    def _api_create_group(self):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        data = self._json_body()
        name = re.sub(r"\s+", " ", clean_control(str(data.get("name") or ""))).strip()
        if len(name) < 1 or len(name) > 30:
            raise ApiError(400, "群聊名称需要 1–30 个字")
        raw_members = data.get("members")
        if not isinstance(raw_members, list):
            raise ApiError(400, "请选择群聊成员")
        usernames = []
        for value in raw_members[:30]:
            username = str(value or "").strip().lower()
            if username and username not in usernames:
                usernames.append(username)
        if not usernames:
            raise ApiError(400, "请至少选择一位好友")
        targets = []
        for username in usernames:
            target = self._find_user(username)
            if not target:
                raise ApiError(404, "好友不存在：" + username)
            if target["id"] == uid:
                continue
            if not self._is_friend(uid, target["id"]):
                raise ApiError(403, "只能把好友加入群聊")
            targets.append(target)
        if not targets:
            raise ApiError(400, "请至少选择一位好友")
        now = iso(utc_now())
        cur = self.db.execute(
            "INSERT INTO chat_groups(name, owner_id, created_at) VALUES (?,?,?)",
            (name, uid, now),
        )
        group_id = cur.lastrowid
        self.db.execute(
            "INSERT INTO chat_group_members(group_id, user_id, joined_at, last_read_id) "
            "VALUES (?,?,?,0)",
            (group_id, uid, now),
        )
        for target in targets:
            self.db.execute(
                "INSERT OR IGNORE INTO chat_group_members(group_id, user_id, joined_at, last_read_id) "
                "VALUES (?,?,?,0)",
                (group_id, target["id"], now),
            )
        self.db.commit()
        group = self._group_for_user(group_id, uid)
        self._send_json(
            {"ok": True, "group": self._group_basic_payload(group, uid)},
            201,
        )

    def _api_delete_group(self, group_id):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        group = self.db.execute(
            "SELECT * FROM chat_groups WHERE id=?", (group_id,)
        ).fetchone()
        if not group:
            raise ApiError(404, "群聊不存在")
        if group["owner_id"] != uid:
            raise ApiError(403, "只有群主可以删除群聊")
        self.db.execute("DELETE FROM chat_groups WHERE id=?", (group_id,))
        self.db.commit()
        self._send_json({"ok": True, "summary": self._social_summary(uid)})

    def _api_group_add_members(self, group_id):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        group = self._group_for_user(group_id, uid)
        if not group:
            raise ApiError(404, "群聊不存在或你不在群里")
        if group["owner_id"] != uid:
            raise ApiError(403, "只有群主可以添加成员")
        data = self._json_body()
        raw_members = data.get("members")
        if not isinstance(raw_members, list) or not raw_members:
            raise ApiError(400, "请选择要添加的好友")
        usernames = []
        for value in raw_members[:30]:
            username = str(value or "").strip().lower()
            if username and username not in usernames:
                usernames.append(username)
        current_count = self.db.execute(
            "SELECT COUNT(*) FROM chat_group_members WHERE group_id=?", (group_id,)
        ).fetchone()[0]
        latest = self.db.execute(
            "SELECT COALESCE(MAX(id), 0) FROM group_messages WHERE group_id=?", (group_id,)
        ).fetchone()[0]
        added = 0
        for username in usernames:
            if current_count + added >= 50:
                raise ApiError(400, "群聊最多 50 人")
            target = self._find_user(username)
            if not target:
                raise ApiError(404, "好友不存在：" + username)
            if target["banned"]:
                raise ApiError(403, "这位吧友已被停用")
            if target["id"] == uid:
                continue
            if not self._is_friend(uid, target["id"]):
                raise ApiError(403, "只能把好友加入群聊")
            cur = self.db.execute(
                "INSERT OR IGNORE INTO chat_group_members(group_id, user_id, joined_at, last_read_id) "
                "VALUES (?,?,?,?)",
                (group_id, target["id"], iso(utc_now()), latest),
            )
            added += cur.rowcount if cur.rowcount > 0 else 0
        self.db.commit()
        group = self._group_for_user(group_id, uid)
        self._send_json(
            {"ok": True, "added": added, "group": self._group_basic_payload(group, uid)}
        )

    def _api_group_remove_member(self, group_id, user_id):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        group = self._group_for_user(group_id, uid)
        if not group:
            raise ApiError(404, "群聊不存在或你不在群里")
        if group["owner_id"] != uid:
            raise ApiError(403, "只有群主可以移除成员")
        if user_id == group["owner_id"]:
            raise ApiError(400, "不能移除群主")
        cur = self.db.execute(
            "DELETE FROM chat_group_members WHERE group_id=? AND user_id=?",
            (group_id, user_id),
        )
        if cur.rowcount == 0:
            raise ApiError(404, "这位成员不在群里")
        self.db.commit()
        group = self._group_for_user(group_id, uid)
        self._send_json({"ok": True, "group": self._group_basic_payload(group, uid)})

    def _api_group_messages(self, group_id):
        info = self._auth()
        uid = info["user"]["id"]
        group = self._group_for_user(group_id, uid)
        if not group:
            raise ApiError(404, "群聊不存在或你不在群里")
        rows = self.db.execute(
            "SELECT gm.*, u.username AS sender_username, u.display_name AS sender_display_name, "
            "u.avatar_url AS sender_avatar_url FROM group_messages gm "
            "JOIN users u ON u.id=gm.sender_id WHERE gm.group_id=? "
            "ORDER BY gm.id ASC LIMIT 500",
            (group_id,),
        ).fetchall()
        if rows:
            self.db.execute(
                "UPDATE chat_group_members SET last_read_id=? WHERE group_id=? AND user_id=?",
                (rows[-1]["id"], group_id, uid),
            )
            self.db.commit()
        stickers = self._sticker_map()
        self._send_json(
            {
                "group": {
                    "id": group["id"],
                    "name": group["name"],
                    "owner_id": group["owner_id"],
                    "members": self._group_members_payload(group_id),
                    "member_count": len(self._group_members_payload(group_id)),
                },
                "messages": [self._group_message_payload(row, uid, stickers) for row in rows],
                "summary": self._social_summary(uid),
            }
        )

    def _api_send_group_message(self, group_id):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        if not self._group_for_user(group_id, uid):
            raise ApiError(404, "群聊不存在或你不在群里")
        data = self._json_body()
        raw_sticker = data.get("sticker_id")
        if raw_sticker not in (None, ""):
            try:
                sticker_id = int(raw_sticker)
            except (TypeError, ValueError):
                raise ApiError(400, "贴图参数不正确")
            if not self._sticker_visible_to_user(sticker_id, uid):
                raise ApiError(404, "贴图不存在")
            body = self._sticker_token(sticker_id)
        else:
            body = clean_control(str(data.get("body") or "")).strip()
            if not body:
                raise ApiError(400, "消息不能为空")
            if len(body) > 2000:
                raise ApiError(400, "单条群消息最多 2000 个字符")
        self._check_rate_or_raise("group-message:" + str(uid), 120, 600, "发送太频繁了，请稍后再试")
        now = iso(utc_now())
        cur = self.db.execute(
            "INSERT INTO group_messages(group_id, sender_id, body, created_at) VALUES (?,?,?,?)",
            (group_id, uid, body, now),
        )
        self.db.execute(
            "UPDATE chat_group_members SET last_read_id=? WHERE group_id=? AND user_id=?",
            (cur.lastrowid, group_id, uid),
        )
        self.db.commit()
        row = self.db.execute(
            "SELECT gm.*, u.username AS sender_username, u.display_name AS sender_display_name, "
            "u.avatar_url AS sender_avatar_url FROM group_messages gm "
            "JOIN users u ON u.id=gm.sender_id WHERE gm.id=?",
            (cur.lastrowid,),
        ).fetchone()
        self._send_json(
            {
                "message": self._group_message_payload(row, uid),
                "summary": self._social_summary(uid),
            },
            201,
        )

    def _api_recall_direct_message(self, message_id):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        row = self.db.execute(
            "SELECT * FROM messages WHERE id=? AND sender_id=?", (message_id, uid)
        ).fetchone()
        if not row:
            raise ApiError(404, "消息不存在")
        if not self._within_recall_window(row["created_at"]):
            raise ApiError(400, "超过 2 分钟的消息不能撤回")
        if row["recalled_at"]:
            raise ApiError(409, "消息已经撤回")
        self.db.execute(
            "UPDATE messages SET recalled_at=? WHERE id=?", (iso(utc_now()), message_id)
        )
        self.db.commit()
        self._send_json({"ok": True})

    def _api_recall_group_message(self, group_id, message_id):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        if not self._group_for_user(group_id, uid):
            raise ApiError(404, "群聊不存在或你不在群里")
        row = self.db.execute(
            "SELECT * FROM group_messages WHERE id=? AND group_id=? AND sender_id=?",
            (message_id, group_id, uid),
        ).fetchone()
        if not row:
            raise ApiError(404, "消息不存在")
        if not self._within_recall_window(row["created_at"]):
            raise ApiError(400, "超过 2 分钟的消息不能撤回")
        if row["recalled_at"]:
            raise ApiError(409, "消息已经撤回")
        self.db.execute(
            "UPDATE group_messages SET recalled_at=? WHERE id=?",
            (iso(utc_now()), message_id),
        )
        self.db.commit()
        self._send_json({"ok": True})

    def _api_forward_message(self):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        data = self._json_body()
        source_type = str(data.get("source_type") or "")
        target_type = str(data.get("target_type") or "")
        try:
            source_id = int(data.get("source_id"))
        except (TypeError, ValueError):
            raise ApiError(400, "源消息参数不正确")
        body = ""
        forwarded_from = ""
        if source_type == "direct":
            row = self.db.execute(
                "SELECT m.*, u.display_name AS sender_name FROM messages m "
                "JOIN users u ON u.id=m.sender_id WHERE m.id=? "
                "AND (m.sender_id=? OR m.receiver_id=?)",
                (source_id, uid, uid),
            ).fetchone()
            if not row or row["recalled_at"]:
                raise ApiError(404, "消息不存在或已撤回")
            body = row["body"]
            forwarded_from = row["sender_name"]
        elif source_type == "group":
            try:
                group_id = int(data.get("group_id"))
            except (TypeError, ValueError):
                raise ApiError(400, "群聊参数不正确")
            if not self._group_for_user(group_id, uid):
                raise ApiError(404, "群聊不存在或你不在群里")
            row = self.db.execute(
                "SELECT gm.*, u.display_name AS sender_name FROM group_messages gm "
                "JOIN users u ON u.id=gm.sender_id WHERE gm.id=? AND gm.group_id=?",
                (source_id, group_id),
            ).fetchone()
            if not row or row["recalled_at"]:
                raise ApiError(404, "消息不存在或已撤回")
            body = row["body"]
            forwarded_from = row["sender_name"]
        else:
            raise ApiError(400, "不支持的转发来源")
        if len(body) > 2000:
            body = body[:2000]
        now = iso(utc_now())
        if target_type == "direct":
            username = str(data.get("target") or "").strip().lower()
            target = self._find_user(username)
            if not target:
                raise ApiError(404, "好友不存在")
            if target["id"] == uid:
                raise ApiError(400, "不能转发给自己")
            if not self._is_friend(uid, target["id"]):
                raise ApiError(403, "只能转发给好友")
            cur = self.db.execute(
                "INSERT INTO messages(sender_id, receiver_id, body, created_at, forwarded_from) "
                "VALUES (?,?,?,?,?)",
                (uid, target["id"], body, now, forwarded_from),
            )
            self.db.commit()
            self._send_json(
                {
                    "ok": True,
                    "message": {
                        "id": cur.lastrowid,
                        "body": body,
                        "sender_id": uid,
                        "receiver_id": target["id"],
                        "created_at": now,
                        "mine": True,
                        "recalled": False,
                        "forwarded_from": forwarded_from,
                    },
                    "summary": self._social_summary(uid),
                },
                201,
            )
            return
        if target_type == "group":
            try:
                target_group_id = int(data.get("target"))
            except (TypeError, ValueError):
                raise ApiError(400, "群聊参数不正确")
            if not self._group_for_user(target_group_id, uid):
                raise ApiError(404, "群聊不存在或你不在群里")
            cur = self.db.execute(
                "INSERT INTO group_messages(group_id, sender_id, body, created_at, forwarded_from) "
                "VALUES (?,?,?,?,?)",
                (target_group_id, uid, body, now, forwarded_from),
            )
            self.db.commit()
            self._send_json(
                {
                    "ok": True,
                    "message": {
                        "id": cur.lastrowid,
                        "body": body,
                        "sender_id": uid,
                        "created_at": now,
                        "mine": True,
                        "recalled": False,
                        "forwarded_from": forwarded_from,
                    },
                    "summary": self._social_summary(uid),
                },
                201,
            )
            return
        raise ApiError(400, "不支持的转发目标")

    def _api_forward_messages(self):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        data = self._json_body()
        source_type = str(data.get("source_type") or "")
        target_type = str(data.get("target_type") or "")
        raw_ids = data.get("source_ids")
        if not isinstance(raw_ids, list) or not raw_ids:
            raise ApiError(400, "请选择要转发的消息")
        source_ids = []
        for value in raw_ids[:20]:
            try:
                message_id = int(value)
            except (TypeError, ValueError):
                continue
            if message_id not in source_ids:
                source_ids.append(message_id)
        if not source_ids:
            raise ApiError(400, "请选择要转发的消息")
        rows = []
        if source_type == "direct":
            for message_id in source_ids:
                row = self.db.execute(
                    "SELECT m.*, u.display_name AS sender_name FROM messages m "
                    "JOIN users u ON u.id=m.sender_id WHERE m.id=? "
                    "AND (m.sender_id=? OR m.receiver_id=?)",
                    (message_id, uid, uid),
                ).fetchone()
                if not row or row["recalled_at"]:
                    raise ApiError(404, "消息不存在或已撤回")
                rows.append(row)
        elif source_type == "group":
            try:
                group_id = int(data.get("group_id"))
            except (TypeError, ValueError):
                raise ApiError(400, "群聊参数不正确")
            if not self._group_for_user(group_id, uid):
                raise ApiError(404, "群聊不存在或你不在群里")
            for message_id in source_ids:
                row = self.db.execute(
                    "SELECT gm.*, u.display_name AS sender_name FROM group_messages gm "
                    "JOIN users u ON u.id=gm.sender_id WHERE gm.id=? AND gm.group_id=?",
                    (message_id, group_id),
                ).fetchone()
                if not row or row["recalled_at"]:
                    raise ApiError(404, "消息不存在或已撤回")
                rows.append(row)
        else:
            raise ApiError(400, "不支持的转发来源")
        lines = []
        for row in rows:
            stamp = str(row["created_at"] or "").replace("T", " ")[:16]
            lines.append(f"{row['sender_name']}  {stamp}\n{row['body']}")
        body = "\n\n".join(lines).strip()
        if len(body) > 4000:
            body = body[:4000]
        forwarded_from = f"合并转发 · {len(rows)} 条"
        now = iso(utc_now())
        if target_type == "direct":
            username = str(data.get("target") or "").strip().lower()
            target = self._find_user(username)
            if not target:
                raise ApiError(404, "好友不存在")
            if target["id"] == uid:
                raise ApiError(400, "不能转发给自己")
            if not self._is_friend(uid, target["id"]):
                raise ApiError(403, "只能转发给好友")
            cur = self.db.execute(
                "INSERT INTO messages(sender_id, receiver_id, body, created_at, forwarded_from) "
                "VALUES (?,?,?,?,?)",
                (uid, target["id"], body, now, forwarded_from),
            )
            self.db.commit()
            self._send_json(
                {
                    "ok": True,
                    "message": {
                        "id": cur.lastrowid,
                        "body": body,
                        "sender_id": uid,
                        "receiver_id": target["id"],
                        "created_at": now,
                        "mine": True,
                        "recalled": False,
                        "forwarded_from": forwarded_from,
                    },
                    "summary": self._social_summary(uid),
                },
                201,
            )
            return
        if target_type == "group":
            try:
                target_group_id = int(data.get("target"))
            except (TypeError, ValueError):
                raise ApiError(400, "群聊参数不正确")
            if not self._group_for_user(target_group_id, uid):
                raise ApiError(404, "群聊不存在或你不在群里")
            cur = self.db.execute(
                "INSERT INTO group_messages(group_id, sender_id, body, created_at, forwarded_from) "
                "VALUES (?,?,?,?,?)",
                (target_group_id, uid, body, now, forwarded_from),
            )
            self.db.commit()
            self._send_json(
                {
                    "ok": True,
                    "message": {
                        "id": cur.lastrowid,
                        "body": body,
                        "sender_id": uid,
                        "created_at": now,
                        "mine": True,
                        "recalled": False,
                        "forwarded_from": forwarded_from,
                    },
                    "summary": self._social_summary(uid),
                },
                201,
            )
            return
        raise ApiError(400, "不支持的转发目标")

    def _api_messages_overview(self):
        info = self._auth()
        uid = info["user"]["id"]
        friend_rows = self.db.execute(
            "SELECT u.*, f.created_at AS friends_since, "
            "(SELECT COUNT(*) FROM posts p WHERE p.user_id=u.id AND p.deleted=0 AND p.is_private=0) AS post_count, "
            "(SELECT COUNT(*) FROM replies r JOIN posts pr ON pr.id=r.post_id WHERE r.user_id=u.id AND r.deleted=0 AND pr.deleted=0 AND pr.is_private=0) AS reply_count, "
            "(SELECT COUNT(*) FROM posts p2 WHERE p2.user_id=u.id AND p2.deleted=0 AND p2.is_private=0) + "
            "(SELECT COUNT(*) FROM replies r2 JOIN posts p4 ON p4.id=r2.post_id WHERE r2.user_id=u.id AND r2.deleted=0 AND p4.deleted=0 AND p4.is_private=0) AS activity "
            "FROM friendships f JOIN users u ON u.id = CASE WHEN f.user_a=? THEN f.user_b ELSE f.user_a END "
            "WHERE (f.user_a=? OR f.user_b=?) AND u.banned=0",
            (uid, uid, uid),
        ).fetchall()

        friends = []
        for row in friend_rows:
            other_id = row["id"]
            last = self.db.execute(
                "SELECT id, sender_id, receiver_id, body, created_at, recalled_at FROM messages "
                "WHERE (sender_id=? AND receiver_id=?) OR (sender_id=? AND receiver_id=?) "
                "ORDER BY id DESC LIMIT 1",
                (uid, other_id, other_id, uid),
            ).fetchone()
            unread = self.db.execute(
                "SELECT COUNT(*) FROM messages WHERE sender_id=? AND receiver_id=? AND read_at IS NULL",
                (other_id, uid),
            ).fetchone()[0]
            friend = self._social_user(row, viewer_id=None)
            friend["friends_since"] = row["friends_since"]
            friend["unread"] = unread
            friend["last_message"] = None
            if last:
                recalled = bool(last["recalled_at"])
                friend["last_message"] = {
                    "id": last["id"],
                    "body": "消息已撤回" if recalled else excerpt(last["body"], 70),
                    "created_at": last["created_at"],
                    "mine": last["sender_id"] == uid,
                    "sender_id": last["sender_id"],
                    "recalled": recalled,
                }
            friends.append(friend)
        friends.sort(
            key=lambda item: (item["last_message"] or {}).get("created_at") or item["friends_since"],
            reverse=True,
        )

        def request_rows(direction):
            if direction == "incoming":
                sql = (
                    "SELECT r.id AS request_id, r.created_at AS request_created_at, u.*, "
                    "(SELECT COUNT(*) FROM posts p WHERE p.user_id=u.id AND p.deleted=0 AND p.is_private=0) + "
                    "(SELECT COUNT(*) FROM replies rp JOIN posts prp ON prp.id=rp.post_id WHERE rp.user_id=u.id AND rp.deleted=0 AND prp.deleted=0 AND prp.is_private=0) AS activity "
                    "FROM friend_requests r JOIN users u ON u.id=r.requester_id "
                    "WHERE r.addressee_id=? AND u.banned=0 ORDER BY r.id DESC"
                )
                params = (uid,)
            else:
                sql = (
                    "SELECT r.id AS request_id, r.created_at AS request_created_at, u.*, "
                    "(SELECT COUNT(*) FROM posts p WHERE p.user_id=u.id AND p.deleted=0 AND p.is_private=0) + "
                    "(SELECT COUNT(*) FROM replies rp JOIN posts prp ON prp.id=rp.post_id WHERE rp.user_id=u.id AND rp.deleted=0 AND prp.deleted=0 AND prp.is_private=0) AS activity "
                    "FROM friend_requests r JOIN users u ON u.id=r.addressee_id "
                    "WHERE r.requester_id=? AND u.banned=0 ORDER BY r.id DESC"
                )
                params = (uid,)
            rows = self.db.execute(sql, params).fetchall()
            result = []
            for r in rows:
                user = self._social_user(r, viewer_id=uid)
                result.append(
                    {
                        "id": r["request_id"],
                        "created_at": r["request_created_at"],
                        "user": user,
                    }
                )
            return result

        group_rows = self.db.execute(
            "SELECT g.*, cm.last_read_id FROM chat_groups g "
            "JOIN chat_group_members cm ON cm.group_id=g.id WHERE cm.user_id=?",
            (uid,),
        ).fetchall()
        groups = [self._group_basic_payload(row, uid) for row in group_rows]
        groups.sort(
            key=lambda item: (item["last_message"] or {}).get("created_at") or item["created_at"],
            reverse=True,
        )
        self._send_json(
            {
                "friends": friends,
                "groups": groups,
                "incoming_requests": request_rows("incoming"),
                "outgoing_requests": request_rows("outgoing"),
                "summary": self._social_summary(uid),
            }
        )

    def _api_conversation(self, username):
        info = self._auth()
        uid = info["user"]["id"]
        target = self._find_user(username)
        if not target:
            raise ApiError(404, "吧友不存在")
        if target["id"] == uid:
            raise ApiError(400, "不能和自己私聊")
        if not self._is_friend(uid, target["id"]):
            raise ApiError(403, "你们还不是好友，请先发送好友申请")
        target_id = target["id"]
        now = iso(utc_now())
        self.db.execute(
            "UPDATE messages SET read_at=? WHERE sender_id=? AND receiver_id=? AND read_at IS NULL",
            (now, target_id, uid),
        )
        self.db.commit()
        rows = self.db.execute(
            "SELECT * FROM (SELECT * FROM messages "
            "WHERE (sender_id=? AND receiver_id=?) OR (sender_id=? AND receiver_id=?) "
            "ORDER BY id DESC LIMIT 200) ORDER BY id ASC",
            (uid, target_id, target_id, uid),
        ).fetchall()
        friend_row = self.db.execute(
            "SELECT u.*, "
            "(SELECT COUNT(*) FROM posts p WHERE p.user_id=u.id AND p.deleted=0 AND p.is_private=0) + "
            "(SELECT COUNT(*) FROM replies r JOIN posts prc ON prc.id=r.post_id WHERE r.user_id=u.id AND r.deleted=0 AND prc.deleted=0 AND prc.is_private=0) AS activity "
            "FROM users u WHERE u.id=?",
            (target_id,),
        ).fetchone()
        stickers = self._sticker_map()
        messages = []
        for r in rows:
            recalled = bool(r["recalled_at"])
            body = "" if recalled else r["body"]
            messages.append(
                {
                    "id": r["id"],
                    "body": body,
                    "sticker": None if recalled else self._sticker_for_body(body, stickers),
                    "sender_id": r["sender_id"],
                    "receiver_id": r["receiver_id"],
                    "created_at": r["created_at"],
                    "mine": r["sender_id"] == uid,
                    "recalled": recalled,
                    "forwarded_from": r["forwarded_from"] or "",
                }
            )
        self._send_json(
            {
                "friend": self._social_user(friend_row, viewer_id=uid),
                "messages": messages,
                "summary": self._social_summary(uid),
            }
        )

    def _api_send_message(self, username):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        target = self._find_user(username)
        if not target:
            raise ApiError(404, "吧友不存在")
        if not self._is_friend(uid, target["id"]):
            raise ApiError(403, "只能给好友发送私信")
        self._check_rate_or_raise("message:" + str(uid), 80, 600, "发送太频繁了，请稍后再试")
        data = self._json_body()
        raw_sticker = data.get("sticker_id")
        if raw_sticker not in (None, ""):
            try:
                sticker_id = int(raw_sticker)
            except (TypeError, ValueError):
                raise ApiError(400, "贴图参数不正确")
            if not self._sticker_visible_to_user(sticker_id, uid):
                raise ApiError(404, "贴图不存在")
            body = self._sticker_token(sticker_id)
        else:
            body = clean_control(str(data.get("body") or "")).strip()
            if not body:
                raise ApiError(400, "消息不能为空")
            if len(body) > 2000:
                raise ApiError(400, "单条私信最多 2000 个字符")
        now = iso(utc_now())
        cur = self.db.execute(
            "INSERT INTO messages(sender_id, receiver_id, body, created_at) VALUES (?,?,?,?)",
            (uid, target["id"], body, now),
        )
        self.db.commit()
        self._send_json(
            {
                "message": {
                    "id": cur.lastrowid,
                    "body": body,
                    "sticker": self._sticker_for_body(body),
                    "sender_id": uid,
                    "receiver_id": target["id"],
                    "created_at": now,
                    "mine": True,
                    "recalled": False,
                    "forwarded_from": "",
                },
                "summary": self._social_summary(uid),
            },
            201,
        )

    def _api_send_friend_request(self):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        data = self._json_body()
        username = str(data.get("username") or "").strip().lower()
        target = self._find_user(username)
        if not target:
            raise ApiError(404, "吧友不存在")
        if target["id"] == uid:
            raise ApiError(400, "不能添加自己为好友")
        self._check_rate_or_raise(
            "friend-request:" + str(uid), 30, 600, "好友申请太频繁了，请稍后再试"
        )
        if self._is_friend(uid, target["id"]):
            raise ApiError(409, "你们已经是好友了")
        incoming = self.db.execute(
            "SELECT 1 FROM friend_requests WHERE requester_id=? AND addressee_id=?",
            (target["id"], uid),
        ).fetchone()
        if incoming:
            raise ApiError(409, "对方已经向你发送了好友申请，请到消息中心处理")
        outgoing = self.db.execute(
            "SELECT 1 FROM friend_requests WHERE requester_id=? AND addressee_id=?",
            (uid, target["id"]),
        ).fetchone()
        if outgoing:
            raise ApiError(409, "好友申请已发送，请等待对方处理")
        try:
            cur = self.db.execute(
                "INSERT INTO friend_requests(requester_id, addressee_id, created_at) VALUES (?,?,?)",
                (uid, target["id"], iso(utc_now())),
            )
            self.db.commit()
        except sqlite3.IntegrityError:
            raise ApiError(409, "好友申请已发送")
        self._send_json(
            {
                "ok": True,
                "request_id": cur.lastrowid,
                "relationship": {"status": "outgoing", "request_id": cur.lastrowid},
                "summary": self._social_summary(uid),
            },
            201,
        )

    def _api_respond_friend_request(self):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        data = self._json_body()
        try:
            request_id = int(data.get("request_id"))
        except (TypeError, ValueError):
            raise ApiError(400, "好友申请参数不正确")
        action = str(data.get("action") or "")
        row = self.db.execute(
            "SELECT * FROM friend_requests WHERE id=? AND addressee_id=?",
            (request_id, uid),
        ).fetchone()
        if not row:
            raise ApiError(404, "好友申请不存在或已处理")
        requester_id = row["requester_id"]
        if action == "accept":
            a, b = friend_pair(uid, requester_id)
            self.db.execute(
                "INSERT OR IGNORE INTO friendships(user_a, user_b, created_at) VALUES (?,?,?)",
                (a, b, iso(utc_now())),
            )
            self.db.execute(
                "DELETE FROM friend_requests WHERE "
                "(requester_id=? AND addressee_id=?) OR (requester_id=? AND addressee_id=?)",
                (uid, requester_id, requester_id, uid),
            )
            self.db.commit()
            self._send_json(
                {
                    "ok": True,
                    "status": "friends",
                    "summary": self._social_summary(uid),
                }
            )
            return
        if action == "reject":
            self.db.execute("DELETE FROM friend_requests WHERE id=?", (request_id,))
            self.db.commit()
            self._send_json(
                {
                    "ok": True,
                    "status": "none",
                    "summary": self._social_summary(uid),
                }
            )
            return
        raise ApiError(400, "未知操作")

    def _api_cancel_friend_request(self):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        data = self._json_body()
        username = str(data.get("username") or "").strip().lower()
        target = self._find_user(username)
        if not target:
            raise ApiError(404, "吧友不存在")
        cur = self.db.execute(
            "DELETE FROM friend_requests WHERE requester_id=? AND addressee_id=?",
            (uid, target["id"]),
        )
        if cur.rowcount == 0:
            raise ApiError(404, "没有可取消的好友申请")
        self.db.commit()
        self._send_json(
            {
                "ok": True,
                "relationship": {"status": "none", "request_id": None},
                "summary": self._social_summary(uid),
            }
        )

    def _api_remove_friend(self, username):
        info = self._mutation_auth()
        uid = info["user"]["id"]
        target = self._find_user(username, include_banned=True)
        if not target:
            raise ApiError(404, "吧友不存在")
        a, b = friend_pair(uid, target["id"])
        cur = self.db.execute("DELETE FROM friendships WHERE user_a=? AND user_b=?", (a, b))
        if cur.rowcount == 0:
            raise ApiError(404, "你们还不是好友")
        self.db.commit()
        self._send_json(
            {
                "ok": True,
                "relationship": {"status": "none", "request_id": None},
                "summary": self._social_summary(uid),
            }
        )

    def _api_my_uploads(self):
        info = self._auth()
        rows = self.db.execute(
            "SELECT id, stored_name, original_name, mime, size, created_at "
            "FROM uploads WHERE user_id=? ORDER BY id DESC LIMIT 200",
            (info["user"]["id"],),
        ).fetchall()
        self._send_json(
            {
                "uploads": [
                    {
                        "id": row["id"],
                        "url": "/uploads/" + row["stored_name"],
                        "name": row["original_name"] or row["stored_name"],
                        "mime": row["mime"],
                        "size": row["size"],
                        "created_at": row["created_at"],
                    }
                    for row in rows
                ],
                "storage": self._storage_payload(info["user"]["id"]),
            }
        )

    def _api_delete_my_upload(self, upload_id):
        info = self._mutation_auth()
        row = self.db.execute(
            "SELECT * FROM uploads WHERE id=? AND user_id=?",
            (upload_id, info["user"]["id"]),
        ).fetchone()
        if not row:
            raise ApiError(404, "图片不存在")
        url = "/uploads/" + row["stored_name"]
        locations = self._image_reference_locations(url)
        if locations:
            raise ApiError(
                409,
                "这张图片仍被引用：{}。请先移除引用".format(
                    self._image_reference_detail(locations)
                ),
            )
        self.db.execute("DELETE FROM uploads WHERE id=?", (upload_id,))
        self.db.commit()
        (UPLOAD_DIR / row["stored_name"]).unlink(missing_ok=True)
        self._send_json({"ok": True, "storage": self._storage_payload(info["user"]["id"])})

    # ---- VNC-over-HTTP bridge --------------------------------------------
    # ClassPortal's iframe proxy forwards ordinary GET/POST requests but
    # cannot carry a WebSocket upgrade. The noVNC page uses a WebSocket shim
    # that creates this bridge, then uploads keyboard/mouse bytes with POST
    # and receives RFB bytes with short long-poll GETs.

    def _vnc_bridge_create(self, port, error_message="远程桌面服务暂时不可用"):
        # Consume an optional small body so HTTP keep-alive stays framed even
        # if a proxy adds one to the session-creation POST.
        try:
            self._body(1024)
        except ApiError:
            pass
        self._vnc_bridge_cleanup()
        self._check_rate_or_raise(
            "vnc-bridge:" + self._client_key(), 20, 60, "远程桌面连接太频繁，请稍后再试"
        )
        with _vnc_bridge_lock:
            if len(_vnc_bridge_sessions) >= VNC_BRIDGE_MAX:
                raise ApiError(429, "远程桌面连接数已满，请稍后再试")
        try:
            sock = socket.create_connection(("127.0.0.1", port), timeout=4)
            sock.settimeout(None)
        except OSError:
            raise ApiError(503, error_message)
        session_id = secrets.token_urlsafe(18)
        token = secrets.token_urlsafe(24)
        session = {
            "sock": sock,
            "token": token,
            "last": time.time(),
        }
        with _vnc_bridge_lock:
            if len(_vnc_bridge_sessions) >= VNC_BRIDGE_MAX:
                self._vnc_bridge_close_socket(session)
                raise ApiError(429, "远程桌面连接数已满，请稍后再试")
            _vnc_bridge_sessions[session_id] = session
        self._send_json({"id": session_id, "token": token}, 201)

    def _api_vnc_bridge_create(self):
        self._vnc_bridge_create(5901)

    def _api_pc_vnc_bridge_create(self):
        self._auth(admin=True)
        self._vnc_bridge_create(
            5902, "我的电脑隧道未连接，请确认电脑开机且反向隧道正在运行"
        )

    def _vnc_bridge_cleanup(self):
        now = time.time()
        stale = []
        with _vnc_bridge_lock:
            for session_id, session in list(_vnc_bridge_sessions.items()):
                if now - session["last"] > VNC_BRIDGE_TTL:
                    stale.append(_vnc_bridge_sessions.pop(session_id))
        for session in stale:
            self._vnc_bridge_close_socket(session)

    @staticmethod
    def _vnc_bridge_close_socket(session):
        sock = session.get("sock")
        if not sock:
            return
        try:
            sock.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass
        try:
            sock.close()
        except OSError:
            pass

    def _vnc_bridge_drop(self, session_id):
        with _vnc_bridge_lock:
            session = _vnc_bridge_sessions.pop(session_id, None)
        if session:
            self._vnc_bridge_close_socket(session)

    def _vnc_bridge_get(self, session_id):
        token = (self.query.get("token", [""])[0] or "").strip()
        now = time.time()
        with _vnc_bridge_lock:
            session = _vnc_bridge_sessions.get(session_id)
            if not session or not token or not hmac.compare_digest(session["token"], token):
                raise ApiError(404, "远程桌面会话不存在或已过期")
            session["last"] = now
            return session

    def _api_vnc_bridge_recv(self, session_id, require_admin=False):
        if require_admin:
            self._auth(admin=True)
        self._vnc_bridge_cleanup()
        session = self._vnc_bridge_get(session_id)
        sock = session["sock"]
        try:
            readable, _, _ = select.select([sock], [], [], 1.5)
            if not readable:
                self._send_json({"data": "", "closed": False})
                return
            chunk = sock.recv(65536)
        except OSError:
            self._vnc_bridge_drop(session_id)
            self._send_json({"data": "", "closed": True})
            return
        if not chunk:
            self._vnc_bridge_drop(session_id)
            self._send_json({"data": "", "closed": True})
            return
        session["last"] = time.time()
        self._send_json(
            {"data": base64.b64encode(chunk).decode("ascii"), "closed": False}
        )

    def _api_vnc_bridge_send(self, session_id, require_admin=False):
        if require_admin:
            self._auth(admin=True)
        self._vnc_bridge_cleanup()
        session = self._vnc_bridge_get(session_id)
        data = self._json_body()
        try:
            raw = base64.b64decode(str(data.get("data") or ""), validate=True)
        except (ValueError, TypeError):
            raise ApiError(400, "远程桌面数据格式不正确")
        if not raw:
            self._send_json({"ok": True})
            return
        if len(raw) > 512 * 1024:
            raise ApiError(413, "远程桌面数据太大")
        try:
            session["sock"].sendall(raw)
        except OSError:
            self._vnc_bridge_drop(session_id)
            raise ApiError(410, "远程桌面连接已断开")
        session["last"] = time.time()
        self._send_json({"ok": True})

    def _api_vnc_bridge_close(self, session_id, require_admin=False):
        if require_admin:
            self._auth(admin=True)
        try:
            self._body(1024)
        except ApiError:
            pass
        self._vnc_bridge_cleanup()
        self._vnc_bridge_get(session_id)
        self._vnc_bridge_drop(session_id)
        self._send_json({"ok": True})

    def _api_pc_vnc_bridge_recv(self, session_id):
        self._api_vnc_bridge_recv(session_id, require_admin=True)

    def _api_pc_vnc_bridge_send(self, session_id):
        self._api_vnc_bridge_send(session_id, require_admin=True)

    def _api_pc_vnc_bridge_close(self, session_id):
        self._api_vnc_bridge_close(session_id, require_admin=True)

    # ---- upload ----------------------------------------------------------

    def _multipart_image(self):
        ctype = self.headers.get("Content-Type", "")
        match = re.match(
            r'multipart/form-data;\s*boundary=(?:"([^"]+)"|([^;]+))', ctype, re.I
        )
        if not match:
            raise ApiError(400, "请使用图片上传表单")
        boundary = (match.group(1) or match.group(2)).strip().encode("utf-8")
        raw = self._body(MAX_UPLOAD_BYTES)
        if not raw:
            raise ApiError(400, "没有收到文件")
        for segment in raw.split(b"--" + boundary):
            segment = segment.strip(b"\r\n")
            if not segment or segment == b"--":
                continue
            if b"\r\n\r\n" not in segment:
                continue
            header_blob, content = segment.split(b"\r\n\r\n", 1)
            if content.endswith(b"\r\n"):
                content = content[:-2]
            header_text = header_blob.decode("latin-1", "ignore")
            disposition = re.search(
                r'Content-Disposition:[^\r\n]*?;\s*name="([^"]+)"(?:;\s*filename="([^"]*)")?',
                header_text,
                re.I,
            )
            if not disposition:
                continue
            if disposition.group(1) != "file":
                continue
            if not disposition.group(2):
                continue
            filename = disposition.group(2)
            try:
                # multipart 头按 latin-1 读取；浏览器通常把中文文件名编码成 UTF-8。
                filename = filename.encode("latin-1").decode("utf-8")
            except (UnicodeEncodeError, UnicodeDecodeError):
                pass
            return content, filename
        raise ApiError(400, "没有收到图片文件")

    def _api_upload(self):
        info = self._mutation_auth()
        self._check_rate_or_raise(
            "upload:" + str(info["user"]["id"]), 40, 600, "上传太频繁了，稍后再试"
        )
        file_data, filename = self._multipart_image()
        if len(file_data) < 64:
            raise ApiError(400, "图片文件太小或已损坏")
        if len(file_data) > MAX_UPLOAD_BYTES:
            raise ApiError(413, "单张图片不能超过 6MB")

        ext = self._sniff_image(file_data)
        if not ext:
            raise ApiError(400, "只支持 JPG、PNG、GIF、WebP 格式的图片")

        storage = self._storage_payload(info["user"]["id"])
        if len(file_data) > storage["remaining_bytes"]:
            remaining_mb = storage["remaining_bytes"] / (1024 * 1024)
            if storage["quota_bytes"] == 0:
                message = "这个账号还没有分配云存储空间，请联系吧主"
            elif remaining_mb < 1:
                message = "云存储空间不足（剩余不足 1MB），请联系吧主扩容"
            else:
                message = "云存储空间不足（剩余 {:.0f}MB），请联系吧主扩容".format(remaining_mb)
            raise ApiError(413, message)

        safe_stem = secrets.token_hex(16)
        out_name = safe_stem + ext
        out_path = UPLOAD_DIR / out_name
        with out_path.open("xb") as fh:
            fh.write(file_data)
        mime = {
            ".jpg": "image/jpeg",
            ".jpeg": "image/jpeg",
            ".png": "image/png",
            ".gif": "image/gif",
            ".webp": "image/webp",
        }.get(ext, "application/octet-stream")
        try:
            self.db.execute(
                "INSERT INTO uploads(user_id, stored_name, original_name, mime, size, created_at) "
                "VALUES (?,?,?,?,?,?)",
                (
                    info["user"]["id"],
                    out_name,
                    Path(filename).name[:120],
                    mime,
                    len(file_data),
                    iso(utc_now()),
                ),
            )
            self.db.commit()
        except Exception:
            self.db.rollback()
            out_path.unlink(missing_ok=True)
            raise
        self._send_json(
            {
                "url": "/uploads/" + out_name,
                "name": Path(filename).name[:120],
                "size": len(file_data),
                "storage": self._storage_payload(info["user"]["id"]),
            },
            201,
        )

    def _store_image_bytes(self, user_id, file_data, filename):
        if len(file_data) < 64:
            raise ApiError(400, "图片文件太小或已损坏")
        if len(file_data) > MAX_UPLOAD_BYTES:
            raise ApiError(413, "单张图片不能超过 6MB")
        ext = self._sniff_image(file_data)
        if not ext:
            raise ApiError(400, "只支持 JPG、PNG、GIF、WebP 格式的图片")
        storage = self._storage_payload(user_id)
        if len(file_data) > storage["remaining_bytes"]:
            remaining_mb = storage["remaining_bytes"] / (1024 * 1024)
            if storage["quota_bytes"] == 0:
                message = "这个账号还没有分配云存储空间，请联系吧主"
            elif remaining_mb < 1:
                message = "云存储空间不足（剩余不足 1MB），请联系吧主扩容"
            else:
                message = "云存储空间不足（剩余 {:.0f}MB），请联系吧主扩容".format(remaining_mb)
            raise ApiError(413, message)
        out_name = secrets.token_hex(16) + ext
        out_path = UPLOAD_DIR / out_name
        with out_path.open("xb") as fh:
            fh.write(file_data)
        mime = {
            ".jpg": "image/jpeg",
            ".jpeg": "image/jpeg",
            ".png": "image/png",
            ".gif": "image/gif",
            ".webp": "image/webp",
        }.get(ext, "application/octet-stream")
        try:
            self.db.execute(
                "INSERT INTO uploads(user_id, stored_name, original_name, mime, size, created_at) "
                "VALUES (?,?,?,?,?,?)",
                (
                    user_id,
                    out_name,
                    Path(filename).name[:120],
                    mime,
                    len(file_data),
                    iso(utc_now()),
                ),
            )
            self.db.commit()
        except Exception:
            self.db.rollback()
            out_path.unlink(missing_ok=True)
            raise
        return {
            "url": "/uploads/" + out_name,
            "name": Path(filename).name[:120],
            "size": len(file_data),
            "storage": self._storage_payload(user_id),
        }

    # ---- LY 云盘插图 ------------------------------------------------------

    @staticmethod
    def _cloud_basic_auth(username, password):
        token = "{}:{}".format(username, password).encode("utf-8")
        return "Basic " + base64.b64encode(token).decode("ascii")

    def _cloud_auth_get(self, info):
        now = time.time()
        key = info["token_hash"]
        with _cloud_auth_lock:
            entry = _cloud_auth_sessions.get(key)
            if not entry:
                return None
            if entry["expires"] <= now:
                _cloud_auth_sessions.pop(key, None)
                return None
            entry["expires"] = now + CLOUD_AUTH_TTL
            return dict(entry)

    def _cloud_auth_set(self, info, username, authorization):
        now = time.time()
        with _cloud_auth_lock:
            expired = [
                key for key, value in _cloud_auth_sessions.items()
                if value["expires"] <= now
            ]
            for key in expired:
                _cloud_auth_sessions.pop(key, None)
            _cloud_auth_sessions[info["token_hash"]] = {
                "username": username,
                "authorization": authorization,
                "expires": now + CLOUD_AUTH_TTL,
            }

    def _cloud_auth_clear(self, info):
        with _cloud_auth_lock:
            _cloud_auth_sessions.pop(info["token_hash"], None)

    def _cloud_api_open(
        self,
        authorization,
        endpoint,
        params=None,
        timeout=CLOUD_API_TIMEOUT,
        method="GET",
        data=None,
        content_type=None,
    ):
        url = CLOUD_API_BASE + endpoint
        if params:
            url += "?" + urlencode(params)
        headers = {
            "Authorization": authorization,
            "Accept": "application/json, */*",
            "User-Agent": "ShiguangTieba/1.0",
        }
        if content_type:
            headers["Content-Type"] = content_type
        request = urllib.request.Request(
            url,
            data=data,
            headers=headers,
            method=method,
        )
        try:
            return urllib.request.urlopen(request, timeout=timeout)
        except urllib.error.HTTPError as exc:
            message = ""
            try:
                raw = exc.read(65536)
                if raw:
                    payload = json.loads(raw.decode("utf-8"))
                    if isinstance(payload, dict):
                        message = str(payload.get("error") or "")
            except Exception:
                message = ""
            if not message:
                message = {
                    401: "LY 云盘需要登录",
                    403: "无权访问这个云盘路径",
                    404: "云盘文件或目录不存在",
                    413: "云盘文件超过大小限制",
                }.get(exc.code, "LY 云盘暂时不可用（HTTP {}）".format(exc.code))
            raise CloudApiError(exc.code, message[:240])
        except (urllib.error.URLError, TimeoutError, OSError):
            raise CloudApiError(502, "连接 LY 云盘失败，请稍后再试")

    def _cloud_api_json(
        self,
        authorization,
        endpoint,
        params=None,
        timeout=CLOUD_API_TIMEOUT,
        method="GET",
        data=None,
        content_type=None,
    ):
        limit = 4 * 1024 * 1024
        try:
            with self._cloud_api_open(
                authorization,
                endpoint,
                params,
                timeout,
                method=method,
                data=data,
                content_type=content_type,
            ) as response:
                raw = response.read(limit + 1)
        except CloudApiError:
            raise
        except (OSError, TimeoutError, http.client.HTTPException):
            raise CloudApiError(502, "连接 LY 云盘失败，请稍后再试")
        if len(raw) > limit:
            raise CloudApiError(502, "LY 云盘返回内容太大")
        try:
            data = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError):
            raise CloudApiError(502, "LY 云盘返回内容格式不正确")
        if not isinstance(data, dict):
            raise CloudApiError(502, "LY 云盘返回内容格式不正确")
        if data.get("ok") is False:
            raise CloudApiError(403, str(data.get("error") or "LY 云盘拒绝了请求")[:240])
        return data

    def _cloud_api_bytes(self, authorization, endpoint, params=None, timeout=30):
        limit = MAX_UPLOAD_BYTES
        try:
            with self._cloud_api_open(authorization, endpoint, params, timeout) as response:
                content_type = response.headers.get("Content-Type", "")
                content_length = response.headers.get("Content-Length")
                if content_length:
                    try:
                        if int(content_length) > limit:
                            raise CloudApiError(413, "云盘图片不能超过 6MB")
                    except ValueError:
                        pass
                chunks = []
                total = 0
                while True:
                    chunk = response.read(256 * 1024)
                    if not chunk:
                        break
                    total += len(chunk)
                    if total > limit:
                        raise CloudApiError(413, "云盘图片不能超过 6MB")
                    chunks.append(chunk)
                return b"".join(chunks), content_type
        except CloudApiError:
            raise
        except (OSError, TimeoutError, http.client.HTTPException):
            raise CloudApiError(502, "连接 LY 云盘失败，请稍后再试")

    def _raise_cloud_error(self, exc, info=None):
        if exc.status == 401:
            if info is not None:
                self._cloud_auth_clear(info)
            raise ApiError(403, "LY 云盘登录已失效，请重新登录", code="cloud_login_required")
        if 400 <= exc.status < 500:
            raise ApiError(exc.status, exc.message)
        raise ApiError(502, exc.message or "连接 LY 云盘失败，请稍后再试")

    def _api_cloud_login(self):
        info = self._mutation_auth()
        self._check_rate_or_raise(
            "cloud-login:" + str(info["user"]["id"]), 20, 600,
            "云盘登录尝试太频繁了，请稍后再试",
        )
        body = self._json_body()
        username = body.get("username")
        password = body.get("password")
        if not isinstance(username, str) or not isinstance(password, str):
            raise ApiError(400, "请输入云盘账号和密码")
        username = clean_control(username).strip()
        if not username or not password:
            raise ApiError(400, "请输入云盘账号和密码")
        if len(username) > 100 or len(password) > 200:
            raise ApiError(400, "云盘账号或密码太长了")
        authorization = self._cloud_basic_auth(username, password)
        try:
            data = self._cloud_api_json(authorization, "/me", timeout=15)
        except CloudApiError as exc:
            if exc.status == 401:
                raise ApiError(403, "云盘账号或密码不正确", code="cloud_auth_failed")
            if 400 <= exc.status < 500:
                raise ApiError(exc.status, exc.message)
            raise ApiError(502, exc.message or "连接 LY 云盘失败，请稍后再试")
        profile = data
        for key in ("user", "me"):
            if isinstance(data.get(key), dict):
                profile = data[key]
                break
        cloud_name = str(profile.get("username") or username)
        nickname = str(profile.get("nickname") or cloud_name)
        self._cloud_auth_set(info, cloud_name, authorization)
        self._send_json(
            {
                "ok": True,
                "username": cloud_name,
                "nickname": nickname,
                "role": str(profile.get("role") or ""),
            }
        )

    def _api_cloud_logout(self):
        info = self._mutation_auth()
        self._cloud_auth_clear(info)
        self._send_json({"ok": True})

    def _api_cloud_list(self):
        info = self._auth()
        self._check_rate_or_raise(
            "cloud-list:" + str(info["user"]["id"]), 300, 600,
            "读取云盘太频繁了，请稍后再试",
        )
        entry = self._cloud_auth_get(info)
        if not entry:
            raise ApiError(403, "请先登录 LY 云盘", code="cloud_login_required")
        path = (self.query.get("path", [""])[0] or "").strip().strip("/")
        if len(path) > 4096:
            raise ApiError(400, "云盘路径太长了")
        try:
            data = self._cloud_api_json(
                entry["authorization"], "/list", {"path": path}, timeout=CLOUD_API_TIMEOUT
            )
        except CloudApiError as exc:
            self._raise_cloud_error(exc, info)
        # 实测云盘 API 在“我的空间”等虚拟空间里会把返回的 path 省掉；
        # 目录层级统一按本次请求的 path 拼，避免子目录和图片路径丢掉前缀。
        entries = data.get("entries") or []
        dirs = []
        images = []
        if isinstance(entries, list):
            for item in entries:
                if not isinstance(item, dict):
                    continue
                name = str(item.get("name") or "")
                if not name:
                    continue
                child = "{}/{}".format(path, name) if path else name
                if item.get("is_dir"):
                    dirs.append({"name": name, "path": child})
                    continue
                ext = str(item.get("ext") or Path(name).suffix.lstrip(".")).lower().lstrip(".")
                if ext not in CLOUD_IMAGE_EXTS:
                    continue
                try:
                    size = int(item.get("size") or 0)
                except (TypeError, ValueError):
                    size = 0
                images.append(
                    {
                        "name": name,
                        "path": child,
                        "size": size,
                        "size_h": str(item.get("size_h") or ""),
                        "too_large": size > MAX_UPLOAD_BYTES,
                    }
                )
        self._send_json(
            {
                "ok": True,
                "path": path,
                "parent": path.rsplit("/", 1)[0] if "/" in path else "",
                "dirs": dirs,
                "images": images,
                "cloud_user": entry["username"],
                "space": data.get("space") if isinstance(data.get("space"), dict) else {},
            }
        )

    def _api_cloud_file(self):
        info = self._auth()
        self._check_rate_or_raise(
            "cloud-file:" + str(info["user"]["id"]), 600, 600,
            "读取云盘太频繁了，请稍后再试",
        )
        entry = self._cloud_auth_get(info)
        if not entry:
            raise ApiError(403, "请先登录 LY 云盘", code="cloud_login_required")
        path = (self.query.get("path", [""])[0] or "").strip()
        if not path:
            raise ApiError(400, "缺少图片路径")
        if Path(path).suffix.lower().lstrip(".") not in CLOUD_IMAGE_EXTS:
            raise ApiError(400, "只能预览图片文件")
        try:
            data, content_type = self._cloud_api_bytes(
                entry["authorization"], "/file", {"path": path}, timeout=30
            )
        except CloudApiError as exc:
            self._raise_cloud_error(exc, info)
        ext = self._sniff_image(data)
        if not ext:
            raise ApiError(400, "这个云盘文件不是支持的图片格式")
        mime = {
            ".jpg": "image/jpeg",
            ".jpeg": "image/jpeg",
            ".png": "image/png",
            ".gif": "image/gif",
            ".webp": "image/webp",
        }.get(ext, content_type or "application/octet-stream")
        self.send_response(200)
        self._common_headers(csp=False)
        self.send_header("Content-Type", mime)
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        if self.method != "HEAD":
            self.wfile.write(data)
        self._response_sent = True

    def _api_cloud_import(self):
        info = self._mutation_auth()
        self._check_rate_or_raise(
            "upload:" + str(info["user"]["id"]), 40, 600,
            "上传太频繁了，稍后再试",
        )
        entry = self._cloud_auth_get(info)
        if not entry:
            raise ApiError(403, "请先登录 LY 云盘", code="cloud_login_required")
        body = self._json_body()
        path = str(body.get("path") or "").strip()
        if not path:
            raise ApiError(400, "请选择云盘图片")
        if len(path) > 4096:
            raise ApiError(400, "云盘路径太长了")
        if Path(path).suffix.lower().lstrip(".") not in CLOUD_IMAGE_EXTS:
            raise ApiError(400, "只能导入图片文件")
        try:
            data, _content_type = self._cloud_api_bytes(
                entry["authorization"], "/file", {"path": path}, timeout=45
            )
        except CloudApiError as exc:
            self._raise_cloud_error(exc, info)
        filename = Path(path).name or "cloud-image"
        result = self._store_image_bytes(info["user"]["id"], data, filename)
        self._send_json({"ok": True, **result}, 201)

    def _local_image_for_cloud(self, source):
        if not isinstance(source, str):
            raise ApiError(400, "缺少图片地址")
        source = source.strip()
        if not source or len(source) > 4096 or re.search(r"[\x00-\x1f\x7f]", source):
            raise ApiError(400, "图片地址不正确")
        parsed = urlparse(source)
        if parsed.scheme or parsed.netloc:
            raise ApiError(400, "只能保存本站帖子里的图片")
        raw_path = unquote(parsed.path or "")
        if raw_path.startswith("/embed/sgb/"):
            raw_path = raw_path[len("/embed/sgb"):]
        default_name = ""
        target = None
        if raw_path.startswith("/uploads/stickers/"):
            name = raw_path[len("/uploads/stickers/"):]
            if not re.fullmatch(r"[a-f0-9]{16,40}\.(?:jpg|jpeg|png|gif|webp)", name):
                raise ApiError(400, "图片地址不正确")
            target = STICKER_DIR / name
            row = self.db.execute(
                "SELECT name FROM stickers WHERE image_url=?",
                ("/uploads/stickers/" + name,),
            ).fetchone()
            if row is not None and row["name"]:
                default_name = str(row["name"])
            else:
                default_name = name
        elif raw_path.startswith("/uploads/"):
            name = raw_path[len("/uploads/"):]
            if not re.fullmatch(r"[a-f0-9]{16,40}\.(?:jpg|jpeg|png|gif|webp)", name):
                raise ApiError(400, "图片地址不正确")
            target = UPLOAD_DIR / name
            row = self.db.execute(
                "SELECT original_name FROM uploads WHERE stored_name=?", (name,)
            ).fetchone()
            if row is not None and row["original_name"]:
                default_name = str(row["original_name"])
            else:
                default_name = name
        elif raw_path.startswith("/static/"):
            rel = raw_path[len("/static/"):]
            target = (STATIC_DIR / rel).resolve()
            if STATIC_DIR not in target.parents or not target.is_file():
                raise ApiError(404, "图片不存在")
            if target.suffix.lower().lstrip(".") not in CLOUD_IMAGE_EXTS:
                raise ApiError(400, "只能保存 JPG、PNG、GIF、WebP 图片")
            default_name = target.name
        else:
            raise ApiError(400, "只能保存本站帖子里的图片")
        if target is None or not target.is_file():
            raise ApiError(404, "图片不存在")
        try:
            if target.stat().st_size > MAX_UPLOAD_BYTES:
                raise ApiError(413, "图片不能超过 6MB")
            data = target.read_bytes()
        except ApiError:
            raise
        except OSError:
            raise ApiError(404, "读取图片失败")
        ext = self._sniff_image(data)
        if not ext:
            raise ApiError(400, "图片文件已损坏或格式不支持")
        return data, ext, default_name

    @staticmethod
    def _cloud_upload_name(raw_name, ext):
        base = clean_control(str(raw_name or "")).strip()
        base = base.replace("\\", "_").replace("/", "_")
        base = re.sub(r'[<>:"|?*]', "_", base)
        base = re.sub(r"\.(?:jpe?g|png|gif|webp)$", "", base, flags=re.I)
        base = re.sub(r"\s+", " ", base).strip(" .")
        if not base:
            base = "tieba-image"
        base = base[:80].rstrip(" .")
        if not base:
            base = "tieba-image"
        return base + ext

    def _api_cloud_save(self):
        info = self._mutation_auth()
        self._check_rate_or_raise(
            "cloud-save:" + str(info["user"]["id"]), 40, 600,
            "保存到云盘太频繁了，请稍后再试",
        )
        entry = self._cloud_auth_get(info)
        if not entry:
            raise ApiError(403, "请先登录 LY 云盘", code="cloud_login_required")
        body = self._json_body()
        image_data, ext, default_name = self._local_image_for_cloud(body.get("url"))
        directory = clean_control(str(body.get("dir") or "")).strip().strip("/")
        if not directory:
            raise ApiError(400, "请选择云盘保存目录")
        if len(directory) > 4096:
            raise ApiError(400, "云盘目录太长了")
        filename = self._cloud_upload_name(body.get("name") or default_name, ext)
        try:
            result = self._cloud_api_json(
                entry["authorization"],
                "/upload",
                {"dir": directory, "name": filename},
                timeout=60,
                method="POST",
                data=image_data,
                content_type="application/octet-stream",
            )
        except CloudApiError as exc:
            self._raise_cloud_error(exc, info)
        self._send_json(
            {
                "ok": True,
                "name": str(result.get("name") or filename),
                "dir": directory,
                "size": len(image_data),
                "size_h": str(result.get("size_h") or ""),
                "cloud_user": entry["username"],
            }
        )

    def _render_pdf_pages(self, user_id, pdf_path, limit=10):
        rasterizer = shutil.which("pdftoppm")
        if not rasterizer:
            return [], {"error": "服务器没有 PDF 转图片工具"}
        total_pages = 0
        pdfinfo = shutil.which("pdfinfo")
        if pdfinfo:
            try:
                info = subprocess.run(
                    [pdfinfo, str(pdf_path)],
                    capture_output=True,
                    timeout=12,
                )
                match = re.search(rb"^Pages:\s+(\d+)", info.stdout, re.M)
                if match:
                    total_pages = int(match.group(1))
            except (subprocess.TimeoutExpired, ValueError):
                total_pages = 0
        images = []
        error = ""
        try:
            with tempfile.TemporaryDirectory(
                prefix="shiguang-pdf-pages-", dir=str(PDF_DIR)
            ) as tmp_dir:
                prefix = Path(tmp_dir) / "page"
                proc = subprocess.run(
                    [
                        rasterizer,
                        "-jpeg",
                        "-jpegopt",
                        "quality=82",
                        "-r",
                        "110",
                        "-f",
                        "1",
                        "-l",
                        str(limit),
                        str(pdf_path),
                        str(prefix),
                    ],
                    capture_output=True,
                    timeout=50,
                )
                if proc.returncode != 0:
                    detail = proc.stderr.decode("utf-8", "replace").strip()
                    return [], {
                        "error": "PDF 页面转图片失败" + ("：" + detail[:120] if detail else ""),
                        "total_pages": total_pages,
                    }
                page_files = sorted(
                    Path(tmp_dir).glob("page-*.jpg"),
                    key=lambda path: int(re.sub(r"\D", "", path.stem) or 0),
                )
                for index, page_file in enumerate(page_files[:limit], 1):
                    data = page_file.read_bytes()
                    if len(data) > MAX_UPLOAD_BYTES:
                        error = f"第 {index} 页图片超过 6MB，已跳过"
                        continue
                    try:
                        stored = self._store_image_bytes(
                            user_id, data, f"PDF 第 {index} 页.jpg"
                        )
                    except ApiError as exc:
                        error = exc.message
                        break
                    images.append(
                        {
                            "url": stored["url"],
                            "page": index,
                            "name": stored["name"],
                            "size": stored["size"],
                        }
                    )
        except subprocess.TimeoutExpired:
            return images, {"error": "PDF 页面转图片超时", "total_pages": total_pages}
        return images, {"error": error, "total_pages": total_pages}

    def _api_pdf_import(self):
        info = self._mutation_auth()
        self._check_rate_or_raise(
            "pdf-import:" + str(info["user"]["id"]), 12, 600, "导入 PDF 太频繁了，稍后再试"
        )
        ctype = self.headers.get("Content-Type", "")
        match = re.match(
            r'multipart/form-data;\s*boundary=(?:"([^"]+)"|([^;]+))', ctype, re.I
        )
        if not match:
            raise ApiError(400, "请使用 PDF 上传表单")
        boundary = (match.group(1) or match.group(2)).strip().encode("utf-8")
        raw = self._body(MAX_PDF_BYTES + 1024 * 1024)
        if not raw:
            raise ApiError(400, "没有收到 PDF 文件")

        file_data = None
        filename = ""
        for segment in raw.split(b"--" + boundary):
            segment = segment.strip(b"\r\n")
            if not segment or segment == b"--" or b"\r\n\r\n" not in segment:
                continue
            header_blob, content = segment.split(b"\r\n\r\n", 1)
            if content.endswith(b"\r\n"):
                content = content[:-2]
            disposition = re.search(
                r'Content-Disposition:[^\r\n]*?;\s*name="([^"]+)"(?:;\s*filename="([^"]*)")?',
                header_blob.decode("utf-8", "replace"),
                re.I,
            )
            if not disposition or disposition.group(1) != "file" or not disposition.group(2):
                continue
            filename = disposition.group(2)
            file_data = content
            break

        if file_data is None:
            raise ApiError(400, "没有收到 PDF 文件")
        if not filename.lower().endswith(".pdf") or not file_data.lstrip().startswith(b"%PDF-"):
            raise ApiError(400, "只支持 PDF 文件")
        if len(file_data) > MAX_PDF_BYTES:
            raise ApiError(413, "PDF 不能超过 15MB")

        extractor = shutil.which("pdftotext")
        if not extractor:
            raise ApiError(500, "服务器暂时无法解析 PDF")
        temp_path = None
        page_images = []
        page_info = {"error": "", "total_pages": 0}
        pdf_links = []
        try:
            with tempfile.NamedTemporaryFile(
                prefix="shiguang-pdf-", suffix=".pdf", dir=str(PDF_DIR), delete=False
            ) as temp:
                temp.write(file_data)
                temp_path = Path(temp.name)
            proc = subprocess.run(
                [extractor, "-layout", "-enc", "UTF-8", str(temp_path), "-"],
                capture_output=True,
                timeout=35,
            )
            if proc.returncode != 0:
                raise ApiError(422, "PDF 解析失败，文件可能已加密或损坏")
            text = proc.stdout.decode("utf-8", "replace")
            info_tool = shutil.which("pdfinfo")
            if info_tool:
                try:
                    link_proc = subprocess.run(
                        [info_tool, "-url", str(temp_path)],
                        capture_output=True,
                        timeout=12,
                    )
                    if link_proc.returncode == 0:
                        seen_links = []
                        for raw_link in re.findall(
                            r"https?://[^\s<>\"']+",
                            link_proc.stdout.decode("utf-8", "replace"),
                        ):
                            link = raw_link.rstrip(").,;]}>")
                            if link and link not in seen_links:
                                seen_links.append(link)
                        pdf_links = seen_links[:30]
                except subprocess.TimeoutExpired:
                    pdf_links = []
            page_images, page_info = self._render_pdf_pages(
                info["user"]["id"], temp_path
            )
        except subprocess.TimeoutExpired:
            raise ApiError(422, "PDF 解析超时，请换一个文件试试")
        finally:
            if temp_path is not None:
                temp_path.unlink(missing_ok=True)

        text = clean_control(text).replace("\r\n", "\n").replace("\r", "\n").strip()
        text = re.sub(r"\n{4,}", "\n\n\n", text)
        if len(text) > 48000:
            text = text[:48000].rstrip() + "\n\n（PDF 内容较长，已截断）"
        if not text and not page_images:
            error_detail = page_info.get("error") or ""
            raise ApiError(
                422,
                "PDF 里没有可提取的文字，页面转图片也失败"
                + ("：" + error_detail if error_detail else "，可能是扫描件"),
            )
        if not text:
            text = "（PDF 没有可复制文字，已按页导入为图片）"

        title = re.sub(r"\s+", " ", clean_control(Path(filename).stem)).strip()[:80]
        if len(title) < 2:
            title = "PDF 导入"

        out_name = secrets.token_hex(16) + ".pdf"
        with (PDF_DIR / out_name).open("xb") as out_file:
            out_file.write(file_data)
        self._send_json(
            {
                "ok": True,
                "title": title,
                "text": text,
                "url": "/pdfs/" + out_name,
                "name": Path(filename).name[:120],
                "size": len(file_data),
                "images": page_images,
                "links": pdf_links,
                "pages_imported": len(page_images),
                "page_count": page_info.get("total_pages") or len(page_images),
                "pages_truncated": bool(
                    page_info.get("total_pages")
                    and page_info.get("total_pages") > len(page_images)
                ),
                "image_error": page_info.get("error") or "",
            },
            201,
        )

    @staticmethod
    def _sniff_image(data: bytes):
        if data.startswith(b"\xff\xd8\xff"):
            return ".jpg"
        if data.startswith(b"\x89PNG\r\n\x1a\n"):
            return ".png"
        if data.startswith((b"GIF87a", b"GIF89a")):
            return ".gif"
        if len(data) > 12 and data[:4] == b"RIFF" and data[8:12] == b"WEBP":
            return ".webp"
        return None

    # ---- admin -----------------------------------------------------------

    def _api_update_site(self):
        info = self._mutation_auth(permission="site")
        data = self._json_body()
        name = re.sub(r"\s+", " ", clean_control(str(data.get("name") or ""))).strip()
        if len(name) < 2:
            raise ApiError(400, "吧名至少需要 2 个字")
        if len(name) > 20:
            raise ApiError(400, "吧名最多 20 个字")
        self.db.execute(
            "INSERT INTO settings(key, value) VALUES ('site_name', ?) "
            "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
            (name,),
        )
        self.db.commit()
        self._send_json({"ok": True, "site": self._site_payload()})

    def _api_update_site_avatar(self):
        self._mutation_auth(permission="site")
        data = self._json_body()
        avatar_url = str(data.get("avatar_url") or "").strip()
        if avatar_url:
            if not avatar_url.startswith("/uploads/") or not valid_image_url(avatar_url):
                raise ApiError(400, "吧头像地址不合法")
            file_name = avatar_url.rsplit("/", 1)[-1]
            if not (UPLOAD_DIR / file_name).is_file():
                raise ApiError(400, "吧头像文件不存在")
        self.db.execute(
            "INSERT INTO settings(key, value) VALUES ('site_avatar', ?) "
            "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
            (avatar_url,),
        )
        self.db.commit()
        self._send_json({"ok": True, "site": self._site_payload()})

    def _api_update_announcement(self):
        self._mutation_auth(permission="site")
        data = self._json_body()
        title = re.sub(
            r"\s+", " ", clean_control(str(data.get("title") or ""))
        ).strip()
        body = clean_control(str(data.get("body") or "")).strip()
        if len(title) > 40:
            raise ApiError(400, "公告标题最多 40 个字")
        if len(body) > 600:
            raise ApiError(400, "公告正文最多 600 个字")
        try:
            post_id = int(data.get("post_id") or 0)
        except (TypeError, ValueError):
            post_id = 0
        if post_id:
            post = self.db.execute(
                "SELECT id FROM posts WHERE id=? AND deleted=0", (post_id,)
            ).fetchone()
            if not post:
                raise ApiError(404, "要关联的帖子不存在")
        if not title and not body:
            self.db.execute(
                "DELETE FROM settings WHERE key IN "
                "('announcement_title','announcement_body','announcement_post_id','announcement_updated_at')"
            )
            self.db.commit()
            self._send_json({"ok": True, "announcement": self._announcement_payload()})
            return
        now = iso(utc_now())
        values = {
            "announcement_title": title,
            "announcement_body": body,
            "announcement_post_id": str(post_id or ""),
            "announcement_updated_at": now,
        }
        for key, value in values.items():
            self.db.execute(
                "INSERT INTO settings(key, value) VALUES (?,?) "
                "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                (key, value),
            )
        self.db.commit()
        self._send_json({"ok": True, "announcement": self._announcement_payload()})

    def _board_form_values(self, data, board=None):
        current_name = board["name"] if board else ""
        current_description = board["description"] if board else ""
        current_sort = board["sort_order"] if board else 0
        name = re.sub(
            r"\s+",
            " ",
            clean_control(str(data["name"] if "name" in data else current_name or "")),
        ).strip()
        description = re.sub(
            r"\s+",
            " ",
            clean_control(
                str(data["description"] if "description" in data else current_description or "")
            ),
        ).strip()
        if len(name) < 2 or len(name) > 20:
            raise ApiError(400, "分区名称需要 2–20 个字")
        if len(description) > 100:
            raise ApiError(400, "分区简介最多 100 个字")
        raw_sort = data.get("sort_order", current_sort)
        if raw_sort in (None, ""):
            raw_sort = current_sort
        try:
            sort_order = int(raw_sort)
        except (TypeError, ValueError):
            raise ApiError(400, "排序必须是整数")
        if sort_order < 0 or sort_order > 9999:
            raise ApiError(400, "排序范围是 0–9999")
        return name, description, sort_order

    def _api_admin_create_board(self):
        self._mutation_auth(permission="boards")
        data = self._json_body()
        name, description, sort_order = self._board_form_values(data)
        slug = str(data.get("slug") or "").strip().lower()
        if not re.fullmatch(r"[a-z0-9][a-z0-9_-]{1,30}", slug):
            raise ApiError(400, "分区标识只能使用 2–31 位小写字母、数字、下划线或短横线")
        if self.db.execute("SELECT 1 FROM boards WHERE slug=?", (slug,)).fetchone():
            raise ApiError(409, "这个分区标识已经被使用")
        if self.db.execute("SELECT 1 FROM boards WHERE name=?", (name,)).fetchone():
            raise ApiError(409, "这个分区名称已经存在")
        if "sort_order" not in data or data.get("sort_order") in (None, ""):
            row = self.db.execute("SELECT COALESCE(MAX(sort_order), 0) FROM boards").fetchone()
            sort_order = int(row[0]) + 1
        try:
            self.db.execute(
                "INSERT INTO boards(slug, name, description, sort_order) VALUES (?,?,?,?)",
                (slug, name, description, sort_order),
            )
            self.db.commit()
        except sqlite3.IntegrityError:
            self.db.rollback()
            raise ApiError(409, "分区标识或名称已经存在")
        self._send_json({"ok": True, "boards": self._boards_payload()})

    def _api_admin_update_board(self, board_id):
        self._mutation_auth(permission="boards")
        board = self.db.execute("SELECT * FROM boards WHERE id=?", (board_id,)).fetchone()
        if not board:
            raise ApiError(404, "分区不存在")
        data = self._json_body()
        name, description, sort_order = self._board_form_values(data, board)
        duplicate = self.db.execute(
            "SELECT 1 FROM boards WHERE name=? AND id<>?", (name, board_id)
        ).fetchone()
        if duplicate:
            raise ApiError(409, "这个分区名称已经存在")
        self.db.execute(
            "UPDATE boards SET name=?, description=?, sort_order=? WHERE id=?",
            (name, description, sort_order, board_id),
        )
        self.db.commit()
        self._send_json({"ok": True, "boards": self._boards_payload()})

    def _api_admin_delete_board(self, board_id):
        self._mutation_auth(permission="boards")
        board = self.db.execute("SELECT * FROM boards WHERE id=?", (board_id,)).fetchone()
        if not board:
            raise ApiError(404, "分区不存在")
        count = self.db.execute("SELECT COUNT(*) FROM boards").fetchone()[0]
        if count <= 1:
            raise ApiError(400, "至少需要保留一个分区")
        fallback = self.db.execute(
            "SELECT * FROM boards WHERE id<>? ORDER BY sort_order ASC, id ASC LIMIT 1",
            (board_id,),
        ).fetchone()
        if not fallback:
            raise ApiError(400, "至少需要保留一个分区")
        self.db.execute(
            "UPDATE posts SET board_id=? WHERE board_id=?", (fallback["id"], board_id)
        )
        self.db.execute(
            "UPDATE post_drafts SET board_slug=? WHERE board_slug=?",
            (fallback["slug"], board["slug"]),
        )
        self.db.execute("DELETE FROM boards WHERE id=?", (board_id,))
        self.db.commit()
        self._send_json(
            {
                "ok": True,
                "moved_to": {"slug": fallback["slug"], "name": fallback["name"]},
                "boards": self._boards_payload(),
            }
        )

    def _api_admin_users(self):
        self._auth(permission="accounts")
        q = self.query.get("q", [""])[0].strip()[:40]
        where = ""
        params = []
        if q:
            escaped = q.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")
            where = "WHERE username LIKE ? ESCAPE '\\' OR display_name LIKE ? ESCAPE '\\'"
            params = ["%" + escaped + "%", "%" + escaped + "%"]
        rows = self.db.execute(
            "SELECT u.*, "
            "(SELECT COUNT(*) FROM posts p WHERE p.user_id=u.id AND p.deleted=0 AND p.is_private=0) AS post_count, "
            "(SELECT COUNT(*) FROM replies r JOIN posts pr ON pr.id=r.post_id WHERE r.user_id=u.id AND r.deleted=0 AND pr.deleted=0 AND pr.is_private=0) AS reply_count, "
            "(SELECT COUNT(*) FROM posts p2 WHERE p2.user_id=u.id AND p2.deleted=0 AND p2.is_private=0) + "
            "(SELECT COUNT(*) FROM replies r2 JOIN posts p4 ON p4.id=r2.post_id WHERE r2.user_id=u.id AND r2.deleted=0 AND p4.deleted=0 AND p4.is_private=0) AS activity, "
            "COALESCE((SELECT SUM(up.size) FROM uploads up WHERE up.user_id=u.id), 0) + "
            "COALESCE((SELECT SUM(s.size_bytes) FROM stickers s JOIN sticker_packs sp ON sp.id=s.pack_id WHERE sp.owner_id=u.id), 0) AS storage_used, "
            "(SELECT COUNT(*) FROM uploads up WHERE up.user_id=u.id) + "
            "(SELECT COUNT(*) FROM stickers s JOIN sticker_packs sp ON sp.id=s.pack_id WHERE sp.owner_id=u.id) AS storage_files "
            "FROM users u " + where + " ORDER BY u.id ASC",
            params,
        ).fetchall()
        self._send_json(
            {
                "users": [
                    {
                        "id": r["id"],
                        "username": r["username"],
                        "display_name": r["display_name"],
                        "avatar_url": r["avatar_url"],
                        "role": r["role"],
                        "banned": bool(r["banned"]),
                        "created_at": r["created_at"],
                        "last_login_at": r["last_login_at"],
                        "post_count": r["post_count"],
                        "reply_count": r["reply_count"],
                        "experience": int(r["experience"] or 0),
                        "level": level_for(r["experience"]),
                        "custom_title": r["custom_title"],
                        "staff_permissions": self._staff_permissions(r),
                        "storage": storage_details(
                            r["storage_quota_mb"], r["storage_used"], r["storage_files"]
                        ),
                    }
                    for r in rows
                ]
            }
        )

    def _api_admin_level_titles(self):
        self._mutation_auth(permission="titles")
        data = self._json_body()
        raw_titles = data.get("titles")
        if not isinstance(raw_titles, list) or len(raw_titles) != len(LEVEL_THRESHOLDS):
            raise ApiError(400, "需要提供 {} 个等级头衔".format(len(LEVEL_THRESHOLDS)))
        titles = []
        for index, raw in enumerate(raw_titles, 1):
            title = re.sub(
                r"\s+", " ", clean_control(str(raw or ""))
            ).strip()
            if not title or len(title) > 12:
                raise ApiError(400, "第 {} 级头衔需要 1–12 个字".format(index))
            titles.append(title)
        for level, title in enumerate(titles, 1):
            self.db.execute(
                "INSERT INTO level_titles(level, title) VALUES (?,?) "
                "ON CONFLICT(level) DO UPDATE SET title=excluded.title",
                (level, title),
            )
        self.db.commit()
        self._send_json({"ok": True, "titles": titles})

    def _api_admin_set_title(self, user_id):
        info = self._mutation_auth(permission="accounts")
        target = self.db.execute("SELECT * FROM users WHERE id=?", (user_id,)).fetchone()
        if not target:
            raise ApiError(404, "用户不存在")
        self._require_manageable_account(info["user"], target)
        data = self._json_body()
        title = re.sub(
            r"\s+", " ", clean_control(str(data.get("title") or ""))
        ).strip()
        if len(title) > CUSTOM_TITLE_MAX:
            raise ApiError(400, "称号最多 {} 个字".format(CUSTOM_TITLE_MAX))
        self.db.execute(
            "UPDATE users SET custom_title=? WHERE id=?", (title, user_id)
        )
        self.db.commit()
        self._send_json(
            {"ok": True, "username": target["username"], "custom_title": title}
        )

    def _api_admin_set_storage(self, user_id):
        info = self._mutation_auth(permission="accounts")
        target = self.db.execute("SELECT * FROM users WHERE id=?", (user_id,)).fetchone()
        if not target:
            raise ApiError(404, "用户不存在")
        self._require_manageable_account(info["user"], target)
        data = self._json_body()
        try:
            quota = int(data.get("quota_mb"))
        except (TypeError, ValueError):
            raise ApiError(400, "请输入有效的容量")
        if quota < 0 or quota > MAX_STORAGE_MB:
            raise ApiError(400, "容量需要在 0 到 {} MB 之间".format(MAX_STORAGE_MB))
        self.db.execute(
            "UPDATE users SET storage_quota_mb=? WHERE id=?", (quota, user_id)
        )
        self.db.commit()
        self._send_json(
            {
                "ok": True,
                "username": target["username"],
                "storage": self._storage_payload(user_id, quota),
            }
        )

    def _api_admin_bulk_storage(self):
        info = self._mutation_auth(permission="accounts")
        data = self._json_body()
        raw_ids = data.get("user_ids")
        if not isinstance(raw_ids, list) or not raw_ids:
            raise ApiError(400, "请至少选择一个账号")
        try:
            quota = int(data.get("quota_mb"))
        except (TypeError, ValueError):
            raise ApiError(400, "请输入有效的容量")
        if quota < 0 or quota > MAX_STORAGE_MB:
            raise ApiError(400, "容量需要在 0 到 {} MB 之间".format(MAX_STORAGE_MB))
        ids = []
        for value in raw_ids[:500]:
            try:
                user_id = int(value)
            except (TypeError, ValueError):
                continue
            if user_id > 0 and user_id not in ids:
                ids.append(user_id)
        if not ids:
            raise ApiError(400, "没有有效的账号")
        placeholders = ",".join("?" for _ in ids)
        query = "SELECT id FROM users WHERE id IN (" + placeholders + ")"
        params = list(ids)
        if info["user"]["role"] != "admin":
            query += " AND role='member'"
        existing = [
            row["id"]
            for row in self.db.execute(query, params).fetchall()
        ]
        if not existing:
            raise ApiError(404, "所选账号不存在或无权管理")
        marks = ",".join("?" for _ in existing)
        self.db.execute(
            "UPDATE users SET storage_quota_mb=? WHERE id IN (" + marks + ")",
            [quota] + existing,
        )
        self.db.commit()
        self._send_json(
            {"ok": True, "updated": len(existing), "quota_mb": quota}
        )

    def _api_admin_create_user(self):
        info = self._mutation_auth(permission="accounts")
        data = self._json_body()
        username = str(data.get("username") or "").strip().lower()
        display_name = re.sub(
            r"\s+", " ", clean_control(str(data.get("display_name") or ""))
        ).strip()
        password = str(data.get("password") or "")
        role = str(data.get("role") or "member")
        if not re.fullmatch(r"[a-z0-9_]{3,20}", username):
            raise ApiError(400, "用户名需为 3–20 位小写字母、数字或下划线")
        if not display_name or len(display_name) > 20:
            raise ApiError(400, "昵称不能为空，且最多 20 个字")
        if len(password) < 8:
            raise ApiError(400, "初始密码至少需要 8 位")
        if role not in ("member", "moderator", "admin"):
            raise ApiError(400, "身份不合法")
        if info["user"]["role"] != "admin" and role != "member":
            raise ApiError(403, "只有吧主可以创建小吧主或吧主账号")
        if self.db.execute("SELECT 1 FROM users WHERE username=?", (username,)).fetchone():
            raise ApiError(409, "这个用户名已经被使用了")
        cur = self.db.execute(
            "INSERT INTO users(username, display_name, password_hash, role, "
            "storage_quota_mb, created_at) VALUES (?,?,?,?,?,?)",
            (
                username,
                display_name,
                hash_password(password),
                role,
                DEFAULT_STORAGE_MB,
                iso(utc_now()),
            ),
        )
        self.db.commit()
        self._send_json(
            {
                "id": cur.lastrowid,
                "username": username,
                "display_name": display_name,
                "password": password,
                "role": role,
            },
            201,
        )

    def _api_admin_update_user(self, user_id):
        info = self._mutation_auth(permission="accounts")
        target = self.db.execute("SELECT * FROM users WHERE id=?", (user_id,)).fetchone()
        if not target:
            raise ApiError(404, "用户不存在")
        data = self._json_body()
        action = str(data.get("action") or "")
        actor_is_admin = info["user"]["role"] == "admin"
        if action not in ("make_admin", "make_moderator", "make_member"):
            self._require_manageable_account(info["user"], target)

        if action == "reset_password":
            password = str(data.get("password") or "")
            if len(password) < 8:
                raise ApiError(400, "新密码至少需要 8 位")
            self.db.execute(
                "UPDATE users SET password_hash=? WHERE id=?",
                (hash_password(password), user_id),
            )
            self.db.execute("DELETE FROM sessions WHERE user_id=?", (user_id,))
            self.db.commit()
            self._send_json(
                {
                    "ok": True,
                    "username": target["username"],
                    "password": password,
                }
            )
            return

        if action in ("ban", "unban"):
            if user_id == info["user"]["id"]:
                raise ApiError(400, "不能停用自己的账号")
            if action == "ban" and target["role"] == "admin":
                raise ApiError(400, "不能停用另一位吧主")
            banned = 1 if action == "ban" else 0
            self.db.execute("UPDATE users SET banned=? WHERE id=?", (banned, user_id))
            if banned:
                self.db.execute("DELETE FROM sessions WHERE user_id=?", (user_id,))
            self.db.commit()
            self._send_json({"ok": True})
            return

        if action in ("make_admin", "make_moderator", "make_member"):
            if not actor_is_admin:
                raise ApiError(403, "只有吧主可以任免吧务")
            if user_id == info["user"]["id"]:
                raise ApiError(400, "不能修改自己的吧主身份")
            role = {
                "make_admin": "admin",
                "make_moderator": "moderator",
                "make_member": "member",
            }[action]
            if target["role"] == "admin" and role != "admin":
                admins = self.db.execute(
                    "SELECT COUNT(*) FROM users WHERE role='admin' AND banned=0"
                ).fetchone()[0]
                if admins <= 1:
                    raise ApiError(400, "至少需要保留一位吧主")
            self.db.execute("UPDATE users SET role=? WHERE id=?", (role, user_id))
            if role != "moderator" or target["role"] != "moderator":
                self.db.execute(
                    "DELETE FROM moderator_permissions WHERE user_id=?", (user_id,)
                )
            self.db.commit()
            self._send_json({"ok": True})
            return

        raise ApiError(400, "未知操作")

    def _api_admin_set_permissions(self, user_id):
        self._mutation_auth(admin=True)
        target = self.db.execute("SELECT * FROM users WHERE id=?", (user_id,)).fetchone()
        if not target:
            raise ApiError(404, "用户不存在")
        if target["role"] != "moderator":
            raise ApiError(400, "只能给小吧主分配额外权限")
        data = self._json_body()
        raw = data.get("permissions")
        if not isinstance(raw, list):
            raise ApiError(400, "权限参数不正确")
        permissions = []
        for value in raw:
            key = str(value or "")
            if key not in STAFF_EXTRA_PERMISSIONS:
                raise ApiError(400, "权限参数不正确")
            if key not in permissions:
                permissions.append(key)
        self.db.execute(
            "DELETE FROM moderator_permissions WHERE user_id=?", (user_id,)
        )
        for key in permissions:
            self.db.execute(
                "INSERT INTO moderator_permissions(user_id, permission) VALUES (?,?)",
                (user_id, key),
            )
        self.db.commit()
        self._send_json(
            {
                "ok": True,
                "username": target["username"],
                "permissions": self._staff_permissions(target),
            }
        )

    def _api_admin_server(self):
        self._auth(permission="server")
        memory = system_memory_stats()
        try:
            load = [round(value, 2) for value in os.getloadavg()]
        except (AttributeError, OSError):
            load = None
        try:
            usage = shutil.disk_usage(str(DATA_DIR))
            disk = {
                "path": str(DATA_DIR),
                "total": usage.total,
                "used": usage.used,
                "free": usage.free,
                "percent": round(usage.used / usage.total * 100, 1) if usage.total else 0.0,
            }
        except OSError:
            disk = None
        self._send_json(
            {
                "ok": True,
                "monitor": {
                    "timestamp": iso(utc_now()),
                    "hostname": socket.gethostname(),
                    "platform": platform.platform(),
                    "python": platform.python_version(),
                    "cpu_count": os.cpu_count() or 0,
                    "cpu_usage": cpu_usage_percent(),
                    "cpu_temp": cpu_temperature_c(),
                    "load": load,
                    "memory": memory,
                    "disk": disk,
                    "uptime": system_uptime_seconds(),
                    "process_uptime": round(time.time() - SERVER_STARTED_AT, 1),
                    "process_rss": process_rss_bytes(),
                    "threads": threading.active_count(),
                },
            }
        )

    def _api_admin_stickers(self):
        self._auth(permission="stickers")
        packs = self.db.execute(
            "SELECT p.*, (SELECT COUNT(*) FROM stickers s WHERE s.pack_id=p.id) AS sticker_count "
            "FROM sticker_packs p WHERE p.owner_id IS NULL ORDER BY p.sort_order ASC, p.id ASC"
        ).fetchall()
        sticker_rows = self.db.execute(
            "SELECT s.* FROM stickers s JOIN sticker_packs p ON p.id=s.pack_id "
            "WHERE p.owner_id IS NULL ORDER BY s.id ASC"
        ).fetchall()
        grouped = {}
        for row in sticker_rows:
            grouped.setdefault(row["pack_id"], []).append(self._sticker_payload(row))
        self._send_json(
            {
                "packs": [
                    {
                        **self._sticker_pack_payload(pack, pack["sticker_count"]),
                        "stickers": grouped.get(pack["id"], []),
                    }
                    for pack in packs
                ]
            }
        )

    def _api_admin_sticker_sources(self):
        self._auth(permission="stickers")
        q = clean_control(str(self.query.get("q", [""])[0] or "")).strip()
        if len(q) > 60:
            q = q[:60]
        sql = (
            "SELECT up.id, up.stored_name, up.original_name, up.size, up.created_at, "
            "u.username, u.display_name AS owner_name "
            "FROM uploads up JOIN users u ON u.id=up.user_id"
        )
        params = []
        if q:
            sql += " WHERE (up.original_name LIKE ? OR u.username LIKE ? OR u.display_name LIKE ?)"
            like = "%" + q + "%"
            params.extend([like, like, like])
        sql += " ORDER BY up.id DESC LIMIT ?"
        params.append(STICKER_SOURCE_LIMIT)
        rows = self.db.execute(sql, params).fetchall()
        images = []
        for row in rows:
            target = UPLOAD_DIR / row["stored_name"]
            if not target.is_file():
                continue
            images.append(
                {
                    "id": row["id"],
                    "url": "/uploads/" + row["stored_name"],
                    "name": row["original_name"] or row["stored_name"],
                    "owner": row["username"],
                    "owner_name": row["owner_name"],
                    "size": int(row["size"] or 0),
                    "created_at": row["created_at"],
                }
            )
        self._send_json({"images": images, "limit": STICKER_SOURCE_LIMIT, "q": q})

    def _api_admin_create_sticker_pack(self):
        info = self._mutation_auth(permission="stickers")
        self._check_rate_or_raise(
            "sticker-pack-create:" + str(info["user"]["id"]), 30, 600,
            "创建表情包分类太频繁了，请稍后再试",
        )
        data = self._json_body()
        name = re.sub(r"\s+", " ", clean_control(str(data.get("name") or ""))).strip()
        if not name or len(name) > STICKER_PACK_NAME_MAX:
            raise ApiError(400, "分类名称需要 1–{} 个字".format(STICKER_PACK_NAME_MAX))
        existing = self.db.execute(
            "SELECT id FROM sticker_packs WHERE owner_id IS NULL AND name=?", (name,)
        ).fetchone()
        if existing:
            raise ApiError(409, "已经存在同名表情包分类")
        next_order = self.db.execute(
            "SELECT COALESCE(MAX(sort_order), 0) + 1 FROM sticker_packs WHERE owner_id IS NULL"
        ).fetchone()[0]
        try:
            cur = self.db.execute(
                "INSERT INTO sticker_packs(owner_id, name, is_default, sort_order, created_at) "
                "VALUES (NULL,?,?,?,?)",
                (name, 0, next_order, iso(utc_now())),
            )
            self.db.commit()
        except sqlite3.IntegrityError:
            self.db.rollback()
            raise ApiError(409, "已经存在同名表情包分类")
        pack = self.db.execute(
            "SELECT * FROM sticker_packs WHERE id=?", (cur.lastrowid,)
        ).fetchone()
        self._send_json(
            {"ok": True, "pack": self._sticker_pack_payload(pack, 0)},
            201,
        )

    def _api_admin_delete_sticker_pack(self, pack_id):
        info = self._mutation_auth(permission="stickers")
        self._check_rate_or_raise(
            "sticker-pack-delete:" + str(info["user"]["id"]), 60, 600,
            "删除表情包分类太频繁了，请稍后再试",
        )
        pack = self.db.execute(
            "SELECT * FROM sticker_packs WHERE id=? AND owner_id IS NULL", (pack_id,)
        ).fetchone()
        if not pack:
            raise ApiError(404, "表情包分类不存在")
        if pack["is_default"]:
            raise ApiError(400, "默认贴图分类不能删除")
        self.db.execute("DELETE FROM sticker_packs WHERE id=?", (pack_id,))
        self.db.commit()
        self._send_json({"ok": True})

    def _api_admin_upload_sticker(self):
        info = self._mutation_auth(permission="stickers")
        self._check_rate_or_raise(
            "sticker-upload:" + str(info["user"]["id"]), 200, 600,
            "上传贴图太频繁了，请稍后再试",
        )
        try:
            pack_id = int(self.query.get("pack_id", [""])[0])
        except (TypeError, ValueError):
            raise ApiError(400, "请选择表情包分类")
        pack = self.db.execute(
            "SELECT * FROM sticker_packs WHERE id=? AND owner_id IS NULL", (pack_id,)
        ).fetchone()
        if not pack:
            raise ApiError(404, "表情包分类不存在")
        file_data, filename = self._multipart_image()
        sticker = self._create_sticker(pack_id, file_data, filename)
        self._send_json({"ok": True, "sticker": sticker}, 201)

    def _api_admin_stickers_from_images(self):
        info = self._mutation_auth(permission="stickers")
        self._check_rate_or_raise(
            "sticker-from-images:" + str(info["user"]["id"]), 60, 600,
            "制作贴图太频繁了，请稍后再试",
        )
        data = self._json_body()
        try:
            pack_id = int(data.get("pack_id"))
        except (TypeError, ValueError):
            raise ApiError(400, "请选择表情包分类")
        if not self.db.execute(
            "SELECT id FROM sticker_packs WHERE id=? AND owner_id IS NULL", (pack_id,)
        ).fetchone():
            raise ApiError(404, "表情包分类不存在")
        raw_ids = data.get("image_ids")
        if not isinstance(raw_ids, list) or not raw_ids:
            raise ApiError(400, "请选择论坛图片")
        if len(raw_ids) > 50:
            raise ApiError(400, "一次最多制作 50 张贴图")
        image_ids = []
        for value in raw_ids:
            try:
                image_id = int(value)
            except (TypeError, ValueError):
                raise ApiError(400, "所选图片参数不正确")
            if image_id not in image_ids:
                image_ids.append(image_id)
        sources = []
        for image_id in image_ids:
            row = self.db.execute(
                "SELECT id, stored_name, original_name FROM uploads WHERE id=?",
                (image_id,),
            ).fetchone()
            if not row:
                raise ApiError(404, "论坛图片不存在")
            target = UPLOAD_DIR / row["stored_name"]
            if not target.is_file():
                raise ApiError(404, "论坛图片文件不存在")
            if target.stat().st_size > MAX_UPLOAD_BYTES:
                raise ApiError(413, "所选图片超过 6MB")
            sources.append((target, row["original_name"] or row["stored_name"]))
        created = []
        for target, raw_name in sources:
            try:
                file_data = target.read_bytes()
            except OSError:
                raise ApiError(400, "读取论坛图片失败")
            created.append(self._create_sticker(pack_id, file_data, raw_name))
        self._send_json(
            {"ok": True, "created": len(created), "stickers": created},
            201,
        )

    def _api_admin_delete_sticker(self, sticker_id):
        info = self._mutation_auth(permission="stickers")
        self._check_rate_or_raise(
            "sticker-delete:" + str(info["user"]["id"]), 120, 600,
            "删除贴图太频繁了，请稍后再试",
        )
        row = self.db.execute(
            "SELECT s.id FROM stickers s JOIN sticker_packs p ON p.id=s.pack_id "
            "WHERE s.id=? AND p.owner_id IS NULL",
            (sticker_id,),
        ).fetchone()
        if not row:
            raise ApiError(404, "贴图不存在")
        self.db.execute("DELETE FROM stickers WHERE id=?", (sticker_id,))
        self.db.commit()
        self._send_json({"ok": True})

    def _api_admin_activities(self):
        self._auth(permission="activities")
        rows = self.db.execute(
            "SELECT a.id, a.title, a.description, a.created_by, a.created_at, "
            "u.display_name AS creator_name, COUNT(p.id) AS post_count "
            "FROM activities a "
            "LEFT JOIN users u ON u.id=a.created_by "
            "LEFT JOIN post_activities pa ON pa.activity_id=a.id "
            "LEFT JOIN posts p ON p.id=pa.post_id AND p.deleted=0 AND p.is_private=0 "
            "GROUP BY a.id ORDER BY a.id DESC"
        ).fetchall()
        self._send_json(
            {
                "activities": [
                    {
                        "id": row["id"],
                        "title": row["title"],
                        "description": row["description"],
                        "created_by": row["created_by"],
                        "creator_name": row["creator_name"] or "",
                        "created_at": row["created_at"],
                        "post_count": row["post_count"],
                    }
                    for row in rows
                ]
            }
        )

    def _api_admin_create_activity(self):
        info = self._mutation_auth(permission="activities")
        data = self._json_body()
        title = re.sub(
            r"\s+", " ", clean_control(str(data.get("title") or ""))
        ).strip()
        description = clean_control(str(data.get("description") or "")).strip()
        if not title:
            raise ApiError(400, "请输入活动名称")
        if len(title) > ACTIVITY_TITLE_MAX:
            raise ApiError(400, "活动名称最多 {} 个字".format(ACTIVITY_TITLE_MAX))
        if len(description) > ACTIVITY_DESC_MAX:
            raise ApiError(400, "活动说明最多 {} 个字".format(ACTIVITY_DESC_MAX))
        now = iso(utc_now())
        cur = self.db.execute(
            "INSERT INTO activities(title, description, created_by, created_at) "
            "VALUES (?,?,?,?)",
            (title, description, info["user"]["id"], now),
        )
        self.db.commit()
        self._send_json(
            {
                "ok": True,
                "activity": {
                    "id": cur.lastrowid,
                    "title": title,
                    "description": description,
                    "created_by": info["user"]["id"],
                    "created_at": now,
                    "post_count": 0,
                },
            },
            201,
        )

    def _api_admin_delete_activity(self, activity_id):
        self._mutation_auth(permission="activities")
        cur = self.db.execute("DELETE FROM activities WHERE id=?", (activity_id,))
        if cur.rowcount == 0:
            raise ApiError(404, "活动不存在")
        self.db.commit()
        self._send_json({"ok": True})

    def _api_admin_set_post_activity(self, post_id):
        self._mutation_auth(permission="activities")
        self._load_post_row(post_id)
        data = self._json_body()
        raw = data.get("activity_id")
        activity = None
        if raw not in (None, "", 0, "0"):
            try:
                activity_id = int(raw)
            except (TypeError, ValueError):
                raise ApiError(400, "活动参数不正确")
            activity = self.db.execute(
                "SELECT id, title FROM activities WHERE id=?", (activity_id,)
            ).fetchone()
            if not activity:
                raise ApiError(404, "活动不存在")
        if activity:
            self.db.execute(
                "INSERT INTO post_activities(post_id, activity_id, created_at) "
                "VALUES (?,?,?) ON CONFLICT(post_id) DO UPDATE SET "
                "activity_id=excluded.activity_id, created_at=excluded.created_at",
                (post_id, activity["id"], iso(utc_now())),
            )
        else:
            self.db.execute(
                "DELETE FROM post_activities WHERE post_id=?", (post_id,)
            )
        self.db.commit()
        self._send_json(
            {
                "ok": True,
                "activity": (
                    {"id": activity["id"], "title": activity["title"]}
                    if activity
                    else None
                ),
            }
        )

    def _api_admin_overview(self):
        self._auth(staff=True)
        stats = self.db.execute(
            "SELECT "
            "(SELECT COUNT(*) FROM users) AS users, "
            "(SELECT COUNT(*) FROM users WHERE banned=1) AS banned, "
            "(SELECT COUNT(*) FROM posts WHERE deleted=0 AND is_private=0) AS posts, "
            "(SELECT COUNT(*) FROM replies r JOIN posts p ON p.id=r.post_id "
            " WHERE r.deleted=0 AND p.deleted=0 AND p.is_private=0) AS replies, "
            "(SELECT COUNT(*) FROM post_likes) AS likes, "
            "(SELECT COUNT(*) FROM sessions WHERE expires_at>?) AS sessions",
            (iso(utc_now()),),
        ).fetchone()
        recent_posts = self.db.execute(
            "SELECT p.id, p.title, p.created_at, p.deleted, p.pinned, p.featured, p.locked, "
            "u.display_name, b.name AS board_name "
            "FROM posts p JOIN users u ON u.id=p.user_id JOIN boards b ON b.id=p.board_id "
            "WHERE p.deleted=0 AND p.is_private=0 ORDER BY p.id DESC LIMIT 8"
        ).fetchall()
        self._send_json(
            {
                "stats": {
                    "users": stats["users"],
                    "banned": stats["banned"],
                    "posts": stats["posts"],
                    "replies": stats["replies"],
                    "likes": stats["likes"],
                    "sessions": stats["sessions"],
                },
                "recent_posts": [
                    {
                        "id": r["id"],
                        "title": r["title"],
                        "created_at": r["created_at"],
                        "display_name": r["display_name"],
                        "board_name": r["board_name"],
                        "pinned": bool(r["pinned"]),
                        "featured": bool(r["featured"]),
                        "locked": bool(r["locked"]),
                    }
                    for r in recent_posts
                ],
            }
        )


def main():
    only_check = "--check" in sys.argv
    seeded = init_db()
    if only_check:
        print("数据库初始化成功：{}".format(DB_PATH))
        return

    if seeded:
        print("=" * 60)
        print("  拾光吧 · 首次初始化完成")
        print("  管理账号：admin / {}".format(DEFAULT_ADMIN_PASSWORD))
        print(
            "  吧友账号：{} - {} / {}".format(
                BULK_USER_START,
                BULK_USER_START + BULK_USER_COUNT - 1,
                DEFAULT_MEMBER_PASSWORD,
            )
        )
        print("  登录后请尽快在「个人设置」中修改密码。")
        print("=" * 60)

    try:
        server = ThreadingHTTPServer((HOST, PORT), Handler)
    except OSError as exc:
        print("启动失败：无法监听 {}:{}（{}）".format(HOST, PORT, exc))
        print("端口可能已被占用。可以设置环境变量 TIEBA_PORT 换一个端口。")
        raise SystemExit(1)
    server.daemon_threads = True
    url = "http://{}:{}/".format("127.0.0.1" if HOST == "0.0.0.0" else HOST, PORT)
    print("拾光吧已启动：{}".format(url))
    print("数据目录：{}".format(DATA_DIR))
    print("按 Ctrl+C 停止服务。")
    if "--no-browser" not in sys.argv and os.environ.get("TIEBA_NO_BROWSER") != "1":
        threading.Timer(0.8, lambda: webbrowser.open(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\n再见。")
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
