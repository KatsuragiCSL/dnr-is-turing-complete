"""
Compile and execute zero-JS Chrome MV3 declarativeNetRequest Turing demos:
  - Demo 0a (Universal, B=1):  Exact 3-rule Universal CTS running DrainDouble(3)
                               with FULL step-by-step CDP WebSocket trace verification (80/80 steps)!
  - Demo 0b (Universal, B=1):  SAME 3-rule rules.json running DrainAdd(2,3)
                               with FULL step-by-step CDP WebSocket trace verification (110/110 steps)!
  - Demo 0c (Universal, B=15): 31-rule batched Universal CTS R_UTM^(15) running DrainAdd(2,3)
                               with FULL step-by-step CDP WebSocket trace verification (110/110 steps)!
  - Demo 1a/1b (Direct 2-Tag): Collatz conjecture (De Mol 2008, 4 rules B=1 / 46 rules B=15)
  - Demo 2a/2b (Direct TM):    Single-tape TM unary multiplication (3*4, 2*5)

Browser discovery order (no hardcoded user paths):
  1. --browser <path> CLI flag
  2. CHROMIUM_BIN environment variable
  3. PATH lookup (chromium, chromium-browser, msedge, microsoft-edge, google-chrome, chrome)
  4. Standard OS installation locations (Windows / macOS / Linux)
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import platform
import re
import shutil
import socket
import struct
import subprocess
import time
import urllib.parse
import urllib.request
from typing import List, Optional, Tuple

from dnr_turing import (
    collatz_2tag,
    compile_tag_to_cts,
    compile_tag_to_dnr,
    compile_tm_to_dnr,
    compile_universal_cts_to_dnr,
    decode_cts_word,
    encode_tm_config,
    simulate_cts_trace,
    simulate_tag,
    simulate_tm,
    unary_add_2tag,
    unary_double_2tag,
    unary_multiply_tm,
    write_mv3_extension,
)

ROOT = os.path.dirname(os.path.abspath(__file__))
BUILD_DIR = os.path.join(ROOT, "build")


def find_chromium_binary(explicit: Optional[str] = None) -> str:
    """Locate a Chromium-based binary supporting --load-extension portably."""
    if explicit:
        if os.path.isfile(explicit):
            return explicit
        raise FileNotFoundError(f"Specified --browser binary not found: {explicit}")

    env_bin = os.environ.get("CHROMIUM_BIN")
    if env_bin and os.path.isfile(env_bin):
        return env_bin

    for name in ("chromium", "chromium-browser", "msedge", "microsoft-edge", "google-chrome", "chrome"):
        found = shutil.which(name)
        if found:
            return found

    sys_name = platform.system()
    candidates: List[str] = []
    if sys_name == "Windows":
        pf86 = os.environ.get("ProgramFiles(x86)", "")
        pf = os.environ.get("ProgramFiles", "")
        local = os.environ.get("LOCALAPPDATA", "")
        candidates = [
            os.path.join(pf86, "Microsoft", "Edge", "Application", "msedge.exe"),
            os.path.join(pf, "Microsoft", "Edge", "Application", "msedge.exe"),
            os.path.join(local, "Chromium", "Application", "chrome.exe"),
            os.path.join(pf, "Google", "Chrome", "Application", "chrome.exe"),
            os.path.join(pf86, "Google", "Chrome", "Application", "chrome.exe"),
        ]
    elif sys_name == "Darwin":
        candidates = [
            "/Applications/Chromium.app/Contents/MacOS/Chromium",
            "/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge",
            "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
        ]
    else:
        candidates = [
            "/usr/bin/chromium",
            "/usr/bin/chromium-browser",
            "/usr/bin/microsoft-edge",
            "/usr/bin/google-chrome",
        ]

    for path in candidates:
        if path and os.path.isfile(path):
            return path

    raise FileNotFoundError(
        "No Chromium-based browser found. Set CHROMIUM_BIN or pass --browser <path>."
    )


class MinimalCDPWebSocket:
    """Zero-dependency RFC 6455 WebSocket client for local Chrome DevTools Protocol."""

    def __init__(self, ws_url: str, timeout: float = 5.0) -> None:
        parsed = urllib.parse.urlparse(ws_url)
        host = parsed.hostname or "127.0.0.1"
        port = parsed.port or 80
        path = parsed.path + (f"?{parsed.query}" if parsed.query else "")
        self.sock = socket.create_connection((host, port), timeout=timeout)
        self.sock.settimeout(timeout)
        key = base64.b64encode(os.urandom(16)).decode("ascii")
        req = (
            f"GET {path} HTTP/1.1\r\n"
            f"Host: {host}:{port}\r\n"
            f"Upgrade: websocket\r\n"
            f"Connection: Upgrade\r\n"
            f"Sec-WebSocket-Key: {key}\r\n"
            f"Sec-WebSocket-Version: 13\r\n\r\n"
        )
        self.sock.sendall(req.encode("ascii"))
        buf = b""
        while b"\r\n\r\n" not in buf:
            chunk = self.sock.recv(4096)
            if not chunk:
                raise ConnectionError("WebSocket handshake closed")
            buf += chunk
        self._extra = buf.split(b"\r\n\r\n", 1)[1]
        self._msg_id = 0

    def _recv_exact(self, n: int) -> bytes:
        out = bytearray()
        if self._extra:
            take = min(n, len(self._extra))
            out.extend(self._extra[:take])
            self._extra = self._extra[take:]
        while len(out) < n:
            chunk = self.sock.recv(n - len(out))
            if not chunk:
                raise ConnectionError("WebSocket closed")
            out.extend(chunk)
        return bytes(out)

    def send_cmd(self, method: str, params: Optional[dict] = None) -> int:
        self._msg_id += 1
        payload = json.dumps({"id": self._msg_id, "method": method, "params": params or {}}).encode("utf-8")
        mask = os.urandom(4)
        header = bytearray([0x81])
        length = len(payload)
        if length < 126:
            header.append(0x80 | length)
        elif length < 65536:
            header.append(0x80 | 126)
            header.extend(struct.pack("!H", length))
        else:
            header.append(0x80 | 127)
            header.extend(struct.pack("!Q", length))
        header.extend(mask)
        masked = bytes(b ^ mask[i % 4] for i, b in enumerate(payload))
        self.sock.sendall(bytes(header) + masked)
        return self._msg_id

    def recv_json(self) -> Optional[dict]:
        b1, b2 = self._recv_exact(2)
        opcode = b1 & 0x0F
        masked = bool(b2 & 0x80)
        length = b2 & 0x7F
        if length == 126:
            length = struct.unpack("!H", self._recv_exact(2))[0]
        elif length == 127:
            length = struct.unpack("!Q", self._recv_exact(8))[0]
        mask = self._recv_exact(4) if masked else b""
        data = self._recv_exact(length)
        if masked:
            data = bytes(b ^ mask[i % 4] for i, b in enumerate(data))
        if opcode == 0x08:
            return None
        if opcode == 0x01:
            return json.loads(data.decode("utf-8"))
        return {}

    def close(self) -> None:
        try:
            self.sock.close()
        except Exception:
            pass


def run_extension_in_chromium(
    ext_dir: str,
    start_url: str,
    browser_bin: Optional[str] = None,
    timeout_s: float = 45.0,
    port: int = 19223,
    capture_urls: bool = False,
) -> Tuple[str, float, List[str]]:
    """
    Launch headless Chromium with an unpacked zero-JS MV3 extension.
    When capture_urls=True, attaches a CDP WebSocket to about:blank BEFORE navigating
    to start_url so every single Network.requestWillBeSent URL is recorded without loss.
    """
    binary = find_chromium_binary(browser_bin)
    prof_dir = os.path.join(BUILD_DIR, f"_prof_{port}")
    if os.path.exists(prof_dir):
        shutil.rmtree(prof_dir, ignore_errors=True)

    initial_arg = "about:blank" if capture_urls else start_url
    cmd = [
        binary,
        "--headless=new",
        f"--user-data-dir={prof_dir}",
        f"--disable-extensions-except={ext_dir}",
        f"--load-extension={ext_dir}",
        f"--remote-debugging-port={port}",
        "--no-first-run",
        "--no-default-browser-check",
        initial_arg,
    ]

    proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    t0 = time.time()
    halted_value: Optional[str] = None
    observed_urls: List[str] = []
    ws: Optional[MinimalCDPWebSocket] = None

    try:
        if capture_urls:
            # Wait for DevTools page target on about:blank
            ws_url = None
            while time.time() - t0 < 10.0:
                try:
                    with urllib.request.urlopen(f"http://127.0.0.1:{port}/json", timeout=1) as resp:
                        tabs = json.loads(resp.read().decode())
                    for tab in tabs:
                        if tab.get("type") == "page" and tab.get("webSocketDebuggerUrl"):
                            ws_url = tab["webSocketDebuggerUrl"]
                            break
                    if ws_url:
                        break
                except Exception:
                    pass
                time.sleep(0.05)
            if not ws_url:
                raise RuntimeError("Could not connect to CDP WebSocket")

            ws = MinimalCDPWebSocket(ws_url, timeout=0.5)
            ws.send_cmd("Network.enable")
            ws.send_cmd("Page.enable")
            time.sleep(0.4)
            t0 = time.time()  # measure navigation-to-halt wall time cleanly
            ws.send_cmd("Page.navigate", {"url": start_url})

            while time.time() - t0 < timeout_s:
                try:
                    msg = ws.recv_json()
                except socket.timeout:
                    continue
                if msg is None:
                    break
                method = msg.get("method")
                if method == "Network.requestWillBeSent":
                    req_url = msg.get("params", {}).get("request", {}).get("url", "")
                    if req_url.startswith("http://127.0.0.1/"):
                        observed_urls.append(req_url)
                    elif req_url.startswith("data:text/html,<title>HALT:"):
                        m = re.match(r"^data:text/html,<title>HALT:(.*?)</title>", req_url)
                        if m:
                            halted_value = m.group(1)
                            break
                elif method == "Page.frameNavigated":
                    frame_url = msg.get("params", {}).get("frame", {}).get("url", "")
                    if frame_url.startswith("data:text/html,<title>HALT:"):
                        m = re.match(r"^data:text/html,<title>HALT:(.*?)</title>", frame_url)
                        if m:
                            halted_value = m.group(1)
                            break
        else:
            while time.time() - t0 < timeout_s:
                try:
                    with urllib.request.urlopen(f"http://127.0.0.1:{port}/json", timeout=1) as resp:
                        tabs = json.loads(resp.read().decode())
                    for tab in tabs:
                        if tab.get("type") == "page":
                            title = tab.get("title", "")
                            if title.startswith("HALT:"):
                                halted_value = title[len("HALT:"):]
                                break
                    if halted_value is not None:
                        break
                except Exception:
                    pass
                time.sleep(0.05)
    finally:
        if ws is not None:
            ws.close()
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except Exception:
            proc.kill()
        shutil.rmtree(prof_dir, ignore_errors=True)

    elapsed = time.time() - t0
    if halted_value is None:
        raise TimeoutError(f"Chromium did not halt within {timeout_s}s for {start_url}")
    return halted_value, elapsed, observed_urls


def parse_cts_trace_from_urls(urls: List[str], batched: bool = False) -> List[Tuple[str, str]]:
    """Extract [(prog, data), ...] from captured http://127.0.0.1/cts/... URLs."""
    pat = (
        re.compile(r"^http://127\.0\.0\.1/cts/[0-9a-h]/([^/]*)/(.*)$")
        if batched
        else re.compile(r"^http://127\.0\.0\.1/cts/([^/]*)/(.*)$")
    )
    out: List[Tuple[str, str]] = []
    # Deduplicate consecutive identical (prog, data) pairs caused by browser startup retries;
    # valid CTS steps always delete one bit from data, so consecutive states never repeat unless a rule is a no-op.
    for u in urls:
        m = pat.match(u)
        if m:
            pair = (m.group(1), m.group(2))
            if not out or out[-1] != pair:
                out.append(pair)
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Run zero-JS MV3 DNR Turing demos.")
    parser.add_argument("--browser", default=None, help="Path to Chromium/Edge binary")
    args = parser.parse_args()

    browser_bin = find_chromium_binary(args.browser)
    print(f"Using browser: {browser_bin}")
    os.makedirs(BUILD_DIR, exist_ok=True)

    # -------------------------------------------------------------------------
    # Demo 0a / 0b / 0c: Universal Cyclic Tag Machine with FULL CDP Trace Verification
    # -------------------------------------------------------------------------
    rules_utm_pure, pref_utm_pure = compile_universal_cts_to_dnr(mode="pure")
    ext_utm_pure = os.path.join(BUILD_DIR, "ext_universal_cts_3rule")
    write_mv3_extension(ext_utm_pure, "Universal Cyclic Tag (3-Rule Pure)", rules_utm_pure)

    rules_utm_fast, pref_utm_fast = compile_universal_cts_to_dnr(mode="fast", batch_size=15)
    ext_utm_fast = os.path.join(BUILD_DIR, "ext_universal_cts_fast")
    write_mv3_extension(ext_utm_fast, "Universal Cyclic Tag (31-Rule Fast)", rules_utm_fast)

    # Demo 0a: DrainDouble(3) on exact 3-rule rules.json (full 80/80 trace verified!)
    dbl = unary_double_2tag()
    cts_dbl, cts_dbl_data, dbl_enc = compile_tag_to_cts(dbl, "axaxaxHx")
    exp_dbl_trace = simulate_cts_trace(cts_dbl, cts_dbl_data)
    peak_dbl_word = decode_cts_word(exp_dbl_trace[32][1], dbl_enc)
    assert peak_dbl_word.count("b") == 6
    got_dbl, dt_dbl, urls_dbl = run_extension_in_chromium(
        ext_utm_pure, f"{pref_utm_pure}{cts_dbl.encode_prog()}/{cts_dbl_data}",
        browser_bin=browser_bin, port=19221, capture_urls=True,
    )
    obs_dbl_trace = parse_cts_trace_from_urls(urls_dbl, batched=False)
    assert got_dbl == "" and obs_dbl_trace == exp_dbl_trace, (
        f"Trace mismatch: len(obs)={len(obs_dbl_trace)} vs len(exp)={len(exp_dbl_trace)}"
    )
    print(
        f"[Demo 0a] Universal UTM [PURE, {len(rules_utm_pure)} rules] DrainDouble(3): "
        f"{len(exp_dbl_trace)-1}/{len(exp_dbl_trace)-1} CDP trace exact (peak={peak_dbl_word!r} -> '') "
        f"in {dt_dbl:.2f}s  [OK]"
    )

    # Demo 0b: DrainAdd(2,3) on the SAME 3-rule rules.json (full 110/110 trace verified!)
    add_ts = unary_add_2tag()
    cts_add, cts_add_data, add_enc = compile_tag_to_cts(add_ts, "axaxbxbxbxHx")
    exp_add_trace = simulate_cts_trace(cts_add, cts_add_data)
    peak_add_word = decode_cts_word(exp_add_trace[60][1], add_enc)
    assert peak_add_word.count("c") == 5
    got_add, dt_add, urls_add = run_extension_in_chromium(
        ext_utm_pure, f"{pref_utm_pure}{cts_add.encode_prog()}/{cts_add_data}",
        browser_bin=browser_bin, port=19222, capture_urls=True,
    )
    obs_add_trace = parse_cts_trace_from_urls(urls_add, batched=False)
    assert got_add == "" and obs_add_trace == exp_add_trace, (
        f"Trace mismatch: len(obs)={len(obs_add_trace)} vs len(exp)={len(exp_add_trace)}"
    )
    print(
        f"[Demo 0b] Universal UTM [SAME 3 rules] DrainAdd(2,3): "
        f"{len(exp_add_trace)-1}/{len(exp_add_trace)-1} CDP trace exact (peak={peak_add_word!r} -> '') "
        f"in {dt_add:.2f}s  [OK]"
    )

    # Demo 0c: Batched Universal UTM R_UTM^(15) (31 rules) running DrainAdd(2,3) (110/110 trace verified!)
    got_add_b, dt_add_b, urls_add_b = run_extension_in_chromium(
        ext_utm_fast, f"{pref_utm_fast}{cts_add.encode_prog()}/{cts_add_data}",
        browser_bin=browser_bin, port=19227, capture_urls=True,
    )
    obs_add_b_trace = parse_cts_trace_from_urls(urls_add_b, batched=True)
    assert got_add_b == "" and obs_add_b_trace == exp_add_trace, (
        f"Batched trace mismatch: len(obs)={len(obs_add_b_trace)} vs len(exp)={len(exp_add_trace)}"
    )
    print(
        f"[Demo 0c] Universal UTM [FAST B=15, {len(rules_utm_fast)} rules] DrainAdd(2,3): "
        f"{len(exp_add_trace)-1}/{len(exp_add_trace)-1} CDP trace exact (peak={peak_add_word!r} -> '') "
        f"in {dt_add_b:.2f}s  [OK]"
    )

    # -------------------------------------------------------------------------
    # Demo 1: Direct Collatz 2-Tag System (4 rules pure / 46 rules fast)
    # -------------------------------------------------------------------------
    col = collatz_2tag()
    rules_collatz_pure, prefix_pure = compile_tag_to_dnr(col, mode="pure")
    ext_collatz_pure = os.path.join(BUILD_DIR, "ext_collatz_pure")
    write_mv3_extension(ext_collatz_pure, "Collatz 2-Tag (Pure 4-Rule)", rules_collatz_pure)

    rules_collatz_fast, prefix_fast = compile_tag_to_dnr(col, mode="fast", batch_size=15)
    ext_collatz_fast = os.path.join(BUILD_DIR, "ext_collatz_fast")
    write_mv3_extension(ext_collatz_fast, "Collatz 2-Tag (Fast 15x)", rules_collatz_fast)

    exp6, steps6 = simulate_tag(col, "a" * 6)
    got6, dt6, _ = run_extension_in_chromium(
        ext_collatz_pure, prefix_pure + "a" * 6, browser_bin=browser_bin, port=19223, capture_urls=True
    )
    assert got6 == exp6
    print(
        f"[Demo 1a] Collatz(n=6) [PURE, {len(rules_collatz_pure)} rules]: "
        f"{steps6} steps -> halt={got6!r} in {dt6:.2f}s ({steps6/dt6:.0f} steps/s)  [OK]"
    )

    exp7, steps7 = simulate_tag(col, "a" * 7)
    got7, dt7, _ = run_extension_in_chromium(
        ext_collatz_fast, prefix_fast + "a" * 7, browser_bin=browser_bin, port=19224, capture_urls=True
    )
    assert got7 == exp7
    print(
        f"[Demo 1b] Collatz(n=7) [FAST, {len(rules_collatz_fast)} rules]: "
        f"{steps7} steps -> halt={got7!r} in {dt7:.2f}s ({steps7/dt7:.0f} steps/s)  [OK]"
    )

    # -------------------------------------------------------------------------
    # Demo 2: Direct Single-Tape Turing Machine -> MV3 DNR (Unary Multiply)
    # -------------------------------------------------------------------------
    tm = unary_multiply_tm()
    rules_tm_pure, _ = compile_tm_to_dnr(tm, mode="pure")
    write_mv3_extension(
        os.path.join(BUILD_DIR, "ext_mul_pure"),
        "Unary Multiply TM (Pure)",
        rules_tm_pure,
    )
    rules_tm_fast, prefix_tm_fast = compile_tm_to_dnr(tm, mode="fast", batch_size=15)
    ext_tm_fast = os.path.join(BUILD_DIR, "ext_mul_fast")
    write_mv3_extension(ext_tm_fast, "Unary Multiply TM (Fast 15x)", rules_tm_fast)

    for m, n, port in [(3, 4, 19225), (2, 5, 19226)]:
        tape_in = "1" * m + "x" + "1" * n
        exp_cfg, exp_trimmed, steps_tm = simulate_tm(tm, tape_in)
        start_cfg = encode_tm_config("", tm.start_state, tape_in, tm.blank)
        got_cfg, dt_tm, _ = run_extension_in_chromium(
            ext_tm_fast, prefix_tm_fast + start_cfg, browser_bin=browser_bin, port=port, capture_urls=True
        )
        assert got_cfg == exp_cfg
        product_unary = exp_trimmed.split("-")[1]
        assert len(product_unary) == m * n
        print(
            f"[Demo 2]  UnaryMul-TM({m} * {n} = {len(product_unary)}) "
            f"[FAST, {len(rules_tm_fast)} rules, pure={len(rules_tm_pure)} rules]: "
            f"{steps_tm} TM steps -> {exp_trimmed} in {dt_tm:.2f}s ({steps_tm/dt_tm:.0f} steps/s)  [OK]"
        )


if __name__ == "__main__":
    main()
