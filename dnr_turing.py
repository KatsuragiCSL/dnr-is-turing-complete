"""
Compilers from:
  1. Universal Cyclic Tag System (Cook 2004) -> Fixed 3-rule MV3 DNR Universal Machine
  2. 2-Tag Systems -> Cyclic Tag (for the Universal Machine) OR direct MV3 DNR rules
  3. Deterministic Single-Tape Turing Machines -> Direct 1-to-1 MV3 DNR rules

Every compiled extension consists strictly of:
  - manifest.json (MV3, zero service worker, zero content scripts)
  - rules.json    (static RE2 regexFilter + redirect.regexSubstitution rules)
"""

from __future__ import annotations

import json
import os
import re
from dataclasses import dataclass
from typing import Dict, List, Literal, Optional, Sequence, Set, Tuple

BASE_HOST = "http://127.0.0.1"
HOP_DIGITS = "0123456789abcdefgh"  # up to 18 pure-redirect hops before trampoline


# =============================================================================
# 0. Universal Cyclic Tag System (Fixed 3-Rule Universal Turing Machine!)
# =============================================================================

@dataclass(frozen=True)
class CyclicTagProgram:
    """A standard Cyclic Tag System P = (p_0, ..., p_{m-1}) over {0, 1}*."""
    name: str
    productions: Tuple[str, ...]

    def validate(self) -> None:
        if len(self.productions) < 2:
            raise ValueError("CyclicTagProgram requires at least 2 productions (comma-separated)")
        pat = re.compile(r"^[01]*$")
        for p in self.productions:
            if not pat.match(p):
                raise ValueError(f"Invalid CTS production {p!r}; expected [01]*")

    def encode_prog(self) -> str:
        self.validate()
        return ",".join(self.productions)


def simulate_cts_trace(
    prog: CyclicTagProgram,
    data: str,
    max_steps: int = 200_000,
) -> List[Tuple[str, str]]:
    """Return full [(encoded_prog, data), ...] trace from start to halt."""
    prog.validate()
    prods = list(prog.productions)
    cur = data
    trace: List[Tuple[str, str]] = [(",".join(prods), cur)]
    steps = 0
    while cur:
        if steps >= max_steps:
            raise RuntimeError(f"CTS exceeded max_steps={max_steps}")
        p_head = prods[0]
        prods = prods[1:] + [p_head]
        bit = cur[0]
        cur = cur[1:] + (p_head if bit == "1" else "")
        steps += 1
        trace.append((",".join(prods), cur))
    return trace


def simulate_cts(
    prog: CyclicTagProgram,
    data: str,
    max_steps: int = 200_000,
) -> Tuple[str, int]:
    """Reference Python simulator for a standard {0, 1} Cyclic Tag System."""
    trace = simulate_cts_trace(prog, data, max_steps=max_steps)
    return trace[-1][1], len(trace) - 1


def compile_universal_cts_to_dnr(
    mode: Literal["pure", "fast"] = "pure",
    batch_size: int = 15,
) -> Tuple[List[dict], str]:
    """
    Emit a FIXED-RULESET Universal Turing Machine in Chrome MV3 declarativeNetRequest!

    - pure mode: EXACTLY 3 static JSON rules!
        Rule 1 (bit '1'): rotate prog, drop '1', append p_head to data
        Rule 2 (bit '0'): rotate prog, drop '0'
        Rule 3 (halt):    data is empty or starts with non-{0,1} (e.g. 'h')
    - fast mode: 2 * batch_size + 1 rules (batch_size-1 pure HTTP redirects per trampoline).
    """
    if not (1 <= batch_size <= 18):
        raise ValueError("batch_size must be in [1, 18]")

    rules: List[dict] = []
    rid = 1

    def add_cts_pair(
        prefix_re: str,
        next_prefix_url: str,
        is_trampoline: bool,
    ) -> None:
        nonlocal rid
        # Pure {0, 1} CTS rules matching Figure 1 byte-for-byte
        specs = [
            (
                f"^{prefix_re}([01]*),([^/]*)/1([01]*)$",
                "\\2,\\1/\\3\\1",
                "\\3\\1",
            ),
            (
                f"^{prefix_re}([01]*),([^/]*)/0([01]*)$",
                "\\2,\\1/\\3",
                "\\3",
            ),
        ]
        for regex_filter, url_tail, data_view in specs:
            target = f"{next_prefix_url}{url_tail}"
            if is_trampoline:
                sub = (
                    f"data:text/html,<title>RUN:{data_view}</title>"
                    f"<meta http-equiv='refresh' content='0;url={target}'>"
                )
            else:
                sub = target
            rules.append({
                "id": rid,
                "priority": 2,
                "action": {"type": "redirect", "redirect": {"regexSubstitution": sub}},
                "condition": {
                    "regexFilter": regex_filter,
                    "isUrlFilterCaseSensitive": True,
                    "resourceTypes": ["main_frame"],
                },
            })
            rid += 1

    if mode == "pure":
        add_cts_pair("http://127\\.0\\.0\\.1/cts/", f"{BASE_HOST}/cts/", True)
        rules.append({
            "id": rid,
            "priority": 1,
            "action": {
                "type": "redirect",
                "redirect": {
                    "regexSubstitution": (
                        "data:text/html,<title>HALT:\\2</title>"
                        "<h1>HALT: \\2</h1>"
                    )
                },
            },
            "condition": {
                "regexFilter": "^http://127\\.0\\.0\\.1/cts/([^/]*)/(.*)$",
                "isUrlFilterCaseSensitive": True,
                "resourceTypes": ["main_frame"],
            },
        })
        return rules, f"{BASE_HOST}/cts/"

    hops = HOP_DIGITS[:batch_size]
    for h_idx, h_char in enumerate(hops):
        next_h = hops[(h_idx + 1) % batch_size]
        is_trampoline = (h_idx == batch_size - 1)
        add_cts_pair(
            f"http://127\\.0\\.0\\.1/cts/{h_char}/",
            f"{BASE_HOST}/cts/{next_h}/",
            is_trampoline,
        )

    rules.append({
        "id": rid,
        "priority": 1,
        "action": {
            "type": "redirect",
            "redirect": {
                "regexSubstitution": (
                    "data:text/html,<title>HALT:\\2</title>"
                    "<h1>HALT (Universal CTS): \\2</h1>"
                )
            },
        },
        "condition": {
            "regexFilter": "^http://127\\.0\\.0\\.1/cts/[0-9a-h]/([^/]*)/(.*)$",
            "isUrlFilterCaseSensitive": True,
            "resourceTypes": ["main_frame"],
        },
    })
    return rules, f"{BASE_HOST}/cts/0/"


# =============================================================================
# 1. 2-Tag System Data Shape, Reference Simulator, CTS Compiler & DNR Compiler
# =============================================================================

@dataclass(frozen=True)
class TagSystem:
    """Post 2-Tag System T = (Sigma, P, H) with deletion number 2."""
    name: str
    productions: Dict[str, str]
    halting_symbols: Set[str]

    def alphabet(self) -> List[str]:
        syms: Set[str] = set(self.productions.keys()) | set(self.halting_symbols)
        for prod in self.productions.values():
            syms.update(prod)
        return sorted(syms)

    def validate(self) -> None:
        url_safe = re.compile(r"^[A-Za-z0-9\-]+$")
        for sym, prod in self.productions.items():
            if len(sym) != 1 or not url_safe.match(sym):
                raise ValueError(f"Tag symbol must be 1 URL-safe char, got {sym!r}")
            if prod and not url_safe.match(prod):
                raise ValueError(f"Production must be URL-safe, got {prod!r}")
        for sym in self.halting_symbols:
            if sym in self.productions:
                raise ValueError(f"Halting symbol {sym!r} cannot have a production")


def simulate_tag(ts: TagSystem, word: str, max_steps: int = 100_000) -> Tuple[str, int]:
    """Reference Python simulator for a 2-Tag System."""
    ts.validate()
    cur = word
    steps = 0
    while len(cur) >= 2 and cur[0] not in ts.halting_symbols and cur[0] in ts.productions:
        if steps >= max_steps:
            raise RuntimeError(f"Exceeded max_steps={max_steps}")
        head = cur[0]
        cur = cur[2:] + ts.productions[head]
        steps += 1
    return cur, steps


def compile_tag_to_cts(
    ts: TagSystem,
    input_word: str,
) -> Tuple[CyclicTagProgram, str, Dict[str, str]]:
    """
    Cook (2004) reduction from an arbitrary k-symbol 2-Tag System T to a
    Cyclic Tag System (2k productions over {0, 1}).

    Each symbol a_i is encoded as the k-bit one-hot word 0^i 1 0^(k-1-i).
    Halting symbols map to 'h' so the universal CTS halts cleanly and preserves
    the encoded output word in the data string.
    """
    ts.validate()
    alpha = ts.alphabet()
    k = len(alpha)
    enc: Dict[str, str] = {
        sym: ("0" * i) + "1" + ("0" * (k - 1 - i))
        for i, sym in enumerate(alpha)
    }

    def encode_word(w: str) -> str:
        return "".join(enc[ch] for ch in w)

    first_half: List[str] = []
    for sym in alpha:
        if sym in ts.halting_symbols or sym not in ts.productions:
            first_half.append("")
        else:
            first_half.append(encode_word(ts.productions[sym]))
    # Second half of 2k cycle: k empty productions to skip the 2nd deleted symbol
    prods = tuple(first_half + [""] * k)
    return CyclicTagProgram(name=f"CTS({ts.name})", productions=prods), encode_word(input_word), enc


def decode_cts_word(bits: str, enc: Dict[str, str]) -> str:
    """Decode a one-hot encoded CTS bitstring back into 2-Tag symbols."""
    if not bits:
        return ""
    inv = {v: k for k, v in enc.items()}
    k = len(next(iter(enc.values())))
    # Strip trailing 'h' if present
    clean = bits.lstrip("h").rstrip("h")
    if len(clean) % k != 0:
        raise ValueError(f"Bitstring length {len(clean)} not divisible by k={k}: {bits!r}")
    return "".join(inv[clean[i:i + k]] for i in range(0, len(clean), k))


def compile_tag_to_dnr(
    ts: TagSystem,
    mode: Literal["pure", "fast"] = "pure",
    batch_size: int = 15,
) -> Tuple[List[dict], str]:
    """
    Compile a 2-Tag System directly into MV3 DNR rules.json entries.
    - pure mode: |Sigma \\ H| + 1 rules.
    - fast mode: batch_size * |Sigma \\ H| + 1 rules.
    """
    ts.validate()
    if not (1 <= batch_size <= 18):
        raise ValueError("batch_size must be in [1, 18]")

    rules: List[dict] = []
    rid = 1

    if mode == "pure":
        for sym, prod in sorted(ts.productions.items()):
            esc_sym = re.escape(sym)
            next_url = f"{BASE_HOST}/t/\\1{prod}"
            sub = (
                f"data:text/html,<title>RUN:\\1{prod}</title>"
                f"<meta http-equiv='refresh' content='0;url={next_url}'>"
                f"Running {ts.name}: \\1{prod}"
            )
            rules.append({
                "id": rid,
                "priority": 2,
                "action": {"type": "redirect", "redirect": {"regexSubstitution": sub}},
                "condition": {
                    "regexFilter": f"^http://127\\.0\\.0\\.1/t/{esc_sym}.(.*)$",
                    "isUrlFilterCaseSensitive": True,
                    "resourceTypes": ["main_frame"],
                },
            })
            rid += 1

        rules.append({
            "id": rid,
            "priority": 1,
            "action": {
                "type": "redirect",
                "redirect": {
                    "regexSubstitution": (
                        f"data:text/html,<title>HALT:\\1</title>"
                        f"<h1>HALT ({ts.name}): \\1</h1>"
                    )
                },
            },
            "condition": {
                "regexFilter": "^http://127\\.0\\.0\\.1/t/(.*)$",
                "isUrlFilterCaseSensitive": True,
                "resourceTypes": ["main_frame"],
            },
        })
        return rules, f"{BASE_HOST}/t/"

    hops = HOP_DIGITS[:batch_size]
    for h_idx, h_char in enumerate(hops):
        next_h = hops[(h_idx + 1) % batch_size]
        is_trampoline = (h_idx == batch_size - 1)
        for sym, prod in sorted(ts.productions.items()):
            esc_sym = re.escape(sym)
            next_url = f"{BASE_HOST}/t/{next_h}/\\1{prod}"
            if is_trampoline:
                sub = (
                    f"data:text/html,<title>RUN:\\1{prod}</title>"
                    f"<meta http-equiv='refresh' content='0;url={next_url}'>"
                    f"Running {ts.name}: \\1{prod}"
                )
            else:
                sub = next_url
            rules.append({
                "id": rid,
                "priority": 2,
                "action": {"type": "redirect", "redirect": {"regexSubstitution": sub}},
                "condition": {
                    "regexFilter": f"^http://127\\.0\\.0\\.1/t/{h_char}/{esc_sym}.(.*)$",
                    "isUrlFilterCaseSensitive": True,
                    "resourceTypes": ["main_frame"],
                },
            })
            rid += 1

    rules.append({
        "id": rid,
        "priority": 1,
        "action": {
            "type": "redirect",
            "redirect": {
                "regexSubstitution": (
                    f"data:text/html,<title>HALT:\\1</title>"
                    f"<h1>HALT ({ts.name}): \\1</h1>"
                )
            },
        },
        "condition": {
            "regexFilter": "^http://127\\.0\\.0\\.1/t/[0-9a-h]/(.*)$",
            "isUrlFilterCaseSensitive": True,
            "resourceTypes": ["main_frame"],
        },
    })
    return rules, f"{BASE_HOST}/t/0/"


# =============================================================================
# 2. Deterministic Single-Tape Turing Machine Data Shape, Simulator & Compiler
# =============================================================================

Direction = Literal["L", "R"]


@dataclass(frozen=True)
class TuringMachine:
    """
    Deterministic single-tape Turing Machine M = (Q, Gamma, blank, delta, q0, q_halt).
    Tape symbols must be single URL-safe chars excluding '_'.
    State names must be alphanumeric without '_'.
    """
    name: str
    blank: str
    start_state: str
    halt_states: Set[str]
    transitions: Dict[Tuple[str, str], Tuple[str, str, Direction]]

    def validate(self) -> None:
        sym_re = re.compile(r"^[A-Za-z0-9\-]$")
        state_re = re.compile(r"^[A-Za-z0-9]+$")
        if not sym_re.match(self.blank):
            raise ValueError(f"Invalid blank symbol: {self.blank!r}")
        if not state_re.match(self.start_state):
            raise ValueError(f"Invalid start_state: {self.start_state!r}")
        for st in self.halt_states:
            if not state_re.match(st):
                raise ValueError(f"Invalid halt state: {st!r}")
        for (q, a), (q2, b, d) in self.transitions.items():
            if not (state_re.match(q) and state_re.match(q2)):
                raise ValueError(f"Invalid state in transition {(q, a)} -> {(q2, b, d)}")
            if not (sym_re.match(a) and sym_re.match(b)):
                raise ValueError(f"Invalid symbol in transition {(q, a)} -> {(q2, b, d)}")
            if d not in ("L", "R"):
                raise ValueError(f"Invalid direction: {d!r}")


def encode_tm_config(left: str, state: str, right: str, blank: str) -> str:
    if not right:
        right = blank
    return f"{left}_{state}_{right}"


def simulate_tm(
    tm: TuringMachine,
    tape_input: str,
    max_steps: int = 100_000,
) -> Tuple[str, str, int]:
    tm.validate()
    left = ""
    state = tm.start_state
    right = tape_input if tape_input else tm.blank
    steps = 0

    while state not in tm.halt_states and (state, right[0]) in tm.transitions:
        if steps >= max_steps:
            raise RuntimeError(f"TM exceeded max_steps={max_steps}")
        q2, write_sym, direction = tm.transitions[(state, right[0])]
        rest_right = right[1:]
        if direction == "R":
            left = left + write_sym
            right = rest_right if rest_right else tm.blank
        else:
            if left:
                right = left[-1] + write_sym + rest_right
                left = left[:-1]
            else:
                right = tm.blank + write_sym + rest_right
        state = q2
        steps += 1

    final_cfg = f"{left}_{state}_{right}"
    trimmed = (left + right).strip(tm.blank)
    return final_cfg, trimmed, steps


def compile_tm_to_dnr(
    tm: TuringMachine,
    mode: Literal["pure", "fast"] = "pure",
    batch_size: int = 10,
) -> Tuple[List[dict], str]:
    tm.validate()
    if not (1 <= batch_size <= 18):
        raise ValueError("batch_size must be in [1, 18]")

    rules: List[dict] = []
    rid = 1
    B = tm.blank

    def add_tm_rules_for_hop(
        path_prefix_re: str,
        next_prefix_url: str,
        is_trampoline: bool,
    ) -> None:
        nonlocal rid
        for (q, a), (q2, b, direction) in sorted(tm.transitions.items()):
            ea = re.escape(a)
            if direction == "R":
                cases = [
                    (
                        f"^{path_prefix_re}([^_]*)_{q}_{ea}(.)(.*)$",
                        f"\\1{b}_{q2}_\\2\\3",
                        3,
                    ),
                    (
                        f"^{path_prefix_re}([^_]*)_{q}_{ea}$",
                        f"\\1{b}_{q2}_{B}",
                        2,
                    ),
                ]
            else:
                cases = [
                    (
                        f"^{path_prefix_re}([^_]*)(.)_{q}_{ea}(.*)$",
                        f"\\1_{q2}_\\2{b}\\3",
                        3,
                    ),
                    (
                        f"^{path_prefix_re}_{q}_{ea}(.*)$",
                        f"_{q2}_{B}{b}\\1",
                        2,
                    ),
                ]

            for regex_filter, cfg_sub, prio in cases:
                target_url = f"{next_prefix_url}{cfg_sub}"
                if is_trampoline:
                    sub = (
                        f"data:text/html,<title>RUN:{cfg_sub}</title>"
                        f"<meta http-equiv='refresh' content='0;url={target_url}'>"
                        f"Running {tm.name}: {cfg_sub}"
                    )
                else:
                    sub = target_url
                rules.append({
                    "id": rid,
                    "priority": prio,
                    "action": {"type": "redirect", "redirect": {"regexSubstitution": sub}},
                    "condition": {
                        "regexFilter": regex_filter,
                        "isUrlFilterCaseSensitive": True,
                        "resourceTypes": ["main_frame"],
                    },
                })
                rid += 1

    if mode == "pure":
        add_tm_rules_for_hop("http://127\\.0\\.0\\.1/tm/", f"{BASE_HOST}/tm/", True)
        rules.append({
            "id": rid,
            "priority": 1,
            "action": {
                "type": "redirect",
                "redirect": {
                    "regexSubstitution": (
                        f"data:text/html,<title>HALT:\\1</title>"
                        f"<h1>HALT ({tm.name}): \\1</h1>"
                    )
                },
            },
            "condition": {
                "regexFilter": "^http://127\\.0\\.0\\.1/tm/(.*)$",
                "isUrlFilterCaseSensitive": True,
                "resourceTypes": ["main_frame"],
            },
        })
        return rules, f"{BASE_HOST}/tm/"

    hops = HOP_DIGITS[:batch_size]
    for h_idx, h_char in enumerate(hops):
        next_h = hops[(h_idx + 1) % batch_size]
        is_trampoline = (h_idx == batch_size - 1)
        add_tm_rules_for_hop(
            f"http://127\\.0\\.0\\.1/tm/{h_char}/",
            f"{BASE_HOST}/tm/{next_h}/",
            is_trampoline,
        )

    rules.append({
        "id": rid,
        "priority": 1,
        "action": {
            "type": "redirect",
            "redirect": {
                "regexSubstitution": (
                    f"data:text/html,<title>HALT:\\1</title>"
                    f"<h1>HALT ({tm.name}): \\1</h1>"
                )
            },
        },
        "condition": {
            "regexFilter": "^http://127\\.0\\.0\\.1/tm/[0-9a-h]/(.*)$",
            "isUrlFilterCaseSensitive": True,
            "resourceTypes": ["main_frame"],
        },
    })
    return rules, f"{BASE_HOST}/tm/0/"


def write_mv3_extension(out_dir: str, name: str, rules: List[dict]) -> None:
    """Emit a complete, zero-JS Chrome Manifest V3 extension directory."""
    if len(rules) > 1000:
        raise ValueError(
            f"Generated {len(rules)} regex rules, exceeding Chrome MV3 limit of 1000"
        )
    os.makedirs(out_dir, exist_ok=True)
    manifest = {
        "manifest_version": 3,
        "name": name,
        "version": "1.0",
        "permissions": ["declarativeNetRequest"],
        "host_permissions": ["<all_urls>"],
        "declarative_net_request": {
            "rule_resources": [
                {"id": "ruleset_1", "enabled": True, "path": "rules.json"}
            ]
        },
    }
    with open(os.path.join(out_dir, "manifest.json"), "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)
    with open(os.path.join(out_dir, "rules.json"), "w", encoding="utf-8") as f:
        json.dump(rules, f, indent=2)


# =============================================================================
# 3. Built-in Classic Programs
# =============================================================================

def collatz_2tag() -> TagSystem:
    """De Mol (2008) 3-symbol 2-Tag System for the Collatz (3n+1) conjecture."""
    return TagSystem(
        name="Collatz-2Tag",
        productions={"a": "bc", "b": "a", "c": "aaa"},
        halting_symbols=set(),
    )


def unary_double_2tag() -> TagSystem:
    """Even-length halting-by-emptying 2-Tag System: expands (ax)^n Hx to (bx)^(2n), then empties."""
    return TagSystem(
        name="UnaryDouble-2Tag",
        productions={"a": "bxbx", "b": "", "x": ""},
        halting_symbols={"H"},
    )


def unary_add_2tag() -> TagSystem:
    """Even-length halting-by-emptying 2-Tag System: sums (ax)^m (bx)^n Hx into (cx)^(m+n), then empties."""
    return TagSystem(
        name="UnaryAdd-2Tag",
        productions={"a": "cx", "b": "cx", "c": "", "x": ""},
        halting_symbols={"H"},
    )


def unary_multiply_tm() -> TuringMachine:
    """Deterministic single-tape TM computing unary multiplication m * n."""
    B = "B"
    t: Dict[Tuple[str, str], Tuple[str, str, Direction]] = {
        ("q0", "X"): ("q0", "X", "R"),
        ("q0", "1"): ("q1", "X", "R"),
        ("q0", "x"): ("qDone", "x", "L"),
        ("q1", "1"): ("q1", "1", "R"),
        ("q1", "x"): ("q2", "x", "R"),
        ("q2", "Y"): ("q2", "Y", "R"),
        ("q2", "1"): ("q3", "Y", "R"),
        ("q2", "-"): ("q5", "-", "L"),
        ("q2", B): ("q5", "-", "L"),
        ("q3", "1"): ("q3", "1", "R"),
        ("q3", "Y"): ("q3", "Y", "R"),
        ("q3", "-"): ("q3b", "-", "R"),
        ("q3", B): ("q3b", "-", "R"),
        ("q3b", "1"): ("q3b", "1", "R"),
        ("q3b", B): ("q4", "1", "L"),
        ("q4", "1"): ("q4", "1", "L"),
        ("q4", "-"): ("q4", "-", "L"),
        ("q4", "Y"): ("q4", "Y", "L"),
        ("q4", "x"): ("q2", "x", "R"),
        ("q5", "Y"): ("q5", "1", "L"),
        ("q5", "x"): ("q6", "x", "L"),
        ("q6", "1"): ("q6", "1", "L"),
        ("q6", "X"): ("q6", "X", "L"),
        ("q6", B): ("q0", B, "R"),
        ("qDone", "X"): ("qDone", "1", "L"),
        ("qDone", B): ("qHalt", B, "R"),
    }
    return TuringMachine(
        name="UnaryMul-TM",
        blank=B,
        start_state="q0",
        halt_states={"qHalt"},
        transitions=t,
    )
