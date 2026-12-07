"""
Bounded-exhaustive verification of Theorems 1/3 and Proposition 1 against the
ACTUAL rules emitted by dnr_turing.py (not the paper's templates).

Matching engine: Python `re` (leftmost-first, same as RE2 default for these patterns).
Reference semantics: written independently from the paper's four-case definition.
"""
import itertools, json, random, re, sys
sys.path.insert(0, sys.argv[1])
from dnr_turing import (TuringMachine, compile_tm_to_dnr, compile_universal_cts_to_dnr)

P_TM = "http://127.0.0.1/tm/"
P_CTS = "http://127.0.0.1/cts/"


# ---------- generic DNR single-step model ----------
class Ruleset:
    def __init__(self, rules):
        self.rules = [(r["priority"], re.compile(r["condition"]["regexFilter"]),
                       r["action"]["redirect"]["regexSubstitution"], r["id"]) for r in rules]

    def matches(self, url):
        out = []
        for prio, rx, sub, rid in self.rules:
            m = rx.search(url)
            if m:
                out.append((prio, rid, m, sub))
        return out

    def step(self, url):
        ms = self.matches(url)
        if not ms:
            return None, 0
        pmax = max(m[0] for m in ms)
        top = [m for m in ms if m[0] == pmax]
        assert len(top) == 1, f"AMBIGUOUS at {url!r}: {[t[1] for t in top]}"
        _, rid, m, sub = top[0]
        # RE2 rewrite semantics: backslash + SINGLE digit (Python's m.expand would read \11 as group 11)
        return re.sub(r"\\([0-9])", lambda g: m.group(int(g.group(1))), sub), rid


def idealize(url):
    """Model the browser: a data: doc with meta refresh navigates to its url=."""
    if url.startswith("data:text/html,<title>RUN:"):
        return re.search(r"url=([^']*)'", url).group(1), True   # (next url, committed a document)
    return url, False


# ---------- reference TM semantics (paper's four cases) ----------
def tm_ref_step(delta, halt, cfg):
    l, q, r = cfg
    a = r[0]
    if q in halt or (q, a) not in delta:
        return None
    q2, b, d = delta[(q, a)]
    if d == "R":
        if len(r) >= 2:
            return (l + b, q2, r[1:])
        return (l + b, q2, "B")
    if l:
        return (l[:-1], q2, l[-1] + b + r[1:])
    return ("", q2, "B" + b + r[1:])


def enc(cfg):
    return f"{cfg[0]}_{cfg[1]}_{cfg[2]}"


# =====================================================================
# 1. THEOREM 1, one-step, EXHAUSTIVE over all machines (compositional)
# =====================================================================
def check_tm_one_step(Gamma, states, halt, maxl, maxr):
    nonhalt = [s for s in states if s not in halt]
    pairs = [(q, a) for q in nonhalt for a in Gamma]
    opts = [(q2, b, d) for q2 in states for b in Gamma for d in "LR"]
    # universal ruleset: one 2-rule group per (pair, transition option)
    groups = {}
    for pair in pairs:
        for o in opts:
            tm = TuringMachine("t", "B", nonhalt[0], set(halt), {pair: o})
            rules, _ = compile_tm_to_dnr(tm, "pure")
            # drop display rule (priority 1) -> abstract model; groups keep 2 rules
            groups[(pair, o)] = Ruleset([r for r in rules if r["priority"] >= 2])
    halt_rs = None
    ls = [""] + ["".join(x) for n in range(1, maxl + 1) for x in itertools.product(Gamma, repeat=n)]
    rs = ["".join(x) for n in range(1, maxr + 1) for x in itertools.product(Gamma, repeat=n)]
    n = 0
    for l in ls:
        for q in states:
            for r in rs:
                cfg = (l, q, r)
                url = P_TM + enc(cfg)
                for (pair, o), rs_ in groups.items():
                    ms = rs_.matches(url)
                    delta = {pair: o}
                    ref = tm_ref_step(delta, set(halt), cfg)
                    if ref is None:
                        assert not ms, f"spurious match {cfg} {pair} {o}"
                    else:
                        assert len(ms) == 1, f"{len(ms)} rules match {cfg} {pair} {o}"
                        got, _ = rs_.step(url)
                        # idealize (pure mode wraps in data:)
                        got, _ = idealize(got)
                        assert got == P_TM + enc(ref), f"{cfg} {pair}->{o}: {got} != {P_TM+enc(ref)}"
                    n += 1
    return n, len(groups), len(ls) * len(states) * len(rs)


# =====================================================================
# 2. THEOREM 1 multi-step + PROP 1 (batched) on many machines
# =====================================================================
def run_model(rs, start_url, max_rules, limit_redirects=20):
    """Run the browser model. Returns (list of config payloads seen, halted payload|None, max chain)."""
    url, chain, maxchain, trace = start_url, 0, 0, [start_url]
    for _ in range(max_rules):
        nxt, rid = rs.step(url)
        if nxt is None:
            return trace, None, maxchain
        chain += 1
        maxchain = max(maxchain, chain)
        assert chain <= limit_redirects, "too many redirects in one navigation"
        if nxt.startswith("data:text/html,<title>HALT:"):
            return trace, re.match(r"data:text/html,<title>HALT:(.*?)</title>", nxt).group(1), maxchain
        url, committed = idealize(nxt)
        if committed:
            chain = 0
        trace.append(url)
    return trace, None, maxchain


def strip_hop(url, kind):
    return re.sub(rf"^(http://127\.0\.0\.1/{kind}/)[0-9a-z]/", r"\1", url)


def check_tm_multistep(nmach, seed, Bs):
    rnd = random.Random(seed)
    Gamma, states, halt = ["B", "1", "-"], ["s", "t", "u", "h"], {"h"}
    nonhalt = ["s", "t", "u"]
    opts = [None] + [(q2, b, d) for q2 in states for b in Gamma for d in "LR"]
    steps_total = 0
    for _ in range(nmach):
        delta = {}
        for q in nonhalt:
            for a in Gamma:
                o = rnd.choice(opts)
                if o:
                    delta[(q, a)] = o
        tm = TuringMachine("m", "B", "s", set(halt), dict(delta))
        for B in Bs:
            rules, prefix = (compile_tm_to_dnr(tm, "pure") if B == 1 else compile_tm_to_dnr(tm, "fast", B))
            rs = Ruleset(rules)
            for _ in range(4):
                l = "".join(rnd.choice(Gamma) for _ in range(rnd.randint(0, 3)))
                q = rnd.choice(states)
                r = "".join(rnd.choice(Gamma) for _ in range(rnd.randint(1, 4)))
                # reference trace
                cfg, ref_trace, halted_ref = (l, q, r), [], False
                for _ in range(60):
                    ref_trace.append(enc(cfg))
                    nx = tm_ref_step(delta, halt, cfg)
                    if nx is None:
                        halted_ref = True
                        break
                    cfg = nx
                trace, halted, maxchain = run_model(rs, prefix + enc((l, q, r)), len(ref_trace) + 2)
                proj = [strip_hop(u, "tm")[len(P_TM):] for u in trace]
                assert proj[:len(ref_trace)] == ref_trace, f"trace mismatch B={B}\n{proj[:8]}\n{ref_trace[:8]}"
                if halted_ref:
                    assert halted == enc(cfg), f"halt payload {halted!r} vs {enc(cfg)!r}"
                else:
                    assert halted is None
                assert maxchain <= B, f"chain {maxchain} > B={B}"
                steps_total += len(ref_trace)
    return steps_total


# =====================================================================
# 3. THEOREM 3 (CTS) exhaustive + Prop 1 for R_UTM^(B)
# =====================================================================
def cts_ref_step(prods, w):
    if not w:
        return None
    p0 = prods[0]
    return prods[1:] + [p0], w[1:] + (p0 if w[0] == "1" else "")


def cts_enc(prods, w):
    return ",".join(prods) + "/" + w


def check_cts(maxprod, maxdata, ms=(2, 3), run_steps=40):
    rules, _ = compile_universal_cts_to_dnr("pure")
    rs = Ruleset(rules)
    strs = [""] + ["".join(x) for n in range(1, maxprod + 1) for x in itertools.product("01", repeat=n)]
    datas = [""] + ["".join(x) for n in range(1, maxdata + 1) for x in itertools.product("01", repeat=n)]
    n = 0
    for m in ms:
        for prods in itertools.product(strs, repeat=m):
            prods = list(prods)
            for w in datas:
                url = P_CTS + cts_enc(prods, w)
                ref = cts_ref_step(prods, w)
                ms_ = rs.matches(url)
                hi = [x for x in ms_ if x[0] == 2]
                if ref is None:
                    assert not hi, f"rule1/2 matched on empty data {url}"
                else:
                    assert len(hi) == 1, f"{len(hi)} high-priority matches {url}"
                    got, _ = rs.step(url)
                    got, _ = idealize(got)
                    assert got == P_CTS + cts_enc(*ref), f"{url} -> {got}"
                n += 1
    return n


def check_cts_batched(Bs, nprog, seed):
    rnd = random.Random(seed)
    steps = 0
    for B in Bs:
        rules, prefix = (compile_universal_cts_to_dnr("pure") if B == 1 else compile_universal_cts_to_dnr("fast", B))
        rs = Ruleset(rules)
        for _ in range(nprog):
            m = rnd.randint(2, 4)
            prods = ["".join(rnd.choice("01") for _ in range(rnd.randint(0, 3))) for _ in range(m)]
            w = "".join(rnd.choice("01") for _ in range(rnd.randint(0, 8)))
            ref, cur_p, cur_w = [], list(prods), w
            for _ in range(80):
                ref.append(cts_enc(cur_p, cur_w))
                nx = cts_ref_step(cur_p, cur_w)
                if nx is None:
                    break
                cur_p, cur_w = nx
            trace, halted, maxchain = run_model(rs, prefix + cts_enc(prods, w), len(ref) + 2)
            proj = [strip_hop(u, "cts")[len(P_CTS):] for u in trace]
            assert proj[:len(ref)] == ref, f"CTS trace mismatch B={B}"
            assert maxchain <= B, f"CTS chain {maxchain} > {B}"
            if cts_ref_step(cur_p, cur_w) is None:
                assert halted is not None, "CTS did not reach display rule on empty data"
            steps += len(ref)
    return steps


if __name__ == "__main__":
    import time
    t = time.time()
    n, g, c = check_tm_one_step(["B", "1", "-"], ["s", "t", "h"], ["h"], 4, 4)
    print(f"[Thm1 one-step] {n} (config,transition-option) checks; {g} transition groups x {c} configs : OK  ({time.time()-t:.1f}s)")
    t = time.time()
    n = check_tm_multistep(300, 1, [1, 2, 3, 7, 15, 18])
    print(f"[Thm1 + Prop1 multi-step] {n} traced steps across B in {{1,2,3,7,15,18}}: OK  ({time.time()-t:.1f}s)")
    t = time.time()
    n = check_cts(2, 5, ms=(2, 3))
    print(f"[Thm3 one-step] {n} (program,data) configs, all m in {{2,3}}, productions<=2 bits, data<=5 bits: OK  ({time.time()-t:.1f}s)")
    t = time.time()
    n = check_cts_batched([1, 2, 5, 15, 18], 400, 7)
    print(f"[Thm3 + Prop1 batched] {n} traced CTS steps across B in {{1,2,5,15,18}}: OK  ({time.time()-t:.1f}s)")
