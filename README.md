# `declarativeNetRequest` is Turing-complete

**Two static JSON rules** (plus one optional browser display rule, for three rules total) in Chrome Extensions Manifest V3 `declarativeNetRequest` form a Universal Turing Machine—with **zero JavaScript, zero service workers, zero content scripts, and zero backend servers**.

- **Paper (LaTeX + PDF):** [`paper/dnr-is-turing-complete.pdf`](paper/dnr-is-turing-complete.pdf) ([source](paper/dnr-is-turing-complete.tex))
- **Lean 4 mechanization (core library only):** [`lean/`](lean/) (`Regex.lean`, `TmPat.lean`, `Tm.lean`, `Thm1.lean`, `Cts.lean`, plus bounded-exhaustive checker `exhaustive.py`)
- **Visual browser demo extension (zero JS):** [`examples/visual-demo-ext/`](examples/visual-demo-ext/) (60 rules: Universal CTS + Collatz + Unary Multiplication TM)
- **Minimal 3-rule universal extension:** [`examples/universal-3rule-ext/`](examples/universal-3rule-ext/) (`manifest.json` + `rules.json` only)

## How It Works

1. **Idealized DNR (no hop cap):** RE2 `regexFilter` + `redirect.regexSubstitution` + redirect chaining simulates Cook's binary **Cyclic Tag Systems** in **2 static JSON rules** (Rule 1 for leading bit `1`, Rule 2 for leading bit `0`; empty data matches nothing and halts). Adding Rule 3 renders a clean `HALT` page in real browsers.
2. **Real Chromium (`kMaxRedirects = 20`):** Wrapping the target URL in `data:text/html,<meta http-equiv='refresh' content='0;url=...'>` acts as a non-computing, state-carrying clock tick that resets Chromium's redirect counter to zero.
3. **Batching (`B` steps per trampoline):** Prepending a 1-character hop counter (`0..B-1`, conservatively `1 ≤ B ≤ 18`) executes `B - 1` fast in-process HTTP redirects per `data:` trampoline, reaching ~162–190 steps/s at `B = 15`.

## Try It Visually in Your Browser (Zero JS, Zero Server)

1. Open `chrome://extensions` (or `edge://extensions`) and enable **Developer mode**.
2. Click **Load unpacked** and select [`examples/visual-demo-ext/`](examples/visual-demo-ext/) (contains only `manifest.json` and `rules.json`).
3. Paste any of these URLs into the address bar and watch the browser compute step-by-step:
   - **Collatz 2-Tag (`n = 6`, 30 steps):** `http://127.0.0.1/t/aaaaaa`
   - **Collatz 2-Tag (`n = 7`, 128 steps):** `http://127.0.0.1/t/aaaaaaa`
   - **Single-Tape TM Unary Multiplication (`2 × 2 = 4`):** `http://127.0.0.1/tm/_q0_11x11`
   - **Single-Tape TM Unary Multiplication (`2 × 3 = 6`):** `http://127.0.0.1/tm/_q0_11x111`

## Quick Start (Automated CLI Benchmarks)

Requires Python 3.9+ (standard library only, zero `pip` dependencies) and a Chromium-based browser that supports `--load-extension` (e.g., Chromium or Microsoft Edge; branded Google Chrome 137+ disables `--load-extension` on the CLI).

```bash
# Run all 7 live browser demos (including 80/80 and 110/110 full CDP WebSocket trace checks)
python run_demos.py

# Or specify a browser binary explicitly
python run_demos.py --browser /path/to/chromium

# Run the automated test suite (5 unit + live-browser tests)
python -m unittest discover -s tests -v
```

## Live Benchmarks (Windows 10 build 19045, Headless Edge 158 / Chromium 158)

All wall times are single-run measurements from CDP `Page.navigate` to halt (excluding browser startup):

| Benchmark | Model & Program | Mode | DNR Rules | Steps | Verification / Halted Output | Wall Time |
| :--- | :--- | :--- | :---: | :---: | :--- | :---: |
| **Demo 0a** | Universal CTS: `DrainDouble(3)` | Pure (`B=1`) | **3** | 80 | 80/80 CDP trace exact (peak `6 bx` → `ε`) | 5.17 s |
| **Demo 0b** | Universal CTS: `DrainAdd(2, 3)` | Pure (`B=1`) | **same 3** | 110 | 110/110 CDP trace exact (peak `5 cx` → `ε`) | 8.08 s |
| **Demo 0c** | Universal CTS: `DrainAdd(2, 3)` | Fast (`B=15`) | 31 | 110 | 110/110 CDP trace exact (peak `5 cx` → `ε`) | 0.68 s |
| **Demo 1a** | Direct 2-Tag: Collatz (`n=6`) | Pure (`B=1`) | 4 | 30 | `a` | 2.15 s |
| **Demo 1b** | Direct 2-Tag: Collatz (`n=7`) | Fast (`B=15`) | 46 | 128 | `a` | 0.74 s |
| **Demo 2a** | Direct TM: `UnaryMul(3, 4)` | Fast (`B=15`) | 781 (53 pure) | 338 | `111x1111-111111111111` (`12`) | 1.78 s |
| **Demo 2b** | Direct TM: `UnaryMul(2, 5)` | Fast (`B=15`) | 781 (53 pure) | 272 | `11x11111-1111111111` (`10`) | 1.65 s |

## Repository Layout

- `dnr_turing.py` — Zero-dependency compilers: Universal Cyclic Tag (`2–3` rules), Direct 2-Tag (`|Σ \ H| + 1` rules), and Direct Single-Tape Turing Machine (`2|δ| + 1` rules), plus Python reference simulators.
- `run_demos.py` — Portable Chromium finder, zero-dependency CDP WebSocket trace verifier (`Network.requestWillBeSent`), and live demo runner.
- `tests/test_dnr_turing.py` — Unit and live-browser integration test suite.
- `examples/universal-3rule-ext/` — Minimal 3-rule zero-JS MV3 universal extension (`manifest.json` + `rules.json`).
- `examples/visual-demo-ext/` — Terminal-styled visual demo extension (60 rules, zero JS) for watching Collatz, Universal CTS, and TM multiplication live in Chrome/Edge.
- `lean/` — Lean 4 mechanization of Lemma 1, Theorem 1, and Theorem 2 (core library only), plus `exhaustive.py`.
- `paper/` — LaTeX source (`dnr-is-turing-complete.tex`, `references.bib`) and compiled PDF (`dnr-is-turing-complete.pdf`).

## License

MIT
