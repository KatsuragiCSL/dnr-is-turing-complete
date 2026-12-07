"""Automated tests for zero-JS MV3 declarativeNetRequest Turing & Universal compilers."""

from __future__ import annotations

import json
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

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
from run_demos import parse_cts_trace_from_urls, run_extension_in_chromium


class TestDnrTuringCompilers(unittest.TestCase):
    def test_universal_cts_has_exact_3_rules_and_pure_re2(self) -> None:
        rules, _ = compile_universal_cts_to_dnr(mode="pure")
        self.assertEqual(len(rules), 3)
        for r in rules:
            self.assertTrue(r["condition"]["isUrlFilterCaseSensitive"])
            self.assertNotIn("(?", r["condition"]["regexFilter"])

    def test_collatz_2tag_reference_and_rule_count(self) -> None:
        ts = collatz_2tag()
        for n in (2, 3, 6, 7):
            final, steps = simulate_tag(ts, "a" * n)
            self.assertEqual(final, "a")
            self.assertGreater(steps, 0)

        pure_rules, _ = compile_tag_to_dnr(ts, mode="pure")
        self.assertEqual(len(pure_rules), 4)

    def test_unary_multiply_tm_reference_grid(self) -> None:
        tm = unary_multiply_tm()
        for m in range(1, 5):
            for n in range(1, 5):
                tape = "1" * m + "x" + "1" * n
                _, trimmed, steps = simulate_tm(tm, tape)
                self.assertGreater(steps, 0)
                self.assertEqual(trimmed, f"{'1'*m}x{'1'*n}-{'1'*(m*n)}")

    def test_mv3_extension_is_strictly_zero_js_and_under_1000_rules(self) -> None:
        tm = unary_multiply_tm()
        rules, _ = compile_tm_to_dnr(tm, mode="fast", batch_size=15)
        self.assertLessEqual(len(rules), 1000)

        with tempfile.TemporaryDirectory() as tmp:
            write_mv3_extension(tmp, "Test TM", rules)
            self.assertEqual(sorted(os.listdir(tmp)), ["manifest.json", "rules.json"])
            with open(os.path.join(tmp, "manifest.json"), encoding="utf-8") as f:
                manifest = json.load(f)
            self.assertEqual(manifest["manifest_version"], 3)
            self.assertNotIn("background", manifest)
            self.assertNotIn("content_scripts", manifest)

    def test_live_chromium_3rule_universal_and_tm(self) -> None:
        # 1. Fixed 3-rule Universal Extension running TWO distinct programs with FULL CDP trace verification!
        rules_u, pref_u = compile_universal_cts_to_dnr(mode="pure")
        with tempfile.TemporaryDirectory() as tmp:
            write_mv3_extension(tmp, "Test 3-Rule UTM", rules_u)

            dbl = unary_double_2tag()
            cts_d, data_d, _ = compile_tag_to_cts(dbl, "axaxaxHx")
            exp_d = simulate_cts_trace(cts_d, data_d)
            got_d, _, urls_d = run_extension_in_chromium(
                tmp, f"{pref_u}{cts_d.encode_prog()}/{data_d}", port=19231, capture_urls=True
            )
            self.assertEqual(got_d, "")
            self.assertEqual(parse_cts_trace_from_urls(urls_d, batched=False), exp_d)

            add_ts = unary_add_2tag()
            cts_a, data_a, _ = compile_tag_to_cts(add_ts, "axaxbxbxbxHx")
            exp_a = simulate_cts_trace(cts_a, data_a)
            got_a, _, urls_a = run_extension_in_chromium(
                tmp, f"{pref_u}{cts_a.encode_prog()}/{data_a}", port=19232, capture_urls=True
            )
            self.assertEqual(got_a, "")
            self.assertEqual(parse_cts_trace_from_urls(urls_a, batched=False), exp_a)

        # 2. Direct Single-Tape TM: 3 * 4 = 12
        tm = unary_multiply_tm()
        rules_m, pref_m = compile_tm_to_dnr(tm, mode="fast", batch_size=15)
        tape = "111x1111"
        exp_cfg, _, _ = simulate_tm(tm, tape)
        start_cfg = encode_tm_config("", tm.start_state, tape, tm.blank)
        with tempfile.TemporaryDirectory() as tmp:
            write_mv3_extension(tmp, "Test Mul", rules_m)
            got_cfg, _, _ = run_extension_in_chromium(tmp, pref_m + start_cfg, port=19233)
        self.assertEqual(got_cfg, exp_cfg)


if __name__ == "__main__":
    unittest.main(verbosity=2)
