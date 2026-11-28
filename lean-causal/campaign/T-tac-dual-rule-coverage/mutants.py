#!/usr/bin/env python3
"""T-tac-dual-rule-coverage: each mutant of lean-causal/scripts/dual_rule_coverage.py must fail
tests.test_programme.DualRuleCoverage (run: python3 -I lean-causal/campaign/T-tac-dual-rule-coverage/mutants.py)."""
import os, sys, types, unittest, importlib.util
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".."))
sys.path.insert(0, ROOT)
sys.dont_write_bytecode = True
import tests.test_programme as tp
SRC = open(os.path.join(ROOT, "lean-causal/scripts/dual_rule_coverage.py"), encoding="utf-8").read()
MUTANTS = {
    "always-covered": ('"covered" if not all(res["own"].values()) else "uncovered"', '"covered"'),
    "any-message-closes": ('elif len(ms) == 1 and ms[0]["severity"] == "error" and ms[0]["data"].startswith(SUCCEEDED):',
                           'elif ms:'),
    "uncovered-ignored": ('        elif st == "uncovered":\n            why.append', '        elif False:\n            why.append'),
    "dry-run-blind": ('            probs.append(line or', '            pass  # (line or'),
    "exception-for-joint": ('return run["key"] in exceptions and not run.get("erase_instead") and not run.get("joint")',
                            'return run["key"] in exceptions'),
    "block-short": ('        out.append((m.group(1), int(m.group(2)), i + 1, j))', '        out.append((m.group(1), int(m.group(2)), i + 1, j - 1))'),
    "model-one-way": ('            if s == 1 and x in of:\n                new.add((x, 0))', '            pass'),
    "pre-ignored": ('    if not all(res["pre"].values()):\n        res["anomalies"]', '    if False:\n        res["anomalies"]'),
    "control-ignored": ('    if not all(res["control"].values()):\n        res["anomalies"]', '    if False:\n        res["anomalies"]'),
    "rc-ignored": ('    if (rc != 0) != (errors > 0):', '    if False:'),
    "own-direction-ignored": ('(d in (None, "intro") or s == (0 if d == "to" else 1))', 'True'),
    "baseline-optional": ('    if bv is None:\n        why.append', '    if False:\n        why.append'),
    "stale-exception-ok": ('            if st == "covered":\n                why.append', '            if False:\n                why.append'),
    # fix round 1 (AUDIT-1): the end of the file as positive evidence, the exit status, Lean's cap, Lake's freshness
    "rc-any": ('    if rc not in RAN_TO_END:', '    if False:'),
    "sentinel-ignored": ('    if len(sent) != 1:\n        res["anomalies"]', '    if False:\n        res["anomalies"]'),
    "sentinel-order-ignored": ('    elif sent[0] != len(msgs) - 1:', '    elif False:'),
    "sentinel-not-written": ('    lines += ["", "end", "", SENTINEL_LINE, ""]', '    lines += ["", "end", ""]'),
    "sentinel-any-line": ('            and m["line"] in end]', '            ]'),
    "lean-capped": ('LEAN_OPTIONS = ("-DmaxErrors=0",)', 'LEAN_OPTIONS = ()'),
    "freshness-blind": ('    if rc == 0:\n        return None', '    if True:\n        return None'),
}
bad = 0
for name, (old, new) in MUTANTS.items():
    assert SRC.count(old) == 1, name
    mod = types.ModuleType("dual_rule_coverage_mut")
    mod.__file__ = os.path.join(ROOT, "lean-causal/scripts/dual_rule_coverage.py")
    exec(compile(SRC.replace(old, new), mod.__file__, "exec"), mod.__dict__)
    tp.drc = mod
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(tp.DualRuleCoverage)
    r = unittest.TextTestRunner(stream=open(os.devnull, "w"), verbosity=0).run(suite)
    killed = not r.wasSuccessful()
    bad += not killed
    print("%-26s %s (%d failures, %d errors)" % (name, "killed" if killed else "SURVIVED", len(r.failures), len(r.errors)))
print("survivors:", bad)
