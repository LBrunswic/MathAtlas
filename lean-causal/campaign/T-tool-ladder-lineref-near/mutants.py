"""T-tool-ladder-lineref-near: in-memory mutants of HUB/tools/ladder.py run against the lineref test
classes of HUB/tests/test_programme.py. Writes nothing.

    python3 -B mutants.py HUB
"""
import io
import sys
import types
import unittest

HUB = sys.argv[1]
sys.path.insert(0, HUB)
sys.path.insert(0, HUB + "/tools")
import tests.test_programme as tp  # noqa: E402

src = open(HUB + "/tools/ladder.py", encoding="utf-8").read()
FAR = "far = [(ln, r) for ln, r in refs if not any(abs(ln - d) <= near for d, _ in dates)]"
MUT = {
    "baseline": [],
    "near=4": [("LINEREF_NEAR = 3\n", "LINEREF_NEAR = 4\n")],
    "near=2": [("LINEREF_NEAR = 3\n", "LINEREF_NEAR = 2\n")],
    "old rule: any sha in the paragraph": [(FAR, "far = [] if dates else refs")],
    "bare :N exempt": [(FAR, FAR.replace("if not any", "if not r.startswith(':') and not any"))],
    "annotations above only": [(FAR, FAR.replace("abs(ln - d) <= near", "0 <= ln - d <= near"))],
    "from the paragraph's first line": [(FAR, FAR.replace("abs(ln - d)", "abs(first - d)"))],
    "nearest not named": [("        if dates:\n            d, sha = min(", "        if False:\n            d, sha = min(")],
    "lists every reference": [("        for ln, r in far:\n            by_line", "        for ln, r in refs:\n            by_line"),
                              (", \".join(r for _, r in far)", ", \".join(r for _, r in refs)")],
    "nearest by line order": [("key=lambda x: (abs(x[0] - at), x[0])", "key=lambda x: x[0]")],
}
for name, reps in MUT.items():
    s = src
    for a, b in reps:
        assert s.count(a) == 1, (name, a)
        s = s.replace(a, b)
    m = types.ModuleType("ladder")
    m.__file__ = HUB + "/tools/ladder.py"
    exec(compile(s, m.__file__, "exec"), m.__dict__)
    tp.ld = m
    suite = unittest.TestSuite(unittest.defaultTestLoader.loadTestsFromTestCase(c)
                               for c in (tp.LadderLineRefNear, tp.LadderLineRefs))
    r = unittest.TextTestRunner(stream=io.StringIO(), verbosity=0).run(suite)
    bad = sorted({t.id().split(".")[-1] for t, _ in r.failures + r.errors})
    print("%-36s ran %d, failing %d: %s" % (name, r.testsRun, len(bad), ", ".join(bad)))
