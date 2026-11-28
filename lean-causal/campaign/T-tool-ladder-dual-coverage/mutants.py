"""T-tool-ladder-dual-coverage: each mutant of HUB/tools/ladder.py, in a scratch hub of its own under
/tmp (tools/ and tests/ copied, everything else symlinked, kb/0341), and the tests it fails. Writes
nothing in HUB.

    python3 -I mutants.py HUB
"""
import os, re, shutil, subprocess, sys, tempfile
SRC = os.path.abspath(sys.argv[1])
TMP = tempfile.mkdtemp(prefix="ldc-mut-")
MUT = {
 "no-rule": ("    if not has_dual_keys(data):\n        return []\n    nodes =",
             "    return []\n    nodes ="),
 "causality-only": ('DUAL_SORTS = ("causality", "pair")', 'DUAL_SORTS = ("causality",)'),
 "geometry-too": ('DUAL_SORTS = ("causality", "pair")', 'DUAL_SORTS = ("causality", "pair", "geometry")'),
 "in-dual-keys": ("    return rev, intro, faults\n",
                  "    faults += [(p.get('id'), 'no dual key') for p in plist if 'dual' not in p and p.get('sort', DEFAULT_SORT) in ('causality', 'pair')]\n    return rev, intro, faults\n"),
 "not-gating": ("        errs += dual_coverage(data)    # T-tool-ladder-dual-coverage: a schema fault, so it gates the contradictions\n",
                ""),
 "valid-keys-only": ("    if not has_dual_keys(data):\n        return []\n    nodes =",
                     "    if not any(isinstance(p, dict) and isinstance(p.get('dual'), str) and p.get('sort', DEFAULT_SORT) != 'geometry' for p in data['property']):\n        return []\n    nodes ="),
}
# not-gating also appends coverage after the contradictions
EXTRA = {"not-gating": ("    if isinstance(text, str):          # T-tool-ladder-lineref-lint",
                        "    errs += dual_coverage(data)\n    if isinstance(text, str):          # T-tool-ladder-lineref-lint")}
TESTS = ["tests.test_programme.LadderDualCoverage", "tests.test_programme.LadderDualKeys",
         "tests.test_programme.LadderFixture", "tests.test_programme.Ladder"]
for name, (a, b) in MUT.items():
    hub = os.path.join(TMP, name)
    shutil.rmtree(hub, ignore_errors=True)
    os.makedirs(hub)
    for x in sorted(e for e in os.listdir(SRC) if not e.startswith(".")):
        s = os.path.join(SRC, x)
        if x in ("tools", "tests"):
            shutil.copytree(s, os.path.join(hub, x), ignore=shutil.ignore_patterns("__pycache__"))
        else:
            os.symlink(s, os.path.join(hub, x))
    p = os.path.join(hub, "tools", "ladder.py")
    t = open(p, encoding="utf-8").read()
    assert t.count(a) == 1, (name, "anchor")
    t = t.replace(a, b)
    if name in EXTRA:
        c, d = EXTRA[name]
        assert t.count(c) == 1, (name, "extra")
        t = t.replace(c, d)
    open(p, "w", encoding="utf-8").write(t)
    r = subprocess.run([sys.executable, "-B", "-m", "unittest", *TESTS], cwd=hub, capture_output=True, text=True)
    failed = sorted(set(re.findall(r"^(?:FAIL|ERROR): (\w+) \(tests\.test_programme\.(\w+)", r.stderr, re.M)))
    print("%-16s %s" % (name, ", ".join("%s.%s" % (c, f) for f, c in failed) or "NOTHING FAILED"))
    shutil.rmtree(hub)
os.rmdir(TMP)
