#!/usr/bin/env python3
"""The import gate of lean-lorentz: only named strict `Causal.*` modules (the DEC-33 pattern).

    python3 scripts/causal_import_gate.py      # exit 1 on a violation

Never `import Causal` (the root, which re-exports every model) and never `CausalScaffold.*`; no
other hub package; and the strict library never imports `LorentzScaffold`.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def imports(src):
    """Every module a Lean source imports. `import` is a keyword of the header only, so with the
    comments stripped each occurrence at the start of a word is an import, whatever its line."""
    src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    src = re.sub(r"--[^\n]*", " ", src)
    return re.findall(r"(?<![\w.])import\s+(?:all\s+)?([^\s]+)", src)


def allowed(m):
    return m == "Mathlib" or m == "Lorentz" or m.startswith(("Mathlib.", "Causal.", "Lorentz.")) \
        or m == "LorentzScaffold" or m.startswith("LorentzScaffold.")


def violations(here):
    bad, seen = [], 0
    for root in ("Lorentz.lean", "Lorentz", "scaffold"):
        top = os.path.join(here, root)
        files = [top] if top.endswith(".lean") and os.path.exists(top) else [
            os.path.join(d, n) for d, _dirs, names in os.walk(top) for n in names if n.endswith(".lean")]
        for path in sorted(files):
            seen += 1
            rel = os.path.relpath(path, here)
            for m in imports(open(path, encoding="utf-8").read()):
                if not allowed(m):
                    bad.append("%s: imports %s" % (rel, m))
                if m.split(".")[0] == "LorentzScaffold" and not rel.startswith("scaffold"):
                    bad.append("%s: the strict library imports %s" % (rel, m))
    if not seen:
        bad.append("no Lean file found")
    return bad, seen


def main():
    bad, seen = violations(HERE)
    for b in bad:
        print("causal_import_gate: FAIL " + b)
    if not bad:
        print("causal_import_gate: ok (%d files)" % seen)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
