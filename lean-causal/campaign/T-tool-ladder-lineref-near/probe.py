"""T-tool-ladder-lineref-near: the distances on a ladder, and the long-run probe, read with the hub's
tools/ladder.py against a commit's (HEAD's) tool. Writes nothing; `git show` is its one git call.

    python3 -I -B probe.py HUB [LADDER [OLD_COMMIT]]
"""
import subprocess
import sys
import types

hub = sys.argv[1]
ladder = sys.argv[2] if len(sys.argv) > 2 else hub + "/programme/ladder.toml"
commit = sys.argv[3] if len(sys.argv) > 3 else "HEAD"


def mod(src):
    m = types.ModuleType("ladder")
    m.__file__ = hub + "/tools/ladder.py"
    exec(compile(src, m.__file__, "exec"), m.__dict__)
    return m


new = mod(open(hub + "/tools/ladder.py", encoding="utf-8").read())
old = mod(subprocess.run(["git", "-C", hub, "show", commit + ":tools/ladder.py"], capture_output=True,
                         text=True, check=True).stdout)
text = open(ladder, encoding="utf-8").read()
lines, paras = text.split("\n"), new.prose_paragraphs(text)
print("ladder: %d lines, %d paragraphs; old tool %d violation(s), new tool %d" % (
    text.count("\n"), len(paras), len(old.lineref_violations(text)), len(new.lineref_violations(text))))
print("the Lean line references and the distance to the nearest annotation of their paragraph:")
for what, first, last, pl in paras:
    refs = new.lean_line_refs(pl)
    if refs:
        dates = [(ln, m.group()) for ln, t in pl for m in new.COMMIT.finditer(t)]
        print("  %s %d-%d, annotations %s" % (what, first, last, dates))
        for ln, r in refs:
            print("    line %d %s: %s" % (ln, r, min((abs(ln - d) for d, _ in dates), default=None)))
print("the five longest paragraphs, an undated 'Causal/Ladder/Dual.lean:12' appended to the line farthest"
      " from their annotations (paragraphs unchanged):")
for what, first, last, pl in sorted(paras, key=lambda p: -(p[2] - p[1]))[:5]:
    dates = [ln for ln, t in pl for _ in new.COMMIT.finditer(t)]
    at = max((ln for ln, _ in pl), key=lambda ln: (min((abs(ln - d) for d in dates), default=10**6),
                                                   -abs(ln - (first + last) / 2)))
    t2 = "\n".join(lines[:at - 1] + [lines[at - 1] + " (probe: read at Causal/Ladder/Dual.lean:12)"] + lines[at:])
    assert [p[1:3] for p in new.prose_paragraphs(t2)] == [p[1:3] for p in paras]
    print("  %s %d-%d (%d lines, %d annotations): probe on line %d, %s lines from the nearest: old tool %d"
          " violation(s), new tool %d" % (what, first, last, last - first + 1, len(dates), at,
                                          min((abs(at - d) for d in dates), default=None),
                                          len(old.lineref_violations(t2)), len(new.lineref_violations(t2))))
com = [p for p in paras if p[0] == "comment"]
dated = [p for p in com if any(new.COMMIT.search(t) for _, t in p[3])]
near = sum(1 for p in com for ln, _ in p[3]
           if any(abs(ln - d) <= new.LINEREF_NEAR for d in [l for l, t in p[3] for _ in new.COMMIT.finditer(t)]))
print("comment paragraphs %d (%d lines), dated %d (%d lines: where the old rule let an undated reference"
      " pass); lines within %d of an annotation of their paragraph (where the new one does): %d" % (
          len(com), sum(p[2] - p[1] + 1 for p in com), len(dated), sum(p[2] - p[1] + 1 for p in dated),
          new.LINEREF_NEAR, near))
