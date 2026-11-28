#!/usr/bin/env python3
"""T-tool-ladder-standing-space: the invariants of a docstring-only change, in one process.

    python3 -B -I probe.py <base hub> <new hub> <ladder.toml> <out.json>

For each hub (a scratch tree whose tools/ holds a real copy of ladder.py, kb/0341) it imports that
hub's tools/ladder.py and reports/blueprint/build.py afresh (sys.modules purged between the two),
loads the ladder from <ladder.toml> (a snapshot), and records:
  * standing(e) of every entry of every table (and of [ambient]);
  * check()'s violations and check_line(summary());
  * matrix(), as sorted "a b class" lines;
  * build.py's ladder_block(Lean(), Ledger("ett"), path): the whole block, and its `cons` list;
  * the consequences without `at`: witness, raw standing, standing(), beyond.
Then compares the two and prints PASS or the keys that differ. Nothing is written but <out.json>,
not even bytecode (build.py sits under reports/, which this target does not write).
"""
import importlib.util
import json
import sys

sys.dont_write_bytecode = True
TABLES = ("implies", "fails", "consequence", "transfer", "fact", "open", "property", "edge_hypothesis")
PURGE = ("ladder", "binder", "roadmap", "lease", "build")


def one(hub, path):
    for m in PURGE:
        sys.modules.pop(m, None)
    sys.path.insert(0, hub + "/tools")
    spec = importlib.util.spec_from_file_location("build", hub + "/reports/blueprint/build.py")
    build = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(build)
    ld = build.ld
    assert ld.__file__ == hub + "/tools/ladder.py", ld.__file__
    data = ld.load(path)
    out = {"ladder_py": ld.__file__, "doc_len": len(ld.__doc__)}
    out["standing"] = {k: [ld.standing(e) for e in data.get(k, [])] for k in TABLES}
    out["standing"]["ambient"] = ld.standing(data.get("ambient", {})) if isinstance(data.get("ambient"), dict) else None
    errs = ld.check(data)
    out["errors"] = errs
    out["line"] = ld.check_line(ld.summary(data, errs))
    out["summary"] = ld.summary(data, errs)
    m = ld.matrix(data)
    out["matrix"] = sorted("%s %s %s" % (a, b, v) for (a, b), v in m.items())
    L = build.ladder_block(build.Lean(), build.Ledger("ett"), path)
    out["block"] = json.loads(json.dumps(L, ensure_ascii=False, default=str))
    out["noat"] = [{"witness": c["witness"], "raw": c.get("standing"), "standing": ld.standing(c),
                    "beyond": bc["beyond"], "eh": bc["eh"]}
                   for c, bc in zip(data.get("consequence", []), L["cons"]) if "at" not in c]
    sys.path.pop(0)
    return out


def main(base, new, path, dest):
    a, b = one(base, path), one(new, path)
    diffs = [k for k in a if k not in ("ladder_py", "doc_len") and a[k] != b[k]]
    res = {"base": {k: a[k] for k in ("ladder_py", "doc_len", "line")},
           "new": {k: b[k] for k in ("ladder_py", "doc_len", "line")},
           "consequences": len(a["standing"]["consequence"]), "noat": b["noat"],
           "noat_count": len(b["noat"]), "matrix_pairs": len(a["matrix"]),
           "differences": diffs, "verdict": "PASS" if not diffs else "FAIL"}
    with open(dest, "w", encoding="utf-8") as fh:
        json.dump(res, fh, ensure_ascii=False, indent=1)
    print("probe: base %s (doc %d chars), new %s (doc %d chars)" % (
        a["ladder_py"], a["doc_len"], b["ladder_py"], b["doc_len"]))
    print("probe: %s" % b["line"])
    print("probe: %d consequences, %d without `at`; equal: standing() of every entry, check, line, summary, "
          "matrix (%d pairs), the blueprint's ladder_block -> %s%s" % (
              res["consequences"], res["noat_count"], len(a["matrix"]), res["verdict"],
              "" if not diffs else " (differ: %s)" % ", ".join(diffs)))
    return 0 if not diffs else 1


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:5]))
