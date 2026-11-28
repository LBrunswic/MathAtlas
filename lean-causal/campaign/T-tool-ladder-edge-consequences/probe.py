#!/usr/bin/env python3
"""The acceptance probe of T-tool-ladder-edge-consequences, in memory: nothing is written to the ladder.

    python3 -I probe.py HUB [OLD_LADDER_PY]

HUB is a hub whose tools/ladder.py is the tool under test (the repository once installed, or the
scratch hub /tmp/lw of work/sync.sh). It reads HUB/programme/ladder.toml, and in memory

  * appends consequences in the new form, with Lean names from the notes of corresponding_compact
    and past_boundary_chart (NEW, TOML text, so that the form is shown to parse);
  * adds edge_hypotheses = ["past_boundary_chart"] to every existing consequence whose `under`
    cites that id as a word (they are at nodes, and keep their `at`);

then reports: check on the ladder and on the probe (both must be []); the summary lines (equal but
for the count C); the matrix, as `ladder.py matrix` prints it, against the CLI's output on the
ladder; emit_lean and emit_test against Causal/Ladder/Rules.lean and Test.lean; the fixtures
(each EDGE_BREAKAGES entry must give exactly one violation, containing its text); whether each
probe witness's signature mentions the edge hypothesis's Lean name (information only, not a check);
and, given OLD_LADDER_PY (the tool before this target, e.g. `git show 842f1d03:tools/ladder.py >
/tmp/ladder_head.py`; its check is given the names and labels, so where it sits does not matter),
what that tool says of the probe. Writes probe_report.json beside this file and prints a summary.
Run 2026-11-28 on the installed tool: final/probe.out.
"""
import importlib.util
import json
import os
import re
import subprocess
import sys
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))

NEW = '''
[[consequence]]
edge_hypotheses = "corresponding_compact"
statement = "For open embeddings j₁, j₂ of W into T2 spaces X, Y with corresponding_compact, Chruściel's H (the non-Hausdorff points of X, nonHausdorffLeft j₁ j₂) is closed in X (DEC-160's compact form)"
witness = "Causal.Gluing.isClosed_nonHausdorffLeft_of_correspondingCompact"
status = "checked"
under = "a gluing datum j₁ : W → X, j₂ : W → Y, both open embeddings, X and Y T2 (classes on X and Y, not on M: no standing); corresponding_compact for (j₁, j₂), an edge hypothesis and no node (DEC-160)"

[[consequence]]
edge_hypotheses = ["corresponding_compact"]
statement = "Under corresponding_compact, Sbierski's C (correspondingLeft j₁ j₂) is closed in X"
witness = "Causal.Gluing.isClosed_correspondingLeft_of_correspondingCompact"
status = "checked"
under = "a gluing datum j₁ : W → X, j₂ : W → Y, no other hypothesis"

[[consequence]]
edge_hypotheses = ["corresponding_compact"]
statement = "With corresponding_compact for (j₁, j₂) and for (j₂, j₁), the non-Hausdorff points of the gluing of X and Y along W are closed in it"
witness = "Causal.Gluing.isClosed_nonHausdorffPoints_of_correspondingCompact"
status = "checked"
under = "j₁, j₂ open embeddings, X and Y T2; corresponding_compact on both sides (one id: the edge hypothesis read for both orders)"

[[consequence]]
edge_hypotheses = "past_boundary_chart"
statement = "Sbierski 2312.07443 Prop 4.2 read causally: an open W, causally arc-connected and future one-connected, ≤_W antisymmetric, with (A) and (B), has a past boundary chart at no point (refutes the edge hypothesis; its hypotheses at W are no nodes)"
witness = "Causal.Causality.not_pastBoundaryChart_of_flrwType"
status = "checked"
under = "an open W; C causally arc-connected and future one-connected on W, ≤_W antisymmetric (no nodes: properties on W); (A) the chronological future in W of every past-inextensible chronal curve of W is W; (B) every I⁻(x, W) contains a Cauchy surface of W; concludes ¬ past_boundary_chart for every Ũ and p"
standing = ["T2", "second_countable"]

[[consequence]]
at = "is_causal"
edge_hypotheses = "past_boundary_chart"
statement = "In a closed causal ambient (≤ closed in M × M, C causal), (A) alone excludes a past boundary chart of W"
witness = "Causal.Causality.not_pastBoundaryChart_of_flrwTypeA_of_isClosed_le"
status = "checked"
under = "≤ closed in M × M (no node); (A) at W; concludes ¬ past_boundary_chart"
standing = ["T2"]
'''


def load_tool(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def matrix_text(ld, data):
    """`ladder.py matrix`'s output, line for line (main's printing)."""
    edges, amb, out = ld.edges_on(data, None), ld.ambient(data), []
    for (a, b), v in sorted(ld.matrix(data).items()):
        extra = ""
        if v == "implied-standing":
            extra = " (%s)" % ", ".join(ld.needed_standing((a,), b, edges + ld.fact_edges(data, a), amb))
        elif v == "fails-off":
            extra = " (on %s)" % "; ".join(", ".join(w) for w in ld.off_spaces(data, a, b))
        out.append("%-24s %-24s %s%s" % (a, b, v, extra))
    return "\n".join(out) + "\n"


def main(argv):
    hub = os.path.abspath(argv[0])
    old_py = argv[1] if len(argv) > 1 else None
    sys.path.insert(0, os.path.join(hub, "tools"))
    import ladder as ld
    assert os.path.abspath(ld.__file__).startswith(hub), ld.__file__
    with open(ld.FILE, encoding="utf-8") as fh:
        text = fh.read()
    ix = ld.lean_index()
    names, labels = set(ix["decls"]), ld.ett_labels()
    base = tomllib.loads(text)
    probe = tomllib.loads(text.rstrip("\n") + "\n" + NEW)
    keyed = []
    for c in probe["consequence"]:
        if "edge_hypotheses" not in c and re.search(r"(?<!\w)past_boundary_chart(?!\w)", c.get("under", "")):
            c["edge_hypotheses"] = ["past_boundary_chart"]
            keyed.append({"at": c["at"], "witness": c["witness"]})
    rep = {"hub": hub, "ladder": ld.FILE, "appended_toml": NEW.strip("\n"), "key_added_to_existing": keyed}
    eb, ep = ld.check(base, names, labels), ld.check(probe, names, labels)
    sb, sp = ld.summary(base, eb), ld.summary(probe, ep)
    lb, lp = ld.check_line(sb), ld.check_line(sp)
    rep["check"] = {"ladder": eb, "probe": ep, "line_ladder": lb, "line_probe": lp,
                    "lines_equal_but_C": lp.replace(" %d consequences;" % sp["consequences"],
                                                    " %d consequences;" % sb["consequences"]) == lb,
                    "summary_ladder": {k: sb[k] for k in ("consequences", "edge_hypotheses", "edge_consequences")},
                    "summary_probe": {k: sp[k] for k in ("consequences", "edge_hypotheses", "edge_consequences")}}
    cli = subprocess.run([sys.executable, "-B", os.path.join(hub, "tools", "ladder.py"), "matrix"],
                         capture_output=True, text=True, check=True).stdout
    rep["matrix"] = {"probe_equals_ladder": ld.matrix(probe) == ld.matrix(base),
                     "probe_text_equals_cli_on_ladder": matrix_text(ld, probe) == cli,
                     "lines": cli.count("\n")}

    def disk(p):
        with open(p, encoding="utf-8") as fh:
            return fh.read()
    rep["emit"] = {"emitted_equal": ld.emitted(probe, ix) == ld.emitted(base, ix),
                   "facts_equal": ld.emitted_facts(probe, ix) == ld.emitted_facts(base, ix),
                   "Rules.lean": "unchanged" if ld.emit_lean(probe, ix) == disk(ld.RULES) else "would change",
                   "Test.lean": "unchanged" if ld.emit_test(probe, ix) == disk(ld.TEST) else "would change",
                   "dual_keys": ld.has_dual_keys(probe)}
    # information only: does the witness's signature (read off the source) mention the edge's Lean name?
    lean_of = {e["id"]: e["lean"] for e in probe["edge_hypothesis"]}
    mention = []
    for c in probe["consequence"]:
        for i in ld.ids_of(c.get("edge_hypotheses")) or []:
            sig = ix["tsigs"].get(c["witness"])
            stem = lean_of[i].rsplit(".", 1)[1]
            hit = sig is not None and bool(re.search(r"(?<![\w.])(?:[\w.]*\.)?%s(?!\w)" % re.escape(stem),
                                                     " ".join(sig[0]) + " " + sig[1]))
            mention.append({"witness": c["witness"], "edge": i, "signature_read": sig is not None, "mentions": hit})
    rep["mention_information"] = mention
    # the fixtures: every breakage's violations, the new ones exactly one
    ns = {"__name__": "ladder_breakages"}
    bpath = os.path.join(hub, "tools", "fixtures", "ladder", "breakages.py")
    with open(bpath, encoding="utf-8") as fh:
        exec(compile(fh.read(), bpath, "exec"), ns)
    fx = {}
    for name, (want, _) in ns["BREAKAGES"].items():
        errs = ld.check(tomllib.loads(ns["broken"](text, name)), names, labels)
        fx[name] = {"want": want, "violations": len(errs), "named": any(want in e for e in errs),
                    "first": errs[0] if errs else None, "edge": name in ns["EDGE_BREAKAGES"]}
    rep["fixtures"] = fx
    if old_py:
        old = load_tool(old_py, "ladder_head")
        rep["old_tool_on_probe"] = old.check(probe, names, labels)
    out = os.path.join(HERE, "probe_report.json")
    with open(out, "w", encoding="utf-8") as fh:
        json.dump(rep, fh, ensure_ascii=False, indent=1)
        fh.write("\n")
    edge_fx = {k: v for k, v in fx.items() if v["edge"]}
    ok = (not eb and not ep and rep["check"]["lines_equal_but_C"] and rep["matrix"]["probe_equals_ladder"]
          and rep["matrix"]["probe_text_equals_cli_on_ladder"] and rep["emit"]["Rules.lean"] == "unchanged"
          and rep["emit"]["Test.lean"] == "unchanged" and all(v["named"] and v["violations"] for v in fx.values())
          and all(v["violations"] == 1 for v in edge_fx.values()))
    print("probe: check ladder %d, probe %d violations; line equal but C: %s" % (
        len(eb), len(ep), rep["check"]["lines_equal_but_C"]))
    print("probe: %s" % lb)
    print("probe: %s" % lp)
    print("probe: summary %s -> %s" % (rep["check"]["summary_ladder"], rep["check"]["summary_probe"]))
    print("probe: matrix equal %s, text equal to the CLI's %s (%d lines); Rules.lean %s, Test.lean %s" % (
        rep["matrix"]["probe_equals_ladder"], rep["matrix"]["probe_text_equals_cli_on_ladder"], rep["matrix"]["lines"],
        rep["emit"]["Rules.lean"], rep["emit"]["Test.lean"]))
    print("probe: %d consequences appended, the key added to %d existing ones" % (NEW.count("[[consequence]]"), len(keyed)))
    for k, v in edge_fx.items():
        print("probe: fixture %s: %d violation(s): %s" % (k, v["violations"], v["first"]))
    print("probe: %d other fixtures fail, each naming its reason: %s" % (
        len(fx) - len(edge_fx), all(v["named"] for k, v in fx.items() if not v["edge"])))
    print("probe: mentions %d of %d" % (sum(m["mentions"] for m in mention), len(mention)))
    if old_py:
        print("probe: the HEAD tool on the probe: %d violation(s)" % len(rep["old_tool_on_probe"]))
    print("probe: %s" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
