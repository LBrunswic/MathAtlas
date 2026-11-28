"""T-lad-dual-keys, step 3: the dual module and its tests, emitted from a keyed ladder, as scratch.

    python3 -I emit_scratch.py TOOLS LADDER [write]

LADDER is the keyed programme/ladder.toml (the live one once installed). Without `write` nothing is
written: the report compares the emitted texts with T-tac-ladder-dual-key's scratch files. With it:
    DualFromLadder.lean       emit_dual's text, as emit-lean would write Causal/Ladder/Dual.lean
    DualFromLadderTest.lean   one file: the edge rules of Rules.lean (emit_lean), the generated dual
                              rules, emit_dual_test's examples and the hand-written examples of
                              Causal/Ladder/DualTest.lean; it imports neither Causal.Ladder.Rules nor
                              the hand-written Causal.Ladder.Dual (keyed.combined asserts it)
Both are imported by nothing. The helpers are keyed.py's (T-tac-ladder-dual-key), unchanged; only
the three header comment lines keyed.combined writes are reworded for this target.
"""
import hashlib
import importlib.util
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS, LADDER = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
WRITE = sys.argv[3:] == ["write"]
sys.path.insert(0, TOOLS)
OLD = os.path.join(HERE, "..", "T-tac-ladder-dual-key")
spec = importlib.util.spec_from_file_location("keyed", os.path.join(OLD, "keyed.py"))
keyed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(keyed)
ld = keyed.ld

COMMENT_OLD = [
    "-- scratch (T-tac-ladder-dual-key): the edge rules of Causal.Ladder.Rules (emit_lean), the dual",
    "-- rules emit_dual generates from the keyed copy of the ladder, and their tests; the hand-written",
    "-- Causal.Ladder.Dual is not imported, directly or transitively."]
COMMENT_NEW = [
    "-- scratch (T-lad-dual-keys): the edge rules of Causal.Ladder.Rules (emit_lean), the dual rules",
    "-- emit_dual generates from the keys of programme/ladder.toml, and their tests; the hand-written",
    "-- Causal.Ladder.Dual is not imported, directly or transitively."]


def sha(t):
    return hashlib.sha256(t.encode("utf-8")).hexdigest()


def main():
    data, ix = ld.load(LADDER), ld.lean_index()
    out = {"ladder": os.path.relpath(LADDER, ld.ROOT), "ladder_sha256": sha(open(LADDER, encoding="utf-8").read())}
    errs = ld.check(data)
    out["check"] = errs or "passes"
    out["check_line"] = ld.check_line(ld.summary(data, errs))
    rev, intro, faults = ld.dual_keys(data, ix)
    out["keys"] = {"reversals": len(rev), "introductions": len(intro), "faults": faults,
                   "by_id": {r["id"]: ({"introduces": r["target"], "lemma": r["lemma"]} if "target" in r
                                       else r["lemma"]) for r in rev + intro},
                   "shapes": {r["id"]: r["shape"] for r in rev + intro},
                   "equal_to_keyed_KEYS": {r["id"]: ({"introduces": r["target"], "lemma": r["lemma"]}
                                                     if "target" in r else r["lemma"]) for r in rev + intro}
                   == keyed.KEYS}
    dual = ld.emit_dual(data, ix)
    gtest = ld.emit_dual_test(data, ix)
    tests = gtest.split("\nopen Lean in\n", 1)[1].splitlines()
    tests = ["open Lean in"] + tests[:-1] + ["", "section", "open Causal Causal.Causality", "",
                                             "-- the hand-written examples of Causal/Ladder/DualTest.lean",
                                             keyed.hand_examples(), "end", "", "end"]
    combined = keyed.combined(data, ix, tests)
    hand = open(os.path.join(keyed.LADDER, "Dual.lean"), encoding="utf-8").read()
    gen_rules, hand_rules = keyed.attribute_rules(dual), keyed.attribute_rules(hand)
    out["rules"] = {"generated": len(gen_rules), "hand_written": len(hand_rules),
                    "hand_written_with_same_name_and_kind": sum(gen_rules.get(n) == k for n, k in hand_rules.items()),
                    "hand_written_only": sorted(set(hand_rules) - set(gen_rules)),
                    "generated_only": {n: gen_rules[n] for n in sorted(set(gen_rules) - set(hand_rules))},
                    "kind_differs": sorted(n for n in hand_rules if n in gen_rules and gen_rules[n] != hand_rules[n])}
    out["theorems"] = {"generated": len(keyed.theorems(dual)), "hand_written": len(keyed.theorems(hand)),
                       "hand_written_not_rules": sorted(set(keyed.theorems(hand)) - set(hand_rules))}
    out["imports"] = keyed.imports(dual)
    out["dual_test_examples"] = gtest.count("\nexample ")
    out["combined_examples"] = combined.count("\nexample ")
    # against T-tac-ladder-dual-key's scratch files
    cmp = {}
    for mine, theirs in ((dual, "DualKeyed.lean"), (gtest, "DualKeyedDualTest.lean"), (combined, "DualKeyedTest.lean")):
        old = open(os.path.join(OLD, theirs), encoding="utf-8").read()
        a, b = old.splitlines(), mine.splitlines()
        cmp[theirs] = {"byte_identical": old == mine, "sha256_old": sha(old), "sha256_new": sha(mine),
                       "differing_lines": [(k + 1, x, y) for k, (x, y) in enumerate(zip(a, b)) if x != y][:20],
                       "length_old_new": (len(a), len(b))}
    out["against_T-tac-ladder-dual-key"] = cmp
    out["rules_lean_unchanged"] = ld.emit_lean(data, ix) == open(ld.RULES, encoding="utf-8").read()
    out["test_lean_unchanged"] = ld.emit_test(data, ix) == open(ld.TEST, encoding="utf-8").read()
    out["dual_generated_while_hand_written"] = ld.dual_generated(data, ix)
    if WRITE:
        for c in COMMENT_OLD:
            assert combined.count(c + "\n") == 1, c
        written = combined
        for c, n in zip(COMMENT_OLD, COMMENT_NEW):
            written = written.replace(c + "\n", n + "\n")
        files = {"DualFromLadder.lean": dual, "DualFromLadderTest.lean": written}
        for name, text in files.items():
            with open(os.path.join(HERE, name), "w", encoding="utf-8") as fh:
                fh.write(text)
        out["written"] = {n: {"sha256": sha(t), "lines": t.count("\n")} for n, t in files.items()}
    print(json.dumps(out, indent=1, ensure_ascii=False, default=sorted))


if __name__ == "__main__":
    main()
