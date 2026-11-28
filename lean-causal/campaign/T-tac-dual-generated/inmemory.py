"""T-tac-dual-generated, step 1: emit in memory with the hand-written Causal.Ladder.Dual and
Causal.Ladder.DualTest out of the index (as after their removal); compare with the campaign files.

    python3 -I inmemory.py TOOLS
Writes nothing; prints JSON.
"""
import copy
import difflib
import hashlib
import json
import os
import sys

TOOLS = os.path.abspath(sys.argv[1])
sys.path.insert(0, TOOLS)
import ladder as ld  # noqa: E402


def sha(t):
    return hashlib.sha256(t.encode("utf-8")).hexdigest()


def main():
    data = ld.load()
    ix = copy.deepcopy(ld.lean_index())
    for m in (ld.DUAL_MODULE, ld.DUAL_TEST_MODULE):
        ix["imports"].pop(m, None)
        ix["generated"].discard(m)
    for n in [n for n, m in ix["decls"].items() if m in (ld.DUAL_MODULE, ld.DUAL_TEST_MODULE)]:
        del ix["decls"][n]
        ix["sigs"].pop(n, None)
        ix["tsigs"].pop(n, None)
    camp = os.path.join(ld.ROOT, "lean-causal", "campaign")
    want = {"Dual": os.path.join(camp, "T-lad-dual-keys", "DualFromLadder.lean"),
            "DualTest": os.path.join(camp, "T-tac-ladder-dual-key", "DualKeyedDualTest.lean")}
    out = {"dual_generated": ld.dual_generated(data, ix)}
    texts = {"Rules": ld.emit_lean(data, ix), "Test": ld.emit_test(data, ix),
             "Dual": ld.emit_dual(data, ix), "DualTest": ld.emit_dual_test(data, ix)}
    for k in ("Dual", "DualTest"):
        ref = open(want[k], encoding="utf-8").read()
        out[k] = {"sha256": sha(texts[k]), "lines": texts[k].count("\n"),
                  "equals_campaign": texts[k] == ref, "campaign_sha256": sha(ref)}
    for k, p in (("Rules", ld.RULES), ("Test", ld.TEST)):
        cur = open(p, encoding="utf-8").read()
        diff = list(difflib.unified_diff(cur.splitlines(), texts[k].splitlines(), lineterm="", n=0))
        out[k] = {"unchanged": cur == texts[k], "diff": diff}
    print(json.dumps(out, indent=1, ensure_ascii=False))


main()
