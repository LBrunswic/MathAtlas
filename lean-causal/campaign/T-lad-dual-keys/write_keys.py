"""T-lad-dual-keys, step 1: write the 24 `dual` keys of T-tac-ladder-dual-key's keyed.py into
programme/ladder.toml, and refresh the five comments that the keys make stale.

    python3 -I write_keys.py TOOLS LADDER [--dry-run]

TOOLS is tools/ (ladder.py), LADDER the programme/ladder.toml to edit. Every edit is asserted: each
text replaced occurs exactly once, each key goes on the [[property]] block of its id, after its
last key line, and the file parses afterwards with every `dual` equal to KEYS.
"""
import importlib.util
import os
import sys
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS, LADDER = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
DRY = sys.argv[3:] == ["--dry-run"]
sys.path.insert(0, TOOLS)
spec = importlib.util.spec_from_file_location(
    "keyed", os.path.join(HERE, "..", "T-tac-ladder-dual-key", "keyed.py"))
keyed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(keyed)          # sys.argv[1] is TOOLS, which keyed.py puts on the path
KEYS = keyed.KEYS
assert len(KEYS) == 24, len(KEYS)


def toml_value(v):
    if isinstance(v, str):
        return '"%s"' % v
    assert sorted(v) == ["introduces", "lemma"], v
    return '{ introduces = "%s", lemma = "%s" }' % (v["introduces"], v["lemma"])


text = open(LADDER, encoding="utf-8").read()
before = tomllib.loads(text)
assert not any("dual" in p for p in before["property"]), "a dual key is already present"

# ---- the 24 keys
lines = text.split("\n")
out, i, done = [], 0, set()
while i < len(lines):
    out.append(lines[i])
    if lines[i] == "[[property]]":
        j = i + 1
        block = []
        while j < len(lines) and lines[j] and not lines[j].startswith("#") and not lines[j].startswith("["):
            block.append(lines[j])
            j += 1
        ids = [l for l in block if l.startswith("id = ")]
        assert len(ids) == 1, (i, block)
        pid = ids[0].split("=", 1)[1].strip().strip('"')
        out.extend(block)
        if pid in KEYS:
            out.append("dual = %s" % toml_value(KEYS[pid]))
            done.add(pid)
        i = j
        continue
    i += 1
assert done == set(KEYS), set(KEYS) - done
text = "\n".join(out)

# ---- the stale comments
EDITS = [
    ("#   below), so it needs no past form. The schema has no `dual` key; that is T-lad-dual-keys'.\n",
     "#   below), so it needs no past form. That iff is the node's `dual` key (T-lad-dual-keys).\n"),
    ("#   through Causal.Causality.dual_stronglyCausalOn; a consequence), so it needs no past form. The\n"
     "#   schema has no `dual` key; that is T-lad-dual-keys'. A causal_ladder rule pair across C.dual is the\n"
     "#   tactician's, as T-tac-dual-future-one-connected is for future_one_connected.\n",
     "#   through Causal.Causality.dual_stronglyCausalOn; a consequence), so it needs no past form. That\n"
     "#   iff is the node's `dual` key (T-lad-dual-keys), and its causal_ladder rule pair across C.dual is\n"
     "#   in Causal.Ladder.Dual (T-tac-dual-future-one-connected), as future_one_connected's is.\n"),
    ("# predicate's two sides swap, Causal.Causality.dual_hasChronalNeighbour). The node's `dual` lemma\n"
     "# for T-lad-dual-keys.\n",
     "# predicate's two sides swap, Causal.Causality.dual_hasChronalNeighbour). The node's `dual` key\n"
     "# (T-lad-dual-keys).\n"),
    ("# Causal.Causality.dual_futureOneConnectedOn. The node's `dual` lemma for T-lad-dual-keys.\n",
     "# Causal.Causality.dual_futureOneConnectedOn. The node's `dual` key (T-lad-dual-keys).\n"),
    ("# shares). The node's `dual` lemma for T-lad-dual-keys.\n",
     "# shares). The node's `dual` key (T-lad-dual-keys).\n"),
    # the schema in short
    ("#                 any); sort (\"causality\", the default when absent; \"geometry\"; \"pair\": below)\n",
     "#                 any); sort (\"causality\", the default when absent; \"geometry\"; \"pair\": below); dual\n"
     "#                 (its time reversal, on a node of sort causality or pair: T-lad-dual-keys' paragraph)\n"),
]
for old, new in EDITS:
    assert text.count(old) == 1, old
    text = text.replace(old, new)

# ---- the change-log paragraph, after T-lad-record-flrw-future-a's
PARA = open(os.path.join(HERE, "changelog.txt"), encoding="utf-8").read()
assert all(l.startswith("#") for l in PARA.rstrip("\n").split("\n")), "paragraph lines must be comments"
anchor = "#\n# Three sorts of property (T-lad-cbg-geometry-nodes, T-lad-nested-nodes, 2026-11-20); `pair` is\n"
prev = "# Causal/Ladder/Rules.lean nor Causal/Ladder/Test.lean changes (emit-lean --dry-run).\n" + anchor
assert text.count(prev) == 1
text = text.replace(prev, prev[:-len(anchor)] + PARA + anchor)

after = tomllib.loads(text)
got = {p["id"]: p["dual"] for p in after["property"] if "dual" in p}
assert got == KEYS, (set(got) ^ set(KEYS))
strip = lambda d: [{k: v for k, v in p.items() if k != "dual"} for p in d["property"]]
assert strip(after) == strip(before)
for t in after:
    if t != "property":
        assert after[t] == before[t], t
if DRY:
    print("dry run: %d keys, %d comment edits, paragraph of %d lines" % (len(got), len(EDITS),
                                                                       PARA.count("\n")))
else:
    with open(LADDER + ".tmp", "w", encoding="utf-8") as fh:
        fh.write(text)
    os.replace(LADDER + ".tmp", LADDER)
    print("written: %d keys, %d comment edits, paragraph of %d lines" % (len(got), len(EDITS),
                                                                       PARA.count("\n")))
