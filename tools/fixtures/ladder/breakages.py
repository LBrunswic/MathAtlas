#!/usr/bin/env python3
"""Breakages of a copy of programme/ladder.toml: one per rule `tools/ladder.py check` gained with
T-tool-ladder-py (and its successors: the `dual` key's, T-tac-ladder-dual-key; a consequence's
edge_hypotheses key, T-tool-ladder-edge-consequences, whose ids its `under` names,
T-tool-ladder-under-names; the line-reference lint,
T-tool-ladder-lineref-lint, and its distance bound, T-tool-ladder-lineref-near; a key on every
causality- and pair-sort node of a keyed ladder, T-tool-ladder-dual-coverage). Each must make the
check fail, with the violation named here; each of EDGE_BREAKAGES, LINEREF_BREAKAGES and
COVERAGE_BREAKAGES with that one violation only.

    python3 breakages.py --list                 the breakage names, one per line
    python3 breakages.py LADDER NAME OUT        write LADDER broken by NAME to OUT

A breakage APPENDS entries to the ladder (TOML lets an array of tables continue anywhere), built
from the ids and witnesses the ladder already has, so that the keeper's edits do not stale it. The
breakages of EDIT_BREAKAGES delete a line instead (a key cannot be taken from a node by appending):
each finds its node by what the ladder says of it, and asserts that the ladder then reads as before
but for that one key. tests/test_programme.py imports BREAKAGES and checks each in-process; run.sh
drives the CLI.
"""
import os
import re
import sys
import tomllib


def _q(x):
    return '"%s"' % x


def ids(x):
    return x if isinstance(x, list) else [x]


def _lst(xs):
    return "[%s]" % ", ".join(_q(x) for x in xs)


def picks(data):
    """The ids and witnesses a breakage is built from; an AssertionError if the ladder lacks one."""
    props = data["property"]
    cau = [p["id"] for p in props if p.get("sort", "causality") == "causality"]
    pair = [p["id"] for p in props if p.get("sort") == "pair"]
    edge = next(e for e in data["implies"] if e.get("status") == "checked")
    conj = next(e for e in data["implies"] if isinstance(e.get("from"), list) and len(e["from"]) > 1)
    cons = next(e for e in data["consequence"] if "." in e["witness"])
    fail = data["fails"][0]
    bare = next(e for e in data["implies"] if e.get("status") == "checked" and not e.get("standing"))
    fact = data["fact"][0]
    eh = next((e["id"] for e in data.get("edge_hypothesis", []) if e.get("id")), None)
    eh_lean = next((e["lean"] for e in data.get("edge_hypothesis", []) if e.get("lean")), None)
    srt = {q["id"]: q.get("sort", "causality") for q in props}
    other = next(q["id"] for q in props if srt[q["id"]] == srt[fact["property"]] and q["id"] != fact["property"])
    assert len(cau) >= 2 and pair, "the ladder needs two causality-sort properties and one pair-sort one"
    assert eh, "the ladder needs an [[edge_hypothesis]]"
    return {"c1": cau[0], "c2": cau[1], "pair": pair[0], "edge": edge, "conj": conj, "cons": cons, "eh": eh,
            "eh_lean": eh_lean,
            "fail": fail, "bare": bare, "fact": fact, "fact_other": other, "lean": props[0]["lean"],
            "props": props, "pair_lean": next(q["lean"] for q in props if q.get("sort") == "pair")}


def _implies(e, extra=""):
    return "\n[[implies]]\nfrom = %s\nto = %s\nwitness = %s\nstatus = \"checked\"\n%s" % (
        _lst(e["from"] if isinstance(e["from"], list) else [e["from"]]), _q(e["to"]), _q(e["witness"]), extra)


def _consequence(at, witness, extra=""):
    return "\n[[consequence]]\nat = %s\nstatement = \"fixture\"\nwitness = %s\nstatus = \"checked\"\n%s" % (
        at, _q(witness), extra)


def _edge_consequence(eh, witness, at=None, extra="", under=True):
    """A [[consequence]] with an edge_hypotheses key (the TOML value `eh`), and `at` only if given. Its
    `under` names the ids of `eh`, or is the text `under`, or is absent (None)."""
    if under is True:
        under = "fixture: %s" % eh.replace('"', "")
    if under is not None:
        extra += "under = %s\n" % _q(under)
    return "\n[[consequence]]\n%sedge_hypotheses = %s\nstatement = \"fixture\"\nwitness = %s\nstatus = \"checked\"\n%s" % (
        "" if at is None else "at = %s\n" % at, eh, _q(witness), extra)


# name -> (a substring of the violation it must cause, data -> the TOML text appended)
BREAKAGES = {
    "standing-word": ("unknown standing word 'Hausdorff'",
                      lambda p: _implies(p["edge"], 'standing = ["Hausdorff"]\n')),
    "standing-word-r1": ("unknown standing word 'R_1'",
                         lambda p: _implies(p["edge"], 'standing = ["R_1"]\n')),
    "standing-not-a-list": ("standing must be a list of words",
                            lambda p: _implies(p["edge"], 'standing = "T1"\n')),
    "unknown-key": ("unknown key 'standnig'",
                    lambda p: _implies(p["edge"], 'standnig = ["T1"]\n')),
    "unknown-table": ("unknown table 'implication'",
                      lambda p: "\n[[implication]]\nfrom = [%s]\nto = %s\n" % (_q(p["c1"]), _q(p["c2"]))),
    "suffix-name": ("witness not found in lean-causal (a full name)",
                    lambda p: _consequence(_q(p["cons"]["at"] if isinstance(p["cons"]["at"], str) else p["cons"]["at"][0]),
                                           p["cons"]["witness"].rsplit(".", 1)[1])),
    "at-unknown": ("unknown property 'no_such_property'",
                   lambda p: _consequence(_lst([p["c1"], "no_such_property"]), p["cons"]["witness"])),
    "at-empty": ("missing at", lambda p: _consequence("[]", p["cons"]["witness"])),
    "at-two-sorts": ("joins two sorts", lambda p: _consequence(_lst([p["c1"], p["pair"]]), p["cons"]["witness"])),
    "label": ("label def:no_such_label is not a label of papers/ett/ledger/ledger.json",
              lambda p: "\n[[property]]\nid = \"zz_fixture\"\nlean = %s\nlabel = \"def:no_such_label\"\nwhat = \"x\"\n"
              % _q(p["lean"])),
    "sort-unknown": ("sort 'spacetime' is not one of",
                     lambda p: "\n[[property]]\nid = \"zz_fixture\"\nlean = %s\nsort = \"spacetime\"\nwhat = \"x\"\n"
                     % _q(p["lean"])),
    "implies-two-sorts": ("joins two sorts",
                          lambda p: _implies({"from": [p["c1"]], "to": p["pair"], "witness": p["edge"]["witness"]})),
    "open-two-sorts": ("joins two sorts",
                       lambda p: "\n[[open]]\nfrom = %s\nto = %s\nnote = \"x\"\n" % (_q(p["c1"]), _q(p["pair"]))),
    "fails-list-contradiction": ("contradiction: counterexample",
                                 lambda p: "\n[[fails]]\nfrom = %s\nto = %s\nwitness = %s\nstatus = \"checked\"\n" % (
                                     _lst(p["conj"]["from"]), _q(p["conj"]["to"]), _q(p["fail"]["witness"]))),
    # T-tool-ladder-space: a counterexample OFF the ambient (space T0) refutes nothing on ETT's
    # spacetimes, but check still reads it on its own space: one that has its `to` by an edge valid
    # on every space is a contradiction.
    "fails-off-contradiction": ("contradiction: counterexample",
                                lambda p: "\n[[fails]]\nfrom = %s\nto = %s\nwitness = %s\nstatus = \"checked\"\n"
                                "space = [\"T0\"]\n" % (_lst(ids(p["bare"]["from"])), _q(p["bare"]["to"]),
                                                          _q(p["fail"]["witness"]))),
    # T-tool-ladder-py-2: a [[fact]] is had by every space of its sort, so a counterexample lacking it
    # is a contradiction; a fact names a property. (The backward reading of conjunctive edges adds no
    # contradiction the forward one misses, so it has no breakage: tests/test_programme.py checks
    # what it classifies.)
    "fact-contradiction": ("contradiction: counterexample",
                           lambda p: "\n[[fails]]\nfrom = %s\nto = %s\nwitness = %s\nstatus = \"checked\"\n" % (
                               _lst([p["fact_other"]]), _q(p["fact"]["property"]), _q(p["fail"]["witness"]))),
    "fact-unknown-property": ("unknown property 'no_such_property'",
                              lambda p: "\n[[fact]]\nproperty = \"no_such_property\"\nwitness = %s\n"
                              "status = \"checked\"\n" % _q(p["fact"]["witness"])),
    "fails-space-word": ("unknown space word 'hausdorff'",
                         lambda p: "\n[[fails]]\nfrom = %s\nto = %s\nwitness = %s\nstatus = \"checked\"\n"
                         "space = [\"hausdorff\"]\n" % (_q(p["fail"]["from"]) if isinstance(p["fail"]["from"], str)
                                                       else _lst(p["fail"]["from"]), _q(p["fail"]["to"]),
                                                       _q(p["fail"]["witness"]))),
    "transfer-sorts": ("is of sort causality, not pair",
                       lambda p: "\n[[transfer]]\npair = %s\nproperty = %s\nwitness = %s\nstatus = \"checked\"\n" % (
                           _q(p["c1"]), _q(p["c2"]), _q(p["edge"]["witness"]))),
    "transfer-witness-and-counterexample": (
        "exactly one of witness",
        lambda p: "\n[[transfer]]\npair = %s\nproperty = %s\nwitness = %s\ncounterexample = %s\nstatus = \"checked\"\n" % (
            _q(p["pair"]), _q(p["c1"]), _q(p["edge"]["witness"]), _q(p["fail"]["witness"]))),
    "ambient-word": ("ambient: unknown standing word 'Hausdorff'",
                     lambda p: '\n[ambient]\nstanding = ["Hausdorff"]\n'),
    "transfer-direction": ("direction must be one of",
                           lambda p: "\n[[transfer]]\npair = %s\nproperty = %s\ndirection = \"down\"\nwitness = %s\n"
                           "status = \"checked\"\n" % (_q(p["pair"]), _q(p["c1"]), _q(p["edge"]["witness"]))),
    "transfer-vacuous": ("vacuous",
                         lambda p: "\n[[transfer]]\npair = %s\nproperty = %s\nnarrower = [%s]\nwitness = %s\n"
                         "status = \"checked\"\n" % (_q(p["pair"]), _q(p["c1"]), _q(p["c1"]), _q(p["edge"]["witness"]))),
    # T-tool-ladder-edge-hypotheses: an edge hypothesis's Lean name resolves, and its id is no property id.
    "edge-hypothesis-lean": ("Lean definition Causal.no_such_edge_hypothesis not found",
                             lambda p: "\n[[edge_hypothesis]]\nid = \"eh_fixture\"\nlean = \"Causal.no_such_edge_hypothesis\"\n"
                                       "what = \"fixture\"\n"),
    "edge-hypothesis-id-clash": ("id is a [[property]] id",
                                 lambda p: "\n[[edge_hypothesis]]\nid = %s\nlean = %s\nwhat = \"fixture\"\n" % (
                                     _q(p["c1"]), _q(p["lean"]))),
    "transfer-contradiction": (
        "contradiction: transfer",
        lambda p: ("\n[[transfer]]\npair = %s\nproperty = %s\nwitness = %s\nstatus = \"checked\"\n"
                   "\n[[transfer]]\npair = %s\nproperty = %s\ncounterexample = %s\nstatus = \"checked\"\n") % (
            _q(p["pair"]), _q(p["c1"]), _q(p["edge"]["witness"]), _q(p["pair"]), _q(p["c1"]), _q(p["fail"]["witness"]))),
}


# T-tac-ladder-dual-key: the `dual` key. A breakage cannot add a key to a node of the ladder (TOML
# closes a table once the next one starts), so it appends fixture nodes `zz_*` carrying the keys.
# The library names they use are the shipped ladder's (DUAL_LIB): the definitions of causally_open
# and causally_open_future, their keys, which the generated Causal/Ladder/Dual.lean cites, and the
# witness of the edge between them; the lemmas a key may not name are found in the Lean index
# (lean_index), so that a move in the library does not stale them.
DUAL_LIB = {"two": "Causal.Causality.CausallyOpen", "one": "Causal.Causality.CausallyOpenFuture",
            "two_key": "Causal.Causality.dual_causallyOpen", "intro": "Causal.Causality.causallyOpen_iff",
            "edge": "Causal.Causality.CausallyOpen.future"}


def _ladder_module():
    try:
        import ladder
    except ImportError:
        sys.path.insert(0, os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
        import ladder
    return ladder


def _index_pick(kind):
    """A theorem of lean-causal stated as a time-reversal iff whose module imports a model
    (kind 'model') or Causal.Ladder.Rules (kind 'rules'); any theorem there if none is an iff."""
    ld = _ladder_module()
    ix = ld.lean_index()

    def bad(n):
        m = ix["decls"][n]
        if kind == "model":
            return ld.model_path(m, ix["imports"]) is not None
        chain = ld.import_chain(m, ix["imports"], ld.RULES_MODULE)
        return chain is not None and len(chain) > 1 and ld.model_path(m, ix["imports"]) is None
    names = sorted(n for n in ix["tsigs"] if bad(n))
    assert names, "no theorem of lean-causal in a module importing %s" % kind
    iffs = [n for n in names if not ix["tsigs"][n][0] and "dual" in (ix["tsigs"][n][1] or "") and "↔" in ix["tsigs"][n][1]]
    return (iffs or names)[0]


def _node(i, lean, dual, sort=None):
    key = _q(dual) if isinstance(dual, str) else "{ %s }" % ", ".join("%s = %s" % (k, _q(v)) for k, v in dual.items())
    return "\n[[property]]\nid = %s\nlean = %s\nwhat = \"fixture\"\n%sdual = %s\n" % (
        _q(i), _q(lean), "sort = %s\n" % _q(sort) if sort else "", key)


def _geo(p):
    return next(q["lean"] for q in p["props"] if q.get("sort") == "geometry")


DUAL_BREAKAGES = {
    # the four of the target's acceptance
    "dual-not-found": ("dual: lemma 'Causal.Causality.no_such_dual' not found in lean-causal (a full name)",
                       lambda p: _node("zz_fixture", DUAL_LIB["two"], "Causal.Causality.no_such_dual")),
    "dual-geometry": ("dual: a geometry node has no time reversal",
                      lambda p: _node("zz_fixture", _geo(p), DUAL_LIB["two_key"], sort="geometry")),
    "dual-introduces-one-sided": (
        "dual: introduces zz_one, a one-sided node (its own key is an introduction)",
        lambda p: (_node("zz_two", DUAL_LIB["two"], DUAL_LIB["two_key"])
                   + _node("zz_one", DUAL_LIB["one"], {"introduces": "zz_two", "lemma": DUAL_LIB["intro"]})
                   + _node("zz_bad", DUAL_LIB["one"], {"introduces": "zz_one", "lemma": DUAL_LIB["intro"]}))),
    "dual-imports-rules": ("which imports Causal.Ladder.Rules",
                           lambda p: _node("zz_fixture", DUAL_LIB["two"], _index_pick("rules"))),
    # the other checks of the key
    "dual-model-layer": ("which imports a model", lambda p: _node("zz_fixture", DUAL_LIB["two"], _index_pick("model"))),
    "dual-shape": ("is neither `C.dual.P ↔ C.P` nor `C.P → C.dual.P`",
                   lambda p: _node("zz_fixture", DUAL_LIB["two"], DUAL_LIB["edge"])),
    "dual-introduces-keyless": (
        "dual: introduces zz_two, which carries no two-sided dual key",
        lambda p: ("\n[[property]]\nid = \"zz_two\"\nlean = %s\nwhat = \"fixture\"\n" % _q(DUAL_LIB["two"])
                   + _node("zz_one", DUAL_LIB["one"], {"introduces": "zz_two", "lemma": DUAL_LIB["intro"]}))),
    "dual-pair-introduction": ("dual: an introduction is the key of a one-sided node of sort causality",
                               lambda p: _node("zz_fixture", p["pair_lean"],
                                               {"introduces": p["c1"], "lemma": DUAL_LIB["intro"]}, sort="pair")),
    "dual-introduction-shape": (
        "is none of `C.Q ↔ C.P ∧ C.dual.P` and",
        lambda p: (_node("zz_two", DUAL_LIB["two"], DUAL_LIB["two_key"])
                   + _node("zz_one", DUAL_LIB["one"], {"introduces": "zz_two", "lemma": DUAL_LIB["two_key"]}))),
    # another node's lemma whose name the node's only starts (the audit of T-tac-ladder-dual-key):
    # strongly_causal keyed with the lemma of strongly_causal_open
    "dual-prefix-name": ("is `C.dual.P ↔ C.P` for a P other than Causal.Causality.StronglyCausal",
                         lambda p: _node("zz_fixture", "Causal.Causality.StronglyCausal",
                                         "Causal.Causality.dual_stronglyCausalOpen")),
    # a two-sided r, r ⇒ p, p one-sided introducing a two-sided q: a counterexample with r and
    # without q is no contradiction on C alone, and is one across time reversal
    "dual-contradiction": (
        "contradiction across time reversal: counterexample",
        lambda p: (_node("zz_r", DUAL_LIB["two"], DUAL_LIB["two_key"])
                   + _node("zz_p", DUAL_LIB["one"], {"introduces": "zz_q", "lemma": DUAL_LIB["intro"]})
                   + _node("zz_q", DUAL_LIB["two"], DUAL_LIB["two_key"])
                   + _implies({"from": ["zz_r"], "to": "zz_p", "witness": DUAL_LIB["edge"]})
                   + "\n[[fails]]\nfrom = \"zz_r\"\nto = \"zz_q\"\nwitness = %s\nstatus = \"checked\"\n" % _q(
                       p["fail"]["witness"]))),
}
BREAKAGES.update(DUAL_BREAKAGES)


# T-tool-ladder-dual-coverage: on a keyed ladder (some [[property]] carries a `dual` key) every node
# of sort causality or pair carries one. Each breakage leaves one such node keyless and causes exactly
# that one violation: a two-sided node's key deleted (the first that no introduction names, so that
# no introduction loses its target), a one-sided node's key deleted, and a keyless pair node
# appended. Two breakages above append a keyless causality-sort node for a rule of their own, label
# and dual-introduces-keyless, so on the keyed shipped ladder they carry this violation beside the
# one they name; tests/test_programme.py pins which breakages carry it.
COVERAGE = "no dual key, on a keyed ladder ("
_HEAD = re.compile(r"\[{1,2}[A-Za-z_][\w.]*\]{1,2}\s*(#.*)?$")


def two_sided_free(p):
    """The first two-sided causality-sort node (its key a lemma) that no introduction names."""
    named = {q["dual"].get("introduces") for q in p["props"] if isinstance(q.get("dual"), dict)}
    return next(q["id"] for q in p["props"] if q.get("sort", "causality") == "causality"
                and isinstance(q.get("dual"), str) and q["id"] not in named)


def one_sided(p):
    """The first one-sided node (its key an introduction)."""
    return next(q["id"] for q in p["props"] if isinstance(q.get("dual"), dict))


def drop_key(text, pid):
    """`text` with the one `dual = …` line of the [[property]] `pid` deleted, asserting that the
    ladder then parses to the same tables but for that node's key."""
    lines = text.split("\n")
    heads = [i for i, line in enumerate(lines) if _HEAD.match(line)] + [len(lines)]
    own = re.compile(r'id\s*=\s*"%s"\s*(#.*)?$' % re.escape(pid))
    hits = [j for a, b in zip(heads, heads[1:]) if lines[a].startswith("[[property]]")
            and any(own.match(line) for line in lines[a + 1:b])
            for j in range(a + 1, b) if re.match(r"dual\s*=", lines[j])]
    assert len(hits) == 1, "property %s: %d `dual =` lines, not one" % (pid, len(hits))
    out = "\n".join(lines[:hits[0]] + lines[hits[0] + 1:])
    want = tomllib.loads(text)
    want["property"] = [{k: v for k, v in q.items() if not (q.get("id") == pid and k == "dual")}
                        for q in want["property"]]
    assert tomllib.loads(out) == want, "deleting the `dual =` line of %s changed more than its key" % pid
    return out


COVERAGE_BREAKAGES = {
    "dual-key-removed": (COVERAGE, lambda text, p: drop_key(text, two_sided_free(p))),
    "dual-introduction-removed": (COVERAGE, lambda text, p: drop_key(text, one_sided(p))),
    "dual-pair-keyless": ("property zz_fixture: " + COVERAGE,
                          lambda p: "\n[[property]]\nid = \"zz_fixture\"\nlean = %s\nsort = \"pair\"\nwhat = \"fixture\"\n"
                                    % _q(p["pair_lean"])),
}
EDIT_BREAKAGES = {"dual-key-removed", "dual-introduction-removed"}
BREAKAGES.update(COVERAGE_BREAKAGES)


# T-tool-ladder-edge-consequences: a [[consequence]] names the edge hypotheses it is a consequence of
# in edge_hypotheses, and may then omit `at`. Each breakage appends one consequence, built from the
# ladder's first edge hypothesis and a consequence witness, and causes exactly one violation (the
# three of the target's acceptance first).
EDGE_BREAKAGES = {
    "edge-consequence-unknown": ("unknown edge hypothesis 'no_such_edge_hypothesis'",
                                 lambda p: _edge_consequence(_lst(["no_such_edge_hypothesis"]), p["cons"]["witness"])),
    "edge-consequence-property-id": ("is a [[property]] id, not an edge hypothesis",
                                     lambda p: _edge_consequence(_lst([p["c1"]]), p["cons"]["witness"])),
    "edge-consequence-witness": ("witness not found in lean-causal (a full name)",
                                 lambda p: _edge_consequence(_lst([p["eh"]]), p["cons"]["witness"].rsplit(".", 1)[1])),
    "edge-consequence-in-at": ("(an [[edge_hypothesis]] id, no node",
                               lambda p: _consequence(_lst([p["eh"]]), p["cons"]["witness"])),
    "edge-consequence-at-empty": ("at is empty (omit it",
                                  lambda p: _edge_consequence(_lst([p["eh"]]), p["cons"]["witness"], at="[]")),
    "edge-consequence-empty": ("edge_hypotheses is empty (omit the key)",
                               lambda p: _edge_consequence("[]", p["cons"]["witness"], at=_q(p["c1"]))),
    "edge-consequence-repeated": ("an edge-hypothesis id is repeated",
                                  lambda p: _edge_consequence(_lst([p["eh"], p["eh"]]), p["cons"]["witness"])),
    "edge-consequence-shape": ("edge_hypotheses must be an id or a list of ids",
                               lambda p: _edge_consequence("1", p["cons"]["witness"], at=_q(p["c1"]))),
    "edge-consequence-two-sorts": ("joins two sorts",
                                   lambda p: _edge_consequence(_lst([p["eh"]]), p["cons"]["witness"],
                                                               at=_lst([p["c1"], p["pair"]]))),
    "edge-consequence-standing": ("unknown standing word 'Hausdorff'",
                                  lambda p: _edge_consequence(_lst([p["eh"]]), p["cons"]["witness"],
                                                              extra='standing = ["Hausdorff"]\n')),
    # T-tool-ladder-under-names: `under` names every id of the key, as a whole word
    "edge-consequence-under-missing": ("missing under: with edge_hypotheses",
                                       lambda p: _edge_consequence(_lst([p["eh"]]), p["cons"]["witness"], under=None)),
    "edge-consequence-under-unnamed": ("(by id, as a whole word)",
                                       lambda p: _edge_consequence(_lst([p["eh"]]), p["cons"]["witness"],
                                                                   under="fixture: the edge hypothesis, in words")),
    "edge-consequence-under-part-word": (
        "(by id, as a whole word)",
        lambda p: _edge_consequence(_lst([p["eh"]]), p["cons"]["witness"],
                                    under="fixture: {0}_on, pre_{0}, {0}-like, non-{0}, Causal.{0}".format(p["eh"]))),
}
BREAKAGES.update(EDGE_BREAKAGES)


# T-tool-ladder-lineref-lint: a Lean line reference in a paragraph of the ladder's prose with no commit
# annotation within 3 lines of it. Each appends one undated reference, in a carrier of its own (a
# comment paragraph after a blank line, a note of a new [[edge_hypothesis]], a statement of a new
# [[consequence]]), and causes exactly one violation. T-tool-ladder-lineref-near adds lineref-far: a
# comment paragraph whose one commit annotation is 4 lines above its reference. tests/test_programme.py
# shows the same texts dated on the reference's line, or as TeX lines, pass, and lineref-far with one
# line fewer (LINEREF_FAR_FILLER dropped: 3 lines away) too.
LINEREF_COMMENT = "# A fixture: the witness was read at Causal/Ladder/Basic.lean:12, and its dual at :20.\n"
LINEREF_NOTE = "read at Causal/Ladder/Basic.lean:12, and its dual at :20"
LINEREF_FAR_FILLER = "# two,\n"
LINEREF_FAR = ("# A fixture (fb728e2b is the only commit annotation of this paragraph). The reference\n"
               "# is four lines below it, one too many:\n"
               "# one,\n" + LINEREF_FAR_FILLER
               + "# the witness was read at Causal/Ladder/Basic.lean:12, and its dual at :20.\n")
LINEREF_BREAKAGES = {
    "lineref-comment": ("with no commit annotation within 3 lines of it in its paragraph (comment,",
                        lambda p: "\n" + LINEREF_COMMENT),
    "lineref-note": ("with no commit annotation within 3 lines of it in its paragraph (note of "
                     "[[edge_hypothesis]],",
                     lambda p: "\n[[edge_hypothesis]]\nid = \"zz_lineref_fixture\"\nlean = %s\nwhat = \"fixture\"\n"
                               "note = %s\n" % (_q(p["eh_lean"]), _q(LINEREF_NOTE))),
    "lineref-statement": ("with no commit annotation within 3 lines of it in its paragraph (statement of "
                          "[[consequence]],",
                          lambda p: _consequence(_q(p["cons"]["at"] if isinstance(p["cons"]["at"], str)
                                                    else p["cons"]["at"][0]), p["cons"]["witness"]).replace(
                              'statement = "fixture"', "statement = %s" % _q(LINEREF_NOTE))),
    "lineref-far": ("the paragraph's nearest annotation, fb728e2b at line ",
                    lambda p: "\n" + LINEREF_FAR),
}
BREAKAGES.update(LINEREF_BREAKAGES)


def broken(text, name):
    """The ladder's TOML text with the breakage `name` appended (or, for EDIT_BREAKAGES, applied)."""
    p = picks(tomllib.loads(text))
    if name in EDIT_BREAKAGES:
        return BREAKAGES[name][1](text, p)
    return text.rstrip("\n") + "\n" + BREAKAGES[name][1](p)


def main(argv):
    if argv == ["--list"]:
        print("\n".join(BREAKAGES))
        return 0
    if len(argv) != 3 or argv[1] not in BREAKAGES:
        sys.exit(__doc__)
    src, name, out = argv
    with open(src, encoding="utf-8") as fh:
        text = broken(fh.read(), name)
    with open(out, "w", encoding="utf-8") as fh:
        fh.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
