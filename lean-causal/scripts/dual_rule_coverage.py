#!/usr/bin/env python3
"""kb/0264's erase-and-fail check, made mechanical (T-tac-dual-rule-coverage): each generated
time-reversal rule of `causal_ladder` is what closes its own examples of the generated
`Causal/Ladder/DualTest.lean`.

    python3 lean-causal/scripts/dual_rule_coverage.py             every dual key, its rules erased
    python3 lean-causal/scripts/dual_rule_coverage.py --per-rule  every rule, erased alone
      --key ID             only this key (repeatable)
      --erase-instead ID   the Lean half of the fixture: each selected key's file erases ID's rules
                           instead of its own, so its examples still close and the run must fail
      --plan               write the scratch files and print the plan; compile nothing
      --keep DIR           keep the scratch files and Lean's output in DIR (never under Causal/,
                           scaffold/ or .lake/); without it they go in a temporary directory, removed
      --json FILE          write the results as JSON
      --cpus LIST          taskset's CPU list (default 0-11)
      --timeout SECONDS    per compile (default 600)

Exit 0: every key covered, but the EXCEPTIONS below, each reported with its reason. Exit 1: a
key not covered (its erasure leaves every own example closing, and it is not an EXCEPTION), a run
that cannot be read (a pre-check or the control failing, an unexpected Lean message, an exit
status other than 0 or 1, no end-of-file sentinel as the last message), a baseline probe that
does not close, an excepted key covered (a stale exception), or a joint run of an exception not
covered (its reason does not hold). Exit 2: a precondition (the generated modules not what
`tools/ladder.py emit-lean --dry-run` writes, Lake reporting the Ladder modules out of date, a
text that does not parse) or an argument: nothing compiled.

What it does. The preconditions first: `emit-lean --dry-run` must report Rules.lean, Dual.lean
and DualTest.lean unchanged (a check against stale generated text proves nothing), and
`lake build --no-build Causal.Ladder.Rules Causal.Ladder.Dual Causal.Ladder.DualTest`, run from
lean-causal/, must exit 0. That is Lake's own judgement, by the hashes in its traces, that the
three oleans and everything they import are current; DualTest imports exactly the modules a
scratch file imports, so the check covers every olean a compile reads, the witness modules
included. It builds nothing (on an out-of-date tree it exits 3 and leaves a `.nobuild` trace
beside the stale module's, Lake's record), and the check never builds: `lake env lean` reads the
oleans as they are, so it trusts Lake's traces and nothing else. `--plan` runs no lake at all.
The keys and their rules are read off Dual.lean (the `attribute [aesop …]` lines under each
`-- <id>: …` comment), the derived examples (85 in the DualTest of 15549bd0) off DualTest.lean
(each follows its `-- P(…) ⇒ Q(…)` comment; the refuted pairs are out of scope, since erasing
rules cannot make a refuted pair close). A key's own
examples: for a two-sided or a pair key its two diagonal examples (P(C) ⇒ P(C.dual) and
P(C.dual) ⇒ P(C)), for an introduction its two introduction examples; per rule, `p_dual` owns the
first diagonal example, `p_of_dual` the second, an introduction both of its own.

One baseline file probes every derived example with nothing erased; each must close, else the
probe cannot see a closing example and every verdict would be vacuous. Then one scratch file per
key (or per rule), in the order of Dual.lean, compiled one at a time by
`taskset -c 0-11 lake env lean -DmaxErrors=0 --json` from lean-causal/, which writes nothing
under .lake (`-DmaxErrors=0`: Lean's default cap of 100 errors would end the run early, and every
closing probe is an error):

    the key's own examples, verbatim                      (pre: each must close)
    erase_aesop_rules [<the rules> (rule_sets := [CausalLadder]), …]
    every derived example, as DualTest writes a refuted one:
      example <hyps> : True := by
        fail_if_success have : <goal> := by causal_ladder
        trivial                                           (own / probe: an error says it closes)
    one own example of another key, verbatim              (control: must close)
    #print "dual_rule_coverage: end of file"              (the sentinel: its message must be the last)

Three readings come from silence (an own or probe block that fails, a pre or control block that
closes), so the end of the file is positive evidence: Lean's command-line driver reports messages
in the order of the commands (Lean/Language/Basic.lean, SnapshotTree.runAndReport: "in tree
preorder"), so the sentinel's message, last, says every block before it has been reported. A run
without it, with a message after it, or with an exit status other than 0 or 1 (a signal, a crash,
a timeout) is unreadable, whatever its blocks say.

The key is covered when at least one of its own examples fails after the erasure. The other
derived examples are reported (those the erasure loses), never required to fail, and compared
with what ladder.py's model of DualTest (dual_lits' edges, the reversals and introductions, as
dual_close reads them) predicts the erasure loses: a disagreement is reported for the planner,
not a failure. A key whose rules are redundant is an EXCEPTION, listed below with the route that
closes its examples without them; each partner on that route gives a joint run, erasing the key's
rules and the partner's, which must be covered, so the exception's reason is checked by Lean too. A
partner is another dual key, or `fact:<id>`: a [[fact]] of the ladder, whose rules (the apply one
and the forward one, one name) are read off Rules.lean, under its `-- fact: <id>` comment. That is
the one justification of a key whose node a fact proves outright (absolutely_minimal).

The verdict logic (reading the two texts, the scratch files, Lean's messages, the exit status)
is tested without Lean in tests/test_programme.py (DualRuleCoverage), on recorded outputs of this
script under tools/fixtures/ladder/dual-coverage/, one of them the fixture on which it fails.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))      # lean-causal/
ROOT = os.path.dirname(HERE)                                            # the hub
LADDER_PY = os.path.join(ROOT, "tools", "ladder.py")
LADDER_DIR = os.path.join(HERE, "Causal", "Ladder")
DUAL = os.path.join(LADDER_DIR, "Dual.lean")
RULES = os.path.join(LADDER_DIR, "Rules.lean")
DUAL_TEST = os.path.join(LADDER_DIR, "DualTest.lean")
#: the modules Lake must report up to date (`lake build --no-build`, which builds nothing): DualTest
#: imports exactly the modules a scratch file imports, so its being up to date covers their closure
FRESH = ("Causal.Ladder.Rules", "Causal.Ladder.Dual", "Causal.Ladder.DualTest")
#: `lake build --no-build`'s exit status when a target is out of date (Lake/Build/Run.lean: noBuildCode)
NO_BUILD_STALE = 3
#: the generated modules the check reads (Rules and Dual as imported, DualTest as the examples)
DRY_RUN_UNCHANGED = ("Rules", "Dual", "DualTest")
RULE_SET = "CausalLadder"
SUCCEEDED = "The tactic provided to `fail_if_success` succeeded but was expected to fail"
#: the last command of every scratch file prints this; its message must be the last of the run, so
#: that a silent block is read only when Lean has reported everything after it (fix round 1)
SENTINEL = "dual_rule_coverage: end of file"
SENTINEL_LINE = '#print "%s"' % SENTINEL
#: the exit statuses of a compile that ran to its end: 0 without an error, 1 with one
RAN_TO_END = (0, 1)
#: passed to Lean: no cap on the errors reported (the default, 100, ends the run at the 101st error
#: with exit status 1, and a closing probe is an error)
LEAN_OPTIONS = ("-DmaxErrors=0",)
AESOP_FAILED = "tactic 'aesop' failed"
PROBE_TAIL = " := by causal_ladder"

#: the prefix of an EXCEPTION's partner that is a fact of the ladder, not a dual key
FACT = "fact:"
_GLUES = "redundant since every causality glues (the fact absolutely_minimal, DEC-167, 2026-12-23): "

#: The keys whose erasure is known to leave every own example closing (per key, and per rule for
#: each of their rules): key id -> (the reason, the partners: dual keys, or FACT + a fact's id).
#: Listed, never hidden: each run of such a key is reported `uncovered (EXCEPTION)`, and the reason
#: is checked, not taken on trust: for each partner, a joint run erases the key's rules with the
#: partner's, and must make an own example fail. An excepted key that turns out covered, or a joint
#: run that is not, fails the check.
EXCEPTIONS = {
    "globally_hyperbolic": (
        "redundant on a bare space (T-tac-dual-rule-coverage, 2026-11-28): globally_hyperbolic(C) gives "
        "is_causal(C) and causally_compact(C) (Causal.Causality.GloballyHyperbolic.isCausal, "
        ".causallyCompact), each crosses to C.dual by its own key, and the conjunctive "
        "Causal.Causality.IsCausal.globallyHyperbolic concludes globally_hyperbolic(C.dual) (DualTest's "
        "conjunctive example `is_causal(C) ∧ causally_compact(C) ⇒ globally_hyperbolic(C.dual)`); the "
        "converse alike", ("is_causal", "causally_compact")),
    "causally_open": (
        _GLUES + "causally_open(C) gives locally_causally_open(C), which crosses to C.dual by its own key and "
        "gives causally_open(C.dual) back, C.dual being absolutely minimal by the fact; the converse alike",
        ("locally_causally_open", FACT + "absolutely_minimal")),
    "locally_causally_open": (
        _GLUES + "locally_causally_open(C) gives causally_open(C) by the fact, which crosses to C.dual by its own "
        "key and gives locally_causally_open(C.dual); the converse alike",
        ("causally_open", FACT + "absolutely_minimal")),
    "causally_open_future": (
        _GLUES + "causally_open_future of C and of C.dual give locally_causally_open_future of both, whose "
        "introduction gives locally_causally_open(C), hence causally_open(C) by the fact",
        ("locally_causally_open_future", FACT + "absolutely_minimal")),
    "locally_causally_open_future": (
        _GLUES + "locally_causally_open_future of C and of C.dual give causally_open_future of both by the fact, "
        "whose introduction gives causally_open(C), hence locally_causally_open(C)",
        ("causally_open_future", FACT + "absolutely_minimal")),
    "absolutely_minimal": (
        _GLUES + "the fact alone closes both own examples, their hypothesis unused; no other key is on the route",
        (FACT + "absolutely_minimal",)),
}

#: DualTest's section headers (`/-! ## <title> -/`) -> the kind of its examples; examples are read
#: from the first derived section to the refuted pairs, an unknown header in between is an error
SECTIONS = (("Derived across time reversal", "single"), ("Derived on `C.dual`", "conj"),
            ("Introductions", "intro"), ("Pair nodes", "pair"))
NOT_DERIVED = "Not derived"

_LIT = re.compile(r"^(\w+)\((C(?:\.dual)?)(?:, C'(?:\.dual)?)?\)$")
_COMMENT = re.compile(r"^-- (.+?) ⇒ (\w+\([^)]*\))(?: \((.*)\))?$")
_KEY = re.compile(r"^-- (\w+)(?: introduces (\w+))?: (\S+) \((.*)\)$")
_ATTR = re.compile(r"^attribute \[aesop safe forward (\(pattern := [^)]*\) )?\(rule_sets := \[(\w+)\]\)\] (\w+)$")
_FACT = re.compile(r"^-- fact: (\w+)\b")
_FACT_ATTR = re.compile(r"^attribute \[aesop safe (?:apply|forward \(pattern := \w+\)) "
                        r"\(rule_sets := \[(\w+)\]\)\] (\S+)$")
_MARK = re.compile(r"^-- \[(pre|own|probe|control) (\d+)\] ")


class Unreadable(ValueError):
    """A generated text the check cannot read: its format moved, so the check stops (exit 2)."""


# ---------------------------------------------------------------- reading the generated texts

def literal(text):
    """(id, side) of a DualTest comment literal: side 0 a property of C (or the pair C, C'), 1 of C.dual."""
    m = _LIT.match(text.strip())
    if not m:
        raise Unreadable("not a literal: %r" % text)
    return m.group(1), 1 if m.group(2) == "C.dual" else 0


def parse_dual(text):
    """The keys of Dual.lean in its order: dicts id, kind ('two', 'intro', 'pair'), target (the node
    an introduction concludes, else None), lemma, rules (dicts name (full), dir: 'to' for the
    patterned C → C.dual rule, 'of' for C.dual → C, 'intro')."""
    keys, kind, ns, cur = [], None, None, None
    for line in text.split("\n"):
        if line.startswith("namespace "):
            ns = line.split()[1]
            continue
        if ns is None:
            continue                 # the module docstring and the imports
        if line.startswith("/-! ## "):
            title = line[len("/-! ## "):]
            kind = ("two" if title.startswith("Two-sided") else "intro" if title.startswith("One-sided")
                    else "pair" if title.startswith("Pair") else None)
            if kind is None:
                raise Unreadable("Dual.lean: unknown section %r" % line)
            cur = None
            continue
        m = _KEY.match(line)
        if m and kind:
            if (m.group(2) is not None) != (kind == "intro"):
                raise Unreadable("Dual.lean: key %s in the %s section" % (m.group(1), kind))
            cur = {"id": m.group(1), "kind": kind, "target": m.group(2), "lemma": m.group(3), "rules": []}
            keys.append(cur)
            continue
        m = _ATTR.match(line)
        if m:
            if cur is None:
                raise Unreadable("Dual.lean: a rule before any key: %r" % line)
            if m.group(2) != RULE_SET:
                raise Unreadable("Dual.lean: a rule of the rule set %s" % m.group(2))
            d = "intro" if kind == "intro" else "to" if m.group(1) else "of"
            cur["rules"].append({"name": "%s.%s" % (ns, m.group(3)), "dir": d})
    if ns is None or not keys:
        raise Unreadable("Dual.lean: no namespace or no key")
    for k in keys:
        dirs = sorted(r["dir"] for r in k["rules"])
        if dirs != (["intro"] if k["kind"] == "intro" else ["of", "to"]):
            raise Unreadable("Dual.lean: key %s has the rules %s" % (k["id"], dirs))
    return keys


def parse_facts(text):
    """The facts of Rules.lean: id -> the names of its rules, off the attribute lines under its
    `-- fact: <id>` comment (its apply rule and its forward one have one name, listed once)."""
    out, cur = {}, None
    for line in text.split("\n"):
        m = _FACT.match(line)
        if m:
            cur = m.group(1)
            out[cur] = []
            continue
        if cur is None or not line.startswith("attribute "):
            cur = None               # the lines of a fact follow its comment, nothing between
            continue
        m = _FACT_ATTR.match(line)
        if not m or m.group(1) != RULE_SET:
            raise Unreadable("Rules.lean: not a rule of the fact %s: %r" % (cur, line))
        if m.group(2) not in out[cur]:
            out[cur].append(m.group(2))
    for x, names in out.items():
        if len(names) != 1:
            raise Unreadable("Rules.lean: the fact %s has the rules %s, not one name" % (x, names))
    return out


def parse_dual_test(text):
    """What the scratch files take from DualTest.lean: imports (its import lines), variable (its
    `variable` line), examples (the derived ones, in order: dicts n (1-based), line (DualTest's line
    number), kind, comment, text (the example line), hyps, goal, lhs [(id, side)], rhs (id, side))."""
    lines = text.split("\n")
    imports = [x for x in lines if x.startswith("import ")]
    variable = next((x for x in lines if x.startswith("variable ")), None)
    if not imports or variable is None:
        raise Unreadable("DualTest.lean: no import or no variable line")
    out, kind, done = [], None, False
    for i, line in enumerate(lines):
        if line.startswith("/-! ## "):
            title = line[len("/-! ## "):-len(" -/")] if line.endswith(" -/") else None
            if title is None:
                raise Unreadable("DualTest.lean:%d: a section header not on one line" % (i + 1))
            if title.startswith(NOT_DERIVED):
                done = True
                break
            kind = next((k for p, k in SECTIONS if title.startswith(p)), None)
            if kind is None:
                raise Unreadable("DualTest.lean:%d: unknown section %r" % (i + 1, title))
            continue
        if kind is None or not line.startswith("example "):
            continue
        if not line.endswith(PROBE_TAIL):
            raise Unreadable("DualTest.lean:%d: a derived example not on one line" % (i + 1))
        m = _COMMENT.match(lines[i - 1])
        if not m:
            raise Unreadable("DualTest.lean:%d: no `-- P ⇒ Q` comment above the example" % (i + 1))
        hyps, goal = split_example(line)
        out.append({"n": len(out) + 1, "line": i + 1, "kind": kind, "comment": lines[i - 1][3:], "text": line,
                    "hyps": hyps, "goal": goal, "lhs": [literal(x) for x in m.group(1).split(" ∧ ")],
                    "rhs": literal(m.group(2))})
    if not done or not out:
        raise Unreadable("DualTest.lean: no derived example, or no `%s` section after them" % NOT_DERIVED)
    return {"imports": imports, "variable": variable, "examples": out}


def split_example(line):
    """(binders, goal) of `example <binders> : <goal> := by causal_ladder`: the first ` : ` outside
    every bracket."""
    body = line[len("example "):-len(PROBE_TAIL)]
    depth = 0
    for k, ch in enumerate(body):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif ch == ":" and depth == 0 and body[k - 1:k + 2] == " : ":
            return body[:k - 1], body[k + 2:]
    raise Unreadable("no top-level ` : ` in %r" % line)


def own(key, examples, d=None):
    """The numbers of a key's own examples (of one rule's direction `d`, 'to' or 'of', if given)."""
    out = []
    for e in examples:
        if key["kind"] == "intro":
            if e["kind"] == "intro" and {x for x, _ in e["lhs"]} == {key["id"]}:
                out.append(e["n"])
        elif e["kind"] in ("single", "pair") and len(e["lhs"]) == 1:
            (a, s), (b, t) = e["lhs"][0], e["rhs"]
            if a == b == key["id"] and t == 1 - s and (d in (None, "intro") or s == (0 if d == "to" else 1)):
                out.append(e["n"])
    return out


# ---------------------------------------------------------------- the model's prediction

def model_close(start, edges, to, of, one):
    """ladder.dual_close with the reversal split by direction: an id of `to` carries side 0 to 1 (the
    patterned p_dual), of `of` side 1 to 0 (p_of_dual); `one` maps an introduction to the node it
    concludes, of C (side 0) from both sides of the one-sided node. Pair ids ride the reversals only."""
    have = set(start)
    while True:
        new = set()
        for e in edges:
            frm = e.get("from") or []
            frm = frm if isinstance(frm, list) else [frm]
            for s in (0, 1):
                if all((x, s) in have for x in frm):
                    new.add((e.get("to"), s))
        for x, s in have:
            if s == 0 and x in to:
                new.add((x, 1))
            if s == 1 and x in of:
                new.add((x, 0))
        for x, t in one.items():
            if (x, 0) in have and (x, 1) in have:
                new.add((t, 0))
        if new <= have:
            return have
        have |= new


def predicted_closing(examples, edges, keys, erased):
    """The numbers of the examples the model closes once the rules named in `erased` are gone (a dual
    key's, or an edge's or a fact's, whose rule has the name of its witness)."""
    edges = [e for e in edges if e.get("witness") not in erased]
    to = {k["id"] for k in keys for r in k["rules"] if r["dir"] == "to" and r["name"] not in erased}
    of = {k["id"] for k in keys for r in k["rules"] if r["dir"] == "of" and r["name"] not in erased}
    one = {k["id"]: k["target"] for k in keys for r in k["rules"] if r["dir"] == "intro" and r["name"] not in erased}
    return {e["n"] for e in examples if e["rhs"] in model_close(set(e["lhs"]), edges, to, of, one)}


def model_edges():
    """The edges ladder.py's DualTest generator reads (dual_lits: emitted edges and facts without
    standing), from the shipped ladder and Lean index; None (with the reason) if ladder.py moved."""
    sys.dont_write_bytecode = True
    sys.path.insert(0, os.path.dirname(LADDER_PY))
    try:
        import ladder
        return ladder.dual_lits(ladder.load(), ladder.lean_index())[4], None
    except Exception as exc:          # the model is reported, never a verdict
        return None, "%s: %s" % (type(exc).__name__, exc)
    finally:
        sys.path.pop(0)


# ---------------------------------------------------------------- the scratch files

def probe_lines(e, role):
    return ["-- [%s %d] %s" % (role, e["n"], e["comment"]),
            "example %s : True := by" % e["hyps"],
            "  fail_if_success have : %s := by causal_ladder" % e["goal"],
            "  trivial"]


def verbatim_lines(e, role):
    return ["-- [%s %d] %s" % (role, e["n"], e["comment"]), e["text"]]


def scratch(dt, title, erased, owns, control):
    """The text of one scratch file: the own examples verbatim (pre), the erasure, every derived
    example probed (own for those in `owns`), the control verbatim. With nothing `erased`: the
    baseline, every example probed, no pre and no control."""
    ex = {e["n"]: e for e in dt["examples"]}
    lines = ["-- dual_rule_coverage.py scratch (T-tac-dual-rule-coverage): imported by nothing, never built"]
    lines += dt["imports"] + ["", "/-! %s -/" % title, "", "section", "", "universe u", "", dt["variable"], ""]
    for n in owns:
        lines += verbatim_lines(ex[n], "pre")
    if erased:
        lines += ["", "erase_aesop_rules [%s]" % ", ".join("%s (rule_sets := [%s])" % (r, RULE_SET) for r in erased), ""]
    for e in dt["examples"]:
        lines += probe_lines(e, "own" if e["n"] in owns else "probe")
    if control is not None:
        lines += [""] + verbatim_lines(ex[control], "control")
    lines += ["", "end", "", SENTINEL_LINE, ""]
    return "\n".join(lines)


def blocks(text):
    """[(role, n, first, last)] of a scratch text, lines 1-based: a block runs from its marker to the
    line before the next marker, blank line or command that is not part of an example."""
    lines = text.split("\n")
    out = []
    for i, line in enumerate(lines):
        m = _MARK.match(line)
        if not m:
            continue
        j = i + 1
        while j < len(lines) and lines[j] and not _MARK.match(lines[j]) and (
                lines[j].startswith("example ") or lines[j].startswith("  ")):
            j += 1
        out.append((m.group(1), int(m.group(2)), i + 1, j))
    return out


# ---------------------------------------------------------------- reading Lean's answer

def messages(stdout):
    """Lean's `--json` messages: dicts line, severity, data; a line that is not a message is kept as
    {'line': None, 'severity': 'output', 'data': <the line>} (it is an anomaly)."""
    out = []
    for raw in stdout.split("\n"):
        if not raw.strip():
            continue
        try:
            m = json.loads(raw)
            out.append({"line": m["pos"]["line"], "severity": m["severity"], "data": m["data"]})
        except (ValueError, KeyError, TypeError):
            out.append({"line": None, "severity": "output", "data": raw})
    return out


def verdict(text, msgs, rc):
    """The verdict on one compiled scratch file, from its text, Lean's messages and exit status:
    dict status ('covered', 'uncovered', 'invalid'; 'baseline-ok', 'baseline-failed' for a file
    with no own example), pre/own/probe/control (n -> True if the example closes), anomalies."""
    bl = blocks(text)
    res = {"pre": {}, "own": {}, "probe": {}, "control": {}, "anomalies": []}
    lines = text.split("\n")
    end = [i + 1 for i, x in enumerate(lines) if x == SENTINEL_LINE]
    if len(end) != 1:
        res["anomalies"].append("the scratch file has %d end-of-file sentinels, not one" % len(end))
    sent = [k for k, m in enumerate(msgs) if m["severity"] == "information" and m["data"] == SENTINEL
            and m["line"] in end]
    if len(sent) != 1:
        res["anomalies"].append("%d end-of-file sentinel messages, not one: Lean's output stops early (killed, "
                                "truncated or capped), so a silent block says nothing" % len(sent))
    elif sent[0] != len(msgs) - 1:
        res["anomalies"].append("%d messages after the end-of-file sentinel" % (len(msgs) - 1 - sent[0]))
    msgs = [m for k, m in enumerate(msgs) if k not in sent]
    if rc not in RAN_TO_END:
        res["anomalies"].append("exit status %s: the compile did not run to its end (killed, crashed or timed out)" % rc)
    at = {}
    for m in msgs:
        b = next((b for b in bl if m["line"] is not None and b[2] <= m["line"] <= b[3]), None)
        if b is None:
            res["anomalies"].append("line %s, %s outside every example: %s" % (m["line"], m["severity"], m["data"][:300]))
        else:
            at.setdefault(b, []).append(m)
    for b in bl:
        role, n = b[0], b[1]
        ms = at.get(b, [])
        if role in ("pre", "control"):
            res[role][n] = not ms
            for m in ms:
                if not (m["severity"] == "error" and m["data"].startswith(AESOP_FAILED)):
                    res["anomalies"].append("%s %d: %s: %s" % (role, n, m["severity"], m["data"][:300]))
        elif not ms:
            res[role][n] = False
        elif len(ms) == 1 and ms[0]["severity"] == "error" and ms[0]["data"].startswith(SUCCEEDED):
            res[role][n] = True
        else:
            res["anomalies"] += ["%s %d: %s: %s" % (role, n, m["severity"], m["data"][:300]) for m in ms]
    errors = sum(1 for m in msgs if m["severity"] == "error")
    if (rc != 0) != (errors > 0):
        res["anomalies"].append("exit status %s with %d error messages" % (rc, errors))
    if not res["own"] and not res["pre"] and not res["control"]:
        bad = sorted(n for n, c in res["probe"].items() if not c)
        res["status"] = "baseline-ok" if not res["anomalies"] and not bad else "baseline-failed"
        res["not_closing"] = bad
        return res
    if not res["own"] or len(res["own"]) != len(res["pre"]) or len(res["control"]) != 1:
        res["anomalies"].append("the file has %d own, %d pre and %d control examples" % (
            len(res["own"]), len(res["pre"]), len(res["control"])))
    if not all(res["pre"].values()):
        res["anomalies"].append("an own example does not close before the erasure")
    if not all(res["control"].values()):
        res["anomalies"].append("the control does not close after the erasure")
    res["status"] = ("invalid" if res["anomalies"] else
                     "covered" if not all(res["own"].values()) else "uncovered")
    return res


def dry_run_problems(output):
    """The problems in `emit-lean --dry-run`'s output: each of DRY_RUN_UNCHANGED not reported
    `unchanged` (stale, absent, or hand-written and kept)."""
    probs = []
    for m in DRY_RUN_UNCHANGED:
        name = "lean-causal/Causal/Ladder/%s.lean" % m
        line = next((x for x in output.split("\n") if x.startswith("ladder: %s " % name)), None)
        if line != "ladder: %s unchanged" % name:
            probs.append(line or "ladder: %s not reported" % name)
    return probs


def fresh_command(cpus):
    """`lake build --no-build` of FRESH: it builds nothing, and exits NO_BUILD_STALE if one is out of
    date by Lake's own traces (hashes, not mtimes)."""
    return _taskset(cpus) + ["lake", "build", "--no-build"] + list(FRESH)


def freshness_problem(rc, output):
    """None if `lake build --no-build` found FRESH up to date (exit 0), else the reason."""
    if rc == 0:
        return None
    if rc == NO_BUILD_STALE:
        return ("Lake reports %s or their imports out of date (lake build --no-build exited %d): build lean-causal "
                "first (make -C lean-causal build)" % (", ".join(FRESH), rc))
    return "lake build --no-build exited %s: %s" % (rc, " ".join(output.strip().split("\n")[-3:])[-300:])


def excepted(run, exceptions=None):
    """Whether a run's uncovered verdict is an EXCEPTION: a run of an excepted key, erasing its own
    rules (not the fixture's, not a joint run)."""
    exceptions = EXCEPTIONS if exceptions is None else exceptions
    return run["key"] in exceptions and not run.get("erase_instead") and not run.get("joint")


def slim_run(run):
    """A run as the --json file keeps it: the probes' outcomes as counts (their losses are `lost`)."""
    if run is None:
        return None
    out = {k: v for k, v in run.items() if k not in ("comments", "probe", "verdict")}
    v = run["verdict"]
    out["verdict"] = {k: v[k] for k in ("status", "pre", "own", "control", "anomalies", "not_closing") if k in v}
    out["verdict"]["probes"] = len(v.get("probe", {}))
    out["verdict"]["probes_closing"] = sum(v.get("probe", {}).values())
    return out


def read_out(text):
    """(rc, stdout) of a `.out` file --keep writes: the exit status on the first line (None for a
    timeout), Lean's output after it."""
    first, _, rest = text.partition("\n")
    return (None if first == "None" else int(first)), rest


def exit_status(runs, baseline, exceptions=None):
    """(0 or 1, the reasons, the notes): 1 for a baseline that failed, a run invalid, a run uncovered
    and not excepted, an excepted run covered (a stale exception) or a joint run uncovered (the
    exception's reason does not hold); the notes name each excepted run, with its reason."""
    exceptions = EXCEPTIONS if exceptions is None else exceptions
    why, notes = [], []
    bv = baseline["verdict"] if baseline is not None else None
    if bv is None:
        why.append("baseline: not compiled (without it a probe that never sees a closing example passes)")
    elif bv["status"] != "baseline-ok":
        why.append("baseline: %s" % ("; ".join(bv["anomalies"]) or "examples %s do not close with nothing erased"
                                     % bv.get("not_closing")))
    for r in runs:
        st, name = r["verdict"]["status"], r["name"]
        leaves = ", ".join("[%d] %s" % (n, r["comments"][n]) for n in sorted(r["verdict"]["own"]))
        if st == "invalid":
            why.append("%s: invalid: %s" % (name, "; ".join(r["verdict"]["anomalies"])))
        elif excepted(r, exceptions):
            if st == "covered":
                why.append("%s: covered, but %s is listed in EXCEPTIONS: remove the exception" % (name, r["key"]))
            else:
                notes.append("%s: not covered, an EXCEPTION: its erasure leaves %s closing; %s" % (
                    name, leaves, exceptions[r["key"]][0]))
        elif st == "uncovered":
            why.append("%s: not covered: its erasure leaves %s closing%s" % (name, leaves, (
                " (a joint run: the EXCEPTION's reason does not hold)" if r.get("joint") else "")))
    return (1 if why else 0), why, notes


# ---------------------------------------------------------------- the runs

def plan(keys, dt, per_rule=False, only=None, erase_instead=None, edges=None, exceptions=None, facts=None):
    """[(name, filename, text, meta)] for the baseline and each run, in Dual.lean's order; a run of an
    excepted key is followed by its joint runs, one per partner. `facts`: parse_facts' answer."""
    exceptions = EXCEPTIONS if exceptions is None else exceptions
    exs = dt["examples"]
    by_id = {k["id"]: k for k in keys}
    comments = {e["n"]: e["comment"] for e in exs}
    partner_rules = {k["id"]: [r["name"] for r in k["rules"]] for k in keys}
    partner_rules.update({FACT + x: names for x, names in (facts or {}).items()})
    for kid, (_, partners) in exceptions.items():
        if kid not in by_id or not partners or not set(partners) <= set(partner_rules) - {kid}:
            raise Unreadable("EXCEPTIONS: %s is not a dual key of Dual.lean, or its partners %s are not dual keys "
                             "or facts (%s<id>) of Rules.lean" % (kid, partners, FACT))
    allnames = []
    out = [("baseline", "Baseline.lean",
            scratch(dt, "dual_rule_coverage: the baseline, nothing erased: every derived DualTest example, probed, "
                        "must close", [], [], None), {"erased": [], "own": [], "control": None, "key": None})]
    for i, k in enumerate(keys):
        if only and k["id"] not in only:
            continue
        units = [(r["name"], [r["name"]], own(k, exs, r["dir"])) for r in k["rules"]] if per_rule else [
            (k["id"], [r["name"] for r in k["rules"]], own(k, exs))]
        if erase_instead is not None:
            units = [(n, [r["name"] for r in by_id[erase_instead]["rules"]], o) for n, _, o in units]
        elif k["id"] in exceptions:
            units = [u2 for n, rules, o in units for u2 in [(n, rules, o, None)] + [
                ("%s+%s" % (n, p), rules + partner_rules[p], o, p)
                for p in exceptions[k["id"]][1]]]
        for name, rules, owns, *joint in units:
            joint = joint[0] if joint else None
            if not owns:
                raise Unreadable("%s: no own example in DualTest.lean" % name)
            keep = predicted_closing(exs, edges, keys, set(rules)) if edges is not None else None
            control = None
            for k2 in keys[i + 1:] + keys[:i]:
                if k2["id"] in (k["id"], erase_instead, joint):
                    continue
                cand = own(k2, exs)
                if cand and (keep is None or cand[0] in keep):
                    control = cand[0]
                    break
            if control is None:
                raise Unreadable("%s: no control example" % name)
            title = ("dual_rule_coverage: %s, erasing %s%s. Before the erasure its own examples close (pre); "
                     "after it every derived DualTest example is probed (own, probe: an error says it still "
                     "closes), and another key's example must close (control)." % (
                         name, ", ".join("`%s`" % r for r in rules),
                         " (the fixture: %s's rules, not its own)" % erase_instead if erase_instead else
                         " (a joint run: the EXCEPTION's reason, with %s's rules)" % joint if joint else ""))
            stem = name.split("+")[0].split(".")[-1] if per_rule else name.split("+")[0]
            fname = "Erase_%s.lean" % re.sub(r"\W", "_", stem + ("_with_" + joint if joint else ""))
            allnames.append(fname)
            meta = {"erased": rules, "own": owns, "control": control, "comments": comments, "key": k["id"],
                    "joint": joint, "predicted_closing": sorted(keep) if keep is not None else None}
            out.append((name, fname, scratch(dt, title, rules, owns, control), meta))
    if len(set(allnames)) != len(allnames):
        raise Unreadable("two runs share a file name")
    return out


def _taskset(cpus):
    return ["taskset", "-c", cpus] if cpus and shutil.which("taskset") else []


def compile_command(path, cpus):
    """`taskset -c CPUS lake env lean -DmaxErrors=0 --json PATH`."""
    return _taskset(cpus) + ["lake", "env", "lean"] + list(LEAN_OPTIONS) + ["--json", path]


def compile_file(path, cpus, timeout):
    """(rc, stdout, seconds) of compile_command, run from lean-causal/."""
    cmd = compile_command(path, cpus)
    t0 = time.monotonic()
    try:
        r = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True, timeout=timeout)
        return r.returncode, r.stdout + ("\n" + "\n".join("stderr: " + x for x in r.stderr.splitlines())
                                         if r.stderr.strip() else ""), time.monotonic() - t0
    except subprocess.TimeoutExpired:
        return None, "timeout after %ss" % timeout, time.monotonic() - t0


def _inside(path, parent):
    path, parent = os.path.realpath(path), os.path.realpath(parent)
    return path == parent or path.startswith(parent + os.sep)


def parse_args(argv):
    opts = {"key": [], "per_rule": False, "erase_instead": None, "plan": False, "keep": None, "json": None,
            "cpus": "0-11", "timeout": 600.0}
    flags = {"--per-rule": "per_rule", "--plan": "plan"}
    vals = {"--key": "key", "--erase-instead": "erase_instead", "--keep": "keep", "--json": "json",
            "--cpus": "cpus", "--timeout": "timeout"}
    k = 0
    while k < len(argv):
        a = argv[k]
        if a in ("-h", "--help"):
            print(__doc__)
            sys.exit(0)
        if a in flags:
            opts[flags[a]] = True
            k += 1
            continue
        if a not in vals or k + 1 >= len(argv):
            sys.stderr.write("dual_rule_coverage: unknown argument or missing value: %r\n" % a)
            sys.exit(2)
        v = argv[k + 1]
        if vals[a] == "key":
            opts["key"].append(v)
        elif vals[a] == "timeout":
            try:
                opts["timeout"] = float(v)
            except ValueError:
                sys.stderr.write("dual_rule_coverage: --timeout takes a number of seconds, not %r\n" % v)
                sys.exit(2)
        else:
            opts[vals[a]] = v
        k += 2
    for flag in ("keep", "json"):
        if opts[flag] and any(_inside(opts[flag], os.path.join(HERE, d)) for d in ("Causal", "scaffold", ".lake")):
            sys.stderr.write("dual_rule_coverage: --%s %s is inside the library or the build\n" % (flag, opts[flag]))
            sys.exit(2)
    return opts


def main(argv):
    opts = parse_args(argv)
    r = subprocess.run([sys.executable, "-B", LADDER_PY, "emit-lean", "--dry-run"], cwd=ROOT,
                       capture_output=True, text=True)
    probs = dry_run_problems(r.stdout) if r.returncode == 0 else ["emit-lean --dry-run exited %d: %s" % (
        r.returncode, r.stderr.strip()[-300:])]
    if probs:
        print("dual_rule_coverage: the generated modules are not what emit-lean writes; nothing compiled:")
        for p in probs:
            print("  " + p)
        return 2
    if not opts["plan"]:               # --plan runs no lake: the hub's tests run it
        r = subprocess.run(fresh_command(opts["cpus"]), cwd=HERE, capture_output=True, text=True)
        why = freshness_problem(r.returncode, r.stdout + r.stderr)
        if why:
            print("dual_rule_coverage: %s; nothing compiled" % why)
            return 2
    try:
        with open(DUAL, encoding="utf-8") as fh:
            keys = parse_dual(fh.read())
        with open(DUAL_TEST, encoding="utf-8") as fh:
            dt = parse_dual_test(fh.read())
        with open(RULES, encoding="utf-8") as fh:
            facts = parse_facts(fh.read())
        ids = {k["id"] for k in keys}
        bad = [x for x in opts["key"] + ([opts["erase_instead"]] if opts["erase_instead"] else []) if x not in ids]
        if bad:
            print("dual_rule_coverage: not a dual key of Dual.lean: %s" % ", ".join(bad))
            return 2
        edges, model_why = model_edges()
        runs = plan(keys, dt, opts["per_rule"], set(opts["key"]), opts["erase_instead"], edges, facts=facts)
    except Unreadable as exc:
        print("dual_rule_coverage: %s; nothing compiled" % exc)
        return 2
    nown = sum(len(m["own"]) for _, _, _, m in runs if not m.get("joint"))
    njoint = sum(1 for _, _, _, m in runs if m.get("joint"))
    print("dual_rule_coverage: %d keys, %d rules (Dual.lean); %d derived examples (DualTest.lean); "
          "%d runs after the baseline (%d own examples), and %d joint runs of the EXCEPTIONS%s" % (
              len(keys), sum(len(k["rules"]) for k in keys), len(dt["examples"]), len(runs) - 1 - njoint, nown,
              njoint,
              "" if edges is not None else "; model unavailable (%s)" % model_why))
    print("dual_rule_coverage: %s" % ("freshness not checked (--plan compiles nothing and runs no lake)" if opts["plan"]
                                      else "Lake reports %s up to date" % ", ".join(FRESH)))
    tmp = opts["keep"] or tempfile.mkdtemp(prefix="dual-coverage-")
    os.makedirs(tmp, exist_ok=True)
    results, baseline = [], None
    try:
        for name, fname, text, meta in runs:
            path = os.path.join(tmp, fname)
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(text)
            if opts["plan"]:
                print("  %-44s erase %-2d rules, own %s, control [%s]" % (
                    name, len(meta["erased"]), meta["own"], meta["control"]))
                continue
            rc, out, secs = compile_file(path, opts["cpus"], opts["timeout"])
            if opts["keep"]:
                with open(path[:-len(".lean")] + ".out", "w", encoding="utf-8") as fh:
                    fh.write("%s\n%s" % (rc, out))
            v = verdict(text, messages(out) if rc is not None else [], rc if rc is not None else -1)
            if rc is None:
                v["status"] = "invalid" if name != "baseline" else "baseline-failed"
                v["anomalies"].append(out)
            if name == "baseline":
                baseline = {"name": name, "file": fname, "seconds": round(secs, 2), "rc": rc, "verdict": v}
                print("  %-44s %-16s %5.1f s  %d probes, %d close" % (
                    name, v["status"], secs, len(v["probe"]), sum(v["probe"].values())))
                if v["status"] != "baseline-ok":
                    break
                continue
            closing = {n for n, c in list(v["probe"].items()) + list(v["own"].items()) if c}
            lost = sorted(n for n in set(v["probe"]) | set(v["own"]) if n not in closing)
            pred = meta["predicted_closing"]
            plost = None if pred is None else sorted(n for n in set(v["probe"]) | set(v["own"]) if n not in pred)
            run = {"name": name, "key": meta["key"], "joint": meta["joint"], "file": fname,
                   "seconds": round(secs, 2), "rc": rc, "erased": meta["erased"],
                   "erase_instead": opts["erase_instead"], "own": meta["own"], "control": meta["control"],
                   "verdict": v, "comments": meta["comments"], "lost": lost, "predicted_lost": plost,
                   "model_agrees": None if plost is None else plost == lost}
            results.append(run)
            shown = v["status"] + (" (EXCEPTION)" if excepted(run) and v["status"] == "uncovered" else "")
            print("  %-44s %-22s %5.1f s  own %s fail %s, control %s, %d examples lost%s" % (
                name, shown, secs, "/".join(str(n) for n in meta["own"]),
                "/".join(str(n) for n in meta["own"] if not v["own"].get(n)) or "none",
                "closes" if all(v["control"].values()) and v["control"] else "FAILS", len(lost),
                "" if run["model_agrees"] in (None, True) else " (model predicts %s)" % plost))
    finally:
        if not opts["keep"]:
            shutil.rmtree(tmp, ignore_errors=True)
    if opts["plan"]:
        print("dual_rule_coverage: plan only (%s), nothing compiled" % (opts["keep"] or "temporary directory, removed"))
        return 0
    status, why, notes = exit_status(results, baseline)
    if opts["json"]:
        slim = [slim_run(r) for r in results]
        with open(opts["json"], "w", encoding="utf-8") as fh:
            json.dump({"mode": "per-rule" if opts["per_rule"] else "per-key", "erase_instead": opts["erase_instead"],
                       "keys": len(keys), "rules": sum(len(k["rules"]) for k in keys),
                       "derived_examples": [{"n": e["n"], "line": e["line"], "comment": e["comment"]}
                                            for e in dt["examples"]],
                       "model": "available" if edges is not None else model_why,
                       "exceptions": {k: {"reason": r, "partners": list(p)} for k, (r, p) in EXCEPTIONS.items()},
                       "baseline": slim_run(baseline), "runs": slim, "exit": status, "reasons": why, "notes": notes},
                      fh, indent=1)
    for w in notes + why:
        print("dual_rule_coverage: " + w)
    covered = sum(1 for r in results if r["verdict"]["status"] == "covered")
    print("dual_rule_coverage: %d of %d runs covered, %d excepted%s" % (
        covered, len(results), len(notes), "" if not why else "; FAILED"))
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
