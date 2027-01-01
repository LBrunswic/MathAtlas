#!/usr/bin/env python3
"""Breakages of a copy of programme/pde: one at least per rule of `tools/pde_atlas.py check`. Each must
make the check fail, with the violation named here and no other.

    python3 pde_breakages.py --list          the breakage names, one per line
    python3 pde_breakages.py DIR NAME OUT    write the three files of DIR, broken by NAME, to OUT

A breakage appends an entry (TOML lets an array of tables continue anywhere) or a line, or cuts a file,
built from the ids and keys the files already have, so that later edits do not stale it.
tests/test_pde_atlas.py checks each in-process; run.sh drives the CLI.
"""
import os
import re
import sys
import tomllib

A, Q, S = FILES = ("atlas.toml", "QUESTIONS.md", "SOURCES.md")
PDE = ("id", "name", "equation", "solutions", "dominated_by", "not_dominated_by", "slowest", "directions",
       "proof", "argument", "checked_by", "lean", "lesson")
NO_DECL = "is not the full name of a declaration of the strict libraries"


def entry(table, keys, **kw):
    """An entry with every key of `keys`; kw replaces a value, adds a key, or (None) drops one."""
    e = dict({k: "fixture" for k in keys}, checked_by="author")
    e.update(kw)
    return "\n[[%s]]\n" % table + "".join("%s = '''%s'''\n" % kv for kv in e.items() if kv[1] is not None)


def pde(**kw):
    return entry("pde", PDE, **dict({"id": "zz-fixture"}, **kw))


def result(i):
    return entry("result", ("id", "statement", "checked_by", "lean"), id=i)


def breakages(t):
    """name -> (the violation, the texts to replace), from the unbroken texts `t`."""
    data = tomllib.loads(t[A])
    n = len(data["result"])
    starred = re.search(r"^- \[([A-Z]\w+)\\\*\]", t[S], re.M).group(1)
    opened = re.search(r"^\*\*\[([A-Z]\w+)\]\*\*", t[S], re.M).group(1)
    atlas = lambda s: {A: t[A] + s}
    quest = lambda s: {Q: t[Q] + "\n" + s + "\n"}
    return {
        "id-twice": ("id used twice", atlas(pde(id=data["pde"][0]["id"]))),
        "id-of-a-result": ("id used twice", atlas(pde(id="R1"))),
        "result-id": ("the id of a result is R and a number", atlas(result("zz-fixture"))),
        "result-without-heading": ("result R%d: no heading" % (n + 1), atlas(result("R%d" % (n + 1)))),
        "heading-without-result": ("heading R%d has no [[result]]" % (n + 1), quest("### R%d. Fixture" % (n + 1))),
        "heading-twice": ("heading R1 is there twice", quest("### R1. Fixture")),
        "results-gap": ("results: R%d is missing" % (n + 1), dict(
            atlas(result("R%d" % (n + 2))), **quest("### R%d. Fixture" % (n + 2)))),
        "checked-by": ("is not one of", atlas(pde(checked_by="lean, but for the distributions: second reader"))),
        "key-missing": ("pde zz-fixture: no slowest", atlas(pde(slowest=None))),
        "key-empty": ("slowest must be a non-empty string", atlas(pde(slowest=" "))),
        "key-unknown": ("unknown key 'checked_notes'", atlas(pde(checked_notes="fixture"))),
        "table-unknown": ("unknown table 'equation'", atlas(entry("equation", ("id",)))),
        "lean-names-nothing": ("its lean names no declaration in full", atlas(pde(checked_by="lean", lean="yes"))),
        "lean-name": ("Causal.zz_fixture " + NO_DECL, atlas(pde(lean="Causal.zz_fixture."))),
        "lean-name-in-a-comment": ("Lorentz.zz_fixture " + NO_DECL, atlas("# see Lorentz.zz_fixture\n")),
        "lean-name-in-questions": ("SymmetricHyperbolic.zz_fixture " + NO_DECL,
                                   quest("Lean: `SymmetricHyperbolic.zz_fixture`.")),
        "lean-name-without-its-namespace": ("Causal.half_bubble " + NO_DECL, atlas(pde(lean="Causal.half_bubble"))),
        "source": ("[ZZF] has no row", atlas(pde(argument="By [ZZF, Theorem 1]."))),
        "source-in-questions": ("[ZZF] has no row", quest("By [ZZF].")),
        "source-star-lost": ("[%s] has no row in SOURCES.md (it has [%s*]" % (starred, starred),
                             atlas(pde(argument="By [%s]." % starred))),
        "source-star-added": ("[%s*] has no row in SOURCES.md (it has [%s]" % (opened, opened),
                              quest("By [%s\\*]." % opened)),
        "no-equation": ("no [[pde]] entry", {A: t[A][:t[A].index("[[pde]]")]}),
        "no-heading": ("no heading", {Q: t[Q].replace("### R", "### r")}),
        "no-source": ("no source", {S: "# Sources\n"}),
        "no-lean-name": ("QUESTIONS.md: no full Lean name was found",
                         {Q: re.sub(r"(Causal|Lorentz|SymmetricHyperbolic)\.", r"\1 ", t[Q])}),
        "not-toml": ("not TOML", atlas("\n[[pde]\n")),
        "file-empty": ("SOURCES.md: empty", {S: "\n"}),
        "file-absent": ("QUESTIONS.md: absent", {Q: None}),
    }


def read(d):
    out = {}
    for f in FILES:
        with open(os.path.join(d, f), encoding="utf-8") as fh:
            out[f] = fh.read()
    return out


def main(argv):
    if argv == ["--list"]:
        here = os.path.dirname(os.path.abspath(__file__))
        print("\n".join(breakages(read(os.path.join(here, "..", "..", "..", "programme", "pde")))))
        return
    if len(argv) != 3:
        sys.exit(__doc__)
    texts = read(argv[0])
    texts.update(breakages(texts)[argv[1]][1])
    os.makedirs(argv[2])
    for f, s in texts.items():
        if s is not None:
            with open(os.path.join(argv[2], f), "w", encoding="utf-8") as fh:
                fh.write(s)


if __name__ == "__main__":
    main(sys.argv[1:])
