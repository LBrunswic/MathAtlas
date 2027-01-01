#!/usr/bin/env python3
"""The catalogue of equations (programme/pde): its ids, its checkers, its Lean names and its sources resolve.

    python3 tools/pde_atlas.py check [--dir D]   atlas.toml, QUESTIONS.md and SOURCES.md of D
                                                 (default: programme/pde)

Schema of atlas.toml. Every table and key not listed here is a violation.

    [[result]]   id (R1, R2, ...), statement, checked_by, lean; optional argument, checked_note
    [[pde]]      id, name, equation, solutions, dominated_by, not_dominated_by, slowest, directions,
                 proof, argument, checked_by, lean, lesson; optional checked_note

Every value is a non-empty string. The check fails on:

    absence      one of the three files absent, empty or not parsed; no [[result]], no [[pde]], no
                 heading « ### Rn. » in QUESTIONS.md, no source in SOURCES.md, no full Lean name
                 in atlas.toml or in QUESTIONS.md: the thing checked is missing.
    ids          an id used twice (the two tables together); a result id which is not R and a number.
    results      the ids of the [[result]] entries and the headings « ### Rn. » of QUESTIONS.md are
                 not the same set, a heading is there twice, or R1 ... Rn has a gap.
    checked_by   a value other than "author", "second reader", "lean". The detail goes in checked_note.
    lean         an entry with checked_by = "lean" whose `lean` names no declaration in full.
    Lean names   a name Causal.*, Lorentz.* or SymmetricHyperbolic.* written in full, in a value or a
                 comment of atlas.toml or in QUESTIONS.md, which is not the full name of a declaration
                 of the strict libraries lean-causal/Causal and lean-lorentz/Lorentz (namespace-exact:
                 tools/ladder.py resolves, tools/binder.py lean_names).
    sources      a key [XX], [XX, Theorem 1], [XX*] or [XX*, YY*] of a value of atlas.toml, or of
                 QUESTIONS.md, which has no row in SOURCES.md. The star is part of the key: it says
                 that the source was not opened, so [Daf] does not resolve to the row [Daf*].

Reading a name. Its components are joined by a full stop with no space, and each starts with a letter
or `_`: so « Causal.foo.1 » and « Causal.foo. Then » are Causal.foo. A Greek letter, « ? » or « ! »
glued to the end is dropped when the name does not resolve with it (some declarations end with a
Greek letter), and so is a closing quotation mark of a name written between two.

Reading a source. A row of SOURCES.md is a line which starts with « **[XX]** », or a list item which
starts with « [XX\\*] » (and a later « ; [YY\\*] » of the same item). A bracket of the text is read as a
citation when its first word, alone or before a comma, is a key: two letters at least, a capital first,
then digits. An interval [a,b] or [0,T] is none. Without a comma after it, or later in the bracket, a
word is a key if it has two capitals or a star. [XX] itself, in QUESTIONS.md, is the placeholder.

Not checked: a short name in a sentence (half_axis, .exists_equiv: write it in full), a name of another
namespace or of the scaffold, and whether the declaration says what the entry says: that is for a reader.
No model is called and no Lean is built; Lean names are resolved by reading the sources.
"""
import os
import re
import sys
import tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import binder as bd  # noqa: E402
import ladder as ld  # noqa: E402

DIR = os.path.join(ROOT, "programme", "pde")
ATLAS, QUESTIONS, SOURCES = FILES = ("atlas.toml", "QUESTIONS.md", "SOURCES.md")
CHECKED_BY = ("author", "second reader", "lean")
REQUIRED = {
    "result": ("id", "statement", "checked_by", "lean"),
    "pde": ("id", "name", "equation", "solutions", "dominated_by", "not_dominated_by", "slowest", "directions",
            "proof", "argument", "checked_by", "lean", "lesson"),
}
OPTIONAL = {"result": ("argument", "checked_note"), "pde": ("checked_note",)}

NAME = re.compile(r"(?<!\w)(?<!\w\.)(?:Causal|Lorentz|SymmetricHyperbolic)(?:\.[^\W\d][\w'!?]*)+")
TAIL = re.compile(r"(?:[^\x00-\x7f₀-₉]|[?!])+$")
RESULT_ID = re.compile(r"R[1-9]\d*")
HEADING = re.compile(r"^### (R\d+)\.", re.M)
KEY = r"[A-Z][A-Za-z]+\d*"
ROW = re.compile(r"^\*\*\[(%s)\]\*\*" % KEY, re.M)
STARRED_ITEM = re.compile(r"^- \[%s\\\*\].*$" % KEY, re.M)
STARRED = re.compile(r"(?:^- |; )\[(%s)\\\*\]" % KEY)
BRACKET = re.compile(r"\[([^\[\]]*)\]")
PLACEHOLDER = "XX"


def load(d=DIR):
    """{file name: its text, or None when it is absent}."""
    out = {}
    for f in FILES:
        p = os.path.join(d, f)
        out[f] = None
        if os.path.exists(p):
            with open(p, encoding="utf-8") as fh:
                out[f] = fh.read()
    return out


def full_names(text, names):
    """[(offset, name as read, resolved)] of the full Lean names of `text`."""
    out = []
    for m in NAME.finditer(text):
        x = m.group()
        tries = [x, TAIL.sub("", x)]
        if x.endswith("'") and text[:m.start()].endswith("'"):
            tries.append(x[:-1])
        hit = next((t for t in tries if ld.resolves(t, names)), None)
        out.append((m.start(), hit or x, hit is not None))
    return out


def source_rows(text):
    """The keys which have a row in SOURCES.md, a star kept: LRR, Met*."""
    return set(ROW.findall(text)) | {k + "*" for item in STARRED_ITEM.findall(text) for k in STARRED.findall(item)}


def cited_keys(text):
    """[(offset, key)] of the sources cited in `text` (the markdown escape of the star is removed)."""
    out = []
    for m in BRACKET.finditer(text):
        for k, part in enumerate(re.split(r"[,;]", m.group(1).replace("\\*", "*"))):
            w = re.match(r"(%s)(\*?)(?=\s|$)" % KEY, part.strip())
            if not w:
                continue
            alone = k == 0 and w.end() == len(part.strip())
            if alone or w.group(2) or len(re.findall(r"[A-Z]", w.group(1))) > 1:
                out.append((m.start(), w.group()))
    return out


def prose(f, text):
    """[(where, first line, text, is a comment)] of the texts to read in the file `f`."""
    if f != ATLAS:
        return [(f, 1, text, False)]
    comments, strings = ld.toml_prose(text)
    return [("%s, comment" % f, ln, t, True) for ln, t, _ in comments] + [
        ("%s, %s of %s" % (f, key, header), lines[0][0], "\n".join(t for _, t in lines), False)
        for header, key, lines in strings]


def check_entries(data, names):
    """The schema, the ids, checked_by, and the declaration which checked_by = "lean" asks."""
    errs, seen = [], set()
    for t in data:
        if t not in REQUIRED:
            errs.append("%s: unknown table %r" % (ATLAS, t))
    for t in REQUIRED:
        entries = data.get(t, [])
        if not isinstance(entries, list) or not all(isinstance(e, dict) for e in entries):
            errs.append("%s: %s must be an array of tables, [[%s]]" % (ATLAS, t, t))
            continue
        if not entries:
            errs.append("%s: no [[%s]] entry" % (ATLAS, t))
        for n, e in enumerate(entries, 1):
            tag = "%s %s" % (t, e.get("id", "number %d" % n))
            for k in REQUIRED[t]:
                if k not in e:
                    errs.append("%s: no %s" % (tag, k))
            for k, v in e.items():
                if k not in REQUIRED[t] + OPTIONAL[t]:
                    errs.append("%s: unknown key %r" % (tag, k))
                elif not isinstance(v, str) or not v.strip():
                    errs.append("%s: %s must be a non-empty string" % (tag, k))
            i, by = e.get("id"), e.get("checked_by")
            if isinstance(i, str):
                if i in seen:
                    errs.append("%s: id used twice" % tag)
                seen.add(i)
                if t == "result" and not RESULT_ID.fullmatch(i):
                    errs.append("%s: the id of a result is R and a number" % tag)
            if isinstance(by, str) and by.strip() and by not in CHECKED_BY:
                errs.append("%s: checked_by %r is not one of %s (the detail goes in checked_note)" % (
                    tag, by, ", ".join('"%s"' % c for c in CHECKED_BY)))
            if by == "lean" and isinstance(e.get("lean"), str) and not any(
                    ok for _, _, ok in full_names(e["lean"], names)):
                errs.append('%s: checked_by "lean", and its lean names no declaration in full' % tag)
    return errs


def check_results(data, questions):
    """R1 ... Rn, the same in the [[result]] entries and in the headings of QUESTIONS.md."""
    entries = data.get("result", [])
    ids = {e["id"] for e in entries if isinstance(e, dict) and isinstance(e.get("id"), str)
           and RESULT_ID.fullmatch(e["id"])} if isinstance(entries, list) else set()
    heads = HEADING.findall(questions)
    if not heads:
        return ["%s: no heading « ### Rn. »" % QUESTIONS]
    num = lambda x: int(x[1:])
    errs = ["%s: heading %s is there twice" % (QUESTIONS, h)
            for h in sorted(set(heads), key=num) if heads.count(h) > 1]
    errs += ["result %s: no heading « ### %s. » in %s" % (x, x, QUESTIONS) for x in sorted(ids - set(heads), key=num)]
    errs += ["%s: heading %s has no [[result]] in %s" % (QUESTIONS, x, ATLAS) for x in sorted(set(heads) - ids, key=num)]
    both = {num(x) for x in ids | set(heads)}
    errs += ["results: R%d is missing between R1 and R%d" % (k, max(both)) for k in range(1, max(both)) if k not in both]
    return errs


def check(texts, names):
    """(violations, counts) of the three texts of load(); `names`: the full names of the declarations."""
    errs = ["%s: %s" % (f, "absent" if texts.get(f) is None else "empty")
            for f in FILES if not (texts.get(f) or "").strip()]
    if not names:
        errs.append("no Lean declaration was read: the names cannot be checked")
    if errs:
        return errs, {}
    try:
        data = tomllib.loads(texts[ATLAS])
    except tomllib.TOMLDecodeError as e:
        return ["%s: not TOML: %s" % (ATLAS, e)], {}
    errs = check_entries(data, names) + check_results(data, texts[QUESTIONS])
    rows = source_rows(texts[SOURCES])
    if not rows:
        errs.append("%s: no source (a line « **[XX]** », or an item « - [XX\\*] »)" % SOURCES)
    found, cited = set(), set()
    for f in (ATLAS, QUESTIONS):
        seen = 0
        for where, first, text, comment in prose(f, texts[f]):
            at = lambda off: first + text.count("\n", 0, off)
            for off, x, ok in full_names(text, names):
                seen += 1
                found.add(x)
                if not ok:
                    errs.append("line %d (%s): %s is not the full name of a declaration of the strict libraries" % (
                        at(off), where, x))
            for off, k in [] if comment else cited_keys(text):
                if f == QUESTIONS and k == PLACEHOLDER:
                    continue
                cited.add(k)
                if rows and k not in rows:
                    other = k[:-1] if k.endswith("*") else k + "*"
                    errs.append("line %d (%s): [%s] has no row in %s%s" % (
                        at(off), where, k, SOURCES, " (it has [%s]: the star says « not opened »)" % other
                        if other in rows else ""))
        if not seen:
            errs.append("%s: no full Lean name was found" % f)
    size = lambda t: len(data[t]) if isinstance(data.get(t), list) else 0
    return errs, {"results": size("result"), "pdes": size("pde"), "names": len(found), "sources": len(cited)}


def main(argv):
    if argv[:1] != ["check"] or len(argv) not in (1, 3) or argv[1:2] not in ([], ["--dir"]):
        print(__doc__)
        sys.exit(0 if argv in (["-h"], ["--help"]) else 2)
    errs, c = check(load(argv[2] if len(argv) == 3 else DIR), bd.lean_names())
    for e in errs:
        print("pde_atlas: " + e)
    print("pde_atlas: %s%s" % (
        "%(results)d results, %(pdes)d equations, %(names)d Lean names, %(sources)d sources cited; " % c if c else "",
        "%d violation(s)" % len(errs) if errs else "all resolve"))
    sys.exit(1 if errs else 0)


if __name__ == "__main__":
    main(sys.argv[1:])
