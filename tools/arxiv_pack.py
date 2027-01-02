#!/usr/bin/env python3
"""The arXiv package of a set of lecture notes.

    python3 tools/arxiv_pack.py lectures/ett --commit SHA [--date "2 January 2027"]

Reads `<notes>/arxiv.toml` and writes `<notes>/arxiv/` (never committed):

    source.tar.gz   the flat LaTeX source, with the .ind file, which arXiv does not make
    notes.pdf       that source, unpacked in an empty folder and compiled by pdflatex alone
    METADATA.txt    title, abstract, categories and comments, to paste in the form

arXiv publishes the source, so what is written for the author is cut out of it, not hidden: the `forauthor` blocks with their
headings, and every comment line. The package is refused if a trace of them is left, if a reference is undefined, or if a field breaks
a rule of arXiv (abstract at most 1920 characters, ASCII fields). SHA is a commit of the public repository: the text says where the Lean
statements are. Nothing is sent: the author uploads.
"""
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib

HUB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BLOCK = re.compile(r"(?:\\clearpage\s*)?\\subsection\*\{Notes for the author[^\n]*\}\s*\\begin\{forauthor\}.*?\\end\{forauthor\}[ \t]*\n?", re.S)
LEFT = re.compile(r"forauthor|[Ff]or the author|\b(?:OQ|DEC)-\d|\\question\b|\\scaffold\{|\bnode1\b|\b[Yy]our?s?\b")
MAX_ABSTRACT = 1920


def clean(text):
    """The text without what is for the author, and without comment lines."""
    text = BLOCK.sub("", text)
    return "".join(l for l in text.splitlines(True) if not re.match(r"\s*%", l))


def leftovers(text):
    return [text[max(0, m.start() - 40):m.end() + 40].replace("\n", " ") for m in LEFT.finditer(text)]


def check_metadata(meta):
    bad = ["%s is missing" % k for k in ("title", "authors", "abstract", "primary", "comments", "msc", "dateline") if not meta.get(k)]
    for k in ("title", "abstract", "comments"):
        if not meta.get(k, "").isascii():
            bad.append("%s is not ASCII" % k)
    n = len(" ".join(meta.get("abstract", "").split()))
    if n > MAX_ABSTRACT:
        bad.append("the abstract has %d characters, arXiv takes %d" % (n, MAX_ABSTRACT))
    return bad


def run(cmd, cwd):
    r = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        raise SystemExit("arxiv_pack: %s failed\n%s" % (" ".join(cmd), r.stdout.decode("utf8", "replace")[-1500:]))


def compile_(d, index):
    for i in range(4):
        run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape", "notes.tex"], d)
        if index and i == 1:
            run(["makeindex", "notes.idx"], d)
    with open(os.path.join(d, "notes.log"), encoding="utf8", errors="replace") as f:
        bad = re.findall(r".*(?:undefined|multiply defined|Rerun to get).*", f.read())
    if bad:
        raise SystemExit("arxiv_pack: " + "; ".join(bad[:5]))


def main(notes, commit, date):
    src = os.path.join(HUB, notes)
    with open(os.path.join(src, "arxiv.toml"), "rb") as f:
        meta = tomllib.load(f)
    bad = check_metadata(meta)
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        bad.append("--commit takes a full commit id of the public repository")
    files = {}
    for n in sorted(os.listdir(src)):
        if n.endswith(".tex"):
            with open(os.path.join(src, n), encoding="utf8") as f:
                files[n] = clean(f.read())
    with open(os.path.join(src, "..", "style", "lectures.sty"), encoding="utf8") as f:
        sty = f.read()
    sty = re.sub(r"\\newif\\ifforauthor.*?\n\\newcommand\{\\question\}[^\n]*\n", "", sty, flags=re.S)
    files["lectures.sty"] = "".join(l for l in sty.splitlines(True) if not re.match(r"\s*%", l))
    main_, n = re.subn(r"\\date\{[^\n]*\}\n", lambda m: "\\date{%s}\n" % (meta["dateline"] % date), files["notes.tex"])
    main_, k = re.subn(r"\\input\{macros\}\n", lambda m: m.group(0) + "\\newcommand{\\leansource}{\\url{%s/tree/%s}}\n" % (meta["lean"], commit), main_)
    if (n, k) != (1, 1):
        bad.append("notes.tex: the \\date or the \\input{macros} line is not found once")
    files["notes.tex"] = main_
    for n, t in files.items():
        bad += ["%s: left for the author: … %s …" % (n, x) for x in leftovers(t)]
    if bad:
        raise SystemExit("arxiv_pack: refused\n  " + "\n  ".join(bad))
    out = os.path.join(src, "arxiv")
    shutil.rmtree(out, ignore_errors=True)
    os.makedirs(out)
    with tempfile.TemporaryDirectory() as a, tempfile.TemporaryDirectory() as b:
        for n, t in files.items():
            with open(os.path.join(a, n), "w", encoding="utf8") as f:
                f.write(t)
        compile_(a, True)
        tar = os.path.join(out, "source.tar.gz")
        with tarfile.open(tar, "w:gz") as z:
            for n in sorted(files) + ["notes.ind"]:
                z.add(os.path.join(a, n), n)
        with tarfile.open(tar) as z:
            z.extractall(b, filter="data")
        compile_(b, False)
        shutil.copy(os.path.join(b, "notes.pdf"), out)
    info = subprocess.run(["pdfinfo", os.path.join(out, "notes.pdf")], capture_output=True, text=True, check=True).stdout
    pages = re.search(r"Pages:\s+(\d+)", info).group(1)
    with open(os.path.join(out, "METADATA.txt"), "w") as f:
        for k, v in (("Title", meta["title"]), ("Authors", meta["authors"]), ("Abstract", " ".join(meta["abstract"].split())),
                     ("Comments", meta["comments"].replace("PAGES", pages)), ("Primary category", meta["primary"]),
                     ("Cross-lists", ", ".join(meta.get("cross", []))), ("MSC class", meta["msc"])):
            f.write("%s\n%s\n\n" % (k.upper(), v))
    print("arxiv_pack: %s: %s pages, source %d kB" % (os.path.relpath(out, HUB), pages, os.path.getsize(tar) // 1024))


if __name__ == "__main__":
    import argparse
    import datetime
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("notes")
    p.add_argument("--commit", required=True)
    t = datetime.date.today()
    p.add_argument("--date", default="%d %s" % (t.day, t.strftime("%B %Y")))
    a = p.parse_args()
    main(a.notes, a.commit, a.date)
