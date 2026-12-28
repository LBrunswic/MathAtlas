#!/usr/bin/env python3
"""The author's answers to OQ-179, OQ-211, OQ-212, OQ-213, OQ-214 and OQ-216, applied to a hub from ALL.json.

    apply_all.py --root HUB --date YYYY-MM-DD all                      as recommended; a rehearsal in memory
    apply_all.py --root HUB --date YYYY-MM-DD all --write              the same, written
    apply_all.py --root HUB --date YYYY-MM-DD 179=YES 211=CAUCHY,YES 213=LOCAL [--write]
    apply_all.py --root HUB statuses --commit SHA [--write]            the roadmap statuses, after the commit and the ledgers

Answers: 179=YES|NO  211=CAUCHY|ACAUSAL,YES|NO  212=YES|NO  213=SLAB|LOCAL  214=YES|NO  216=YES|NO. Any subset, on one day or
several: what is applied already is read in registers/DECISIONS.md. OQ-193 takes no answer here: YES to OQ-179 closes it as
without object, and after NO it is asked again. Nothing is written unless every old string is found exactly once.
It writes registers/DECISIONS.md, papers/bbs/certificate/curation.toml, roadmap/roadmap.toml, reports/atlas/hub.toml, comments of
lean-gx/GX and two entries of lean-gx/kb. It runs no build, no ledger command, no git. The steps after it are ALL.json, « after ».
"""
import datetime
import json
import os
import re
import subprocess
import sys
from fnmatch import fnmatchcase

HERE = os.path.dirname(os.path.abspath(__file__))
REG = "registers/DECISIONS.md"
ORDER = ["179", "211", "212", "213", "214", "216"]


def die(msg):
    sys.exit("apply_all: refused: " + msg)


def parse(words, recommended):
    if words == ["all"]:
        return list(recommended)
    if "all" in words:
        die("« all » is given alone")
    got = {}
    for w in words:
        m = re.fullmatch(r"(?:OQ-)?(\d+)=([A-Z,]+)", w)
        if not m:
            die("%r is not of the form 179=YES" % w)
        q, a = m.groups()
        if q == "193":
            die("OQ-193 takes no answer here: YES to OQ-179 closes it as without object; after NO it is a question of its own, with no text prepared")
        allowed = {"179": ["YES", "NO"], "211": ["CAUCHY,YES", "ACAUSAL,YES", "CAUCHY,NO", "ACAUSAL,NO"], "212": ["YES", "NO"],
                   "213": ["SLAB", "LOCAL"], "214": ["YES", "NO"], "216": ["YES", "NO"]}
        if q not in allowed:
            die("OQ-%s is not one of the six questions" % q)
        if a not in allowed[q]:
            die("OQ-%s: %r is not an answer; one of %s%s" % (q, a, " | ".join(allowed[q]),
                "; both words are needed" if q == "211" else ""))
        if q in got:
            die("OQ-%s is answered twice" % q)
        got[q] = a
    if not got:
        die("no answer given")
    return ["%s=%s" % (q, got[q]) for q in ORDER if q in got]


def state(reg):
    """{question: (answer, DEC number)} of what is applied, and the set of the open ones."""
    done, is_open = {}, set()
    for q in ORDER:
        row = re.search(r"^\| OQ-%s \|.*\| ([^|]*) \|$" % q, reg, re.M)
        if not row:
            die("no row OQ-%s in %s" % (q, REG))
        if row[1] == "OPEN":
            is_open.add(q)
            continue
        n = re.fullmatch(r"RULED \(DEC-(\d+)\)", row[1])
        r = n and re.search(r"^\| DEC-%s \| [^|]* \| OQ-%s, answers? ([A-Z]+(?: and [A-Z]+)?):" % (n[1], q), reg, re.M)
        if not r:
            die("OQ-%s is %s, and not by one of these lists" % (q, row[1]))
        done[q] = (r[1].replace(" and ", ","), n[1])
    return done, is_open


def matches(when, answers):
    return all(any(fnmatchcase(a, w) for a in answers) for w in when)


def plan(root, answers, date, data):
    files = {}

    def read(f):
        if f not in files:
            with open(os.path.join(root, f), encoding="utf-8", newline="") as fh:
                files[f] = fh.read()
        return files[f]
    reg = read(REG)
    done, is_open = state(reg)
    for a in answers:
        if a[:3] not in is_open:
            die("OQ-%s is answered already: %s, DEC-%s" % ((a[:3],) + done[a[:3]]))
    decs = [(int(n), d) for n, d in re.findall(r"^\| DEC-(\d+) \| (\d{4}-\d\d-\d\d) \|", reg, re.M)]
    last, last_date = max(decs)
    if date < last_date:
        die("the date %s is before that of DEC-%d, %s" % (date, last, last_date))
    num = {q: n for q, (_, n) in done.items()}
    for i, a in enumerate(answers):
        num[a[:3]] = str(last + 1 + i)

    def fill(s):
        s = re.sub(r"@(\d{3})@", lambda m: num.get(m[1]) or die("a text names OQ-%s, which is not answered" % m[1]), s)
        return s.replace("@DATE@", date)

    def swap(p, extra=lambda s: s):
        t, old, new = read(p["file"]), fill(p["old"]), fill(extra(p["new"]))
        n = t.count(old)
        if p.get("once") and n == 0 and t.count(new) == 1:
            return False
        if n != 1:
            die("%s: old string found %d times in %s: %r" % (p["id"], n, p["file"], old[:120]))
        files[p["file"]] = t.replace(old, new)
        return True
    rows, count = "", 0
    for a in answers:
        q, word = a.split("=")
        key, extra = a, (lambda s: s)
        if q == "211" and word.endswith(",NO"):
            key, w = "211=W,NO", word.split(",")[0]
            extra = lambda s, w=w: re.sub(r"\bW\b", w, s.replace("(l.3035, l.3046) is W.", "(l.3035, l.3046) is %s." % ("a CAUCHY surface" if w == "CAUCHY" else "ACAUSAL")))
        block = data["answers"][key]
        row = fill(extra(block["dec_row"]))
        if "\n" in row or row.count(" | ") != 4 or not row.startswith("| DEC-%s | %s | OQ-%s, answer" % (num[q], date, q)):
            die("the DEC row of %s is not well formed" % a)
        rows += row + "\n"
        count += sum(swap(p, extra) for p in block["pairs"])
    before = ["%s=%s" % (q, w) for q, (w, _) in done.items()]
    after = before + answers
    for p in data["joint"]:
        if matches(p["when"], after) and not matches(p["when"], before):
            count += swap(p)
    t = files[REG]
    m = re.search(r"^\| DEC-%d \|.*\n" % last, t, re.M)
    files[REG] = t[:m.end()] + rows + t[m.end():]
    left = [f for f, t in files.items() if re.search(r"@(\d{3}|DATE)@|DEC-(NNN|MMM)", t)]
    if left:
        die("a placeholder is left in %s" % ", ".join(left))
    return files, count, {a: "DEC-" + num[a[:3]] for a in answers}


def statuses(root, data):
    done, _ = state(open(os.path.join(root, REG), encoding="utf-8").read())
    have = ["%s=%s" % (q, w) for q, (w, _) in done.items()]
    out = [s for a in have for s in data["answers"].get(a, {}).get("statuses", [])]
    return out + [{"id": s["id"], "status": s["status"]} for s in data["joint_statuses"] if matches(s["when"], have)]


def main(argv):
    data = json.load(open(os.path.join(HERE, "ALL.json"), encoding="utf-8"))
    write = "--write" in argv
    argv = [a for a in argv if a != "--write"]
    opt = {}
    for k in ("--root", "--date", "--commit"):
        if k in argv:
            i = argv.index(k)
            if i + 1 >= len(argv):
                die("%s without a value" % k)
            opt[k] = argv[i + 1]
            del argv[i:i + 2]
    if not argv or "--root" not in opt:
        sys.exit(__doc__)
    root = opt["--root"]
    if argv == ["statuses"]:
        if not re.fullmatch(r"[0-9a-f]{7,40}", opt.get("--commit", "")):
            die("statuses needs --commit SHA")
        import tomllib
        cur = {t["id"]: t["status"] for t in tomllib.load(open(os.path.join(root, "roadmap/roadmap.toml"), "rb"))["target"]}
        for s in statuses(root, data):
            if cur[s["id"]] == s["status"]:
                continue
            print("%s: %s -> %s" % (s["id"], cur[s["id"]], s["status"]))
            if write:
                cmd = [sys.executable, "tools/roadmap.py", "set", s["id"], s["status"]]
                subprocess.run(cmd + (["--commit", opt["--commit"]] if s["status"] == "done" else []), cwd=root, check=True)
        return
    try:
        date = datetime.date.fromisoformat(opt.get("--date", "")).isoformat()
    except ValueError:
        die("--date YYYY-MM-DD is needed")
    answers = parse(argv, data["recommended"])
    files, count, decs = plan(root, answers, date, data)
    if write:
        for f, t in files.items():
            with open(os.path.join(root, f), "w", encoding="utf-8", newline="") as fh:
                fh.write(t)
    print("%s: %d pairs in %d files; %s" % ("written" if write else "rehearsed, nothing written", count, len(files),
                                            ", ".join("%s %s" % x for x in decs.items())))
    for f in sorted(files):
        print("  " + f)


if __name__ == "__main__":
    main(sys.argv[1:])
