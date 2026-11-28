#!/usr/bin/env python3
"""Each binder's verdict on a blueprint page against `tools/binder.py check`'s, as `agree` does for the
ladder line (`make -C reports/blueprint agree-binders`).

    python3 agree_binders.py [PAGE]     PAGE defaults to index.html beside this file

For every binder the page shows, `tools/binder.py check SLUG` is run as a command (so its verdict is the
tool's own, with the ladder ids and [[edge_hypothesis]] ids its main reads off programme/ladder.toml),
and its violation lines are compared with the page's, as multisets, and its exit status with whether
the page reports any. `tools/binder.py check` with no slug is run once more, and its count of binders
compared with the page's. Exit 1 on any difference, saying where; nothing is written (python3 -B).
A page built from another ladder (build.py --ladder L) is compared all the same, and said to be one:
binder.py check reads programme/ladder.toml only.
"""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
BINDER = os.path.join(ROOT, "tools", "binder.py")
PREFIX = "binder: "
SUMMARY = re.compile(r"^binder: (\d+) binder\(s\), (?:all links resolve|(\d+) violation\(s\))$")


def page_data(path):
    s = open(path, encoding="utf-8").read()
    i = s.index("const DATA = ") + len("const DATA = ")
    return json.JSONDecoder().raw_decode(s[i:])[0]


def tool(*slugs):
    """(exit status, violation lines, summary line) of `tools/binder.py check [SLUG...]`."""
    p = subprocess.run([sys.executable, "-B", BINDER, "check", *slugs], cwd=ROOT, capture_output=True, text=True)
    lines = [x for x in p.stdout.split("\n") if x]
    if not lines or not SUMMARY.match(lines[-1]) or any(not x.startswith(PREFIX) for x in lines):
        sys.exit("blueprint: tools/binder.py check %s printed no verdict it can be compared with (exit %d):\n%s%s" % (
            " ".join(slugs), p.returncode, p.stdout, p.stderr))
    return p.returncode, [x[len(PREFIX):] for x in lines[:-1]], lines[-1]


def main(argv):
    page = os.path.abspath(argv[0] if argv else os.path.join(HERE, "index.html"))
    D = page_data(page)
    ladder = (D.get("prov", {}).get("inputs") or [{}])[0].get("path", "")
    bad, said = [], []
    for B in D["binders"]:
        slug, mine = B["slug"], list(B["errors"])
        rc, theirs, line = tool(slug)
        if sorted(mine) != sorted(theirs):
            only_p = [e for e in mine if e not in theirs]
            only_t = [e for e in theirs if e not in mine]
            bad.append("%s: the page reports %d violation(s), tools/binder.py check %d (%s)" % (
                slug, len(mine), len(theirs), "; ".join(
                    (["only on the page, e.g. %r" % only_p[0]] if only_p else []) +
                    (["only in the tool, e.g. %r" % only_t[0]] if only_t else []) or ["the same lines, repeated differently"])))
        elif (rc != 0) != bool(mine):
            bad.append("%s: tools/binder.py check exits %d with the page's %d violation(s)" % (slug, rc, len(mine)))
        said.append("%s %s" % (slug, "%d violation(s)" % len(mine) if mine else "all links resolve"))
    _, _, line = tool()
    n = int(SUMMARY.match(line)[1])
    if n != len(D["binders"]):
        bad.append("the page shows %d binder(s), tools/binder.py check reads %d (%s)" % (len(D["binders"]), n, line))
    note = "" if ladder in ("", "programme/ladder.toml") else (
        " (the page was built from %s; tools/binder.py check reads programme/ladder.toml)" % ladder)
    if bad:
        for b in bad:
            print("blueprint: " + b)
        print("blueprint: %d of %d binder verdict(s) on %s differ from tools/binder.py check's%s" % (
            sum(1 for b in bad if not b.startswith("the page shows")), len(D["binders"]),
            os.path.relpath(page, ROOT) if page.startswith(ROOT + os.sep) else page, note))
        sys.exit(1)
    print("blueprint: each binder's verdict on the page is tools/binder.py check's: %s (%s)%s" % (
        ", ".join(said), line[len(PREFIX):], note))


if __name__ == "__main__":
    main(sys.argv[1:])
