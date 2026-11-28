#!/usr/bin/env python3
"""The false-positive survey of T-tool-ladder-lineref-lint: every line-number token of a ladder's
prose (a file path with a line, a dotted name with a line, a bare :N), classified as tools/ladder.py's
lint reads it, with its paragraph's commit annotations.

    python3 -I survey.py HUB LADDER [LINE ...]   HUB: the hub whose tools/ladder.py is read;
                                                  LINE: list only the tokens on these lines

Prints one row per token (line, carrier, token, reading, the paragraph's span and annotations), then
the counts. Writes nothing.
"""
import collections
import os
import sys


def main(argv):
    hub, path, only = argv[0], argv[1], {int(x) for x in argv[2:]}
    sys.path.insert(0, os.path.join(hub, "tools"))
    import ladder as ld
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    counts = collections.Counter()
    for what, first, last, lines in ld.prose_paragraphs(text):
        shas = sorted({s for _, t in lines for s in ld.COMMIT.findall(t)})
        prev = None          # (token, ext or 'lean', has a line)
        for ln, t in lines:
            for m in ld._LINEREF.finditer(t):
                if m.group("path"):
                    lean, has = m.group("ext") == "lean", bool(m.group("pline"))
                    prev = (m.group(), "lean" if lean else m.group("ext"), has)
                    if not has:
                        continue
                    reading = "lean reference" if lean else "%s line (not Lean)" % m.group("ext")
                elif m.group("mod"):
                    prev = (m.group(), "lean", True)
                    reading = "lean reference (dotted name)"
                elif prev is None:
                    reading = "bare, no file before it in its paragraph (not Lean)"
                elif not prev[2]:
                    reading = "bare, after %s with no line (not Lean)" % prev[0]
                elif prev[1] == "lean":
                    reading = "bare, continues %s (lean reference)" % prev[0]
                else:
                    reading = "bare, continues %s (not Lean)" % prev[0]
                counts["lean" if "lean reference" in reading else "not lean"] += 1
                if not only or ln in only:
                    print("%5d  %-28s %-28s %s; paragraph %d–%d, annotations: %s" % (
                        ln, what[:28], m.group(), reading, first, last, ", ".join(shas) or "none"))
    viol = ld.lineref_violations(text)
    print("tokens: %d Lean references, %d not Lean; violations: %d" % (counts["lean"], counts["not lean"], len(viol)))
    for v in viol:
        print("  " + v)


if __name__ == "__main__":
    main(sys.argv[1:])
