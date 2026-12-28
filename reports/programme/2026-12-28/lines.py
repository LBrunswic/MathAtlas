#!/usr/bin/env python3
"""The line numbers and the counts of this note, read off one commit, and the checks of its names.

    python3 lines.py OUTDIR --rev REV     write OUTDIR/generated/lines.tex

It completes reports/programme/numbers.py, which gives the other figures. Everything is read from REV
(`git show`, `git archive`), except report.tex and insertions/*.tex, which are the text checked:

  \\at{key}                the line of papers/ett/legacy/labeled/ETT.tex where the statement `key` begins (its
                          ledger row), `end:key` where it ends, `proofend:key` where its proof ends, or
                          the only line which contains NEEDLES[key]
  \\gains{OQ-a,OQ-b}{labels}  the number of these rows. Each row is open in papers/ett/ledger, each question is
                          open, and the row is named by one of them in registers/DECISIONS.md
  \\leaves{label}          an open row that would leave the count; with those of \\gains, ALL the open rows of ETT, each once
  \\numRowsAfter           the closed rows, and the open ones whose `blocked_on` in the ledger names a question asked
                          on page 1; these have to be the rows of \\gains
  \\lean, \\cbg, \\sub, \\ext, \\scaff   the full name is declared in lean-causal or lean-lorentz (namespaces followed)
  insertions/*.tex        the first line says « ready » or « draft, waits on OQ-n » (open), and the lines of
                          ETT.tex it goes to, which are those of the keys in brackets

The generation fails if one of these is not so.
"""
import io, json, os, re, subprocess, sys, tarfile, glob

HERE = os.path.dirname(os.path.abspath(__file__))
ETT = "papers/ett/legacy/labeled/ETT.tex"
THESIS = "papers/gx/sources/thesis/these.tex"
NEEDLES = {
    "C": r"$$C:=\left\{(p,q)\in M_1\times M_2",
    "stepB": r"\setminus\{P\}\subset j_1(N)$, follow a past lightlike geodesic",
    "stepB:use": r"Proposition \ref{prop:C_connexe} then shows that $c_n$",
    "morph:a": r"and $\mass{\geq0}$-morphism means a map which reads",
    "morph:b": r"map is in particular a local homeomorphism and a morphism of topological spacetimes.",
    "analytique:a": "Here it follows from the fact that there is no unreasonable",
    "analytique:b": "We use both facts as quoted.",
    "psi": r"Since $X$ is non-singular, $\psi$ is a local diffeomorphism.",
    "independent": "It is logically independent of Definition",
    "pushup:a": r"Definitions \ref{defi:causalement_plat} and \ref{defi:pushup} are the topological",
    "transparent:a": r"Absolute minimality is \emph{not} inherited by open subsets.",
    "transparent:b": "This is a topological spacetime, and it is even causally plain.",
    "clopen": "Absolute minimality is hereditary only for clopen subsets.",
    "plongement:a": "push-up enters: at a point which is strongly tarentin in the past",
    "plongement:b": r"plain, $K^-(x)=I^-(x)$",
    "limit:a": r"\begin{proof}[Proof of Theorem \ref{theo:CBG}]",
}
# a line fixed by another one: (key, offset, what the line contains)
OFFSETS = {"pushup:b": ("pushup:a", 5, "interior.")}
THESIS_NEEDLES = {"thesis:a": "Il serait cependant intéressant d'avoir une version plus générale",
                  "thesis:b": "est égal au cônes en",
                  "thesis:q": r"Soient $M_0$ un espace-temps globalement hyperbolique plat singulier, $M_1$ son extension de Cauchy maximale,"}
ARXIV = "papers/gx/sources/1605.05530/src/BTZ_HAL_1.tex"
ARXIV_NEEDLES = {"arxiv:q": r"\begin{conjecture}",
                 "arxiv:ext": r"\label{theo:BTZ_ext}",
                 "arxiv:cauchy": "Then, there exists a  maximal Cauchy-extension"}


def git(*a, text=True):
    return subprocess.run(["git", "-C", HERE] + list(a), capture_output=True, text=text, check=True).stdout


def archive(rev, paths):
    top = git("rev-parse", "--show-toplevel").strip()
    tar = subprocess.run(["git", "-C", top, "archive", "--format=tar", rev, "--"] + paths, capture_output=True, check=True).stdout
    with tarfile.open(fileobj=io.BytesIO(tar)) as tf:
        return {m.name: tf.extractfile(m).read().decode() for m in tf.getmembers() if m.isfile() and m.name.endswith(".lean")}


DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|scoped|unsafe)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([^\s({\[:]+)")


def names_of(src):
    """The full names declared in a Lean file: `namespace`, `section` and `end` are followed."""
    stack, out, depth = [], set(), 0
    for line in src.splitlines():
        if depth == 0:
            m = re.match(r"(?:noncomputable\s+|public\s+)?(namespace|section|mutual)\b\s*(\S*)", line)
            if m:
                stack.append((m[1], m[2]))
            elif re.match(r"end\b", line) and stack:
                stack.pop()
            else:
                m = DECL.match(line)
                if m:
                    n = m[1]
                    ns = ".".join(x for k, x in stack if k == "namespace")
                    out.add(n[7:] if n.startswith("_root_.") else (ns + "." + n if ns else n))
        depth = max(0, depth + line.count("/-") - line.count("-/"))
    return out


def the_line(lines, needle):
    hits = [i for i, l in enumerate(lines, 1) if needle in l]
    assert len(hits) == 1, "%d lines contain %r" % (len(hits), needle)
    return hits[0]


def main(out, rev):
    sha = git("rev-parse", rev + "^{commit}").strip()
    show = lambda p: git("show", "%s:%s" % (sha, p))
    raw = open(os.path.join(HERE, "report.tex"), encoding="utf-8").read()
    text = re.sub(r"(?<!\\)%.*", "", raw).split("\\begin{document}", 1)[1]
    bad = []

    # ---- lines
    ett = show(ETT).splitlines()
    led = json.loads(show("papers/ett/ledger/ledger.json"))["statements"]
    rows = {r["label"]: r for r in led}
    pos = {}
    for l, r in rows.items():
        assert "\\begin" in ett[r["line"] - 1], "%s does not begin at line %d" % (l, r["line"])
        pos[l], pos["end:" + l] = r["line"], r["tex_span"][1]
        if r.get("proof_span"):
            pos["proofend:" + l] = r["proof_span"][1]
    for k, n in NEEDLES.items():
        pos[k] = the_line(ett, n)
    for k, (base, d, n) in OFFSETS.items():
        pos[k] = pos[base] + d
        assert n in ett[pos[k] - 1], k
    th = show(THESIS).splitlines()
    for k, n in THESIS_NEEDLES.items():
        pos[k] = the_line(th, n)
    pos["thesis:q"] -= 1    # the environment begins on the line before
    assert "\\begin{question}" in th[pos["thesis:q"] - 1]
    ax = show(ARXIV).splitlines()
    for k, n in ARXIV_NEEDLES.items():
        pos[k] = the_line(ax, n)

    # ---- questions, rows
    dec = {}
    for line in show("registers/DECISIONS.md").splitlines():
        m = re.match(r"\| *((?:OQ|DEC)-\d+) *\|", line)
        if m:
            dec[m[1]] = line
    is_open = lambda q: q in dec and re.search(r"\| *OPEN[^|]*\| *$", dec[q])
    closed = lambda r: r.get("bucket") == "A" and r.get("lean_proved") == "closed"
    todo = {l for l, r in rows.items() if r.get("bucket") != "T" and not closed(r)}
    split = lambda s: [x.strip() for x in s.split(",") if x.strip()]
    gains, seen = {}, []
    for qs, ls in re.findall(r"\\gains\{([^}]*)\}\{([^}]*)\}", text):
        assert qs not in gains, qs
        gains[qs] = len(split(ls))
        seen += split(ls)
        bad += ["not open: " + q for q in split(qs) if not is_open(q)]
        bad += ["%s is not named by %s" % (l, qs) for l in split(ls) if not any(l in dec.get(q, "") for q in split(qs))]
    waiting = len(seen)
    leaves = re.findall(r"\\leaves\{([^}]*)\}", text)
    # what the answers give, read off the blockers of the ledger
    asked = {q for qs in gains for q in split(qs)}
    blockers = {l: set(re.findall(r"OQ-\d+", rows[l].get("blocked_on") or "")) for l in todo}
    freed = {l for l in todo if blockers[l] & asked}
    bad += ["%s is freed by the blockers, not by page 1, or the reverse" % l for l in freed ^ set(seen + leaves)]
    for l in sorted(todo):
        if blockers[l] - asked:
            print("lines: note: the blocker of %s also names %s" % (l, sorted(blockers[l] - asked)))
    after = sum(map(closed, led)) + len(freed - set(leaves))
    seen += leaves
    bad += ["row counted twice: " + l for l in set(seen) if seen.count(l) > 1]
    bad += ["open row not on page 1: " + l for l in sorted(todo - set(seen))]
    bad += ["not an open row: " + l for l in sorted(set(seen) - todo)]
    order = [gains[q] for q in gains]

    # ---- Lean names
    lean = set()
    for src in archive(sha, ["lean-causal/Causal", "lean-causal/scaffold", "lean-lorentz/Lorentz"]).values():
        lean |= names_of(src)
    full = [n for n in re.findall(r"\\(?:lean|scaff)\{([^}]*)\}", text)]
    full += ["Causal.SingularCBG." + n for n in re.findall(r"\\cbg\{([^}]*)\}", text)]
    full += ["Causal.SingularCBG.CommonSubExtension." + n for n in re.findall(r"\\sub\{([^}]*)\}", text)]
    full += ["Causal.SingularCBG.CauchyExtension." + n for n in re.findall(r"\\ext\{([^}]*)\}", text)]
    bad += ["not declared: " + n for n in sorted(set(full)) if n not in lean]

    # ---- the texts to insert
    ins = {}
    head = re.compile(r"% (ready|draft, waits on (OQ-\d+(?: and OQ-\d+)*))\. (After|Replaces) ETT\.tex l\.(\d+)(?:-(\d+))? \[([^\]]+?)(?:\.\.([^\]]+))?\]$")
    for f in sorted(glob.glob(os.path.join(HERE, "insertions", "*.tex"))):
        stem, src = os.path.basename(f)[:-4], open(f, encoding="utf-8").read()
        m = head.match(src.splitlines()[0])
        assert m, "first line of %s" % f
        a, b = pos[m[6]], pos[m[7]] if m[7] else None
        if (int(m[4]), int(m[5]) if m[5] else None) != (a, b):
            bad.append("%s says l.%s-%s, the text is at %s-%s" % (stem, m[4], m[5], a, b))
        bad += ["%s waits on %s, which is not open" % (stem, q) for q in re.findall(r"OQ-\d+", m[2] or "") if not is_open(q)]
        ins[stem] = "%s; %s l.\\,%s" % (m[1][0].upper() + m[1][1:], m[3].lower(), "%d--%d" % (a, b) if b else a)
        new = set(re.findall(r"\\label\{([^}]*)\}", src))
        labels = set(re.findall(r"\\label\{([^}]*)\}", "\n".join(ett)))
        bad += ["%s: \\ref to %s, which ETT.tex does not have" % (stem, l) for l in re.findall(r"\\ref\{([^}]*)\}", src) if l not in labels | new]
        if stem not in re.findall(r"\\insertion\{([^}]*)\}", text):
            bad.append("not in the report: " + stem)
    for k in re.findall(r"\\(?:at|atno|thesisat)\{([^}]*)\}", text):
        if k not in pos:
            bad.append("no line for " + k)
    if bad:
        sys.exit("lines: FAIL\n  " + "\n  ".join(bad))

    used = set(re.findall(r"\\(?:at|atno|thesisat)\{([^}]*)\}", text))
    f = ["% generated by lines.py -- do not edit"]
    f += ["\\expandafter\\def\\csname ettl@%s\\endcsname{%d}" % (k, pos[k]) for k in sorted(used)]
    f += ["\\expandafter\\def\\csname gain@%s\\endcsname{%d}" % (k, v) for k, v in sorted(gains.items())]
    f += ["\\expandafter\\def\\csname ins@%s\\endcsname{%s}" % kv for kv in sorted(ins.items())]
    with_findings = [r for r in led if r.get("paper_findings")]
    for k, v in (("RowsOpen", len(todo)), ("RowsWaiting", waiting), ("RowsLeaving", len(leaves)), ("RowsAfter", after),
                 ("FindingRows", len(with_findings)), ("Findings", sum(len(r["paper_findings"]) for r in with_findings)),
                 ("Ready", sum(v.startswith("Ready") for v in ins.values())), ("Drafts", sum(v.startswith("Draft") for v in ins.values()))):
        f.append("\\newcommand{\\num%s}{%d}" % (k, v))
    os.makedirs(os.path.join(out, "generated"), exist_ok=True)
    with open(os.path.join(out, "generated", "lines.tex"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(f) + "\n")
    print("lines: %d lines of ETT.tex, %d Lean names found, %d texts, rows gained in order %s; %d + %d = %d open rows, %d closed after the answers" % (
        len(used), len(set(full)), len(ins), order, waiting, len(leaves), len(todo), after))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[sys.argv.index("--rev") + 1])
