#!/usr/bin/env python3
"""The gate of the lecture notes (lectures/<course>/, style in lectures/STYLE.md).

    python3 tools/lecture.py check lectures/ett     # exit 1 on any failure
    python3 tools/lecture.py check lectures/ett 02-curves.tex     # with a draft which notes.tex does not input yet
    python3 tools/lecture.py names lectures/ett     # statement -> Lean files, for the auditor

Only the chapters that notes.tex inputs are read: a draft beside them breaks nothing.

What it refuses:
  - a theorem, proposition, lemma or corollary with none of \\lean{...}, \\scaffold{...}{OQ-n}, \\admitted{...};
  - a \\lean name which no strict file of the `libraries` of lecture.toml (lean-causal and lean-lorentz if it does not say) declares under that full name, or
    whose file contains a `sorry`;
  - a \\scaffold name declared nowhere, or already strict, or a question which is not OPEN;
  - a \\question{OQ-n} which is not OPEN in registers/DECISIONS.md: an answered question leaves the notes;
  - an exercise without a solution, a solution without its exercise;
  - a hierarchy which does not hold (first rule of STYLE.md): the statement or the proof of anything but an illustration
    which refers to an illustration or an exercise; a structural point which no later statement or proof refers to, and
    which lecture.toml announces neither in [later] (label = the chapter which uses it) nor in `goals`;
  - in the chapters which lecture.toml lists in [theory] (the general theory, raw: the author, 2026-12-31), outside the notes for the
    author: a reference to a statement of a later part, or one of the `later_words`;
  - a run of twelve words shared with papers/<paper>/legacy/orig (tools/no_legacy_prose.py).
It does not judge that the Lean says what the notes say: an auditor does, statement by statement.
"""
import glob, os, re, sys, tomllib

HUB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HUB, "tools"))
import ledger            # declared_names, strip_lean_comments
import no_legacy_prose   # normalise, shingles

STATEMENTS = ("theorem", "proposition", "lemma", "corollary", "illustration")   # these name their Lean
STRICT = {"lean-causal": "Causal", "lean-lorentz": "Lorentz", "lean-gx": "GX"}
SCAFFOLD = {"lean-causal": "scaffold/CausalScaffold", "lean-lorentz": "scaffold/LorentzScaffold", "lean-gx": "scaffold/GXScaffold"}


def sources(table):
    out = {}
    for root, sub in table.items():
        base = os.path.join(HUB, root, sub)
        for d, _, names in os.walk(base):
            for n in names:
                if n.endswith(".lean"):
                    p = os.path.join(d, n)
                    out[os.path.relpath(p, HUB)] = open(p, encoding="utf-8", errors="replace").read()
    return out


NAMES = {}      # file -> what it declares


def declares(src, name):
    word, out = name.split(".")[-1], []
    for f in sorted(src):
        if word in src[f]:
            if f not in NAMES:
                NAMES[f] = ledger.declared_names(src[f])
            if name in NAMES[f]:
                out.append(f)
    return out


def uncomment(t):
    return re.sub(r"(?<!\\)%.*", "", t)


def group(t, i):
    """The braced group which starts at t[i] == '{', and the index after it."""
    d, j = 0, i
    while True:
        d += {"{": 1, "}": -1}.get(t[j], 0)
        j += 1
        if d == 0:
            return t[i + 1:j - 1], j


def macro(t, name, nargs):
    out = []
    for m in re.finditer(r"\\%s(?=\{)" % name, t):
        i, a = m.end(), []
        for _ in range(nargs):
            g, i = group(t, i)
            a.append(g.strip())
        out.append(a)
    return out


def questions():
    reg = os.environ.get("LECTURES_REGISTER", os.path.join(HUB, "registers", "DECISIONS.md"))
    return {m.group(1): m.group(2) for m in
            re.finditer(r"^\| (OQ-\d+) .*\| *([^|]*?) *\|\s*$", open(reg, encoding="utf-8").read(), re.M)}


def statements(files):
    for f, t in files:
        for m in re.finditer(r"\\begin\{(%s)\}(.*?)\\end\{\1\}" % "|".join(STATEMENTS), t, re.S):
            lab = re.search(r"\\label\{([^}]*)\}", m.group(2))
            yield f, t[:m.start()].count("\n") + 1, m.group(1), lab.group(1) if lab else None, m.group(2)


REF = re.compile(r"\\(?:ref|eqref)\{([^}]*)\}")
BLOCK = re.compile(r"\\begin\{(definition|%s|exercise|proof)\}(.*?)\\end\{\1\}" % "|".join(STATEMENTS), re.S)


def hierarchy(files, conf):
    """The test « can this point be removed? », on the references."""
    bad, low, structural, used, blocks, terms = [], set(), {}, set(), [], {}
    for f, t in files:
        inside = [(m.start(), m.end()) for m in re.finditer(r"\\begin\{structural\}.*?\\end\{structural\}", t, re.S)]
        last = None
        for m in BLOCK.finditer(t):
            lab = re.search(r"\\label\{([^}]*)\}", m.group(2))
            lab = lab.group(1) if lab else None
            env = m.group(1)
            if env in ("illustration", "exercise"):
                low.add(lab)
            elif env != "proof" and any(a < m.start() < b for a, b in inside):
                structural[lab] = f
                d = re.search(r"\\defn(?:\[[^\]]*\])?\{([^}]*)\}", m.group(2))
                if env == "definition" and d:
                    terms[lab] = d.group(1)
            owner = last if env == "proof" else (env, lab)
            blocks.append((f, owner, m.group(2)))
            if env != "proof":
                last = owner
    for f, (env, lab), body in blocks:
        for x in REF.findall(body):
            if env not in ("illustration", "exercise"):
                if x in low:
                    bad.append("%s: %s %s rests on %s, an example or an exercise" % (f, env, lab, x))
                if x != lab:
                    used.add(x)
        if env not in ("illustration", "exercise"):
            for x, w in terms.items():       # a definition is used through the word it defines
                if x != lab and w.lower() in body.lower():
                    used.add(x)
    later, goals = conf.get("later", {}), conf.get("goals", [])
    for lab, f in structural.items():
        if lab not in used and lab not in later and lab not in goals:
            bad.append("%s: %s is said structural, and nothing rests on it: say in lecture.toml where it is used" % (f, lab))
    for lab in list(later) + list(goals):
        if lab not in structural:
            bad.append("lecture.toml: %s is not a structural point of the notes" % lab)
    if not structural:
        bad.append("no structural point in the notes")
    return bad


def theory(files, conf):
    """The general theory does not use what comes in the parts on constructions."""
    th = conf.get("theory")
    if not th:
        return []
    bad, last = [], th["last"]
    if last not in [f for f, _ in files]:
        return ["lecture.toml: [theory] last = %s is not a chapter of the notes" % last]
    label = {x: f for f, t in files for x in re.findall(r"\\label\{([^}]*)\}", t) if not x.startswith("ch:")}
    for f, t in files:
        if f > last or f.startswith("00"):
            continue
        t = re.sub(r"\\begin\{forauthor\}.*?\\end\{forauthor\}", "", t, flags=re.S)
        for x in sorted(set(REF.findall(t))):
            if label.get(x, "") > last:
                bad.append("%s: the general theory refers to %s, of %s" % (f, x, label[x]))
        for w in th["later_words"]:
            if w in t:
                bad.append("%s: the general theory speaks of « %s »" % (f, w))
    return bad


def names_of(body, mac="lean"):
    k = 1 if mac == "lean" else 2
    return [(n.strip(), a) for a in macro(body, mac, k) for n in a[0].split(",") if n.strip()]


def main(argv):
    if len(argv) < 2 or argv[0] not in ("check", "names"):
        print(__doc__); return 2
    course = os.path.abspath(argv[1])
    inputs = re.findall(r"\\input\{([^}]*)\}", uncomment(open(os.path.join(course, "notes.tex"), encoding="utf-8").read()))
    files = [(os.path.basename(p), uncomment(open(p, encoding="utf-8").read()))
             for p in sorted(glob.glob(os.path.join(course, "[0-9]*.tex")))
             if os.path.basename(p) in argv[2:] or os.path.basename(p)[:-4] in inputs]
    if not files:
        print("lecture: FAIL no chapter in %s" % course); return 1
    conf = tomllib.load(open(os.path.join(course, "lecture.toml"), "rb"))
    libs = conf.get("libraries", ["lean-causal", "lean-lorentz"])      # the packages whose theorems the course names
    bad, strict = [], sources({k: STRICT[k] for k in libs})
    scaff, oq, seen, nst = None, questions(), {}, 0
    for f, ln, env, lab, body in statements(files):
        nst += 1
        where = "%s:%d %s %s" % (f, ln, env, lab or "(no label)")
        if not lab:
            bad.append(where + ": no \\label")
        L, S, A = names_of(body), names_of(body, "scaffold"), macro(body, "admitted", 1)
        if not (L or S or any(a[0] for a in A)):
            bad.append(where + ": none of \\lean, \\scaffold, \\admitted")
        for n, _ in L:
            if n not in seen:
                seen[n] = declares(strict, n)
            if not seen[n]:
                bad.append("%s: no strict file declares %s" % (where, n))
            for g in seen[n]:
                if re.search(r"(?<![\w'])sorry(?![\w'])", ledger.strip_lean_comments(strict[g])):
                    bad.append("%s: %s has a sorry" % (where, g))
            if argv[0] == "names":
                print("%s\n    %s  %s" % (where, n, ", ".join(seen[n])))
        for n, a in S:
            scaff = scaff if scaff is not None else sources({k: SCAFFOLD[k] for k in libs})
            if declares(strict, n):
                bad.append("%s: %s is strict now, use \\lean" % (where, n))
            elif not declares(scaff, n):
                bad.append("%s: no scaffold file declares %s" % (where, n))
            if oq.get(a[1]) != "OPEN":
                bad.append("%s: %s is not an open question" % (where, a[1]))
    bad += hierarchy(files, conf) + theory(files, conf)
    for f, t in files:
        for (q,) in macro(t, "question", 1):
            if oq.get(q) != "OPEN":
                bad.append("%s: \\question{%s} is not an open question (%s)" % (f, q, oq.get(q, "absent")))
        ex = re.findall(r"\\begin\{exercise\}(?:\[[^\]]*\])?\\label\{([^}]*)\}", t)
        if len(ex) != t.count(r"\begin{exercise}"):
            bad.append("%s: an exercise has no \\label" % f)
        so = [a[0] for a in macro(t, "solution", 1)]
        for e in sorted(set(ex) ^ set(so)):
            bad.append("%s: exercise %s: %s" % (f, e, "no solution" if e in ex else "a solution, no exercise"))
    old = {}
    for p in conf["papers"]:
        legacy = glob.glob(os.path.join(HUB, "papers", p, "legacy", "orig", "**", "*.tex"), recursive=True)
        if not legacy:
            bad.append("no legacy source for %s: nothing to compare with" % p)
        for q in legacy:
            text = open(q, encoding="utf-8", errors="replace").read()
            old.update(dict.fromkeys(no_legacy_prose.shingles(no_legacy_prose.normalise(text), 12), q))
    for f, t in files:
        for s in no_legacy_prose.shingles(no_legacy_prose.normalise(t), 12):
            if s in old:
                bad.append("%s: shares « %s » with %s" % (f, " ".join(s), os.path.relpath(old[s], HUB)))
    for b in bad:
        print("lecture: FAIL " + b)
    if bad:
        return 1
    print("lecture: %s: %d chapters, %d statements, %d Lean names, all found and strict" %
          (os.path.relpath(course, HUB), len(files), nst, len(seen)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
