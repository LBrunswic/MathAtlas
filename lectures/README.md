# Lecture notes

The mathematics of LeanArticles written to be read, in the style of the lecture notes of Frédéric Paulin
(`STYLE.md`). This is how the author is told about the mathematics since 2026-12-29: a result, a correction or an
open question is explained at its place in a course, with its proof, and not in a table of decisions.

| path | what |
|---|---|
| `STYLE.md` | the style: what was read, the rules, what LeanArticles adds |
| `style/lectures.sty` | the LaTeX of it; `\lean`, `\scaffold`, `\admitted`, `forauthor`, `\question` |
| `ett/` | *Causality without a metric*, the course on ETT; `PLAN.md` is the plan and the state of each chapter |
| `particles/` | *Spacetimes with particles*, the course on gx, btz and bbs; it quotes the first one by `\Iref{label}`; `PLAN.md` as above, and the material of each chapter in `audit/dossier-*.md` |

`make -C lectures/ett` builds `notes.pdf`. `python3 tools/lecture.py check lectures/ett` is the gate (`make check` runs it):
every numbered statement names Lean theorems which exist and are strict, every exercise has its solution, every question
asked is still open, no prose comes from the drafts. That the Lean says at least what the notes say is the work of an
auditor, chapter by chapter; the state is in `PLAN.md`.

A new chapter: write it from the Lean and the ledger (its corrections included), not from the draft; read it as an adversary,
exercises included; `make`; look at the pages; then the audit.
