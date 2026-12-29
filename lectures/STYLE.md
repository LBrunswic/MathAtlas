# The style of the lecture notes

The lecture notes follow those of **Frédéric Paulin** (the author's request, 2026-12-29). This file is
what was read, what was kept, and the rules that `tools/lecture.py` checks.

## Sources read

Four of his courses, from <https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/liste_notescours.html>
(local copies on node1, `/data/scmd/scratch/article-style/paulin/`; not in the repository):
*Topologie, analyse et calcul différentiel* (AN, 322 p.), *Introduction aux groupes de Lie pour la physique*
(LIE, 128 p.), *Théorie spectrale et analyse harmonique* (SP, 244 p.), *Introduction à la théorie ergodique et aux
systèmes dynamiques* (ERG, 427 p.). The counts are those of the study made for the skill `research-article`
(`~/.claude/skills/research-article/evidence/paulin.md`); the pages below were read again for the notes: ERG 1-50, and
AN 7, 43, 60 for the page layout.

## What makes the notes what they are

| # | rule | where it is seen |
|---|---|---|
| 1 | A **preamble** says where the subject comes from outside mathematics, what the course does and does not do, one reference, then all the conventions and a *Caveat*. | ERG 7-8, LIE 4-5 |
| 2 | A **chapter** opens with its references, then one sentence with its aim or guiding idea. No list of results. | AN 7, 43; ERG 31 |
| 3 | A **section** opens on what the previous result does not give. « Poincaré's theorem gives points which come back; it gives no control on the time between two returns. » | ERG 33 |
| 4 | **Definitions are prose**: the term in italics, in the sentence that needs it, in bullets when several come together, each followed by « for example ». Nine *Définition* environments in 1121 pages. | ERG 10, 31-32 |
| 5 | One counter for all statements in a chapter; **assertions numbered (1), (2), ...**, and the proof follows the numbers. | ERG 32, 41-43 |
| 6 | A main theorem is **framed**: a paragraph before (what it adds to the last one, what it says in the case that matters), then the statement, then remarks (i), (ii), ... which say it in words, then the proof. | ERG 40-43 (Birkhoff) |
| 7 | **Every proof is there**, or a precise reference is given in its place. Each equality has its reason in the sentence (« by the invariance of µ »). Reductions are said: « we may assume that ». | ERG 34, 40 |
| 8 | The **case not treated is named**: « we only give the proof in discrete time, the continuous case is similar ». | ERG 39, 42 |
| 9 | **Pictures** without number, called by « see the figure below », placed before the formal statement, of the very objects of the text. | ERG 29, 37; AN 60 |
| 10 | **Exercises** numbered E.1, E.2, ... through the course, some in the middle of a section and quoted later in proofs; each chapter ends with the exercises and then their **solutions**, written out. | ERG 27-30, 34-38 |
| 11 | **Footnotes** carry the asides: a convention, a warning on vocabulary, a small proof, a person. | ERG 33, 42 |
| 12 | *Caution* where two notions can be confused, with the example which separates them. | AN 173 |
| 13 | *We* throughout, long sentences held by *since, hence, indeed, conversely*. No adjective of importance without its reason; the word « intuitively » is not used. | counts in the study |
| 14 | An **index** and a list of references close the course. | all |

Not imitated: the portraits of mathematicians in the footnotes (rights), and the jokes.

## What LeanArticles adds

* Every numbered statement carries `\lean{Full.Name}` (a small L, linked to a table at the end), or `\scaffold{names}{OQ-n}`, or
  `\admitted{reference}`. **The Lean statement must say at least what the notes say**: checked by an auditor, statement by statement,
  as for the papers. The proofs of the notes are written for a reader; they follow the Lean when it is shorter than the paper.
* The notes give the corrected mathematics, and do not tell the history of the corrections. What differs from the paper, and what
  the author has to decide, is in a `forauthor` paragraph at the end of the chapter, removed by `\forauthorfalse`. A question is
  asked where its mathematics has just been explained.
* No prose is copied from the drafts (`tools/no_legacy_prose.py`, twelve words).
