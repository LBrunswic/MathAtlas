# Spectral gaps of EGF generator families: a literature knowledge base

Built 2026-12-09/10 with the lit-review skill, for the spectral-gap estimator of *Ergodic Generative
Flows* (DEC-298 (3), DEC-299): three rounds, 39 papers read (plus one unresolvable letter read as a
lead), 1208 verified quotes.

- Start with `SYNTHESIS.md`. Its last section, **"For the Lean plan"**, is the input for the
  `lean-egf` targets.
- `INDEX.md` lists every source with its trust tier.
- `notes/<key>.md` holds one note per paper, with verbatim quotes checked against `text/<key>.txt`.
- `rounds/` holds the plans, the summaries, the reader brief and the Mathlib inventory at the hub's pin
  (`mathlib-inventory.md`).
- `INDEX.md` and `refs.bib` are generated (`kb.py render`).
- PDFs are not committed (see `.gitignore`).

Round 4 (2026-12-10, DEC-305 (1), T-egf-alpha-litreview) extends the KB to state-dependent weights
αᵢ(x): 16 more papers read (55 in all), 1726 verified quotes. SYNTHESIS.md's last section answers
Q5–Q8 and ends with **"For the α Lean plan"**; `rounds/round-4-plan.md`, `round-4-summary.md`,
`round-4-keypoints.md` and `reader-brief-r4.md` hold the round.
