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

Round 5 (2026-12-10, DEC-305 (2), T-egf-quant-litreview) extends the KB to quantitative convergence:
trajectory length, Green operators, mixing of non-reversible chains from L² densities, Markov-chain
concentration, and the formal assets for sample-complexity bounds. 15 more papers were read (70 in
all) and 2311 quotes verified. SYNTHESIS.md's last section answers Q9–Q11 and ends with **"For the
quantitative Lean plan"**. `rounds/round-5-plan.md`, `round-5-summary.md` and `reader-brief-r5.md`
hold the round, and `rounds/mathlib-inventory.md` has a round-5 section.

Round 6 (2026-12-23, T-egf-quant-flow-litreview) extends the KB to exact flows with a prescribed
divergence: SYNTHESIS.md Q12, `rounds/round-6-plan.md`, `round-6-summary.md`.

Round 7 (2026-12-23, T-egf-quant-heads-litreview) places the one-head and the two-head policies of
`lean-egf/EGF/Quant/SourceHead.lean` and `TwoHeads.lean`: SYNTHESIS.md Q13 (verdicts, safe sentences,
what to cite), `rounds/round-7-plan.md`, `round-7-summary.md` (with the sentences of the Lean files to
amend). 11 more papers read, 99 in all.
