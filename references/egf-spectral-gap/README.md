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
