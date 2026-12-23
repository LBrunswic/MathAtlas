---
id: 0376
title: "The precausality of the curves of a precausality always glues"
kind: pattern
created: 2026-12-23
---
To replace a causality that does not glue by one that does, take `Precausality.byCurves` (`Causal.PuncturedPlaneCurve`):
`x ≤_U y`, `x ≪_U y` when a curve of `P` in `U` over `[0, 1]` joins them.

- It glues and is causally arc-connected for every `P` (`byCurves_glues`, `byCurves_causallyArcConnected`), and its
  relations are relations of `P`. Openness of `≪` and `≪ ⊆ ≤` remain to be proved.
- It may be smaller than `P` in `M`: compute its relations there (`puncturedPlaneCurve_le_top_iff`).
- A claim that reads only the relations of `M` passes to any causality with the same ones: rewrite `Jplus ⊤`, `Jminus ⊤`,
  then `Kplus ⊤`, `Kminus ⊤` (`puncturedPlaneCurve_hypothesis_a_needed`).
