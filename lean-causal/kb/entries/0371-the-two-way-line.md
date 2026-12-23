---
id: 0371
title: "The two-way line relates points of ℝ both ways and glues; relating any two points of U does not"
kind: fact
created: 2026-12-23
---
`Causal.twoWayLine` (`Causal.DiamondConfinement`): `x ≤_U y` iff `uIcc x y ⊆ U`, `≪` empty.

- Its `≤` is that of `NoGluing.LineDevelopment.pathRelated ℝ`, whose `≪` is not empty.
- With `x ≤_U y` iff `x, y ∈ U`, no chain joins 1/2 to 5/2 in `]0, 1[ ∪ ]2, 3[` covered by its two intervals
  (`campaign/T-abs-gluing-pre-planes/Probe.lean`).
- It shows that `LocallyStronglyCausal` is not necessary for the confinement hypothesis, among causalities that glue.
