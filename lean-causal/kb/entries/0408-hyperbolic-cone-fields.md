---
id: 0408
title: "Hyperbolic cone fields and global hyperbolicity: compact `J(K, K')`, and a chain in a compact set in place of longer and longer curves"
kind: pattern
created: 2026-12-28
---
`Causal.CompactJ` (layer 1), `Causal.Cone.Hyperbolic`, `Causal.Remarks.SingularConeHyperbolic`. `ClosedConeField.IsHyperbolic` (Bernard–Suhr, § 1.1): no full cone, causal, `J(K, K')` compact (`Causality.CompactJ`). It reads the closed
cones only, and empty cones are allowed.

**Against ETT's global hyperbolicity** (causal, `J(p, q)` compact). Hyperbolic gives it for any causality with the same `≤` (`HasOrder`, whatever its `≪`). The converse asks for tarentin (`isHyperbolic_iff_globallyHyperbolic`), which holds
when the open cones are nowhere empty and on every `E_{≥0}`-manifold, BTZ line included. Without it, it fails: the horizontal half lines on the plane less the origin.

**`CompactJ` closes `≤`** on a locally compact Hausdorff space, with no causality and no tarentin (`CompactJ.isClosed_le`). To prove `CompactJ`: `≤` closed, and `J(K_i, K_i)` in a compact set for an exhaustion
(`isHyperbolic_of_exhaustion`).

**A chain in place of a long curve.** With `≤` closed and antisymmetric, `x_n ≤ x_{n+1}` in a compact set converges (`IsCausal.exists_tendsto_of_chain`). So a chain with steps of a fixed size cannot be endless: this bounds the number of
steps of the causal curves of a compact set, with no arc length and no complete limit curve.

**Pitfall.** Causal and no closed curve are not enough for such a bound: an irrational flow on the torus is causal, and its `≤` is not closed.
