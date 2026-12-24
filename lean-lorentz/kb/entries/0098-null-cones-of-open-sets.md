---
id: 0098
title: "The null hypothesis of `Causal.ChartReentry`, and null geodesics without cut points"
kind: pattern
created: 2026-12-24
---
- `HasLocalNullCones C` (`Lorentz/FlrwHyperbolicNull/Open.lean`): for every open `U`, `x ≤_U y` and `x ≪ y` give `x ≪_U y`. It is `hnull` of `Causal.ChartReentry` for all `U` and `s`. Its dual is the same statement (`HasLocalNullCones.dual`), so one proof serves both boundaries.
- Proof in Minkowski space: if not `x ≪_U y`, `exists_isNullGeodesicOn_of_le_of_not_lt` puts the segment from `x` to `y` in `U`; as `x ≪ y` it is timelike, so `minkowskiTime_lt_of_norm_lt` gives `x ≪_U y`. No velocity is computed. `U` need not be convex.
- To carry it to a conformal image of a part of Minkowski space three facts are enough: `≤_U` and `≪_U` are Minkowski's in the image of `U`, `≪` is Minkowski's `≪`, images of open sets are open.
- It fails on the static closed cylinder (`Causal.Model.ChartReentryCylinder`). Do not state it for a general globally hyperbolic spacetime.
- From it, « a null geodesic from `x` never enters `I⁺(x)` » follows by continuous induction, with `NullLinesOverlap` (two null segments with a common part make one): `TimeOrientation.IsNullGeodesicOn.not_lt`. Neither the geodesic equation nor the conformal invariance of null geodesics is needed. That `≪` has no loop is not a hypothesis: `HasLocalNullCones.not_lt_self`.
- Past directed null geodesics are `τ.reverse.IsNullGeodesicOn`; use `reverse_causality` and the `dual` of the two properties.
