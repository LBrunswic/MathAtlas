---
id: 0099
title: "The quotient of a Lorentzian manifold by a local homeomorphism, and its causality; causality from a Cauchy surface"
kind: pattern
created: 2026-12-24
---
- Charts of a quotient: `IsLocalHomeomorph.localInverseAt`. The changes of charts are lifts of the identity, so locally deck transformations (`contDiffOn_of_toCircle_eq`, for `ℝ → ℝ/ℤ`).
- Metric and time orientation: `exists_metric_of_metricsAgree` and `exists_timeOrientation_of_orientationsAgree` with one piece, `ι = Unit`. The pieces need not be embedded.
- Its causality: compare on the images of short intervals with `Causal.Causality.eq_of_agree_on_basis`; there `le_iff_of_isLocalDiffeomorph` applies (`circleTime_causality`).
- A product with closed timelike curves: `warpedMetric circleMetric h 1`; lift the arcs with `isArc_timelike_slice_iff`.
- To use the circle write `attribute [local instance] circleChartedSpace circle_isManifold circle_isManifold_one`: they are not global instances.
- `IsCausal` need not be assumed beside a Cauchy surface: `TimeOrientation.isCausal_of_isCauchySurface`, for a locally Lipschitz metric in dimension at least 2. It feeds the theorems of `Lorentz.SmoothGeroch` that ask a causal spacetime. In dimension 1 it fails on the circle, because `IsCauchySurface` counts the points of the image and not the parameters.
