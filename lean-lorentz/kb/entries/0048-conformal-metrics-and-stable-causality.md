---
id: 0048
title: "Conformal metrics, stable causality, and the causality of the Born–Infeld solutions"
kind: pattern
created: 2026-12-23
---
- Conformal metrics: `Metric.IsConformalTo` (two metrics on one manifold), `Metric.IsConformalMap` (a map), continuous metrics, any positive factor. Same `≤`, `≪` on every open set (`causality_eq`), same inextendible timelike curves, same global hyperbolicity and Cauchy surfaces, for both notions of Cauchy surface. The forms `…_of_diffeomorph` ask nothing on the time orientations; the source is preconnected.
- Stably causal: exhibit `T` with `dT > 0` on the future causal vectors (`TimeOrientation.IsTemporal`); `Metric.isStablyCausal_of_isTemporal` widens the metric to `g - dT ⊗ dT`. Open sets of a vector space of finite dimension only; the converse is not in Lean.
- A level set of a time function is not a Cauchy surface by itself. In Minkowski space `minkowskiTime_isCauchySurface_level` asks that the function follow `t` up to a constant on each `J⁺(y₀)` and `J⁻(y₀)`; slices: `minkowskiTime_isCauchySurface_slice`.
- A Born–Infeld solution: `IsProfile.solutionMetric` is `(U, g)`, `flatMetric` is `(V, m̂)`, `IsProfile.hodographDiffeo` is `Ψ` between them. Global hyperbolicity on a chosen `V`: `flat_globallyHyperbolic_iff` with `L = nullCoord` (`c > 0`) or `nullCoordSwap` (`c < 0`), then a causally convex set of the Minkowski plane. The same `V` can be globally hyperbolic for one sign of `c` only: `instance_not_globallyHyperbolic`, `instance_ers_lemma_3_31_super`.
- The paper's time orientation is `IsProfile.IsStandard`; it matters in Lemma 3.29 only.
