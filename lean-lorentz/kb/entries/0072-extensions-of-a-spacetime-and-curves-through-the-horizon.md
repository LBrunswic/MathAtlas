---
id: 0072
title: "Extensions of a spacetime: to prove one, to exclude one, and the Schwarzschild exterior through its horizon"
kind: pattern
created: 2026-12-23
---
- To prove `IsCkExtension`: an isometric map (`Metric.IsIsometricMap`) that is injective between manifolds of equal dimension is an open embedding (`IsIsometricMap.isOpenEmbedding`). No inverse is needed.
- To exclude that a curve γ extends: `TimeOrientation.IsCkExtension.not_extends_of_tendsto_lorentzDist`, for a future one-connected spacetime and d(γ(r), γ(s)) → ∞ from every r. If the direction of γ is not given, look for a function that increases along `≪` and is not bounded on γ (`Schwarzschild.isFutureDirectedCurve_of_vStar`).
- A smooth extension of `M_ext`: `Schwarzschild.eddMap c`, (t, r, θ) ↦ (v^*, r, θ), into `Eddington d` = (ℝ × ]0, ∞[) × S^{d-1} with `eddMetric` (`eddMap_isCkExtension`). It has no time orientation yet and its part r < r₊ is not compared with `M_int`. Use it to test a statement on extensions of `M_ext`.
- The differential of a map between open sets of ℝ², read in ℝ²: `mfderiv_eddPlaneMap`, `mfderiv_timeMap`.
- A curve of `M_ext` with r^* prescribed: `radius d m` (`hasDerivAt_radius`, `contDiff_radius`, `tendsto_radius_atBot`, `tendsto_radius_atTop`), as in `slopeCurve`.
- In Lean, `Schwarzschild.max_futureExtendible` (entry 0074): when u and v of a timelike curve of the maximal spacetime converge to a point of H, its angle converges too, since the angular length is at most a constant times the change of u + v, and the sphere is complete.
