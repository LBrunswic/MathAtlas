---
id: 0061
title: "C⁰-inextendibility by the distance along a curve, and timelike curves with no time orientation"
kind: pattern
created: 2026-12-23
---
- `N` future one-connected, `ι : N → M` isometric into a Hausdorff `M` with a continuous metric, `ι ∘ γ` extended to `[-1, 0]` as a timelike curve: then `d(γ(r), γ(s)) ≤ C (s - r)` near the end (`exists_lorentzDist_le_of_extends`). So a divergence of `d` excludes the extension: `not_extends_of_tendsto_lorentzDist`; for an extension of Definition 2.15, `TimeOrientation.IsCkExtension.not_extends_of_tendsto_lorentzDist`. No time orientation of `M`.
- The divergence is asked from every `r`, or at least between points of `γ` arbitrarily near the end (`not_extends_of_forall_exists_lt_lorentzDist`). From the first point only it is not enough: `funnelPast_counterexample`.
- To leave `N`: `TimeOrientation.IsCkExtension.exists_leaving_lift` gives the curve of `M`, the curve of `N`, and Definition 2.10. If the curve of `N` is past-directed, compose with an isometry that reverses the time: `isCkInextendible_zero_of_tendsto_lorentzDist`.
- In a Hausdorff manifold, a homotopy by timelike curves from `(-s₀, 0)` to `(-s₁, 0)`, `0 < s₁ < s₀ < ε`,
  stays in a near-Minkowskian chart if its first curve does: `timelikeHomotopy_mapsTo_chart`. The direction of time in the chart is read off the two ends of the curve.
- Timelike curves with no time orientation: `Metric.isPiecewiseTimelikeCurve_iff_oneSided`, then carry the one-sided conditions by a linear map, `Metric.OneSidedTimelikeAt.map`. Done: `mono`, `congr`, `comp_affine` of `Metric.IsPiecewiseTimelikeCurve`, and `Metric.IsIsometricMap.exists_lift` for `ι⁻¹ ∘ γ̃`.
- Minkowski space on `ℝ^{d+1}` with the matrix `diag(-1, 1, …, 1)`: `coordMinkowski`, `coordMinkowskiTime`. A statement on extensions passes along an isometry by `TimeOrientation.IsCkExtension.comp_isometry`.
