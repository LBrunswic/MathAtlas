---
id: 0069
title: "Lower bounds of Lorentzian lengths and distances: conformal factor, right derivatives, stretching the time"
kind: pattern
created: 2026-12-23
---
- For `g' = Ω g`: `Metric.le_lorentzLength_conformal`, `lorentzLength_conformal_le` ask the bounds of Ω along the curve only; `Metric.IsConformalTo.le_lorentzDist`, `lorentzDist_le` ask them on the whole manifold. For a region, bound the length of the one curve and use the first two.
- A length from below, corners allowed: `Metric.sub_le_lorentzLength`, for a function F with right derivatives at most the integrand off a countable set.
- A long curve near a given timelike curve of a static metric (`Schwarzschild.exists_stretch`): `≪` is open, so go to the start moved back by δ in t; then keep r, θ and replace t by the affine function of t with slope 1 + δ/T, T the increase of t. The length is at least √(2 δ T) for `-dt² + h̄`. No Riemannian distance, no parametrisation by t.
- `d(p, q) ≤ d(p, r)` for q ≪ r: `TimeOrientation.lorentzDist_mono_right`, and `_mono_left`. They bring a bound at some points of a curve to all later ones.
- A limit at the end of a curve over any interval: state it as ∃ s ∈ I, ∀ s' ∈ I, s ≤ s' → …; `[0, ∞)` and `[-1, 0)` are then two short corollaries.
- A timelike curve of `M_ext` at a fixed angle from its derivatives: `Schwarzschild.ext_isFutureDirectedCurve_of_hasDerivAt`.
- `Ico_mem_nhdsLT` used under `.and`: state it first as a `have` of type `∀ᶠ`; otherwise the membership unfolds.
