---
id: 0055
title: "Lorentzian length, distance and timelike diameter of a continuous metric"
kind: pattern
created: 2026-12-23
---
- `Metric.lorentzLength g c a b` is real; `TimeOrientation.lorentzDist τ n p q` and `timelikeDiam τ n` are in `ℝ≥0∞`. Sbierski's Definition 2.9 is `n = ∞`.
- Bound d from below by `ofReal_lorentzLength_le`, over any `[a, b]`, and from above by `lorentzDist_le`. On an open U with `g|_U`: `restrict_lorentzDist_eq`, `restrict_lorentzDist_le`. Between classes of curves only `lorentzDist_anti` is known; do not swap `n` in a general metric.
- To bound the length of a curve with corners: `intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le`. Right derivatives exist everywhere and at a corner the integrand is 0, so no subdivision is needed (`minkowski_sqrt_mul_lorentzLength_le`).
- Change of parameter without continuity of the integrand: `MeasureTheory.integral_image_eq_integral_abs_deriv_smul` on the interval minus a countable set (`lorentzLength_comp`).
- Distance is not length: along a future inextendible timelike curve of Minkowski space `d(λ(0), λ(s)) → ∞`, but the length of λ can stay bounded (`nullHug`).
- `d(p, q) = ∞` happens for a smooth metric: `funnelMetric`, `-e^{2y} dt² + dy²`.
- Over `[0, ∞)`, future inextendible is « no limit as s → ∞ »; it is Def 2.10 after a change of time (`futureExtendible_comp_iff`).
