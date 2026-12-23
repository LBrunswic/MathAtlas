---
id: 0071
title: "The distance of the round sphere, the reach of causal curves, and global hyperbolicity over a line"
kind: pattern
created: 2026-12-23
---
- The distance of the round metric of `S^n`, `n ≥ 1`, is the angle: `WarpedProduct.pathEDist_roundSpeed`. For one curve: `ofReal_angle_le_arcLength`, or without the metric `angle_le_integral_norm_derivWithin`. If the speed is at most `S'` with `S` known, use `angle_le_of_norm_derivWithin_le`: no integral to compute.
- In the Schwarzschild interior `x ≤ y` gives `angle ≤ Θ(r(x)) - Θ(r(y))`, `Θ = angleReach`, and `|Δt| ≤ r^*_int(r(y)) - r^*_int(r(x))` (`int_angle_le`, `int_abs_le_of_le`). State such bounds for `≤`, then read them on curves; no parametrisation by `r` is needed.
- Causally related points of the interior are at an angle `< π/(d-2)`, never antipodal (`int_angle_lt_pi`, `int_ne_neg`).
- Global hyperbolicity of a spacetime over a line: `HasBoundedFibres` with base `lineTime.restrict J`, `J` an open interval, the other coordinates as a closed embedding in a normed space, and for `φ` a function of the time that dominates their change. Then `globallyHyperbolic` and `isCauchySurface`, with `lineTime_restrict_isCauchySurface`. The fibre need not be Euclidean, only closed in a normed space.
- From ETT's Cauchy surface to Definition 2.12: `TimeOrientation.isCauchyHypersurface_of_isCauchySurface`, once the surface is a smooth embedded hypersurface.
