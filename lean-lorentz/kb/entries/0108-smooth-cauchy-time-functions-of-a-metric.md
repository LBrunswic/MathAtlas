---
id: 0108
title: "Smooth Cauchy time functions of a metric, and which causal curves"
kind: pattern
created: 2026-12-28
---
- `IsSmoothCauchyTime τ C n T`: `T` of class C^n, `dT > 0` on the future causal vectors, a Cauchy time function for `C`, levels Cauchy surfaces. From global hyperbolicity: `exists_isSmoothCauchyTime` (locally Lipschitz metric, `τ.causality`), `exists_isSmoothCauchyTime_cone` (continuous metric, `τ.coneCausality`).
- By hand, and global hyperbolicity with it: a proper `ρ` and a `T` with `dT > 0` and `|dρ| ≤ dT` on the cones, `isSmoothCauchyTime_of_isSteep` (example: `Spiral.spiral_isSmoothCauchyTime`). No diamond has to be shown compact. It gives `τ.coneCausality`; for a C² metric `causality_eq_coneCausality` carries it to `τ.causality`.
- `dT > 0` on the causal cones gives a past-directed timelike gradient, for a continuous metric: `exists_past_gradient`. `IsSmoothCauchyTime.level` gives each level as a smooth embedded spacelike hypersurface.
- Locally Lipschitz metric, `τ.causality` globally hyperbolic: `τ.causality = τ.coneCausality` (`causality_eq_coneCausality_of_globallyHyperbolic`). Rewrite, and use whichever is easier.
- Only continuous: global hyperbolicity does not pass from `coneCausality` to `causality`, nor does « Cauchy surface » (`Spiral.spiral_not_globallyHyperbolic`, `Spiral.spiral_slice_not_isCauchySurface`).
- **Pitfall.** Inextensible depends on `≤`. A curve that converges to a point `y` is still inextensible if its points are not `≤ y`: `Spiral.spiral_half_inextensible`. So a smaller `≤` can have more inextensible curves, and a Cauchy surface of the larger one need not be one of the smaller.
- A causal curve without end point is inextensible for every causality: `TimeOrientation.inextensible_of_not_isEnd` (`Lorentz.ExtendIsometry.TimelikeCurves`). So a Cauchy surface for one of the two `≤` is met once by every inextendible timelike curve.
