---
id: 0100
title: "Past-inextendible curves of FLRW with `K = -1`: take the limit in Minkowski space"
kind: pattern
created: 2026-12-24
---
- A chronal curve over `]0, 1]` of `J × ℍ` has a limit `P` in Minkowski space under `coneMap`, by monotonicity alone (`IsChronalPast.exists_isConeLimit`, `Lorentz/FlrwHyperbolicTifs/Limit.lean`). The union of the futures of its points is the part of the spacetime in `I⁺(P)` (`IsConeLimit.mem_futureUnion_iff`). A statement on TIFs is then one on two points of Minkowski space (`IsConeLimit.futureUnion_subset_iff`).
- « No past end point » and « no particle horizons » give `P` on the light cone, the vertex included (`IsConeLimit.norm_eq`). With horizons `P` can be on the hyperboloid `|P| = inf ρ`, and Proposition 3.8 fails: the observer at rest for `a = √t` (`restCurve_horizon`, `restCurve_horizon_u`).
- `e^u = Y₁ + |Y₂|` (`exp_flrwU`), `Y` the image after the boost that takes the centre `p` to `0`. `P = 0` is `u → -∞`; else `P = (e^{u₀}/2)(1, ω₀)`, up to the boost (`nullPoint`).
- In the chart of `hypMetric` the direction around the centre `0` is `|x|⁻¹ x` (`polarAngle_zero`). The same direction is used for Proposition 3.13.
- To give a curve by its coordinates: `posTime G` is a map to `posLine` by definition, `isPiecewiseTimelike_posTime` asks two derivatives and one inequality, `not_isPastEnd_of_tendsto_zero` gives the end.
- `ω` alone is a token under `open scoped ContDiff`: write `θ`, or `ω₀`.
