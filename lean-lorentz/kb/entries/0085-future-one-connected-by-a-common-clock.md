---
id: 0085
title: "Future one-connected, by a common clock and common timelike segments"
kind: pattern
created: 2026-12-23
---
- `TimeOrientation.isFutureOneConnected_of_clock` (`Lorentz/CommonClock.lean`): give a function `f` of class C^k with `df(v) > 0` for every future timelike `v` (`flrw_clock`: `t`; `intLine_clock`: `-r`). What is left is to join two curves with `f(c₀ s) = f(c₁ s)`.
- `TimeOrientation.timelikeHomotopic_of_segments`: give the family `G`, its joint continuity, its ends, and that `G u` is a timelike segment on `[x, y]` when `c₀` and `c₁` are. Do not redo the common pieces with `max` and `min`.
- If the clock increases along the two curves only (the angle, in the Schwarzschild exterior), the first lemma does not apply: use `exists_inverse_time`, then the second.
- A fibre that is a vector space: `WarpedProduct.timelikeHomotopic_of_fst_eq_flat`, any base. A sphere `S^n`, `n ≥ 2`: `WarpedProduct.isFutureOneConnected_of_line` first; no conformal change of the metric is needed.
- The derivative of a coordinate of `W × F`, `W` open in a vector space: compose `hasMFDerivAt_fst`, the inclusion, and conclude with `mfderiv_opens_val`.
- `K = -1` is in `Lorentz.FlrwHyperbolicModel` (entry 0095): the same clock, then the geodesics of hyperbolic space instead of convex combinations (`timelikeHomotopic_of_fst_eq_hyp`).
