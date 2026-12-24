---
id: 0095
title: "FLRW with `K = -1`: the hyperboloid chart, the light cone, and where the regularity of `a` goes"
kind: pattern
created: 2026-12-24
---
- Hyperbolic space is `hypMetric V` (`Lorentz/FlrwHyperbolicModel/Space.lean`): the vector space `V` with `|b|² - (x·b)²/(1 + |x|²)`, the hyperboloid in the chart `x ↦ (√(1 + |x|²), x)`. Polar coordinates, (1.1) of 2312.07443 around any point: `hypForm_hypPolarMap_at`; transitive isometries: `hypTransDiffeo`, `hypForm_hypTrans`.
- Compute in Minkowski space (`hypForm_eq_minkowskiForm`, `hypCosh_eq`), not with distances: `hypCosh p q` is `cosh r` in the polar coordinates around `p` (`hypCosh_hypPolarMap`). For a triangle inequality use `hypRoot x`, linear with `|hypRoot x b|² = h_x(b, b)`.
- The relations are explicit: `flrw_hyp_lt_iff`, `(s, p) ≪ (t, q)` if and only if `s < t` and `hypCosh p q < cosh ∫_s^t dt/a`; in Minkowski space, `flrw_hyp_lt_iff_minkowski`; in an open set `U`, `flrw_hyp_lt_iff_image`, with `exists_opens_image` for the image of `U`.
- Sbierski's one-connectedness (piecewise smooth curves) must not go through the conformal map, which is of class C^{m+1} for `a` of class C^m, so C³ in the paper. Join two curves with the same clock `t` by the points `hypMix u x y` between theirs; the speed is at most the greater of the two (`norm_hypRoot_derivWithin_hypMix_le`). A continuous `a` is enough.
- Global hyperbolicity, the slices and ETT's one-connectedness do go through the map, and so ask only a continuous `a`: compare with the scale factor `t` on the interval `ρ(J)`, smooth, by the same band of the light cone. `IsLocallyClosedLE.of_isCausalIso` replaces `isLocallyClosedLE_causality` when the metric is not C².
- The band is causally convex always (`coneBand_causallyConvexIn`), and for `d ≥ 1` convex exactly when `ρ(J)` is not bounded above (`convex_coneBand`, `not_convex_coneBand`). Particle horizons concern `inf ρ(J)` and do not matter for this.
- A conformal diffeomorphism that keeps the time orientation is a causal isomorphism: `Metric.IsConformalMap.isCausalIso` (`Lorentz/BornInfeldCausal/Conformal.lean`).
