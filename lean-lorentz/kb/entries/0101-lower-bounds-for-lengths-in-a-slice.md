---
id: 0101
title: "Lower bounds for lengths in a slice: a coordinate that shrinks speeds, and one curve at a time"
kind: pattern
created: 2026-12-24
---
- To show that the curves of `{t} × F` are long for `-dt² + a(t)² h`: `arcLength_slice` (`Lorentz/FlrwHyperbolicDistance/Angle.lean`), the length is `a(t)` times the length in `F`, `F` hyperbolic space. Then `arcLength_comp_le` for a smooth map `f` from an open set of `F` to a normed space with `|df(v)| ≤ R⁻¹ speed(v)`, and `enorm_sub_le_arcLength`: a straight line is shortest. Corners, integrability and changes of parameter are inside these two lemmas.
- For hyperbolic space `f = hypDir p`, the angle around `p`, and `R` a lower bound of `sinh r`; the inequality is `|x|² |d(x/|x|)(b)|² ≤ h_x(b, b)` (`sq_norm_fderiv_dir_le`), moved to `p` by an isometry.
- State the bound for each curve. `le_pathEDist` gives the one for the distance, `Metric.arcLength_spaceSpeed_eq` the one with the integral over `[0, 1]`.
- Off `J⁻(q)` the distance to any centre is large: `cosh d(x, y) ≤ 2 cosh d(p, x) cosh d(p, y)` (`hypCosh_le`) and `flrw_hyp_le_iff`; no point of `J⁻(q)` over `p` has to be chosen.
- Before proving that `t → 0` along a curve, check that it is needed: for a bound at small `t` it is enough that `t` increases along the curve.
