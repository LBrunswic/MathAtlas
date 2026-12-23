---
id: 0066
title: "The Schwarzschild regions: points, vectors, curves, functions that increase"
kind: pattern
created: 2026-12-23
---
- `open scoped Lorentz.WarpedProduct Lorentz.Schwarzschild`; carry `[Fact (3 ≤ d)] [Fact (0 < m)]`. A point is `((t, r), θ)`: `t = x.1.1.1`, `r = x.1.1.2`, `θ = x.2`. The horizon is `rPlus d m`, `2m` only for d = 3 (`rPlus_three`).
- Read a vector by `extTime_isFutureTimelike_iff`, `intTime_isFutureTimelike_iff`, a curve by `ext_isTimelikeSegment_iff`, `int_isTimelikeSegment_iff`, two points of one angle by `ext_lt_slice_iff`, `int_lt_slice_iff` (or `_null`, in `v^*`, `u^*`).
- Future is t increasing outside, r decreasing inside. The reflections of t reverse the orientation of `M_ext` and keep that of `M_int`.
- Join points: `ext_exists_lt_sphere` (other angle, same radius), `ext_exists_lt_radial` (other radius, uniform in `v^*`). Near r = 0: `int_exists_abs_t_lt`.
- A function that increases along the relations: `TimeOrientation.lt_of_lt_of_mfderiv_pos`; for a null coordinate and `≤`, `le_of_le_of_mfderiv_nonneg` with a second function k, dk > 0. Differentiate a function of (t, r) on `W × S^{d-1}` by `hasMFDerivAt_lift`. Name the function, `(f := fun x : Exterior d m ↦ …)`, or Lean takes a projection of the point for f.
- `Real.log` is log|·|: `rStar` is one formula on both sides of the horizon. `rStar` depends on its zero c ≥ 0, `rStarInt` does not; they differ by a constant inside (`rStar_eq_rStarInt_add`).
- For d = 3 the plane and its form are those of `schwMetric` (`extPlane_three`). `WarpedProduct.schwSphereMetric` is the same exterior on another type; do not build on it.
