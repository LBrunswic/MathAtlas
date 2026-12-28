---
id: 0416
title: "The causal order of a hyperbolic cone field from its enlargements, and from its smooth time functions"
kind: pattern
created: 2026-12-28
---
`Causal.Cone.Order.Stable`, `Causal.Cone.Order.Times`, `Causal.Remarks.SingularSmoothTime.Order` (Bernard–Suhr, arXiv 1512.08410, Theorem 3, last sentence). `ClosedConeField.IsHyperbolic.coneLe_tfae`, equivalent: `x ≤ y`; `y` in the stable
future `F_C(x)`; `x ≤ y` for the hull of every open field around `C`; `f x ≤ f y` for the `C^n` functions with `df ≥ 0`, or with `df > 0`, or steep for a given `ρ`. Empty cones allowed. The Lyapounov functions of the source are between the two
families `df > 0` and `df ≥ 0`.

**From a Lipschitz causal curve to a timelike chain**: `ClosedConeField.eq_or_coneLt_of_coneLe`, `C` inside the open `Ω`, no hypothesis on `C`. Near a point the increment of a causal curve is in the wide cone, over the whole ball, so the
segment of the chart is timelike; then `le_imp_of_local` for the family « both in `U`, and equal or `≪` ». No smoothing of the curve.

**To separate `x` from `y`** when `x ≰ y`: `IsHyperbolic.exists_separating_enlargement`, then a step function at the future set `{x} ∪ I⁺_Ω(x)` (with `x` itself, so that an empty cone at `x` does no harm), then `T + λF`, still steep.

**Strictness.** « `x ≤ y` and `x ≠ y` » is « `T x < T y` » for the Cauchy time functions with `dT > 0` on the closed cones, not for all: by hand, on `ℝ × ℝ` with Minkowski's cones, `T = u + h(v)`, `u = t - x`, `v = t + x`, `h` smooth, non-decreasing,
constant on `[0, 2]` and `h(v) = v` far away. It increases along `≪`, is open since `∂T/∂u = 1`, is unbounded along the inextensible curves, and is constant on a lightlike segment.

**Without hyperbolicity** the functions give a closed relation, and `≤` need not be closed: Minkowski space less a point.
