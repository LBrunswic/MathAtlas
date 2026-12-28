---
id: 0405
title: "Step functions of a cone field: exponential sums of linear forms, and which neighbourhood is chosen first"
kind: pattern
created: 2026-12-28
---
`Causal.Cone.Step.*`: `IsFutureSet.exists_step`, `exists_step_strict`, `exists_rising_off_hull`, `lt_of_coneLe_of_incAt`.

**The cap.** Take forms `l_1, …, l_N`, positive on `C(x)`, with « unit `w`, all `l w ≥ -1` » inside the wide cone. In the chart `w(y) = N + 1 - Σ exp(-k l(y - q))` has `w(q) = 1`, `dw > 0` on `C`, and `w(y) > 0` far from `q`
forces `y - q` into the wide cone, so `y` into the future set. Multiply `expNegInvGlue ∘ w` by a bump function: outside the future set the bump is constant, or the other factor is zero with its derivative. So the product is smooth on `M`,
with `df ≥ 0` on `C` at every point outside `A`. No Clarke differential, no de Rham smoothing, no collar.

**State the sign outside `A` only.** `F = smoothTransition (sum of caps)` outside `A`, `1` on `A`, is smooth because the sum is `> 1` near the boundary. `A` need not be open, `C` may have singular points, the wide field may be empty
somewhere.

**Quantifiers.** « `F = 0` off a given neighbourhood `N` of the closure of `A`, strict at `x` near `A` » is false if `N` may avoid `x` (`exists_not_strict_step`). Choose a neighbourhood `O` of `x` first, then `V`, then `A` whose closure
meets `V`, then `N` which contains `O`.

**For a time function** use `exists_rising_off_hull`. The pieces are bounded on compact sets and say nothing at infinity: take a proper `ρ` first, and coefficients with `a df ≥ |dρ|` over each compact piece (`exists_mul_of_incAt_compact`).
Then `|ρ y - ρ x| ≤ T y - T x` along `≤` (`abs_sub_le_of_coneLe`).

**Strict increase for free.** `df > 0` on `C` gives `f x < f y` for `x ≤ y`, `x ≠ y`: on the compact image of the curve a multiple of `f` is steep for a bump function which separates `x` and `y`.

**Pitfalls.** `mfderiv f x v` has a tangent space of `ℝ` as type, without order: use `dAt f p : ℝ`. `ContMDiff.mul` on the reals needs `Mathlib.Geometry.Manifold.Algebra.Structures`. A module listed in `Causal.Cone` must not import
`Causal.Cone`.
