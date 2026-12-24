---
id: 0096
title: "Move a boundary chart instead of proving it again"
kind: pattern
created: 2026-12-24
---
- `IsFutureBoundaryChart` is a list of statements on points and curves. It passes to the coordinates `x` with `ψ = c + (x₀, R x')`, `c` a point of the graph and `R` a linear isometry of the space coordinates (`IsFutureBoundaryChart.recenter`, `Lorentz/BoundaryDifferentiable.lean`): every field is the old one at another point. `∂/∂x₀` and the order of `x₀` do not change. Only `|g̃ - m|` has to be estimated: a factor `(d + 1)²` (`abs_form_spaceRot_sub_lt`), so start with `δ/(d + 1)²`.
- So a refinement at a well chosen point of the graph needs neither the proof of the chart again nor tangent cones. Differentiability: Rademacher on the open base, which has positive measure (`exists_differentiableAt_rotation`). A direction with zero derivative: the kernel of a linear form on `ℝ^d`, `d ≥ 2`, and `Schwarzschild.exists_rotation`.
- For the past boundary: the future one for `τ.reverse`, then `IsFutureBoundaryChart.flip`; the graph function changes its sign.
- What this does not give is `g̃ = m` at the centre: that needs an orthonormal basis, which moves `∂/∂x₀` too, and then the graph has to be found again.
