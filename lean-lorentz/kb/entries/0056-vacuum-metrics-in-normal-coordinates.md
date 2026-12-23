---
id: 0056
title: "Vacuum metrics in normal coordinates: the reduced system and uniqueness"
kind: pattern
created: 2026-12-23
---
- A metric `-dt² + h(t, y)` on `ℝ × K` is `IsGaussianForm B y₀`. Two of them, C³ and Ricci-flat near `(0, y₀)`, with the same `h` and `∂_t h` at `t = 0`, are equal near `(0, y₀)`: `IsGaussianForm.eventuallyEq_of_slice`, `K` of finite dimension. The constraint equations are not needed.
- For a hypersurface of a manifold: `normalExpIn τ c e` is the normal exponential map in charts, `isGaussianForm_normalExpIn` gives the form, for `t ≠ 0` too, and `pullField_normalExpIn_eventuallyEq` the equality of two vacuum metrics with the same `(ḡ, k̄)`.
- The frame parallel along `∂_t`: `exists_isParallelFrame`, C^m for `Γ` C^m, from `ContDiffOn.exists_localFlow` for the field `(p, L) ↦ (∂_t, -Γ_p(∂_t) L)`. Its equations: `IsParallelFrame.fderiv_time`, `IsParallelFrame.fderiv_frameConn_time`, `reduced_system`.
- A quantity constant along `∂_t`: `eventually_eq_zero_of_transport`; no uniqueness theorem for an ODE is needed.
- Uniqueness for a quasilinear first order system: take the principal part of the first solution. The difference of the principal parts, applied to the derivative of the second solution, is of order zero in the unknowns. Put these derivatives in a parameter `θ` and use `exists_lipschitz_along` for a C¹ function `P(θ, x)`.
- When the unifier unfolds `frameConn`, `frameCurvature`, `christoffel` and runs out of time, make them locally irreducible.
