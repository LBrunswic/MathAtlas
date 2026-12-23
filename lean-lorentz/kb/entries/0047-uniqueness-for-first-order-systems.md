---
id: 0047
title: "Uniqueness for first order systems: symmetric hyperbolic, with transport equations, Maxwell-like"
kind: pattern
created: 2026-12-23
---
- `Lorentz/HyperbolicSystem/`, namespace `SymmetricHyperbolic`. `U` C¹, `|∑ A i ∂_{X i} U| ≤ C |U|`, `U = 0` on `{φ = 0}`, `∑ dφ(X i) A i` positive definite at `x₀`: `U = 0` near `x₀`. On an inner product space: `eventuallyEq_zero_of_norm_le`, `eventuallyEq_of_linear`. With any norm and a form `h` that depends on the point: `eventuallyEq_zero_of_symmetrizer`. Coupled with `∂_Y v = O(|v| + |r|)`: `eventuallyEq_zero_transport`. For `F_j`, `G_ij = -G_ji`: `eventuallyEq_zero_maxwell`.
- The versions `exists_nhds_forall_…` give one neighbourhood for all solutions on a given `O`, whatever the constant `C`: `C` only says how large `λ` has to be.
- For two solutions of a quasilinear system apply the inequality to the difference: a difference of coefficients times a derivative of the second solution is `O(|U|)`.
- Give the principal part by `A : V → W →L W →L V` with `p (A w w') = ⟨A(p) w, w'⟩`: the energy current is `A(U, U)`, and no inner product, no basis of `V` enters. Blocks: `prodForm`, `SymmHypAt.prod`.
- The antisymmetry `G_ij = -G_ji` is a hypothesis on the solution: the system is symmetric only after `G_kj` is replaced by its antisymmetric part.
- Vector-valued Lagrange multipliers: compose with a dual vector, `SeparatingDual.eq_zero_iff_forall_dual_eq_zero`; the target may have infinite dimension.
- `WaveUniqueness` and `SymmetricHyperbolic` both have `current`, `traceL_fderiv_current` and `eq_zero_of_lt`: do not open both.
