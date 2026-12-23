---
id: 0041
title: "Uniqueness for wave equations, and energy estimates without slices"
kind: pattern
created: 2026-12-23
---
- Two solutions of (4.61) with the same data on a spacelike `{f = 0}` agree near each of its points: `Quasilinear.smoothUniqueNear V` (smooth `g`, `F`), `Quasilinear.uniqueNear` (`g` C¹, `F` locally Lipschitz). It discharges a hypothesis `UniqueNear g F`. The neighbourhood may depend on the two solutions, and nothing says that it is globally hyperbolic.
- One linear equation: `linearWave_eventuallyEq_zero` (`b` covariant, `formTrace`), `linearWave_eventuallyEq_zero_of_basis` (`b^{ij}` given). For a difference of two solutions use the inequality `eventuallyEq_zero_of_abs_formTrace_le`: there are no linear coefficients to construct.
- The gradient has to be timelike: `characteristic_cube`, `not_uniqueness_of_null_gradient`.
- An energy estimate without slices: a current with the weight `e^{-λs}`, a cut-off, the integral of a divergence over the whole space is 0 (`WaveUniqueness.integral_traceL_fderiv_eq_zero`), then `λ → ∞` (`WaveUniqueness.eq_zero_of_lt`). No divergence theorem on a domain, no coarea formula, no Grönwall.
- Second derivatives on a level set where `dw = 0`: `WaveUniqueness.fderiv_fderiv_eq_zero`, by Lagrange multipliers applied to a constant function; no implicit function theorem.
