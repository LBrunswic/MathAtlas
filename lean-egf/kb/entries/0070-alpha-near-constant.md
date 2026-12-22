---
id: 0070
title: Near-constant weights: rho + delta < 1 gives the invariant density by a Neumann series, uniqueness, decay and universality
kind: pattern
created: 2026-12-22
---
Found by T-egf-alpha-near-constant (EGF/Alpha/NearConstant.lean) and its audit (AUDIT-1 minor).
- The transfer on L²(λ) without invariance is transferOpW (sum of koopman of the inverse moves after nearConstMul); its restriction transferOpW₀ equals transferOp₀ when λ is invariant. Any norm gap κ < 1 of transferOpW₀ gives h, uniqueness among invariant probabilities ≪ λ, decay and ergodic moves.
- Near-constant weights that vanish somewhere can break equivalence and universality although ρ + δ < 1 (NearConstVanishing, ρ = 0, δ = 5/6).
- To show a policy is not universal on a finite space, bound the inflow at a state entered only from itself; Measure.sub_le_iff_le_add.mp le_rfl gives A <= (A - B) + B.
