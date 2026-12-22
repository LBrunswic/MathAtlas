---
id: 0069
title: Dirichlet and variance forms relative to an invariant measure, gap comparison c m/M, and mixing from a bounded density
kind: pattern
created: 2026-12-22
---
Found by T-egf-alpha-dirichlet (EGF/Alpha/Dirichlet.lean) and its audit (AUDIT-1 minor).
- The Markov operator f -> ∫ f dπ(·) on L²(ν), for any Markov kernel leaving a finite ν invariant, is EGF.kernelOpL2 := adjoint of Markov.densityActionL2 (coeFn_kernelOpL2); on L²₀, adjoint_transferOp₀. Bochner integrals against ν.bind π go through Measure.comp_eq_comp_const_apply, then Kernel.integral_comp and Integrable.integral_comp (integrable_kernelIntegral_and_integral_bind).
- Invariance νπ = ν alone makes the EGF formula ∑ αᵢ f∘Φᵢ well defined ν-a.e.: a null set is avoided by Φᵢ x whenever αᵢ(x) ≠ 0 (IsEGFPolicy.ae_forall_of_ae); no quasi-measure-preserving hypothesis is needed.
- Change of reference measure: transfer π λ n φ = ρ · transfer π ν n (φ/ρ) λ-a.e. for ν invariant, ν ~ λ, ρ = dν/dλ (transfer_ae_eq_rnDeriv_mul); λ is not assumed invariant.
- An upper density bound suffices when the operator is relative to λ (isSummablyL2Mixing_of_invariant_density_le); relative to the invariant measure the lower bound is used, and a chain o -> y_k -> z_k -> o with density 1/k at y_k (argued on paper, not in Lean) shows it cannot be dropped.
- Pitfall: rw [real_inner_smul_left] does not match a smul in ↥(L2Zero ℝ μ); rewrite with Submodule.coe_inner and Submodule.coe_smul first.
