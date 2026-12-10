---
id: 0057
title: Dense subgroups of SO(3) from a non-integral trace (Niven), and the R6 family
kind: pattern
created: 2026-12-10
---
Found by T-egf-sg-r6-dense (EGF/SpectralGap/R6Dense.lean) and its audit. EGF.r6 is the ablation's R6 (order x, x⁻¹, y, y⁻¹, z, z⁻¹, right-handed rotY); EGF.r3 is R3. Density goes through R_x(π/2), R_y(π/2) and a non-integral trace (Niven), not through a second axis.
- Density in SO(3) with no second explicit axis: a subgroup that contains R_x(pi/2), R_y(pi/2) and some M with tr M - 1 not an algebraic integer is dense (EGF.dense_of_not_isIntegral_trace). The pieces: every rotation is k R_z(theta) k^-1 (EGF.exists_conj_rotZ), its trace is 1 + 2 cos theta (EGF.trace_conj_rotZ), and Niven's integrality half (Real.isIntegral_two_mul_cos_rat_mul_pi) covers algebraic, non-rational cosines (EGF.irrational_of_not_isIntegral_two_mul_cos). A subgroup containing every R_z(t) and one gamma with gamma_22^2 <= 1/2 is SO(3), closed or not (EGF.eq_top_of_rotZ_mem).
- Non-symmetric families: hasNormGap_sphere_three_of_dense_differences needs the differences Phi_i Phi_j^-1 to be dense. Get that from EGF.eq_top_of_conj_rotZ_mem_of_entry with one irrational difference and one difference g satisfying <u, g u>^2 <= 1/2 for its axis u. Compute u from the fixed-vector equations (EGF.mulVec_col_two_of_eq_conj_rotZ). Template: EGF.r3_differences_dense.
- Pitfall: `set K := (k : Matrix ..)` does not capture `↑k i j` terms that a later simp produces, and linear_combination then sees mismatched atoms. Use `generalize (k : Matrix (Fin 3) (Fin 3) ℝ) i j = u at h ⊢` (and `generalize Real.sqrt 2 = r`) before linear_combination or nlinarith. IsIntegral.exists_int_iff_exists_rat (Mathlib/NumberTheory/Niven.lean) turns a rational algebraic integer into an integer.
