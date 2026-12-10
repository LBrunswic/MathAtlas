---
id: 0048
title: Refuting a gap: no Kazhdan pair kills N1–N5 at once
kind: pattern
created: 2026-12-10
---
Found by T-egf-sg-refute-sphere-plane (EGF/SpectralGap/RefuteSpherePlane.lean) and T-egf-sg-refute-torus. Caveat from its audits: for position-dependent weights only an isometric test function (‖P‖ ≥ 1, no norm gap) and raw N1 are proved; ‖P‖ can exceed 1 (up to √2).
- Refutations: produce ¬ HasKazhdanPair (a fixed vector by not_hasKazhdanPair_of_fixed, or almost invariant test functions), then read off every notion at once with EGF.noGap_avgOp_of_not_hasKazhdanPair (‖Pᵐ‖ = 1, no N1, N2, N3, Gelfand radius 1, N4) and isLUB_re_inner_avgOp_of_not_hasKazhdanPair; markovOp and markovOp₀ are avgOp by definition, so the abstract lemmas apply by `exact`.
- Real L² functions as 𝕜-valued classes: EGF.realToL2 with inner_realToL2 (⟪F, G⟫ = ∫ F G), norm_realToL2_sq, koopman_realToL2, realToL2_sub, realToL2_mem_L2Zero turn a raw-function computation into an operator statement over ℝ or ℂ.
- A raw HasBGSpectralGap refutation with position-dependent weights reduces to ∫(F∘τᵢ − F)² ≤ η∫F² through the pointwise AM–GM bound EGF.sum_mul_ge_of_weights; with an invariant F it is integral_congr_ae alone, with no integrability (not_hasBGSpectralGap_egfKernel_of_invariant).
- SO(n), n odd: EGF.exists_fixed_unit_vector (det(A − 1) = 0, Matrix.exists_mulVec_eq_zero_iff). Mean zero of ⟨x, u⟩ on S^{n−1}: the antipodal map is LinearIsometryEquiv.neg ℝ in measurePreserving_rotation_sphere. ∫F² > 0 for a continuous F ≠ 0 somewhere on a sphere: Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero with HasCompactSupport.of_compactSpace.
- Fubini for products on EuclideanSpace: EGF.integral_euclidean_prod / integrable_euclidean_prod; when the factor is a lambda, rw fails on the higher-order pattern ∏ g i (x i): use (integral_euclidean_prod (fun i t => …)).trans. Real.volume_real_Icc and Set.Icc_inter_Icc compute ∫ 1_{[0,R]}(t + c) 1_{[0,R]}(t + d) = (R − |c − d|)₊ with no hypothesis on R.
