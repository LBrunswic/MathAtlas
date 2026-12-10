---
id: 0043
title: Integrating on spheres: polar coordinates and Gaussian moments
kind: pattern
created: 2026-12-10
---
Found by T-egf-sg-sphere-moments (EGF/SpectralGap/SphereMoments.lean).
- Polar coordinates on EuclideanSpace ℝ (Fin n): EGF.integral_euclidean_eq_sphere_prod (∫ g = ∫ g(r•u) d(sphereVolume n × volumeIoiPow (n−1)), [NeZero n] for NoAtoms) from Measure.measurePreserving_homeomorphUnitSphereProd + MeasurePreserving.integral_comp + integral_subtype_comap + restrict_compl_singleton (root namespace, not Measure.); rewrite finrank by finrank_euclideanSpace_fin. EGF.integral_volumeIoiPow turns ∫ ∂volumeIoiPow n into ∫ in Ioi 0, r^n * g r (the last step of Mathlib's integral_fun_norm_addHaar).
- Gaussian moments need no integrability: odd by integral_neg_eq_self, even by integral_comp_abs, the half-line by integral_rpow_mul_exp_neg_rpow (p = 2) after simp only [Real.rpow_natCast, Real.rpow_two]; integral_prod_mul and MeasurePreserving.integral_comp are unconditional. Fubini on EuclideanSpace: (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).integral_comp', then rw [volume_pi] and `exact integral_fintype_prod_eq_prod (fun i t => …)` (rw fails on the higher-order pattern ∏ i, ?f i (x i)). EGF.integral_prod_pow_sphereVolume_mul gives every monomial integral on every S^{n−1}, and the area 2π^{n/2}/Γ(n/2) at α = 0.
