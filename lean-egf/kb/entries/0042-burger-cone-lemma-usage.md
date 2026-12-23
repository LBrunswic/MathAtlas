---
id: 0042
title: Burger's cone lemma: use the sum form, and the shear names
kind: pattern
created: 2026-12-10
---
Found by T-egf-sg-burger-cones (EGF/SpectralGap/BurgerCones.lean) and its audit. The audit's caveats: the ℝ² boundary and the sharpness of 1/4 hold for the cone-union form only; the moves' frequency maps are `burgerShears m' m` (m and m' swapped), so apply the lemmas at (m', m).
- Burger's cone lemma is EGF.SpectralGap.BurgerCones. Downstream use the sum form EGF.burger_sum_defects (four paired defects add up to the mass off 0), not the max form EGF.burger_lemma: with Shalom's Claim 2 and Cauchy-Schwarz it gives a one-sided gap 1/128 for the unit shears and 1/512 for EGF's {S^+-1, T^+-1}, against 1/512 and 1/4608 from the max form.
- Membership in a shear image: rewrite the image to a preimage first (simp only [image_shearUp, image_shearLo]), then simp [burgerConeA, ...] and omega. A plain simp rewrites shearUp_mulVec inside the lambda first and image_shearUp no longer matches. omega treats m * m' as an atom, so nonlinear terms that are not needed do not block it.
- One finitely additive core generic over [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [MeasurableSpace (Fin 2 -> R)] serves Z (MeasurableSet.of_discrete, measurable_of_countable) and R (measurableSet_lt on the coordinates, (Continuous.matrix_mulVec continuous_const continuous_id).measurable); linarith and nlinarith work over such R.
- Cheap witnesses on Z^2 for tsum statements: finite sums of point masses (fun k => if k = p then 1 else 0), summable by (hasSum_ite_eq p 1).summable, with set masses S.indicator 1 p (tsum_ite_eq; EGF.burgerMass_dirac). No Finset and no distinctness of the points is needed.
- SL(2,Z) names: ModularGroup.coe_T_zpow gives T^m = [[1, m], [0, 1]] (EGF.shearUpSL_eq_T_zpow); the lower shear [[1, 0], [m, 1]] is S T^{-m} S^-1 (EGF.shearLoSL_eq, via SpecialLinearGroup.coe_inv and adjugate_fin_two).
- On R^2 the cone-union form of Burger's lemma holds iff |m m'| >= 1 (EGF.burger_real_coneUnion_iff); for |m m'| >= 1 with min(|m|, |m'|) < 1 use the sum form EGF.burger_real_sum_defects at (|m|, |m'|) (burgerShears_abs), since EGF.burger_sum_defects_of_additive needs both >= 1.
