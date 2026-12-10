---
id: 0049
title: Pitfalls at this pin from the second spectral-gap wave
kind: pitfall
created: 2026-12-10
---
Found by T-egf-sg-bridges and T-egf-sg-refute-sphere-plane.
- Pitfalls with operators on L2Zero at this pin: `map_sum` through ContinuousLinearMap.adjoint on L2Zero →L L2Zero times out in typeclass search (prove adjoints with ContinuousLinearMap.eq_adjoint_iff on Submodule.coe_inner instead); spectralRadius_real_eq_zero_of_sq_add_self_add_one applied to an L2Zero operator times out in whnf (use spectrum_real_eq_empty_of_sq_add_self_add_one, then simp [spectralRadius]); rw [← star_pow] does not match there; `norm_nonneg _` against an operator norm fails to unify (SeminormedAddGroup.toNorm vs ContinuousLinearMap.hasOpNorm): give the operator explicitly, norm_nonneg (T ^ n).
- Pitfalls at this pin: the ∫ binder absorbs - and + (parenthesize (∫ x, f x) - 2 * (∫ x, g x)); integral_add on hf.sub hg fails to unify with a lambda (state the lambda's integrability as a `have`, kb 0038); simp on an equation between products of rotated coordinates can leave `True ∨ …` that ring cannot close: prove coordinate lemmas (rotSphere_rotX_coord, …) first, then linear_combination; integrable_finset_sum and integral_finset_sum are deprecated for integrable_finsetSum, integral_finsetSum.
