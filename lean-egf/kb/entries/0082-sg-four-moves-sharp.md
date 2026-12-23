---
id: 0082
title: The minimal four moves' gap pinned to within 0.0004: weights by cell above, the Stern-Brocot tree below; the unit shears exactly
kind: pattern
created: 2026-12-23
---
Found by T-egf-sg-four-moves-sharp (EGF/SpectralGap/FourMovesSharp.lean) and its audits (AUDIT-1 minor, fixed; AUDIT-2 clean).
- A norm gap on T^d for every translation from weights on the frequencies: EGF.normGap_of_frequencyWeights (any d, any finite paired family, constant weights): give the maps (A_i)^-T as permutations, positive W_i with W_{sigma i}(N_i z) W_i(z) = 1 and row sums <= c at z != 0.
- Weights depending on the cell of a frequency only: define them by nested ifs on linear conditions and natAbs, and prove the product relation at every (x, y) by split_ifs, omega on impossible branches and simp on the rest.
- Lower bounds on T^2 through the Stern-Brocot tree on (|z_0|, |z_1|): work on pairs of naturals (EGF.sbLevel, sum_sbLevel_succ turns a level sum into a sum over children) and transfer by EGF.exists_test_of_profile; a profile with two values per level gives 0.98053 for the minimal four moves, 0.0004 below the four-cell upper bound.
