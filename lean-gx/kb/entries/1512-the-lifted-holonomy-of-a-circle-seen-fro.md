---
id: 1512
title: The lifted holonomy of a circle seen from its disc: split on « it has a fixed point », not on the type of the element of PSL(2, ℝ)
kind: pattern
created: 2027-01-02
---
Found by T-gx-scatter-pair-more. GX.ScatterPair.isSlow_or_fixed (GX/BBS/ScatterPairMore.lean). D is increasing and D(s + 1) = f(D s), so f moves one point forward. Either f has a fixed point: it is not elliptic, and not over 1 (GTilde.toPSL_eq_one_iff_of_fixed would give f = 1). Or f moves every point forward (GTilde.lt_apply_of_forall_ne), and the product formula applies (GX.ScatterProduct.isSlow_of_lt). The element δ^k g, g a boost, k ≥ 1, is excluded by the second case. Then GX.BlackHole.fixed_iff_not_surjective and whole_surface give the black holes.
