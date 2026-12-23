---
id: 1153
title: To find an element of SO₀(1,2) known only through its action up to an integer depending on the point: uncountably many labels, two with the same integer, then three null directions (CycleReturn.parabolic_factor)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-cycle-return. GX/BBS/HSCycleReturn.lean. G sends each label ℓ_t to Pⁿ ℓ_t with n = n(t) ∈ ℤ, P parabolic. An interval of t is uncountable, so n is not injective on it (Cardinal.mk_Ioo_real, Set.MapsTo.countable_of_injOn): two distinct labels have the same n, and with the direction of the leaf this makes three null directions fixed by P⁻ⁿG. CycleReturn.eq_self_of_three: an element that fixes three points of the sphere with pairwise B ≠ 0 fixes the vector of the third, hence of each. CycleReturn.isoCurve_label_ne gives B ≠ 0 between the ε-labels of two distinct points of one (−ε)-line of dS². No continuity of n is needed.
