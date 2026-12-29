---
id: 1383
title: Strong causality of a quotient M = Ω/Γ of a dual domain: causal curves lift by GX.DualCausal.exists_lift_curve, then finitely many γ with B₋₁(a, γ b) ≤ 1 are enough
kind: pattern
created: 2026-12-29
---
Found by T-bbs-s7-pp-strongly-causal. GX/BBS/DualDomainCausal.lean. GX.DualDomainData.causality is the Causality of record of M (regularCausality of str), causality_le_iff its curves. exists_lift_curve: mathlib's IsQuotientCoveringMap from IsProperlyDiscontinuous and freeness (isCoveringMap_proj), exists_path_lifts, then IsIso.regClause of the inverse of the local isomorphism of exists_isIso_proj. stronglyCausal_of_finite asks one null vector in Λ and, near any x, z, finitely many γ with B₋₁(a, γ b) ≤ 1; γ ≠ 1 is excluded by x ⪯ γ x ⪯ γ² x ⪯ …. Finiteness: IsTwoSided.finite_kPolar_le, for every bound K, when h_l and h_r are each discrete (GX.IsDiscreteHolonomy; for surfaces IsComplete.finite_bounded): the limits of ρ(γ_n)/(‖A_n‖‖B_n‖) have rank one, v ↦ B(μ, v) ν, and keep the cone of Λ (act, act_vecMulVec, pos_of_rankOne). GX.HolonomyPair.finite_bounded bounds the pair only and is not enough for this proof.
