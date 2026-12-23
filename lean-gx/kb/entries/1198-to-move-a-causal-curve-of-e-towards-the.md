---
id: 1198
title: To move a causal curve of e(Σ) towards the vertex through the rays over 𝒮, dilate the curve (tanh(ρ/2) ↦ c tanh(ρ/2)): GX.kle_dil and GX.LiftedSingularHSStructure.dil (CTCOwn)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ctc-own. GX/BBS/CTCOwn.lean. On {Q ≥ 0}, κ = −1, the map v ↦ dilFactor c (Q v) • v keeps KLe (−1) for 0 < c ≤ 1 (GX.kle_dil), and the polar moves to 1 uniformly: 1 − 2c² ≤ P′ (GX.one_sub_le_kPolar_dil). The factor depends on Q only, which SO₀(1,2) keeps, so it defines a map of e(Σ) through valQ, continuous on all of e(Σ) when Σ is a lifted singular HS-surface (continuous_dil), and the clause at a ray point transfers in one local model (exists_devVal_of_scaled after CauchyPrinted.lineClause_in_model). KLe has three conditions at κ = −1 (GX.kle_neg_one_iff). The third, the sign of time, comes from two causal vectors w, w′ with ⟨w, w′⟩ < 0 (GX.mul_fst_nonneg_of_causal); when the two distances are equal ⟨w, w′⟩ may be 0 and the case is done apart. CTCVertex's fEps pushes a curve to a level of ρ and is defined for the curves that avoid 𝒮; the dilation needs no level.
