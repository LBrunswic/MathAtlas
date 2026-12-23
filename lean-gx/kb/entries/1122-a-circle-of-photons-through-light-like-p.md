---
id: 1122
title: A circle of photons through light-like points has a developing pair from the side of H: LightlikeSides.TwoSides.exists_isHypSidePair
kind: pattern
created: 2026-12-23
---
Found by T-bbs-lightlike-two-sides. GX/BBS/HSLightlikeSides.lean. Hypotheses TwoSides A T H Z b: DeSitterSide.Hyps A T Z b, H ∈ A.hypRegions b, Z ⊆ closure H; exists_twoSides gives H from Hyps. No sign is asked. Without T, compactness or a hypothesis on closed causal curves: HypDegreeLightlike.exists_isHypSidePair. At a light-like apex p of degree 2 the side map is LightlikeSides.disc, [cos t p + sin t w(s)] ↦ [E s, t] for the directions w(s) of the open arc ]z₀, z₁[ that enter ℍ²₊, and p ↦ p̄: every point of the closed disc other than p has its direction in that arc, so the slit is not met (ArcData.exists_side; exists_arcData gives the arc). Work over ∂ℍ²₊; for b = false take the antipodal structure and come back by isHypSidePair_of_signed. The labels are glued along Z by exists_development, so no uniqueness at the light-like point is needed.
