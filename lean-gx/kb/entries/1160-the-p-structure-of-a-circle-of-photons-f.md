---
id: 1160
title: The ℝP¹-structure of a circle of photons from the de Sitter side needs nothing of the inside of T: SideLocal.Hyps
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-side-tachyon. GX/BBS/HSSideLocal.lean. Hyps A T H Z b: a singular HS-surface no photon of which has degree ≥ 4, Z a component of the non-isolated photons, IsCircle Z, PhotonSides.Sides A Z b T H; T may contain tachyons and closed causal curves, and Σ need not be compact. Get it from Hyps.of_adjacent (T ∈ A.dsRegions and a point of sign b of Z in closure T), exists_hyps (any circle contained in the photons), Hyps.of_deSitterSide, Hyps.of_twoSides; the H found is the given one by sides.hyp_unique. It gives exists_isSidePair along every periodic covering, exists_eq and existsUnique_eq (two pairs), comp (change of parameter), existsUnique_holonomy, surjective_iff, pointCompare, holonomy_le, holonomy_ge, surjective_of_positiveGlue, surjective_of_positive; if Z has no singular point, isSidePair_iff_isHypSidePair. For two pairs with different coverings, change the parameter first (HypDegreeLightlike.exists_reparam, then comp). Use it in place of DeSitterSide.Hyps and LightlikeSides.TwoSides. « D_S onto » does not follow: instance_torus.
