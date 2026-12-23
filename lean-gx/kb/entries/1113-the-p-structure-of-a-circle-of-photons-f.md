---
id: 1113
title: The ℝP¹-structure of a circle of photons from the de Sitter side, light-like points allowed: DeSitterSide.IsSidePair, sideChartedSpace
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-side-structure. GX/BBS/HSDeSitterSide.lean. Under Hyps A T Z b (Σ compact, no photon of degree ≥ 4, T without closed causal curve and with BTZ-like singular points only, Z a circle): exists_isSidePair, IsSidePair.exists_eq, IsSidePair.surjective_iff; if Z has no singular point the pairs are those of IsDev A Z (isDev_iff_isSidePair). To show that (E, D) is a pair, one foliation is enough (isSidePair_iff_one). The pairs are the developing pairs of sideChartedSpace h (isSidePair_iff_isDevPair), so the results on AnnulusFullTurn.IsDevPair apply, after letI := sideChartedSpace h; haveI := side_hasGroupoid h. IsDegreeZero for this structure is « D not onto » (IsSidePair.isDegreeZero_iff). For b = false everything is read for the antipodal structure signed A false.
