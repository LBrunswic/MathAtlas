---
id: 0516
title: A chart e of the maximal atlas of adsCoverStructure is, near x, g⁻¹ • π
kind: pattern
created: 2026-12-04
---
Found by T-bbs-ads-slice-spacelike. A chart e of the maximal atlas of adsCoverStructure is, near x, g⁻¹ • π: from maximalAtlas_adsCover get g with ∀ᶠ y in 𝓝 x, chartAt (adsCover x) (adsCover y) = g • e y, simp [chartAt_self_eq] gives adsCover y = g • e y, and inv_smul_smul gives (e y : KAmb) = (g⁻¹ : ≃ₗ) (adsCoverMap y); this discharges IsSpacelikeC1 in every chart of the maximal atlas (GX.adsCoverStructure_isSpacelikeC1_adsSlice).
