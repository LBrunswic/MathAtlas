---
id: 1458
title: The cone chart of a space glued along a face: give Φ, the axis, one period and σ read in Φ; GX.GammaLinkCircle.DevData.IsGlueLine
kind: pattern
created: 2026-12-29
---
Found by T-bbs-ads-photon-space. GX/BBS/AdSPhotonChart.lean, GX/BBS/AdSPhotonSingular.lean. For a quotient F/(p ∼ σ p) with GX.AdSPhotonSpace.IsSlopeGlue (kb 1454), IsGlueLine asks: Φ : ℝ^{1,2} → ũAdS₃ an open embedding over k ∘ kStraight (−1); the fixed set is the axis; the developing map is injective over [0, 1], with image the directions of F; the face is at s = 0; σ is the holonomy read in Φ. Free then: lineHomeo, e(𝔢(L)) onto an open neighbourhood of the whole line; its readings in the two pieces of the glued structure (lineHomeo_reads_inD, lineHomeo_reads_inE); isIso_lineChart, an isomorphism of singular structures from the whole of e(𝔢(L)). For a closed set glued otherwise, IsLeafGlue is enough for the homeomorphism: IsGlueLine.leafHomeo (GX/BBS/AdSMisnerSingular.lean). Do not split cases on the end where the period begins: IsWedgeLink.exists_devData gives data that begin at either end of the wedge, with h or h⁻¹, for Q(p) ≥ 0 and no direction of the closed wedge fixed by h. For a light-like geodesic with any data (Q, U): exists_isPhotonLineLink; a statement known for one datum only goes to the others by IsAdsPhotonData.exists_affine and IsPhotonLineLink.of_affine.
