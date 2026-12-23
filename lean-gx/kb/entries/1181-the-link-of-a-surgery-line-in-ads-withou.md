---
id: 1181
title: The link of a surgery line in ũAdS₃ without building the glued space: GX.GammaLinkCircle.IsPhotonLineLink
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-photon-lines. GX/BBS/AdSPhotonLine.lean. State « C is the link at the line ℓ of the wedge W removed and glued by U » as a structure on a chart Φ : ℝ^{1,2} → ũAdS₃ over g ∘ kStraight (−1), g ∈ kGroup (−1) 2: ℓ is the axis ℝ C.pt, the directions of W are ]a, b[, those of the faces are a and b in either order, those of D are off [a, b], U is linear in the chart, and C.IsWedgeLink θ a b h. No normalisation enters, so the signs are proved for every such circle and all data (IsPhotonLineLink.signs), and isometries carry links to links (IsPhotonLineLink.image). That h fixes no direction of [a, b] needs no coordinates: U_s, s = ±(a₂ − a₁), carries each leaf P_x, x ∈ [a₁, a₂], to another leaf (IsPhotonLineLink.exists_wedge). GX.GammaLinkCircle.IsWedgeLink.lightlike then gives the sign, without asking on which side the wedge lies, which face comes first, or whether the gluing is U or its inverse. This is about the link only: a statement on the glued spacetime needs its charts, as in GX/BBS/AdSTachyonLine.lean and GX/BBS/AdSTachyonSingular.lean.
