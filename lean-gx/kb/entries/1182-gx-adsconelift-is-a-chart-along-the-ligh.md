---
id: 1182
title: GX.adsConeLift is a chart along the light-like line of record too: adsConeLift_mem_between_iff, _mem_leaf_iff, _mem_wedge_iff, _mem_edge_iff, adsPhotonU_adsConeLift
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-photon-lines. GX/BBS/AdSPhotonLine.lean. GX.adsConeLift η (GX/BBS/AdSTachyonLine.lean) is a chart at a point over ±p₀ in all directions, so it serves a light-like geodesic through that point as well as a space-like one. Along c̃ = adsPhotonGeod (η = 1) and c̃₊ (η = −1), with p = GX.adsPhotonRay = [(1; 1, 0)] and n(u) = u_t − u₁: I⁺(c̃) ∩ I⁻(c̃₊) is {η n > 0} (adsConeLift_mem_between_iff), P_a is the direction adsSlopeDir η a (adsConeLift_mem_leaf_iff), the line is ℝ p (adsConeLift_mem_edge_iff), and U_s is the linear map A_s (adsPhotonU_adsConeLift). Only the first needs an argument (mem_adsBetween_of_sheet): where n > 0, the angles below −π/2 and above 3π/2 are excluded, because there t < 0 and −1 < η x₀ < 0, so t² < y₁² and x₀² < 1, against x₀² + t² = 1 + |y|². The chart at c̃₊ is the chart at c̃ followed by adsNegLift (adsConeLift_neg_one).
