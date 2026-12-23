---
id: 1138
title: To show that a point at the end of a hyperbolic region is cuspidal, find a punctured neighbourhood in the region: HypDegreeHyperbolic.isCuspidalAt_of_punctured
kind: pattern
created: 2026-12-23
---
Found by T-bbs-hypdegree0-hyperbolic. GX/BBS/HSHypDegreeHyperbolic.lean. x ∈ closure H, x ∈ A.sing ∩ A.photonPart, V ∈ 𝓝 x with V \ {x} ⊆ H: IsCuspidalAt A x, with no hypothesis on the degree. To find V, as in IsCuspMap.exists_cuspidal: the points of closure H at that end are not regular photons (IsCuspMap.photon_notMem), so they are singular, and A.sing is discrete; take V small, without other singular point, missing a compact level set of the end, with V \ {x} connected (exists_isPreconnected_diff_singleton_of_chart); the end is open and closed in V \ {x}. That there is only one cuspidal point comes from HSAnnulusFill.IsPuncture.sphere: with two, closure H would be H and these two points, but it contains a regular photon.
