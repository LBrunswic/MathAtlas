---
id: 1081
title: Hausdorff and locally compact quotients: prove the class map proper
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-tachyon-space. If the class map of a quotient of a locally compact Hausdorff space is closed with finite classes, isProperMap_iff_isClosedMap_and_compact_fibers makes it proper; GX.t2Space_of_isProperMap_surjective and GX.weaklyLocallyCompactSpace_of_isProperMap_surjective conclude, and LocallyCompactSpace follows by infer_instance once T2Space is in scope. For a gluing of two closed faces by a global homeomorphism σ with σ(face₁) = face₂, the faces meeting only in fixed points of σ, the saturation of a closed F is F ∪ σ(F ∩ face₁) ∪ σ⁻¹(F ∩ face₂), which is closed (AdSTachyonSpace.isClosedMap_mk).
