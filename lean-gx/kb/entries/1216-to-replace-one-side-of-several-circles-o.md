---
id: 1216
title: To replace one side of several circles of a surface and to recognise the result as a sphere: LiteralSphere.exists_capped, Capped, sphere_of_three
kind: pattern
created: 2026-12-23
---
Found by T-bbs-thierry-literal-sphere. GX/BBS/ThierryLiteralSphere.lean. exists_capped keeps an open set Y of M and glues to it an open set V of two copies of N (twoCopies, on N × Bool) in one gluing, so the Hausdorff clause is checked once; it returns open partial homeomorphisms J : M → X and K i : N → X with sources Y and V, and regions, links, signs and closed causal curves pass through them (Capped.regions, isCausal, isPositive) by the lemmas _iff_of_isIso, without subtypes. sphere_of_three: an annulus S × ℝ → X and two maps S' × ℝ → X, read on [0, 1], that are discs attached along its ends make X a sphere; the two boundary parametrisations need not agree, and no classification of surfaces is used. To extend a chart of a punctured surface continuously to the puncture, in a compact target, show that the only cluster value is the added point: le_nhds_of_unique_clusterPt, as in continuous_annMap.
