---
id: 1475
title: From a flat singular point of btz or gx to a line of bbs: GX.FlatCones.hasType_zero_iff_hasLineType, hasType_iff_hasLineClass
kind: pattern
created: 2027-01-02
---
Found by T-gx-flat-cones. GX/BBS/FlatCones.lean. 𝔼_α (MassModel α) is the whole cone e(𝔢(L)), κ = 0, for every L at a time-like p of cone angle α (massive_cone); 𝔼₀ (BTZE0) is the cone for every L with linkType.toLine = .extremeBTZ false (btz_cone), that is L future cuspidal at p, or extreme BTZ-like past at −p; btz's line has a future and no past. The links called BTZ-like in bbs (.btzPast, .btzFuture) are others: p space-like, holonomy hyperbolic. For a singular (Isom₀, ℝ^{1,2})-manifold M, kStructure M is its singular κ = 0 structure, isIsoChart_iff_isIso compares the isomorphisms, and the types of btz are the line types of bbs, at each singular point. An explicit 𝔼₀ link: cuspCircle, cuspDevData; the angle of the library is the opposite of the printed one. To identify another cone with a developed cylinder, build a FlatCones.Reading. Not there: the causal relations of the two sides.
