---
id: 1472
title: The two notions of singular manifold: from a marked set with charts (SingularChartStructure, bbs) to the maximal atlas (SingularGXStructure, gx)
kind: pattern
created: 2027-01-02
---
Found by T-gx-singular-compare. GX/Singular/Compare.lean, (G,X) rigid, X locally connected and Hausdorff, M any space. If A.sing is skeletal, A.toSingularGXStructure; its singular set is the set of the marked points that are not A.IsRemovable (sing_toSingularGXStructure). Without structures: existsUnique_maximalAEAtlas_of_isSkeletal. To prove the marks skeletal: isSkeletal_sing_of_local, small neighbourhoods with a connected unmarked part, at the marked points only. For a singular κ-spacetime it is done, every κ: IsSingularKSpacetime.isSkeletal_sing, existsUnique_singularGXStructure. An IsIso is an a.e. isomorphism that respects the marks (isIso_iff_isAEMorphism).
