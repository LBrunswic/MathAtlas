---
id: 1476
title: Simply connected spaces beyond mathlib: spheres, balls without a leaf of codimension ≥ 3, unions, retracts; a proper local homeomorphism onto one is a homeomorphism (GX.Singular.LeafCodim)
kind: pattern
created: 2027-01-02
---
Found by T-gx-leaf-codim-three. GX/Singular/LeafCodim.lean. Not found in mathlib v4.31.0 (searched: SimplyConnectedSpace, sphere, ball, retract). GX.simplyConnectedSpace_sphere (unit sphere of a real normed space of rank > 2, any norm), GX.isSimplyConnected_ball_diff_leaf (a ball of F × Z centred on {0} × Z, without {0} × Z, rank F > 2), GX.isSimplyConnected_ball_diff_zero (rank > 2), GX.isSimplyConnected_union (two open simply connected sets with a connected intersection), GX.simplyConnectedSpace_of_retract. GX.isHomeomorph_of_isProperMap: a proper local homeomorphism from a connected Hausdorff space to a simply connected, locally path-connected space is a homeomorphism; for a covering map, Causal.Flat has isHomeomorph_of_isCoveringMap (Causal/Flat/CauchyComplete.lean), which only BTZ/ and Lorentz/ may import. To carry IsSimplyConnected through a chart: OpenPartialHomeomorph.homeomorphOfImageSubsetSource.
