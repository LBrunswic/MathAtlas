---
id: 1157
title: No closed leaf continued through tachyons in a region positive of record: TachyonCycle.noClosedExtLeafIn_surface, with leaf_ends_of_positive, hyps_of_positive, hypotheses_of_positive, extRegionOver_of_positive
kind: pattern
created: 2026-12-23
---
Found by T-bbs-tachyon-cycle-positive. GX/BBS/HSTachyonCycle.lean. A a singular HS-surface, ε = ±1, T ∈ A.dsRegions without closed causal curve, every x ∈ T ∩ S₂ with IsPositiveGlueAt and HasHolonomyAt (a link of type other than .trivialHolonomy 2): ¬ HasClosedExtLeafIn A ε T. Use it wherever a statement of LeafEndsGeneral or ExtLeafProduct asks for that hypothesis: under their other hypotheses, compactness among them, leaf_ends_of_positive and extRegionOver_of_positive are leaf_ends and extRegionOver without it, hyps_of_positive gives LeafEndsGeneral.Hyps (so DSEnds) and hypotheses_of_positive gives ExtLeafProduct.Hypotheses. From A.IsPositiveGlue the sign at x ∈ S₂ is by sTwo_subset_sing. For one leaf, trivialHolonomy_of_region: positivity is asked only of the points of the leaf with non-trivial holonomy, and one such point excludes the leaf. The hypothesis on the holonomy cannot be dropped on a non-compact surface (parabolic_instance); on a compact one it is not known. Instances: the double of a DSTriangle (dsDouble_instance), the suspension of a circle of type .spacelike false 2, with photons (susp_instance).
