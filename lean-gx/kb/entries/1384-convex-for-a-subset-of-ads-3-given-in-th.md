---
id: 1384
title: « Convex » for a subset of AdS_{3,+} given in the quadric X₋₁: GX.IsProjConvex; a dual domain is convex iff B₋₁ > −1 between its points
kind: pattern
created: 2026-12-29
---
Found by T-bbs-s7-pp-strongly-causal. GX/BBS/DualDomainCausal.lean. IsProjConvex S: of the two segments of ℝP³ between the images of two points of S one is in the image of S; projCone S are the vectors over S and −S. It is implied by convexity in an affine chart {φ ≠ 0} that contains S (IsProjConvex.of_convex_chart), so its negation is the strong form. isProjConvex_dualDomain_iff; neither_segment for one pair with B₋₁ ≤ −1; dualDomain_eq_trace, what always holds (the trace of a convex cone). HolonomyPair.SingularSpacetime.exists_sign: two data for one (h_l, h_r) have the same Ω up to x ↦ −x, so a property shown on GX.HolonomyPair.QuadricData passes to every SingularSpacetime.
