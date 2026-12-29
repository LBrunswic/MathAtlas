# 0182 — Contact points with B ≠ A ≠ C: use the vector form, and not in the proof of Prop. 7

*Found 2026-12-29 by T-bz-c3-contact-nd; recorded by the master session.*

Chapter3/ContactNonDegenere: for disjoint U, V, A is a contact point with B ≠ A ≠ C iff some v has A - t v ∈ U and A + t v ∈ V for 0 < t < 1 (mem_ensembleContactND_iff). Collinearity is gone, so convexity is a convex combination of the pairs (A, v). The contact set of Déf. 2 (ensembleContact) has more points, all of them in U ∪ V (ensembleContact_subset), and the proof of Prop. 7, which states H ∩ W = F, needs them: the vertex of the cone 0 ≤ y ≤ x in the cone |y| ≤ x (coin_prop7). To show that a set of ℝ × ℝ spans, IsOpen.affineSpan_eq_top on an open part, then affineSpan_mono.
