---
id: 1143
title: To show that no extended leaf closes up through x ∈ S₂: a continuous time function (LeafEndsGeneral.no_self_of_time), or one leaf from x that ends outside S₂ (no_end_of_closed)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-leaf-ends-general. GX/BBS/HSLeafEndsGeneral.lean. (1) no_self_of_time: if no point of S is regular (true of S₂) and τ : M → ℝ is continuous at the points of S and increases along A.IsoFutLeafRel, strictly between distinct points, then x ⇝ x for no x ∈ S. The function that proves the absence of closed causal curves often does it: on the double of a de Sitter triangle, the time of the fold (fold_time_futPathRel). (2) no_end_of_closed: if x ⇝ x, no point after x has an end outside S; so one half-leaf from x that ends outside S is enough. In a suspension over dS² of degree ≥ 1 it is exists_leaf_from_apex, the constant direction n from the apex to the photon [n]. To test a statement on a region that contains BTZ-like points and a tachyon, use hyps_dsDouble: the double of any DSTriangle, dsKite for one, satisfies all the hypotheses of leaf_ends for both ε. (3) By the signs, for a de Sitter region of a singular HS-surface: TachyonCycle.noClosedExtLeafIn_surface, if the region contains no closed causal curve and its points of S₂ are positive of record and of non-trivial holonomy (GX/BBS/HSTachyonCycle.lean).
