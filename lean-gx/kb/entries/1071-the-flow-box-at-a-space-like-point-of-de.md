---
id: 1071
title: The flow box at a space-like point of degree 2 is ApexFlowBox.exists_isFlowBox; work with the predicate IsFlowBox, not with apex_flowBox
kind: pattern
created: 2026-12-23
---
Found by T-bbs-apex-flow-box. IsFlowBox A ε x H is about a chart H : OpenPartialHomeomorph M (ℝ × ℝ) with target ]-1,1[² and H x = (0,0). From it: chain (points of a plaque, on one side of x if it is the plaque of x, are joined by arcs inside the box), chain_iff, swap (the box for -ε, coordinates exchanged, so every lemma for ε gives the one for -ε), pass_beside and futPathRel_beside (from (a, 0), a < 0, to (a', b), a' > 0, b > 0, beside x), futureEnd_iff and pastEnd_iff (M Hausdorff). apex_flowBox is the same written with W and a homeomorphism h, for reading. LeafNotTrapped.exists_flowBox is something else: at a regular point, a map along the leaves to a transversal. Such an x is not a sink: the hypothesis of LeafSink.futureEnd_of_sink fails there (take V the box and a point with b ≠ 0), so accumulating at x does not give ending at x by that route.
