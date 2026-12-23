---
id: 1184
title: To glue lines in a 1-manifold, build a continuous injective map from ℝ: CompactOneManifold.isOpenEmbedding_of_injective makes it an open embedding
kind: pattern
created: 2026-12-23
---
Found by T-bbs-compact-one-manifold. Invariance of domain in dimension 1: X with HasLines X, not necessarily Hausdorff, f : ℝ → X continuous and injective, then f is an open embedding. exists_glue makes such a map from a line f and a half-line that starts at the limit of f at +∞ and does not meet f. In place of monotone transition maps use clopen sets of ℝ: range_subset_of_mem_of_notMem (X Hausdorff; a line that is on the line g at x and off it at a < x and at b > x contains g) and exists_limit (X compact Hausdorff; a line converges at +∞ to a point outside it). not_circle_of_three_arcs: a set with three arcs from one point that meet only there is not a circle. GX/Topology/CompactOneManifold.lean; the last one in GX/BBS/HSPhotonCircles.lean.
