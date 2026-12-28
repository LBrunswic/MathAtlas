---
id: 1377
title: Lift of geodesic segments by a local homeomorphism whose half-ball pieces have no uniform radius: one open and closed argument along the segment, and « a geodesic of finite length has an end »
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-complete. GX/BBS/SurfaceComplete.lean, GX.HypSeg.lifts_of_complete, isClosedEmbedding_of_lifts, geodConvex_of_lifts. Along the segment use IsClosed.Icc_subset_of_forall_exists_gt on the set of t such that all u ≤ t are good. The only limit step is at the far end of a half-open lift, and it uses completeness, nothing else. State it with a filter G for the far end (GX.HypSeg.reach: D tends to b along G, and the segments to b lift frequently): one lemma then gives that the set of ends is closed and that the image is closed. With a uniform radius see GX.HypSeg.lifts (GX/BBS/SurfaceConvex.lean).
