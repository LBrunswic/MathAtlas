---
id: 1368
title: A compact surface with geodesic boundary: do not double it
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-surface. To prove that a developing map of a compact hyperbolic surface with geodesic boundary is injective with closed convex image, lift geodesic segments: the set of the ends of lifted segments from a point is open and closed. Done in GX/BBS/SurfaceConvex.lean (GX.HypSeg.lifts); the double needs a gluing, orientation-reversing charts and the convexity all the same. Discreteness, no parabolic, not elementary, one side of a boundary axis follow (GX/BBS/SurfaceHolonomy.lean); Gauss-Bonnet is not needed.
