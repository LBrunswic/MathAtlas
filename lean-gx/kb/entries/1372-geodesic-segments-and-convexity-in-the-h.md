---
id: 1372
title: Geodesic segments and convexity in the hyperbolic plane: GX.HypSeg, the coordinates (Re z, |z|²)
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-cyclic. GX/BBS/SurfaceConvex.lean. mathlib has no geodesic segment of UpperHalfPlane. GX.HypSeg.klein z = (Re z, |z|²) sends geodesics to affine lines, so segPt a b t (continuous in a, b, t), seg a b and GeodConvex reduce to affine convexity; PSL(2, ℝ) acts by projective maps (exists_weights, smul_mem_seg); balls and half-planes {0 ≤ Re (g z)} are convex (dist_le_of_mem_seg, re_nonneg_of_mem_seg), balls strictly (dist_segPt_lt, SurfaceHolonomy.lean). mem_seg_iff gives the metric form d(a, z) + d(z, b) = d(a, b). The parameter of segPt is not the arc length. `open scoped UpperHalfPlane` makes σ a token: do not name a variable σ.
