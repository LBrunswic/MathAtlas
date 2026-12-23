---
id: 1207
title: To show that the vertex of e(Σ) is not on a singular line, compare the direction of the rays: a singular line through a vertex has a half run towards it (BigBangFuture.isInteraction_vertex, exists_pole_curves, r_le_of_curve)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-big-bang-future. GX/BBS/BigBangFuture.lean. The general germ rigidity at a vertex is not needed when all the rays of e(Σ) are causal and of one time direction. If φ is a local model at the vertex with values in e(𝔢(L)): p is not space-like (HasLinkSign of a point of the line, IsIso.isSingLinePointVia_of); then exists_pole_curves runs one half of the singular line towards the vertex by causal curves of record, IsIso.isCurve_symm_comp pulls them back, subset_ray_of_isPreconnected puts them in one ray, and r_le_of_curve bounds the radius below, against its limit 0. When it holds, IsOwnCurve.isCurveV applies: the own curves are curves of record in the sense of DEC-269 (c).
