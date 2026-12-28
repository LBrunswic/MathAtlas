---
id: 1364
title: Developing maps of a space with boundary: GX.LocalMaps asks for rigid local maps, not for open ones
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-surface. GX/BBS/SurfacePair.lean. GX.LocalMaps G X N is a family of local maps N → X, one around each point, that differ by elements of G, each element being determined by its values near a point (field rigid). On a simply connected N there is a developing map (GX.LocalMaps.exists_isDev), unique up to G (GX.LocalMaps.IsDev.exists_smul). GX.developing_theorem needs charts that are open in X, so it does not apply to a manifold with boundary. For hyperbolic surfaces with geodesic boundary the result is GX.GeodesicBoundaryStructure.exists_isHolonomy.
