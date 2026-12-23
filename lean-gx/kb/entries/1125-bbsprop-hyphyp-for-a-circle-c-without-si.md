---
id: 1125
title: bbsprop:hyphyp for a circle C without singular point: HyphypRegular.disc_or_concl; do not ask that the other components of the photons be circles: HyphypRegular.shape_of_adjacent
kind: pattern
created: 2026-12-23
---
Found by T-bbs-hyphyp-regular-circles. GX/BBS/HSHyphypRegular.lean. For one pair (T, H): M compact, no photon of degree ≥ 4, no closed causal curve in T, the points of T ∩ A.sing BTZ-like, AnglesLe A H, no singular point on C; then H is an open disc, frontier H = C and H̄ = H, or HyphypConcl A T C. Light-like points on the other end of T are allowed. IsAdjacentAlong contains Nonempty (C ≃ₜ Circle), and RegionAnnulus.regionOver_of_adjacent gives T ∖ A.sing ≃ₜ C × ℝ, so shape_of_adjacent has the annulus or the disc with one BTZ-like point without CompactOneManifoldInput; RegionShapes.dsShape asks for the circles because it starts from a component it has to find. That C has no singular point follows from the same condition on the components of the non-isolated photons by RegionGraph.mem_nonisolatedComponents_of_sides.
