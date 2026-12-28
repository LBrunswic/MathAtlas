---
id: 1378
title: A complete hyperbolic metric with geodesic boundary without a length metric: every unit speed geodesic [0, a[ → S has a limit; how to verify it on an example
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-complete. GX/BBS/SurfaceComplete.lean, GX.GeodesicBoundaryStructure.IsComplete. It is equivalent to « a developing map is a closed embedding in ℍ » (isComplete_iff_isClosedEmbedding), and with it « no cusp » is « h(γ) hyperbolic for γ ≠ 1 » (IsComplete.no_cusp_iff). On an example do not look at geodesics: give for each point a chart whose image contains the ball of one radius ε about it; isComplete_and_no_cusp gives both. π₁(S) not cyclic follows from two compact boundary components (IsComplete.noncyclic_of_two).
