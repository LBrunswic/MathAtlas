---
id: 0017
title: "The causality of a convex set, and small globally hyperbolic neighbourhoods"
kind: pattern
created: 2026-12-23
---
- `IsConvexNormal.lt_iff`, `le_iff`, `le_iff_nonpos` (two closed conditions). On the spacetime `V`, start from
  `TimeOrientation.restrict_le_top_iff`.
- Small globally hyperbolic neighbourhoods: `exists_lens_basis` (one `w`, causally convex in `V₀`) or
  `exists_isConvexNormal_globallyHyperbolic`. A chart ball is convex and need not be globally hyperbolic
  (`disc_not_globallyHyperbolic`).
- Convexity along geodesics where a coercive bound is missing: from `f'' ≤ D f'²`, `−exp(−D f)` is concave
  (`min_lens_le_of_geodesic`); no second-derivative test.
- The cones near a point: `Metric.eventually_cone`, for a continuous metric.
