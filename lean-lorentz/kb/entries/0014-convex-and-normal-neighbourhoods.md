---
id: 0014
title: "Convex and normal neighbourhoods: IsConvexNormal for a set, IsNormalNbhd at a centre"
kind: pattern
created: 2026-12-23
---
- `Metric.IsConvexNormal g m V w`, by `exists_isConvexNormal` (no chart) or `exists_isConvexNormal_chartBall`
  (every smaller ball with the same `w`). Two convex sets intersect well only for a common `w`
  (`IsConvexNormal.inter`).
- `IsConvexNormal.exists_isNormalNbhd` gives a normal neighbourhood at each point; then `lt_iff`, `le_iff`.
- Euclidean balls for any norm: `L ⁻¹' ball (L p) r` with `L : E ≃L[ℝ] H`; `L = toEuclidean` gives
  `Euclidean.ball` by `rfl`.
- A C^m map into `TangentBundle` given by chart coordinates: `Metric.contMDiffOn_tangentBundle_of_chart`.
  `prodChartedSpace` and `chartedSpaceSelf` on `ModelProd` differ syntactically: `rw [chartedSpaceSelf_prod]`.
