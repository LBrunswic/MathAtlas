---
id: 0013
title: "Extending chart data to the whole space; comparing cones locally"
kind: pattern
created: 2026-12-23
---
- Compose with `x ↦ p + φ(x)(x − p)`, `φ` a `ContDiffBump` (`exists_map_into_ball`): smooth, any norm, the
  identity on the half ball, and a pointwise property such as the signature is kept.
- A local comparison of cones may use a constant timelike vector as orienting field (`fc_ft_congr`): only
  the cone enters the relations.
- Read an arc in a chart with `exists_chart_curve`, carry one back with `exists_curve_of_chart`; a curve C¹
  on `[0, 1]` extends to the line by `exists_extension_of_hasDerivWithinAt`.
