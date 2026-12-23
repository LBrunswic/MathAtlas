---
id: 0015
title: "Differentiating a geodesic in its initial data for a C² metric"
kind: pattern
created: 2026-12-23
---
- `exp` is only C¹: never exchange two derivatives of `exp`. Use `first_variation_geodesicFlowIn` in a chart, or
  `Metric.IsFlowRead` (the flow at time 1 in two charts, with energy and first variation).
- The whole domain of `exp` is open (`isOpen_expDomain`, `contMDiffOn_exp`, `expDomainAt`): no need to shrink.
- `isIntegralCurveOn_sprayIn_iff`: give both `(x := …)` and `(v := …)`, or unification unfolds `ODE.flow`.
