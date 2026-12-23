---
id: 0028
title: "Null geodesics: causal curves without ≪, corners, joining two geodesic pieces"
kind: pattern
created: 2026-12-23
---
- A causal curve without `≪_U` between its ends: `TimeOrientation.eqOn_or_isNullPregeodesicOn_of_not_lt` (constant, or a
  null geodesic up to its parameter). The parameter is continuous and monotone only: the curves of ETT may stop.
- In an achronal set: `exists_isNullGeodesicOn_of_achronal`. To pass to a metric equal to the first on one side:
  `causalCurveIn_of_mem_closure`; the orientations need only be compared on the open side
  (`val_field_neg_of_mem_closure`).
- Equality of two continuous metrics passes to the closure of any set (`Metric.val_eq_of_mem_closure`): prove
  `g(v, v) = g₂(v, v)` on a closed set of the tangent bundle, then polarise. No chart, no derivative.
- To join two geodesic pieces with proportional velocities, write both by `exp` at the junction
  (`IsGeodesicOn.exp_sub_smul`), then `isGeodesicOn_exp_join`: no function by cases. Join monotone parameters with `min`
  and `max`, not with `if`.
- A corner gives `≪` by the first derivative of `radialSq` (`IsExpDiffeo.hasMFDerivAt_radialSq`) and push-up: no second
  variation.
- Test a statement on two metrics with two that are not conformal: conformal metrics have the same causal curves.
