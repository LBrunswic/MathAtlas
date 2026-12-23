---
id: 1174
title: A local property of M(S) needs no metric on S: transport it to the model cones, HypConeStructure.fst_le_of_isCurve; for the time along a causal curve use UnorientedHypConeStructure.exists_time_monotone
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-particle-printed. A chart φ of S that is an isomorphism onto an open set of a hyperbolic cone structure gives id × φ, an isomorphism of M(S) onto an open set of the M of the model (`GX.isIso_fuchsKStructure_prod`), and `GX.SingularChartStructure.IsIso.isCurve` carries the causal curves of record. The models `HypPlaneCone α` are geodesic with a compatible metric (`GX.HypPlaneCone.isConeMetric_self`), so `GX.HypConeStructure.staticLe_of_isCurve` applies there. At a cone point φ is the cone chart. At a regular point it is a chart e of S followed by the inverse of a chart of the model, an isomorphism by `GX.SingularChartStructure.isIso_trans_symm`: `hypPlaneOPH` on the upper sheet; on the lower one `hypPlaneOPH` followed by `hypSnNeg`, then `GX.isIso_timeFlip_lowerUpper`, which reverses the time. The result for the time is `GX.UnorientedHypConeStructure.exists_time_monotone`, with a sign ε = ±1 at each point. Limit: this gives local statements only; acausality of a whole level still uses a compatible geodesic metric (`GX.HypConeStructure.fuchsK_isAcausal_level`).
