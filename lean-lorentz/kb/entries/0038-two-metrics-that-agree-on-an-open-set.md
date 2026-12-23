---
id: 0038
title: "Two metrics that agree on an open set, and curves in its frontier"
kind: pattern
created: 2026-12-23
---
- Two metrics on two open sets U₁, U₂ of M: for the relations, compare the cones with ambientCausality_le_of_cones, ambientCausality_lt_of_cones. For curves, restrict both to U₁ ∩ U₂ with Metric.restrictOfLE and come back with restrictOfLE_ambientCausality_iff and ambientCausality_causalCurveIn_iff.
- A causal curve that leaves an open W has no end point in W there: exists_first_exit, then futureInextensible_of_forall_not_tendsto. It meets a Cauchy surface of W by FutureInextensible.exists_mem_of_mem_Jminus. State it for the future and get the past by dual.
- A causal curve in the frontier of V is causal for a second metric that agrees with the first on V only: it must be achronal, hence a null geodesic (causalCurveIn_of_mem_closure). A general causal curve in ∂V need not be.
- Time orientations of two developments with a connected S need no hypothesis: sameFutureOn_or_reverse, and reversing σ₂ dualises its causality.
- Test metrics for exG with u = f(t): profile_*. The causal relation of a band is explicit (profileTime_ambient_le_iff), so causal convexity of a region is an inequality, and a Cauchy surface passes to it by IsCauchySurfaceOn.of_causallyConvexIn. Two such u are not two solutions of one equation.
