---
id: 1287
title: A time function must be strict along the causal curves, not only the time-like ones
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-temporal-metric. Causal.Causality.IsTimeFunction asks T x < T y for x ≪ y and T x ≤ T y for x ≤ y. With it « stably causal if and only if there is a time function » is false: on (ℝ × 𝕊¹, −du dv) the function u is one, and the circles u = cte are closed light-like curves (GX.MetricDomination.nullCylinder_fst_isTimeFunction, nullCylinder_bee96StableTimeIn_false). For a smooth metric use GX.MetricDomination.LorentzMetric.IsTimeFunction, for a singular structure GX.TimeAcrossLines.IsTimeFunctionFor, for a Causality alone GX.MetricDomination.IsStrictTime (DEC-340). Before a cited theorem is carried as a hypothesis, test it on one degenerate example, light-like curves included.
