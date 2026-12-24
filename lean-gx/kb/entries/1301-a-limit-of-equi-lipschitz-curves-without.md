---
id: 1301
title: A limit of equi-Lipschitz curves without Arzelà–Ascoli
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-metric-caps. Take an ultrafilter on ℕ: the curves being in one compact set, they converge pointwise (IsCompact.ultrafilter_le_nhds'); with one Lipschitz constant the limit is Lipschitz and the convergence is joint at each point, which is what GX.MetricDomination.LorentzMetric.isCausalCurveOn_of_tendsto asks. Used in IsCapChart.exists_causalCurve_of_tendsto.
