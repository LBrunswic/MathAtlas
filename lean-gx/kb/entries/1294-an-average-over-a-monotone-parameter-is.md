---
id: 1294
title: An average over a monotone parameter is continuous by dominated convergence
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-hawking-time. For F(a, p) monotone in a, with F(b′, p) − ε ≤ F(a, q) ≤ F(b, p) + ε for b′ < a < b and q near p, F(a, ·) is continuous at p at each a where F(·, p) is continuous, so for all a but countably many (Monotone.countable_not_continuousAt); then intervalIntegral.continuousAt_of_dominated_interval. No uniform shift of a is needed. Used in GX.MetricDomination.LorentzMetric.continuous_hawkingTime.
