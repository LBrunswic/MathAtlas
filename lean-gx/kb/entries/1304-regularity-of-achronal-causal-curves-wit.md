---
id: 1304
title: Regularity of achronal causal curves without geodesics: the parallelogram law
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-metric-time-smooth. In a chart where g is Lipschitz, a causal curve (t, y(t)) without two points joined by ≪ is C¹: the chord over a time h has g(b, b) = O(h³) from both sides (causal curve; the segment is not time-like), and g(b − a, b − a) = 2g(a, a) + 2g(b, b) − g(a + b, a + b) for two consecutive chords, b − a being a space vector; so the second differences of y are O(h^{3/2}), and exists_deriv_of_second_diff gives C¹. See IsCapChart.curve_const_false in GX/Lorentz/MetricArcs.lean.
