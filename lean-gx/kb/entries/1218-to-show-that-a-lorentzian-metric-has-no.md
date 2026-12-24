---
id: 1218
title: To show that a Lorentzian metric has no periodic time-like curve, give a function with nonzero differential on time-like vectors: LorentzMetric.isChronological_of_mfderiv_ne_zero
kind: pattern
created: 2026-12-23
---
Found by T-bbs-metric-domination. GX/Lorentz/MetricDomination.lean. f : X → ℝ differentiable with df(v) ≠ 0 for every time-like v: no C¹ periodic time-like curve, by Rolle's theorem along the curve; no time orientation is needed. For domination, irreflexivity is Dominates.irrefl, with X nonempty and 1 < Module.finrank ℝ E: in dimension 1 every nonzero vector is time-like and g ≺ g' for all g, g' (dominates_of_finrank_eq_one).
