---
id: 0093
title: "Theorem 1.5 of 2312.07443: where each hypothesis goes"
kind: pattern
created: 2026-12-23
---
- Closed FLRW, `a ∈ C²`, `a > 0`, `∫₀¹ dt/a = ∞`, `d ≥ 2`. The road: `FlrwCausal` (Cauchy slices, (A), (B); C² and the horizons), `FlrwOneConnected` and `ChronalPolygons` (one-connectedness for chronal curves; `d ≥ 2` and C²), `BoundaryGraph` and `PastBoundaryChart` (the chart at a past boundary point; any continuous metric), `Causal.FlrwTwoCausalities` (the contradiction).
- `pastBoundary_eq_empty` joins them. For another spacetime only these have to be given: (A), (B), causality, one-connectedness, and a set without isolated points met once by every inextendible timelike curve.
- `a → 0` is never used. Without it « no particle horizons » cannot be dropped: `a = 1` has a past boundary point in the static cylinder (`not_isPastCkInextendible_constScale`).
- An inextendibility defined by « every extension … » holds for no reason when the spacetime itself fails a hypothesis of the definition of an extension: conclude also that it is a manifold of the setting with a metric of the class. Prove also, for one spacetime of the same type, that the conclusion fails.
- A curve run backwards on a warped product: use the orientation `warpedTime h _ _ lineTime.reverse`, not the reverse of `staticTime`; `Metric.isPiecewiseTimelikeCurve_iff` takes any time orientation.
