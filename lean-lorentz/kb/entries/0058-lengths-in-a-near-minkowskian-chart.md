---
id: 0058
title: "Lengths in a near-Minkowskian chart, the diameter of a diamond, and curves through an isometric map"
kind: pattern
created: 2026-12-23
---
- In the domain U of a near-Minkowskian chart a timelike curve has length at most `√(1 + δ(d+1))` times its increase of x₀, `√(39/32)` for `δ = coneDelta d`: `Metric.IsNearMinkowskiChart.lorentzLength_le`, no time orientation of M. For a curve of N sent into U by an isometric `ι : N → M`: `Metric.IsIsometricMap.lorentzLength_le_chart`. On U with `IsChartOrientation`: `lorentzDist_le_chart`, `step_1_3`.
- `timelikeDiam_timelikeDiamond`: the timelike diameter of `I⁺(x) ∩ I⁻(y)` is `d(x, y)`, for any continuous metric. The vertices are not in the diamond of a chronological spacetime: a curve from x to y is shortened at both ends (`Metric.tendsto_lorentzLength_shorten`).
- A curve of M with values in an open U is a timelike curve of `(U, g|_U)`: `Metric.IsPiecewiseTimelikeCurve.lift_opens`; the converse is `opens_val`. Neither needs a time orientation.
- To bound d from below by hand: a level curve, joined to the two points by `CurveLt` and `lorentzDist_add_le` (`rootDiamond_diam`); no curve with corners has to be written.
- `d(γ(r), γ(s)) → ∞` for one r says nothing for a later r: the reverse triangle inequality goes the other way. State such hypotheses for every r.
