---
id: 0052
title: "Lorentzian manifolds without a time orientation, extensions, and Cauchy hypersurfaces as Sbierski defines them"
kind: pattern
created: 2026-12-23
---
- A metric without a time orientation has no `Causality`. Argue in the neighbourhood of `Metric.exists_nhds_timeOrientation`, on the manifold U with `g.restrict U`, and bring timelike curves back with `Metric.IsPiecewiseTimelikeCurve.opens_val`.
- Sbierski's C^k-extension is `TimeOrientation.IsCkExtension τ g̃ k ι`. To build one from a connected open subset: `Metric.isCkExtension_opens`. To refute `IsCkInextendible`, an extension in any universe serves (`IsCkExtension.isCkExtendible`).
- To move a manifold to another universe or model space: `carriedChartedSpace H L`, with `small_of_secondCountable`; then pull the metric back by the inverse (`Metric.pullback`).
- Def 2.12 of 1507.00601 is `IsCauchyHypersurface F ι`; work with `IsTimelikeCauchyOn` through `isCauchyHypersurface_iff` (dimension at least 2). Test surfaces: `graph_isCauchyHypersurface`, and `smoothStep`, smooth with a null piece, not a Cauchy surface of ETT.
- To change an inextendible timelike curve between two of its times, keep its interval and use `IsInextendibleTimelike.exists_through`.
- A Lorentzian manifold in one chart with no time orientation: `twistedMetric`, `-Re(p̄ v²)` on the plane without the origin.
