---
id: 0091
title: "One chart of an extension: its cones when the image is not a cube, and its causality"
kind: pattern
created: 2026-12-23
---
- The cone lemmas of `Lorentz/C0ConeSandwich/` are pointwise in the image of the chart, but stated for a cube centred at `0`. For another image take, about each point `x₀`, the translate `y ↦ ψ⁻¹(x₀ + y)` on a small cube (`IsNearChart.exists_translate`, `Lorentz/PastBoundaryChart/ConvexChart.lean`): its coordinate vectors at `y` are those of `ψ` at `x₀ + y`, so the statements on vectors pass at once.
- The statements on curves follow from those on vectors. The outer cone comes by integration and needs no convexity (`IsNearChart.sub_mem_conePlus_of_lt`); the inner cone comes from the segment, which only has to be in the image (`IsNearChart.exists_segment`).
- An extension has no time orientation, one chart of it has: orient its domain by `∂/∂x₀` (`IsNearChart.exists_isChartOrientation`) and carry its causality to the manifold by `TimeOrientation.ambientCausality`. On the open sets of the domain it is the causality of the domain (`ambient_lt_iff`).
- An isometric embedding that preserves the time orientation on an open set gives the agreement of `≪` on all the open subsets, by `Metric.IsIsometricMap.rel_iff` for the map between the open sets, `opensMap` (`IsPastBoundaryChart.lt_iff`).
- To show that hypotheses on `N` and on its extension can hold together: the half `{t < 0}` of `ℝ × S^d` in the whole, `d ≥ 2`. Its past is infinite, so it has no particle horizons, and its future boundary is not empty (`WarpedProduct.half_pastBoundary_eq_empty`).
