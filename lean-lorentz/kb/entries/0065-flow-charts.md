---
id: 0065
title: "Flow charts of a vector field, and charts with a prescribed inverse"
kind: pattern
created: 2026-12-23
---
- Straightening, no metric: `exists_isFlowChart`, for a C^n field on a C^{n+1} manifold, 1 ≤ n ≤ ∞, `T p ≠ 0`, with the domain in a given neighbourhood. `IsFlowChart.narrow` makes ε smaller; `IsFlowChart.exists_eq_flowPoint`: an integral curve in the domain runs in one line of the chart.
- With `T p` timelike for a continuous metric: `IsFlowChart.exists_narrow_connected` keeps Δ, works for every small ε, and joins the orbits to each other and to the centre, both ways, inside the chart. To start inside an open set, choose the first chart there.
- A chart with a prescribed inverse: give `exists_chart_of_parametrisation` a C^n map G on an open set of ℝ^{d+1}, with `G 0 = chartAt E p p` and G′(0) invertible. It returns the box, both C^n clauses and the germ of `φ.symm`. Use it for a flow chart whose slice {x₀ = 0} is a given hypersurface.
- Openness of the timelike cone in points and directions at once: `continuousOn_chartVector₂` with `TimeOrientation.isOpen_isFutureTimelike`, then `mem_nhds_prod_iff`.
