---
id: 0076
title: "A spacetime inside a chart of its extension: time orientations, pasts that stay inside, and a set-up to be refuted"
kind: pattern
created: 2026-12-23
---
- To compare the time orientation of N with that of a chart of an extension of N: `TimeOrientation.agreeSet ι τ σ`, open. On a connected set that ι sends into the chart, one point of agreement is enough (`subset_agreeSet`); then `lt_of_lt_agreeSet` sends `≪` of N to `≪` of the chart. Apply it to the image of a curve. No connectedness component is needed.
- To show that a timelike curve of the chart ending in ι(N) stays in ι(N): take its last time a outside ι(N), lift the rest (`Metric.IsIsometricMap.exists_lift`), and show that the lift converges at a. In `M_int`: `Schwarzschild.int_exists_tendsto_past`, if r stays below some r₀ < r₊.
- A barrier such as S_aux: put the property « the causal past meets {r = r₀} in S_aux only » in a definition (`IsPastCaught`) that passes to the past. A theorem that returns the same property can be applied again.
- A set in the chronological diamond of two points of a curve stays in the chart: `ExitChart.confinement`, from future one-connectedness and `timelikeHomotopy_mapsTo_chart`.
- For a proof by contradiction cut into several targets, put the hypotheses in a structure (`InteriorExit`) with exactly the hypotheses of the theorem to be refuted, prove everything else from it, and say in the docstring that it has no instance in the end.
- A tube about a future curve in a spacetime with isometries: ≪ is open, and an isometry close to the identity moves the rest of the curve (`int_exists_tube`). No deformation of the curve.
