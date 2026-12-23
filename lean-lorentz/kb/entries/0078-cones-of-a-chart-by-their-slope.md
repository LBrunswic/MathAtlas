---
id: 0078
title: "Cones of a chart by their slope, a broken line on the boundary of a double cone, segments of a chart as curves of the spacetime"
kind: pattern
created: 2026-12-23
---
- The cone C⁺_a = {⟨x, e₀⟩ > a |x|} of ℝ^{d+1} is {|x′| < k x₀}, k = √(1 - a²)/a (`mem_conePlus_67_iff`, k = √13/6 for 6/7; `norm_sq_eq_spacePart`). With rational bounds of the slopes (0.601 for 6/7, 33/50 for 5/6) the geometry is linear arithmetic.
- A curve down the boundary of a double cone is a broken line of at most two segments through the edge x₀ = 0 (`exists_way_down`); no curve in a hypersurface is needed.
- To run a segment of a chart in a spacetime that the chart extends: `isArc_segment` on `chartOn`, lift by `IsIsometricMap.exists_lift`, and take its direction from one point where the time orientations agree (`ExitChart.exists_segment`).
- To show that a curve does not leave an open set given in a chart: take the first time outside. The limit is in the closed set, compact in the chart, so still in the chart (`ExitChart.exists_future_subset_doubleCone`).
- Two timelike curves over [0, 1] as one over [0, 1]: `IsPiecewiseTimelike.exists_concat`; for other intervals `exists_glue`.
- A proof by contradiction cut into targets: say in each file which statements assume the set-up to be refuted, and give an instance to those that do not (`exists_forall_meets_instance`).
