---
id: 0049
title: "The second Bianchi identity, and the curvature in a frame"
kind: pattern
created: 2026-12-23
---
- `∇R`: `covCurvature Γ y u a b c` is `(∇_u R)(a, b)c` in a chart, `Metric.covRiemann` on `T_x M` (C³ metric, C⁴ manifold). `covCurvature_second_bianchi` asks a symmetric `Γ` of class C² and no metric. From the manifold to the hypotheses in a chart: `Metric.coordIn_chart_data`, `Metric.ricciTrace_eq_zero_of_isRicciFlat`.
- Contracted: `divCurvature_eq` on the first pair, with a metric; `trace_covCurvature` on the upper index, with none. `metricTrace b S` is `b^{ij} S(e_i, e_j)` with values in any normed space; compute it with `metricTrace_eq_sum_gram` or, for a unit timelike `e₀`, `metricTrace_eq_split`.
- In a frame field `A : E → (F →L E)`: `frameConn` (ω), `frameCurvature` (𝓡). If `ω(e₀) = 0`, `fderiv_frameMagnetic_sub` and, for `Ric = 0` near the point and `e₀` unit timelike and orthogonal to the `e i`, `fderiv_frameElectric_sub` rewrite the left sides that `SymmetricHyperbolic.exists_nhds_forall_eq_zero_maxwell` bounds, with `Y = A e₀`, `X i = A e_i`. The right sides: `connAct_sub`, `norm_connAct_apply_le`, then `exists_norm_le_of_antisymm`. `F` and `G` are C¹ for a C¹ frame, `ω` for a C² frame.
- Change of frame and change of chart are one computation, `covDeriv_intertwine`, for a field `M` of linear maps with `D_x M v + γ(M v) = M(W v)`.
- Kasner's metrics are homogeneous: in their frame the spatial derivatives vanish, so they do not test the terms of first order of an equation of evolution.
- When a general theorem is applied to a concrete frame on `ℝ × ℝ × ℝ × ℝ` and the unifier runs out of recursion, make the concrete definitions locally irreducible.
