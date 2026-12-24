---
id: 0107
title: "A metric as a cone field: which `≤`, and a continuous metric for which it matters"
kind: pattern
created: 2026-12-24
---
- `τ.conePair` is the cone pair of a time orientation, `τ.coneCausality` its causality, with `≤` by one locally Lipschitz curve. Its `≪` is the package's (`coneCausality_lt_iff`); its `≤` contains the package's (`leNested_coneCausality`).
- The two are equal for a C² metric: `causality_eq_coneCausality`. To prove it for another metric, small open sets are enough: `causality_eq_of_basis`. For a locally Lipschitz metric it is the local closedness of the C¹ `≤` on arbitrarily small open sets: `causality_eq_coneCausality_iff`.
- `≤` locally closed, below C²: use `coneCausality`, for which it holds for every continuous metric in finite dimension (`coneCausality_isLocallyClosedLE`). It is `≤_U` closed in `U × U` for small `U`, not `≤_M` closed near every point. The C¹ `≤` can fail both: `Spiral.spiral_not_closed`.
- Test a claim on C⁰ metrics that uses C¹ causal curves on the spiral metric, `Spiral.spiralTime`: a null line through the axis has no tangent there. The recipe: pull a flat metric back by `z ↦ z e^{iθ(|z|²)}`, `θ` of class C¹ off `0`, with `q θ'(q) → 0` and `|θ| → ∞` at `0`.
- Whether C¹ arcs may stop matters: the spiral is C¹ with velocity zero at the axis, `s ↦ (s³, c(s³))`. The arcs of the package have a causal velocity, so never zero.
- To bound a curve where the map applied to it is not differentiable: `image_le_of_liminf_slope_right_le_deriv_boundary`, with the slopes bounded apart at the bad points (`Spiral.arc_norm_le`).
- A C¹ function with non-negative derivative on the cones does not decrease along a locally Lipschitz causal curve: `CausalBubble.monotoneOn_comp`, for that metric; the proof is general.
- From C¹ arcs with one-sided ends to curves of the line: `exists_contDiff_extension`, `vel_eq_velocity`.
