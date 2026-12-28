---
id: 0109
title: "A smooth product structure from a time function: glue the field in the open cones, complete it with a proper function"
kind: pattern
created: 2026-12-28
---
- `T` smooth with `dT > 0` on an open cone field `Ω`, nowhere empty: `{v ∈ Ω, dT(v) = 1}` is convex, so `exists_contMDiffSection_forall_mem_convex_of_local` gives a smooth `V` in it; the local section is `FiberBundle.extend`, divided by `dT` (`exists_unit_field`). No metric and no gradient, and the lines are timelike by construction.
- Complete without a Riemannian metric: if `T` is steep for a proper `ρ` on a closed field that contains `Ω`, then `|dρ(V)| ≤ 1`, so in a finite time a line stays in a compact set; a cluster point and a flow chart there prolong it (`IsMaximalFlow.eq_univ_of_proper`).
- The product: the flow is smooth in both variables since `V` has no zero (`IsMaximalFlow.contMDiffAt`), and `x ↦ (T x, Φ(-T x, x))` is the diffeomorphism onto `ℝ × T⁻¹(0)` (`exists_diffeomorph_of_flow`). The level is `Lorentz.RegularLevel`; a map into it is smooth if it is so into `M` (`RegularLevel.contMDiff_of_val`).
- Closed cones with an empty interior: take `Ω` inside a hyperbolic enlargement; any prescribed enlargement works, by intersection. The lines cannot be asked in the closed cones: a closed cone field is only upper semicontinuous and may contain no continuous vector field, as with two rays on the two sides of a line (`forkField`).
- A product with a steep first component is hyperbolic again (`IsConeSplitting.isHyperbolic`): state both ways, it costs nothing.
- lean-causal has the same two steps for a field given with its integral curves and a level of a function in slice charts (`T-loc-singular-smooth-splitting`, `Causal.SmoothSplit`); this package has them for `IsMaximalFlow` and `RegularLevel`. Do not write a third.
- Lean: for smoothness on `X = ℝ × N`, give `ChartedSpace (ℝ × K) (ℝ × N)` by `letI := prodChartedSpace …`, after rewriting with `modelWithCornersSelf_prod`. With terms in a `TangentSpace`, `simp` may refuse for reasons of transparency: use `rw`, `exact` or a type ascription.
