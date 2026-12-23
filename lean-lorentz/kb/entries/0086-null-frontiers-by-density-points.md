---
id: 0086
title: "Null frontiers by density points, and a finite measure of the class of Lebesgue on a manifold"
kind: pattern
created: 2026-12-23
---
- `Lorentz.measure_eq_zero_of_ball_disjoint`: a measurable set is null if at each of its points a ball of a fixed cone misses it at every small scale (`Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet`). No Lipschitz graph is needed. For the frontier of an open past set the ball comes from the cone of a near-Minkowskian chart (`volume_frontier_past_future`), for a continuous metric.
- A finite measure with the null sets of countably many charts: `Measure.sum` of the images of Lebesgue, then `Measure.toFinite`; `toFinite_apply_eq_zero_iff` and `Measure.sum_apply_eq_zero` bring each question to one chart. No weights.
- For ETT's admissible measures use `Lorentz.admissiblePast_of_frontier` (any causality): condition 3 needs distinct pasts, not `J⁻(p)` closed.
- Null boundaries `∂I^±(p)` for the points `p` do not give null boundaries `∂I^±(A)` for the sets `A` (`exists_not_admissible_of_points`): add a measure carried by a slice.
- Strong causality gives distinct pasts and futures by `Causal.Causality.Iminus_injOn_Zminus` and `Iplus_injOn_Zplus` of lean-causal.
