---
id: 0105
title: "A distance made large by a change of time: no geodesic of the fibre, no regularity of the scale factor"
kind: pattern
created: 2026-12-24
---
- To bound `lorentzDist` from below along a curve `(t, σ)` of `-dt² + a² h`, keep the curve in the fibre and change the time only: `(F(t), σ)`. The fibre plays no role (`delay_facts`), so the three FLRW fibres are one proof.
- Gain first: `≪` is open, so `x ≪ (t₁ - δ, σ(s₁))` (`exists_forall_le_lorentzDist`). Then spend the gain: with speed `1 - u` in the conformal time, the cost is `∫ u/a dt` and the length at least `∫ √u dt`. With `u = l a²/(1 + a²)` the length is of the order of `√(∫ a/√(1 + a²))`.
- `lorentzDist` with `k = ∞` wants smooth curves. A change of time that solves an equation in `a` is only as smooth as `a` allows: solve it for a smooth `A` a little below `a`; the inequalities are strict and have room (`exists_delay`).
- `IsPiecewiseTimelike.map_of_cones_at`: a map that keeps the cones at the points of one curve is enough; elsewhere it may be arbitrary (`posTime`).
- `t` unbounded along a curve without a future end point: `exists_lt_time_of_not_isFutureEnd`, for a fibre with `IsBoundedEmbedding`, by `exists_limit_of_cone` run backwards. No Cauchy surface, and `a` only continuous.
- `flrw_futureBoundary_eq_empty` joins it to `not_extends_of_tendsto_lorentzDist` and future one-connectedness. The criterion itself does not ask that the curve has no future end point; for a boundary point it is a consequence.
