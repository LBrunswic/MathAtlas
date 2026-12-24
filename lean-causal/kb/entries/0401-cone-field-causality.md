---
id: 0401
title: "Cone field causality: the pair, its curves, how to identify it, and the point without open cone"
kind: pattern
created: 2026-12-24
---
`Causal.Cone` (DEC-343; Bernard–Suhr, arXiv 1512.08410). A `ConePair` is an open cone field inside a closed one, on a `C¹` manifold, with
no metric. Every pair has a `Causality`, `ConePair.causality`: `≤_U` is **one** locally Lipschitz curve (`IsLipCurve C.withZero`), `≪_U` a
chain of `C¹` arcs (`IsTimeArc`). It is causally arc-connected. Push-up is not automatic (`slopePair_one_two_not_pushUp`).

**To identify the causality of a pair**, compare on a basis of open sets: `constPair_causality_eq` on a normed space (convex opens),
`ConePair.pullback_causality` along a `C¹` local diffeomorphism, `ConePair.onOpen_causality` on an open subset. Wider cones give wider
relations: `ConePair.Le.leNested`, `.ltNested`.

**The hull reads the neighbouring points.** `ClosedConeField.hull S` at `x` contains the limits of vectors of `S` at points near `x`. That is how a
cone appears on a singular line where `S` has none.

**Limits.** `IsLipCurve.of_tendsto_const`: `c n s → γ t` as `(n, s) → (∞, t)`, and `γ` locally Lipschitz. The curves may be in `V` and the
limit in a larger `U`: this is the form of `LocalLimitsLe`. For equi-Lipschitz curves, `of_tendsto_of_equiLipschitz`. To make the causal curves
near a regular point equi-Lipschitz, take a form `p ≥ δ‖·‖` on the cones and the parameter `t ↦ p(γ t) + ε t`: it is strictly increasing and
bi-Lipschitz, so nothing has to be collapsed where the curve is at rest.

**A point with an empty open cone has empty `I^±`** (`ConePair.not_lt_of_coneAt_eq_empty_left`). A BTZ line needs another `≪`: an open
question to the author; the two candidates are `Causal.InteriorChronology` and `CausalScaffold.ConeStart`. In a causally arc-connected causality with
push-up and chronal futures at every point, `≪_U` is the interior of `≤_U` in `M × M` (`Causality.lt_iff_mem_interior_le`); `y ∈ Int J⁺(x)` is not the
same (`E₀`).

**Pitfall.** Give a tangent vector the type of the model space, `(p.2 : V) ∈ K`: order and norm instances are not found on `TangentSpace`.
