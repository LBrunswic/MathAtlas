---
id: 0422
title: "An example with two kinds of singular points: a branched cover, not a gluing"
kind: technique
created: 2026-12-28
---
`Causal.Remarks.SingularTwoLines`, `Causal.FiniteProperMap` (`theo:CBG`, unmarked).

**Idea.** To have a massive line beside another singular line, take the double cover of the model branched along a timelike geodesic of
its regular part: angle `4π` there, the other line untouched, with two copies. No overlap to choose, no edge.

**Define it by an equation**, `{(p, w) | w² = ζ(p)}`, with `ζ` continuous, equal to the flat coordinate near the geodesic and without
another zero.
- Hausdorff and second countable are free.
- The chart into `E_{4π}` is `(p, w) ↦ (t, w|w|)`; its inverse halves the angle by `u/√|u|`.
- `ζ` through `θ = π`: use `arccos (cos θ)²` and `arcsin (sin θ)`, continuous on the circle.
- `ζ ≠ 0` on the other singular line, so the cover is trivial around it.

**Connected.** A square root with non-negative real part is continuous on a closed half-plane: four images of convex sets through
one branch point.

**Global hyperbolicity** passes to the source of a finite proper order-preserving map (`Causality.GloballyHyperbolic.of_finite_proper`):
no time function. A causal loop is in a finite fibre, so constant; intervals are closed by local closedness (`NestedClosed`).

**Transitions.** `isAEChart_of_charts` asks for one pair of charts at each point.

**Pitfall.** `MassAModel (some κ)` reduces to `Massive κ` before instance search: add the local instances `E0GX.singularGX`,
`EAlphaGX.singularGX`.

**Limit.** Covers of `E₀` give angles that are multiples of `2π`, so above `2π`: a negative mass for a physicist. Say it when citing.
