---
id: 0103
title: "To extend a spacetime: a smooth embedding built on a smooth scale factor, one curve, and coefficients as functions of the time"
kind: pattern
created: 2026-12-24
---
- An extension (`IsExtensionOfClass`) is a smooth embedding. Coordinates that integrate `a` are only of class C^{l+1} for `a` of class C^l. Do not ask `a` smooth: build the coordinates on a smooth `b` near `a` (`exists_smooth_near`), with an error as small as one wants near the boundary. The metric has then an additional term that tends to `0`.
- This is not a gap in the papers. Sbierski's manifolds are smooth by convention, and Remark 2.2 of 2007.12049 changes the smooth structure of the extension so that a C¹ isometric embedding becomes smooth. That theorem is not in Lean here. Look for such a convention before reporting a regularity.
- `not_isPastCkInextendible_of_curve`: give a smooth injective isometric map and one smooth timelike curve over `[-1, 0]` that leaves the image at `0`, run towards the past. The embedding, the frontier and the lift are proved in it. No time orientation of the extension is needed.
- A coefficient `F(t)` with a limit at the boundary, as a continuous function of the coordinate across the boundary: `exists_profile`, `exists_line_profile`.
- `a(t) exp ∫_t^1 dt'/a = a/ρ`, `ρ` the radius in the light cone (`growth_eq`). For `K = -1` and `a` smooth the metric is `(a/ρ)² m` in the cone, so a limit `c ∈ ]0, ∞[` gives the extension by `c² m`.
- When the radius is bounded above, take for the extension an open set of the vector space without the points of the cone of too large a norm (`radiusSet`): the image need not be the whole cone.
