---
id: 0404
title: "The closure criterion along a closed set: `≤` is the limit of the regular relations, `≪` comes by push-up"
kind: pattern
created: 2026-12-24
---
`Causal.SingularClosure`, `.Chronology` (layer 1); `Causal.Remarks.SingularClosure` (`E_{≥0}`-manifolds, Misner). `Causality.IsClosureAlong`: near each point of a closed `S`, for a basis of open `U`, `a ≤_U b` iff `(a, b)`
is in the closure, in `U × U`, of the `≤` of `U ∖ S`.

**Two halves.** Relations are limits of regular ones (density); limits are relations (closedness). Uniqueness of `≤` uses the density of one causality and the closedness of the other, then gluing; the two bases need not agree.
Density contains « `M ∖ S` is dense » (apply it to `x ≤ x`).

**`≪` is not read from the closure** (`hollow`: the same `≤`, no `≪` at `S`). With causal arc-connectedness and push-up, `x ≪_U y` iff `x ≤_U a ≪ b ≤_U y` with `a ≪ b` in `U ∖ S` (`lt_iff_through_away`): between `x` and
`y` there is a regular point, and the end of a chronal curve to it is regular. Prefer it to « `≪` is the interior of `≤` », which needs chronal futures, false for the time reversal of `E₀`.

**Density.** Do not approximate the curve. If `x ≤ y`, take `y' ≫ y` near `y`; `x` is in the open set `I⁻(y')`, so a regular `x'` near `x` is `≪ y'`. Then join two chronally related regular points off `S`
(`AvoidsChronally`): check it in a strongly causal model at the top level, carry it by charts, and move the intermediate points of a chain off `S` (`AvoidsChronally.le_away`). On a cone: either the time allows the way through
the apex with something to spare, and one turns near the apex in the spare time, or the geodesic does not meet the apex. If nothing off `S` is before `S`, avoidance is free.

**Existence** can fail: limits need not be transitive when `S` separates (`timelikeLine_no_closure`).

**Closure and tarentin are independent**: the Misner cone has the first only, `Misner.slideCausality` the second only.

**Pitfall.** `MassAModel none` does not find its `SingularGXStructure` instance; name the parameter (`def oBTZ := none`).
