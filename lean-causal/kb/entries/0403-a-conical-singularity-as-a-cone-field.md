---
id: 0403
title: "A conical singularity as a closed cone field: the hull in a chart, the order without the velocity on the line, and what depends on the smooth structure"
kind: pattern
created: 2026-12-24
---
`Causal.Cone.Chart`, `Causal.Remarks.SingularCone` (`hull_isRegular`, `hull_le_iff`, `massivePair_causality`).

**The hull is local** (`hull_iff_of_matches`): a `C¹` chart with a `C¹` inverse, and vectors which correspond over its source. The reason: a cone field read in a chart
and full outside its source is a closed cone field (`ClosedConeField.pullChart`).

**One closed condition for all points.** Write the cones as `‖A_z v‖ ≤ dt ‖z‖`, `A_z` linear in `v`, together with the slope of the hull. At `z = 0` the first is void, so closedness
and convexity cost nothing (`modelField`). To identify the hull show that each vector on the line is causal in one direction (`exists_direction`).

**The order, without the velocity on the singular set.** Take the first and the last parameter on the line. Before and after, use the flat charts and the closedness of
`J^±(x)`; between them use only a time function (`le_top_of_isLipCurve`). This gives `γ s ≤ γ t` in the whole model; strong causality then makes `γ` a causal curve of every open set
that contains it (`Causality.causalCurveOn_of_le_top`). For the converse replace a causal curve near the line, in a ball of the coordinates, by two segments and a piece of the line.

**An open cone on a line of angle `κ`** is `|w| < min(1, 2π/κ) dt`: a timelike arc slows down before it reaches the line (`coneLt_line`).

**What depends on the smooth structure.** The tangent space on the line, hence the hull there. In cylindrical coordinates `E_κ` and `E₀` have a regular hull and the Misner cone a full
one. By hand, in `(t + r, z)` the hull on the line of `E_κ` is full, and in `(x + 2T, z)` that of the Misner cone is regular, but its curves run along the line (`Misner.slideCausality`). So always
name the coordinates.

**Pitfalls.** With `none` given, `modelOpen none` unfolds and `isDefEq` times out: define the field for every `o` first. `g • v` on `Minkowski 2` may need
`synthInstance.maxHeartbeats 200000`.
