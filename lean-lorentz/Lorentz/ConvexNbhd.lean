import Lorentz.ConvexNbhd.Examples

/-!
# Convex neighbourhoods (Whitehead's theorem)

For a C² Lorentzian metric on a C³ manifold, every point has arbitrarily small open neighbourhoods `V`
such that two points `x, y` of `V` are joined by exactly one geodesic over `[0, 1]` that stays in `V`; its
initial velocity `w x y` is C^m in `(x, y)` for a C^n metric, `m + 1 ≤ n`; and `V` is in a normal
neighbourhood of each of its points (O'Neill, *Semi-Riemannian Geometry*, Ch. 5, Prop. 7).

* `ConvexNbhd.Chart`: the convexity of `t ↦ ‖L (c t - p)‖²` along the geodesics `c` of a small ball, and
  the theorem in a chart, `Metric.exists_uniform_convex_ball`.
* `ConvexNbhd.Manifold`: the predicate `Metric.IsConvexNormal g m V w`, its consequences, and the theorem
  on `M`: `Metric.exists_isConvexNormal_chartBall`, `Metric.exists_isConvexNormal`; without the Hausdorff
  axiom, `Metric.exists_chartBall_existsUnique_geodesic`.
* `ConvexNbhd.Examples`: Minkowski space, where every convex open set is convex for the geodesics, and
  `e^{2x} (-dt² + dx²)`, where the whole space is and the half-plane `{x < 0}` is not.

## SCOPE (disclosed)

* No positivity of the metric is used: the convexity is that of a Hilbert norm of the chart, not of a
  distance of `g`. The causality of `V` is in `Lorentz.ConvexCausality`.
* No uniformity over a compact set, and no countable cover by convex sets, is stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
