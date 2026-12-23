import Lorentz.ConvexCausality.Examples

/-!
# The causality of a convex neighbourhood

For a time-oriented C² Lorentzian metric on a Hausdorff C³ manifold of finite dimension, and an open `V` that
is convex for the geodesics (`Metric.IsConvexNormal g m V w`), the causality of `V` is read off the initial
velocity `w x y` of the geodesic from `x` to `y` (O'Neill Ch. 14,
Lemma 2; the hub has no copy of the book, the number is from memory).
Programme target `T-lor-exp-convex`. No label.

* Used from lean-causal, `Causal.StrongCausalityCriteria`: a causal causality with a closed `≤` is strongly causal,
  and its inextensible curves are eventually outside every compact set.
* `ConvexCausality.Relations`: `≪_V` and `≤_V` by `w`; `≤_V` closed in `V × V`; the spacetime `V` causal,
  strongly causal, without causal end point; short geodesics as timelike arcs, continuous in their ends; the
  hypotheses of T-abs-inextensible-nested-local; a C² metric is locally strongly causal.
* `ConvexCausality.Lens`, `ConvexCausality.GloballyHyperbolic`: every point has a basis of relatively compact
  neighbourhoods that are convex with one `w` and globally hyperbolic, `Metric.exists_lens_basis`,
  `Metric.exists_isConvexNormal_globallyHyperbolic`.
* `ConvexCausality.Examples`: Minkowski space, a disc that is convex and not globally hyperbolic,
  `e^{2x} (-dt² + dx²)`, the curved metric `e^{2x²} (-dt² + dx²)`.

## SCOPE (disclosed)

* The time separation is in `Lorentz.TimeSeparation`; the null geodesics are in `Lorentz.NullGeodesic`.
* Nothing is said of the causal convexity of `V` in `M`, which needs `M` strongly causal.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
