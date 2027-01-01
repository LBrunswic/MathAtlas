import Lorentz.MetricCone.Pair
import Lorentz.MetricCone.Lipschitz
import Lorentz.MetricCone.Bubble
import Lorentz.MetricCone.Spiral
import Lorentz.MetricCone.Collapse

/-!
# A Lorentzian metric as a cone field, and the two causal relations

Programme target `T-cone-metric-instance` (`programme/roadmap.toml`; DEC-343; it bears on OQ-180, which it does not rule). **No label is marked.**
Sources: P. Bernard, S. Suhr, arXiv 1512.08410 (the causality of a cone field, `Causal.Cone`); P. T. Chruściel, J. D. E. Grant, arXiv 1111.0400 (the
bubbling metric).

For a time-oriented continuous Lorentzian metric, `C = τ.causality` is the causality of the package, by piecewise C¹ curves, and
`D = τ.coneCausality` that of the cones: `≤` by one locally Lipschitz curve with future causal or zero velocity almost everywhere.

| file | what |
|---|---|
| `MetricCone.Pair` | the cone pair; `C` and `D` have the same `≪`; `≤` of `C` is in that of `D`; `D` is locally closed; restriction; two metrics |
| `MetricCone.Lipschitz` | locally Lipschitz metrics: push-up, plainness and `K^± = I^±` for `D`; `C = D` iff `≤` of `C` is locally closed; C² metrics: `C = D` |
| `MetricCone.Bubble` | the bubbling metric, Hölder of exponent `0 < a < 1`: `C = D` |
| `MetricCone.Spiral` | a continuous metric on `ℝ³` with `C ≠ D`, for which the `≤` of `C` is not locally closed |
| `MetricCone.Collapse` | for `D`: push-up is the conjunction of two collapses; locally Lipschitz, or Osgood's condition: the openings of `≤`, `K^±` and `≪` are one relation |

## Is `C = D`?

| metric | `C = D` | where |
|---|---|---|
| C², on a Hausdorff C³ manifold of finite dimension | yes, on every open set | `causality_eq_coneCausality` |
| locally Lipschitz | if and only if the `≤` of `C` is locally closed on arbitrarily small open sets; same closure of `≤_U` in any case | `causality_eq_coneCausality_iff` |
| the bubbling metric, Hölder and not Lipschitz, dimension 2 | yes, on every open set | `CausalBubble.causality_eq_coneCausality` |
| continuous, dimension 3 | **no** in general | `Spiral.spiral_causality_ne` |

## Hypothesis checklist

| Bernard–Suhr, p. 4 | here |
|---|---|
| « continuous Lorentzian metric », time-oriented | ✓ carried |
| smooth manifold, complete Riemannian metric | ⚠ weakened: a C¹ manifold |
| finite dimension | ⚠ asked only where a limit of curves or a Lipschitz model is used; completeness of the model space for `≪` |

## SCOPE (disclosed)

* **Locally Lipschitz and not C²: `C = D` is not decided here**, in any dimension. What is missing: a locally Lipschitz causal curve without
  a pair of points in the relation `≪` has a C¹ parametrisation whose velocity is nowhere zero. For a C² metric this is replaced by the
  convex neighbourhoods. By hand, for a locally Lipschitz metric, `C = D` follows from C. Lange, A. Lytchak, C. Sämann, arXiv 2009.08834,
  Proposition 7.2 (a maximal curve is C¹ in the Euclidean arc length) and the existence of maximal curves in small open sets; their
  Proposition 1.3 is the same for Hölder metrics. Nothing here rests on it.
* **The arcs of `C` have a causal velocity at every point, so nowhere zero**, one-sided at the ends of each arc. The spiral of
  `MetricCone.Spiral` has a C¹ parametrisation with velocity zero at the axis, `s ↦ (s³, c(s³))` (by hand): with such curves allowed the
  example would not separate the two `≤`.
* Hölder metrics other than the bubbling one are not treated. The metric of `MetricCone.Spiral` is not Hölder at the axis (by hand).
* `Lorentz.IsLocallyClosedLE` asks one open set about each point, however large; `IsLocallyClosedLEBasis` asks arbitrarily small ones and is what
  the criterion needs. `D` has the second for every continuous metric.
* The `≪` of both is by C¹ timelike curves. The locally Lipschitz timelike curves of Chruściel and Grant are not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
