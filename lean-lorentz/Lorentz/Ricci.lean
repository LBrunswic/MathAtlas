import Lorentz.Ricci.Curvature
import Lorentz.Ricci.Tensor
import Lorentz.Ricci.Class
import Lorentz.Ricci.Examples
import Lorentz.Ricci.Kasner
import Lorentz.Ricci.Vacuum

/-!
# The Ricci tensor and the class of the Ricci-flat metrics

Target T-lor-ricci (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

| module | what |
|---|---|
| `Ricci/Curvature` | the curvature of a Christoffel map on a normed space, its naturality and symmetries; the Ricci contraction |
| `Ricci/Tensor` | `Metric.riemann`, `Metric.ricci` on `T_x M`; independence of the chart; naturality under C² isometric maps |
| `Ricci/Class` | `IsRicciFlat`, a class of metrics; it is an `IsLocalClass` and passes to open subsets |
| `Ricci/Examples` | Minkowski space and the flat metrics are Ricci-flat; `e^{x²} (-dt² + dx²)` is not |
| `Ricci/Kasner` | Kasner's metrics in dimension 4: the Ricci tensor for all exponents; one that is Ricci-flat and not flat |
| `Ricci/Vacuum` | the common extension and the maximal development of `Lorentz/VacuumGeometry` for `Ric = 0`; local uniqueness is a hypothesis, proved in `Lorentz/VacuumUniqueness/Local.lean` |

Conventions: `R(u, v)w = ∇_u∇_v w - ∇_v∇_u w - ∇_[u,v] w`, `Ric(v, w) = tr (u ↦ R(u, v)w)`, signature `(-, +, …, +)`; those of
Misner–Thorne–Wheeler, from memory.

## Hypothesis checklist

| target | here |
|---|---|
| C² metric, C³ manifold, finite dimension | carried or weakened; see the table of each module |

## SCOPE (disclosed)

That the class of the Ricci-flat metrics has local uniqueness (Choquet-Bruhat 1952) is not here: `vacuumLocalUniqueness`,
`Lorentz/VacuumUniqueness/Local.lean`. Schwarzschild's metric is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
