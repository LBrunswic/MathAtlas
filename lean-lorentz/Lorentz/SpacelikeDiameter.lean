import Lorentz.SpacelikeDiameter.Field
import Lorentz.SpacelikeDiameter.Hypersurface
import Lorentz.SpacelikeDiameter.Length
import Lorentz.SpacelikeDiameter.Definition
import Lorentz.SpacelikeDiameter.Theorem
import Lorentz.SpacelikeDiameter.Examples
import Lorentz.SpacelikeDiameter.Spiral

/-!
# The spacelike diameter (Sbierski, arXiv 1507.00601, Definitions 5.1 and 5.2, Theorem 5.3)

Programme target T-loc-spacelike-diameter-finite (`programme/roadmap.toml`; layer 3, model C0). Marked: Definition 5.2 in
`SpacelikeDiameter.Definition`; Theorem 5.3 and its twin of the introduction in `SpacelikeDiameter.Theorem`. Definition 5.1 is not marked: OQ-114.

* `SpacelikeDiameter.Field`: the maximal integral curves of a vector field on a manifold; an inextendible timelike curve through every point, for a
  continuous metric.
* `SpacelikeDiameter.Hypersurface`: the Cauchy hypersurfaces of Definition 2.12 are achronal, have no timelike tangent vector, are locally graphs over the
  charts with `∂/∂x₀` timelike, and are connected when the spacetime is.
* `SpacelikeDiameter.Length`: lengths, distances and diameters for a degenerate metric; Step 1 of the proof of Theorem 5.3.
* `SpacelikeDiameter.Definition`: Definitions 5.1 and 5.2, for a continuous metric.
* `SpacelikeDiameter.Theorem`: Theorem 5.3, `sbierski_theorem_5_3`.
* `SpacelikeDiameter.Examples`: Minkowski space, infinite; the development of a ball, finite; a degenerate induced metric.
* `SpacelikeDiameter.Spiral`: why `diam_e(B)` is taken by the curves in `B`: with `sup ‖x - y‖` in its place the bound of Theorem 5.3 would not hold.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
