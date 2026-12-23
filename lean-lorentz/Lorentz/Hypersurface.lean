import Lorentz.Hypersurface.Linear
import Lorentz.Hypersurface.Basic
import Lorentz.Hypersurface.LevelSet
import Lorentz.Hypersurface.Rigid
import Lorentz.Hypersurface.Cauchy
import Lorentz.Hypersurface.TimelikeCauchy
import Lorentz.Hypersurface.TimeLevel
import Lorentz.Hypersurface.LocallyAcausal
import Lorentz.Hypersurface.Examples

/-!
# Spacelike hypersurfaces of Lorentzian manifolds

Target T-lor-hypersurfaces (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). The label
`mghdcor:welldefined` is marked in `Hypersurface.TimelikeCauchy`.

* `Hypersurface.Linear`: the future unit normal of a spacelike hyperplane; linear isometries that agree on
  one are equal.
* `Hypersurface.Basic`: `Metric.IsSpacelikeHypersurface`, the induced Riemannian metric and its distance, the
  future unit normal field.
* `Hypersurface.LevelSet`: the C^m manifold structure of a regular level set; with a timelike gradient it is
  a spacelike hypersurface; acausality.
* `Hypersurface.Rigid`: two morphisms that agree on a spacelike hypersurface agree to first order there, hence
  on a connected open set.
* `Hypersurface.Cauchy`: the first-order step along a set without timelike tangent.
* `Hypersurface.TimelikeCauchy`: Sbierski's Cor 3.2, for any Cauchy surface.
* `Hypersurface.TimeLevel`: the level sets of the time separation.
* `Hypersurface.LocallyAcausal`: a spacelike hypersurface is locally a level set, and locally acausal.
* `Hypersurface.Examples`: the slices, flat, boosted and hyperbolic, of Minkowski space, and a Cauchy surface that is
  not smooth.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
