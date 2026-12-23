import Lorentz.ExtendIsometry.Geodesics
import Lorentz.ExtendIsometry.Local
import Lorentz.ExtendIsometry.Jets
import Lorentz.ExtendIsometry.Global
import Lorentz.ExtendIsometry.TimelikeCurves
import Lorentz.ExtendIsometry.MaximalGeodesic
import Lorentz.ExtendIsometry.TimelikeCauchy
import Lorentz.ExtendIsometry.Main
import Lorentz.ExtendIsometry.Examples

/-!
# The isometry of a common development extends to the corresponding boundary points

Target T-loc-vacuum-rigid-germ (`programme/roadmap.toml`): Sbierski 1309.7591, Lemma 3.8.

* `ExtendIsometry.Geodesics`: maps isometric on an open set, geodesics and `exp`.
* `ExtendIsometry.Local`: the extension `exp ∘ dψ ∘ exp⁻¹` at one point.
* `ExtendIsometry.Jets`: the derivatives of the pulled-back metric on `closure U`.
* `ExtendIsometry.Global`: the extension to `U ∪ C`, for a causally convex `U`.
* `ExtendIsometry.TimelikeCurves`: inextendible timelike curves and their Cauchy surfaces.
* `ExtendIsometry.MaximalGeodesic`: maximal geodesics have no end point.
* `ExtendIsometry.TimelikeCauchy`: a common Cauchy surface gives causal convexity.
* `ExtendIsometry.Main`: the setting and the lemma, with its label.
* `ExtendIsometry.Examples`: a half-plane of Minkowski space and a boost.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
