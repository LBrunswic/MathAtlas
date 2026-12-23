import Lorentz.SecondFundamentalForm.Calculus
import Lorentz.SecondFundamentalForm.Basic
import Lorentz.SecondFundamentalForm.Natural
import Lorentz.SecondFundamentalForm.NormalExp
import Lorentz.SecondFundamentalForm.Converse
import Lorentz.SecondFundamentalForm.Uniqueness
import Lorentz.SecondFundamentalForm.Examples

/-!
# The second fundamental form of a spacelike hypersurface

Target T-lor-second-fundamental-form (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* `SecondFundamentalForm.Calculus`: the covariant second derivative of a map, in coordinates; first jets of pull-backs.
* `SecondFundamentalForm.Basic`: `k(v, w) = g(∇_v N, dι w)`, `N` the future unit normal; symmetric, the same in all charts, smooth.
* `SecondFundamentalForm.Natural`: `(ḡ, k̄)` is determined by the first jet of the metric; kept by isometries.
* `SecondFundamentalForm.NormalExp`: the normal exponential map, Gaussian normal coordinates near the whole hypersurface.
* `SecondFundamentalForm.Converse`: two metrics with the same `(ḡ, k̄)` have the same first jet, after a diffeomorphism fixing the
  hypersurface.
* `SecondFundamentalForm.Uniqueness`: `LocalUniqueness` is equivalent to its form on the data `(ḡ, k̄)`.
* `SecondFundamentalForm.Examples`: the slices and the hyperboloid of Minkowski space.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
