import Lorentz.QuasilinearExistence.Patching
import Lorentz.QuasilinearExistence.Orientation
import Lorentz.QuasilinearExistence.Theorems
import Lorentz.QuasilinearExistence.WaveLine

/-!
# ERS, Theorem 4.75: existence of a globally hyperbolic development from local existence

Programme target T-loc-quasilinear-existence (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**

* `QuasilinearExistence.Patching`: local solutions of the data patch to a GHD, when the metrics `g(u, du)` are time-orientable.
* `QuasilinearExistence.Orientation`: they are, for `g` Lorentz metric valued; a solution whose metric is not, for a `g` that is Lorentzian along it only.
* `QuasilinearExistence.Theorems`: the named hypothesis `LocalExistence g F`; Theorem 4.75; Theorems 4.79 and 4.80 with it.
* `QuasilinearExistence.WaveLine`: `LocalExistence` proved for the wave equation in the plane, so the three theorems with no hypothesis added there.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
