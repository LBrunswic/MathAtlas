import Lorentz.VacuumReduced.Frame
import Lorentz.VacuumReduced.Equations
import Lorentz.VacuumReduced.Data
import Lorentz.VacuumReduced.Uniqueness
import Lorentz.VacuumReduced.Gaussian
import Lorentz.VacuumReduced.NormalCoordinates
import Lorentz.VacuumReduced.Examples

/-!
# The vacuum equation in a parallel frame along the normal geodesics of a spacelike hypersurface

Target T-loc-vacuum-reduced-system (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked. For
T-loc-vacuum-local-uniqueness, the uniqueness half of Sbierski 1309.7591, Theorem 2.6.

* `Frame`: the frame `A` parallel along `∂_t`: existence, regularity, invertibility; `ω(∂_t) = 0`; the transport equation of `A`.
* `Equations`: the second structure equation in a frame, the transport equation of `ω`; metrics `-dt² + h(t, y)`, the Gram matrix of the frame.
* `Data`: `(A, ω, 𝓡)` at `t = 0` is determined by `h` and `∂_t h`, with `Ric = 0`.
* `Uniqueness`: **`reduced_system`**; **`IsGaussianForm.eventuallyEq_of_slice`**: two Ricci-flat metrics `-dt² + h(t, y)` with the same first jet at `t = 0` near
  `(0, y₀)` are equal near `(0, y₀)`.
* `Gaussian`, `NormalCoordinates`: a metric is `-dt² + h(t, y)` in Gaussian coordinates for `t ≠ 0` too; **`pullField_normalExpIn_eventuallyEq`**: two smooth
  Ricci-flat metrics with the same `(ḡ, k̄)` are equal in the coordinates of their normal exponential maps.
* `Examples`: Kasner's metric in proper time.

## SCOPE (disclosed)

* Uniqueness only, near one point; no existence theorem, no domain of dependence, no cosmological constant.
* The isometry between open sets of the two manifolds, and `VacuumLocalUniqueness`, are in `Lorentz/VacuumUniqueness/Local.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
