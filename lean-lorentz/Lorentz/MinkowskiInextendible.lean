import Lorentz.MinkowskiInextendible.Curves
import Lorentz.MinkowskiInextendible.General
import Lorentz.MinkowskiInextendible.Theorem
import Lorentz.MinkowskiInextendible.OneStartingPoint
import Lorentz.MinkowskiInextendible.Coordinates

/-!
# Minkowski space is C⁰-inextendible (Sbierski 1507.00601, Theorem 3.1)

Target T-loc-minkowski-c0-inextendible (`programme/roadmap.toml`; layer 3, model C0). Marked: `schwthm:MinkInex`, Theorem 3.1, in `Coordinates`.
The parts:

* `Curves`: timelike curves of a Lorentzian manifold without a time orientation: smaller intervals, affine changes of time, `ι⁻¹ ∘ γ̃` for an isometric embedding
  `ι`; the timelike curve that leaves `ι(M)`, read in `M`, is future inextendible;
* `General`: the confinement of a timelike homotopy in a near-Minkowskian chart; if `(M, g)` is future one-connected and `ι ∘ γ` extends to `[-1, 0]` as a
  timelike curve, then `d(γ(r), γ(s)) ≤ C (s - r)` near the end; so if `d(γ(r), γ(s)) → ∞` for every `r`, `ι ∘ γ` does not extend. No time orientation of `M̃`;
* `Theorem`: Theorem 3.1 on `ℝ × F` and `ℝ × ℝ^d`; C^k-inextendible for `k = 0, 1, …, ∞`; no extension in any universe;
* `OneStartingPoint`: the general form with one starting point `r` is false;
* `Coordinates`: Theorem 3.1 on `ℝ^{d+1}` with `m_{μν} = diag(-1, 1, …, 1)`.

## SCOPE (disclosed)

* Theorem 4.10 of the paper, on the Schwarzschild exterior, is in `Lorentz.ExteriorInextendible`. Theorem 4.11, on the interior, is in `Lorentz.InteriorInextendible`, and Theorem 4.9, on the maximal spacetime, in `Lorentz.MaximalInextendible`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
