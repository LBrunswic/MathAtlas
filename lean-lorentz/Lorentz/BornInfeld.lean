import Lorentz.BornInfeld.Hodograph
import Lorentz.BornInfeld.Solution
import Lorentz.BornInfeld.Examples

/-!
# The Born–Infeld scalar in 1+1 dimensions: ERS 1802.03020, Section 3.5

Programme target T-loc-born-infeld-solution (`programme/roadmap.toml`; layer 3, model `quasilinear`). The marks are in `Hodograph` and `Solution`.

* `Hodograph`: the map `Ψ` (3.18), its Jacobian (3.24); Lemmas 3.23, 3.32; `Ψ` is a diffeomorphism of `ℝ²` when `Φ₁'² Φ₂'² < 1`.
* `Solution`: the equation (3.7) as an equation of the package, subluminal for `c = 1`, superluminal for `c = -1`; Theorem 3.22, Lemmas 3.25, 3.27,
  Theorem 3.35.
* `Examples`: an instance of each statement, for `c = 1` and `c = -1` where `c` occurs; the condition of Lemma 3.23 is not sufficient.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
