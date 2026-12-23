import Lorentz.BornInfeldCausal.Conformal
import Lorentz.BornInfeldCausal.StablyCausal
import Lorentz.BornInfeldCausal.MinkowskiLevels
import Lorentz.BornInfeldCausal.Solution
import Lorentz.BornInfeldCausal.Theorems
import Lorentz.BornInfeldCausal.Examples

/-!
# The Born–Infeld scalar in 1+1 dimensions, its causality: ERS 1802.03020, Lemmas 3.29, 3.31, 3.39

Programme target T-loc-born-infeld-causal (`programme/roadmap.toml`; layer 3, model `quasilinear`). The marks are in `Theorems`.

* `Conformal`: conformal metrics have the same causal relations and the same inextendible timelike curves; conformal diffeomorphisms.
* `StablyCausal`: stably causal metrics; a metric with a global time function is stably causal.
* `MinkowskiLevels`: level sets that are Cauchy surfaces of Minkowski space.
* `Solution`: the spacetimes `(U, g)` and `(V, m̂)`, `Ψ` between them, the time orientation, the fields `∂/∂ρ`, `∂/∂σ`.
* `Theorems`: Lemmas 3.29, 3.31, 3.39.
* `Examples`: an instance of each, for `c = 1` and `c = -1`, and a solution that is not globally hyperbolic.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
