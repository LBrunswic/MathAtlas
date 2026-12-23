import Lorentz.BornInfeldGHDs.PastSets
import Lorentz.BornInfeldGHDs.Development
import Lorentz.BornInfeldGHDs.Regions
import Lorentz.BornInfeldGHDs.Theorems
import Lorentz.BornInfeldGHDs.Etale

/-!
# Two globally hyperbolic developments of the same data for the Born–Infeld equation

Programme target T-loc-born-infeld-ghds (`programme/roadmap.toml`; layer 3, model `quasilinear`): Eperon–Reall–Sbierski 1802.03020, Theorem 3.45 and the remark on
smoothness after it (`papers/ers-predictability/legacy/orig/ghd_02_19.tex:560–730`).

* `PastSets`: an open past set of Minkowski space that contains a Cauchy surface of the whole space is globally hyperbolic with this Cauchy surface.
* `Development`: regions of the plane `(ρ, σ)` that give globally hyperbolic developments; two regions give developments of the same data.
* `Regions`: the regions `V_a` and `V_b` of the paper, Steps 1 to 4 of its proof, for a class of profiles that contains `a e^{-x²}`, `a > 1`.
* `Theorems`: the theorem and the remark; `curve_nested` for the developments; the overlap is not connected.
* `Etale`: the two developments glued, by `Causal.ers_theorem_3_45_etale`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
