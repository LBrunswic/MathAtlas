import Lorentz.QuasilinearLocal.SliceFunction
import Lorentz.QuasilinearLocal.LocalUniqueness
import Lorentz.QuasilinearLocal.Proposition
import Lorentz.QuasilinearLocal.Theorems
import Lorentz.QuasilinearLocal.Examples

/-!
# Local uniqueness for quasilinear wave equations: ERS, Proposition 4.63

Programme target T-loc-quasilinear-local-development (`programme/roadmap.toml`; layer 3, model `quasilinear`). The mark is in `Proposition`.
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:836–844`.

* `SliceFunction`: a local equation of an embedded hypersurface, smooth, with zero set the hypersurface.
* `LocalUniqueness`: the neighbourhoods `DS_p`; `Causal.Causality.LocalUniqueness` in `U₁ ∩ U₂` and in a region `L`, for `g` C² and `F` with `UniqueNear g F`.
* `Proposition`: Prop 4.63 as printed, for smooth `g` and `F`, no cited hypothesis; under `UniqueNear g F`; for `g` C².
* `Theorems`: one `DS_p` for all solutions; the component form of Theorem 4.64 (`:850`); Theorems 4.75, 4.79, 4.80 with Prop 4.63 proved.
* `Examples`: a metric that depends on `u`, on two different domains.
-/
