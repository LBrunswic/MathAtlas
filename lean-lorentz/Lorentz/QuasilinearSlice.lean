import Lorentz.QuasilinearSlice.Region
import Lorentz.QuasilinearSlice.Restart
import Lorentz.QuasilinearSlice.Ers
import Lorentz.QuasilinearSlice.Developments
import Lorentz.QuasilinearSlice.Examples
import Lorentz.QuasilinearSlice.Smooth

/-!
# The restart of ERS, Theorem 4.64, for the solutions of a quasilinear wave equation

Programme target T-loc-quasilinear-slice (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:885–915`.

The only hypothesis on the equation is `Lorentz.Quasilinear.UniqueNear g F`, uniqueness near a point of a spacelike hypersurface, a theorem
for `g` and `F` smooth.

* `Region`: the part of a spacetime that depends on `S ∩ L` only; no metric.
* `Restart`: `Causal.Causality.SliceRestart` for two solutions that agree on a common development, in `U₁ ∩ U₂` or in a region `L`.
* `Ers`: Theorem 4.64, Remark 4.67, Corollaries 4.68, 4.69, 4.71, 4.73, the agreement in Theorem 4.75, `S` in ETT's sense or for the timelike curves.
* `Developments`: the same for the developments of initial data as the paper defines them; Theorems 4.79, 4.80, 4.82.
* `Examples`: `UniqueNear` for the wave equation in dimension `1 + 1`; the restart and Theorem 4.64 applied.
* `Smooth`: `g` and `F` smooth, `UniqueNear` discharged: Theorem 4.64 and its corollaries from Proposition 4.63 alone.
-/
