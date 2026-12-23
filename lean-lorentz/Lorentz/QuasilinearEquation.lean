import Lorentz.QuasilinearEquation.Equation
import Lorentz.QuasilinearEquation.Data
import Lorentz.QuasilinearEquation.Overlap
import Lorentz.QuasilinearEquation.Family
import Lorentz.QuasilinearEquation.Theorems
import Lorentz.QuasilinearEquation.Frontier
import Lorentz.QuasilinearEquation.Examples

/-!
# The quasilinear wave equation of Eperon–Reall–Sbierski in Lean

Programme target T-loc-quasilinear-equation (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**

* `Equation`: (4.61), `IsSolution`; local uniqueness across a spacelike hypersurface, `UniqueNear`, and the theorem that the paper cites,
  `SmoothUniqueNear`: propositions, proved in `Lorentz.WaveUniqueness`.
* `Data`: initial data on a hypersurface; globally hyperbolic developments, for any `g`; the solution predicate of the ERS theorems and its locality.
* `Overlap`: solutions that agree have the same causality, for any `g`; Remark 4.67, second part.
* `Family`: for a subluminal `g`, one causality for every function.
* `Theorems`: Theorems 4.79 and 4.80 for the solutions of the equation, with the hypotheses that remain.
* `Frontier`: the same theorems without `hstay`, by `Lorentz.QuasilinearFrontier`.
* `Examples`: the wave equation, a metric that depends on `u`, dimension `0 + 1`.
-/
