import Lorentz.RoughWaves.WeakWave
import Lorentz.RoughWaves.Mollify
import Lorentz.RoughWaves.Lipschitz
import Lorentz.RoughWaves.ProfileWave
import Lorentz.RoughWaves.BelowOsgood
import Lorentz.RoughWaves.OsgoodTransport
import Lorentz.RoughWaves.MollifyIntegrable
import Lorentz.RoughWaves.Osgood
import Lorentz.RoughWaves.OsgoodExamples
import Lorentz.RoughWaves.Examples
import Lorentz.RoughWaves.Comparison

/-!
# The wave equation of a continuous metric in dimension `1 + 1`: the class of the solutions, and Osgood's condition

Programme targets `T-lor-waves-lipschitz`, `T-lor-waves-below-osgood`, `T-lor-waves-log-lipschitz` and `T-lor-waves-osgood` (`programme/roadmap.toml`), result R13 of `programme/pde/atlas.toml`. **No label is marked**: there is no paper and no ledger.
This module imports the others, and has no declaration.

The equation is `d * du = 0` in the weak sense (`weakWaveEquation`), for a metric which is only continuous. Do its closed light cones dominate it?

| the solutions | the metric | the answer |
|---|---|---|
| locally Lipschitz, or `C^k`, `k ≥ 1` | any continuous metric | **yes**: `coneCausality_dominates_lipschitz`, `coneCausality_dominates_contDiff` |
| continuous, in `W^{1,1}_loc` | any metric which has near each point a modulus `C ω` with `∫₀ ds/ω = ∞` | **yes**: `coneCausality_dominates_of_osgood` |
| continuous, in `W^{1,1}_loc` | for each concave modulus `ω` with `∫₀ ds/ω < ∞`, one of modulus `C ω` | **no**: `exists_wave_not_dominated` |
| continuous, in `H¹_loc` | the same, if `∫₀ ds/ω² < ∞` | **no**: `exists_wave_not_dominated_sobolev` |

So, for a concave `ω`, the cones of all the metrics of modulus `C ω` dominate in `W^{1,1}_loc` iff `∫₀ ds/ω = ∞`: `osgood_iff_dominates`. This is also the condition of push-up, `Lorentz.osgood_tfae`.

| file | what |
|---|---|
| `WeakWave` | the equation, in each class of functions |
| `Comparison` | for a metric of class `C¹` and solutions of class `C²` it is `□_g u = 0` |
| `Mollify`, `Lipschitz` | the domination among the locally Lipschitz solutions |
| `ProfileWave`, `BelowOsgood` | the counterexample |
| `OsgoodTransport`, `MollifyIntegrable`, `Osgood` | the domination under Osgood's condition, and the equivalence |
| `OsgoodExamples` | a log-Lipschitz metric, and a solution which is not locally Lipschitz |
| `Examples` | a metric which is not locally Lipschitz, and solutions of class `C¹` |

## SCOPE (disclosed)

* The solutions are continuous. Solutions of `W^{1,1}_loc` which are not continuous are not maps, and are not treated.
* Not here: dimension `1 + n`, `n ≥ 2` (question Q1 of `programme/pde/QUESTIONS.md`); for a metric which does not satisfy Osgood's condition, the class `H¹_loc` when `∫₀ ds/ω² = ∞` (question Q3).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
