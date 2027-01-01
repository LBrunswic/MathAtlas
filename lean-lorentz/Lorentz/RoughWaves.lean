import Lorentz.RoughWaves.WeakWave
import Lorentz.RoughWaves.Mollify
import Lorentz.RoughWaves.Lipschitz
import Lorentz.RoughWaves.ProfileWave
import Lorentz.RoughWaves.BelowOsgood
import Lorentz.RoughWaves.Examples
import Lorentz.RoughWaves.Comparison

/-!
# The wave equation of a continuous metric in dimension `1 + 1`: the class of the solutions decides

Programme targets `T-lor-waves-lipschitz` and `T-lor-waves-below-osgood` (`programme/roadmap.toml`), result R13 of `programme/pde/atlas.toml`. **No label is marked**: there is no paper and no ledger.
This module imports the others, and has no declaration.

The equation is `d * du = 0` in the weak sense (`weakWaveEquation`), for a metric which is only continuous. Do its closed light cones dominate it?

| the solutions | the metric | the answer |
|---|---|---|
| locally Lipschitz, or `C^k`, `k ≥ 1` | any continuous metric | **yes**: `coneCausality_dominates_lipschitz`, `coneCausality_dominates_contDiff` |
| continuous, in `W^{1,1}_loc` | for each concave modulus `ω` with `∫₀ ds/ω < ∞`, one of modulus `C ω` | **no**: `exists_wave_not_dominated` |
| continuous, in `H¹_loc` | the same, if `∫₀ ds/ω² < ∞` | **no**: `exists_wave_not_dominated_sobolev` |

| file | what |
|---|---|
| `WeakWave` | the equation, in each class of functions |
| `Comparison` | for a metric of class `C¹` and solutions of class `C²` it is `□_g u = 0` |
| `Mollify`, `Lipschitz` | the domination among the locally Lipschitz solutions |
| `ProfileWave`, `BelowOsgood` | the counterexample |
| `Examples` | a metric which is not locally Lipschitz, and solutions of class `C¹` |

## SCOPE (disclosed)

* Not here: under Osgood's condition the cones dominate in `W^{1,1}` (the first half of R13); dimension `1 + n`, `n ≥ 2` (question Q1 of `programme/pde/QUESTIONS.md`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
