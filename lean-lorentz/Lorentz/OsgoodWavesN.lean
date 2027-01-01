import Lorentz.OsgoodWavesN.Coordinates
import Lorentz.OsgoodWavesN.Weak
import Lorentz.OsgoodWavesN.Mollify
import Lorentz.OsgoodWavesN.Curves
import Lorentz.OsgoodWavesN.Slab
import Lorentz.OsgoodWavesN.Change
import Lorentz.OsgoodWavesN.Flux
import Lorentz.OsgoodWavesN.Local
import Lorentz.OsgoodWavesN.Bridge
import Lorentz.OsgoodWavesN.Equation
import Lorentz.OsgoodWavesN.Classical
import Lorentz.OsgoodWavesN.Theorems
import Lorentz.OsgoodWavesN.Corollaries
import Lorentz.OsgoodWavesN.Examples
import Lorentz.OsgoodWavesN.Plane
import Lorentz.OsgoodWavesN.Instance

/-!
# In every dimension, Osgood's condition along one time-like direction: the closed light cones dominate the wave equation in `H¹`

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`; layer 3, model `C0`): the geometric half, from the estimate of `Lorentz.OsgoodDuality`. **No label is marked**: there is no paper and no ledger.

> In every dimension, for a continuous metric whose modulus of continuity along one time-like direction satisfies Osgood's condition, the closed light cones dominate the wave equation in divergence form among the solutions in `H¹`.

* **`WaveNear.eventually_eq_zero`, the analytic statement**: `G` is a continuous field of Lorentzian forms near `p`, in a space of finite dimension, with `|G_{y + rT} - G_y| ≤ C ω(|r|)` for one time-like vector `T`, and `∫₀ ds/ω = ∞`. `φ` is
  differentiable at `p`, and `dφ_p` is positive on the closed future cone. A function of `H¹` near `p` with `∂_i (√|G| G^{ij} ∂_j u) = 0`, which is `0` a.e. where `φ < φ(p)`, is `0` a.e. near `p`.
* **`coneCausality_dominatesAE_of_osgood`**: on a manifold, with the hypothesis of `TimeOrientation.coneCausality_pushUp_of_osgood` (`Metric.HasTimeModulusAt` near each point), the closed light cones dominate `waveEquation g`, by the past and by
  the future, modulo null sets.
* `coneCausality_dominates_of_osgood`: among the continuous functions of `H¹_loc`, the same for `Causal.Causality.DominatesEquation`. `osgood_pushUp_and_dominates`: one hypothesis for the curves and for the waves.
* `coneCausality_dominatesAE_of_invariant`, `_of_lipschitz_time`, `_of_hasLocalModulus`, `_of_isLocallyLipschitz`: the cases. `cuspTime_dominatesAE`: `-(1 + √|x|) dt² + |dx|²`, in every dimension.
* **`wMetric_dominatesAE`**: an instance in dimension `1 + 2` which is Osgood and not Lipschitz in the time, `-dt² + (1 + ω(|t|)) |dx|²`, `ω(s) = s log (1/s)` near `0`, with the solutions `f(t) cos ⟨k, x⟩`.
* `exists_ae_eq_zero_of_isWeakOn`: the uniqueness for `∂_i (A^{ij} ∂_j u) = 0`, `A` of Lorentzian type, with no density asked: in dimension `1 + 1`, `det A` need not be constant.
* `osgood_contrast`: in dimension `1 + 1`, for a concave `ω`, domination in `H¹` if `∫₀ ds/ω = ∞`, and a counterexample if `∫₀ ds/ω² < ∞`.

| module | what |
|---|---|
| `Coordinates` | the chart `(s, x) ↦ p + (s - η|x|²) T + L x`, its coefficients, the support of a function which is `0` where `φ < φ(p)` |
| `Weak`, `Mollify` | `H¹` on an open set, the equation `∂_i (A^{ij} ∂_j u) = 0`, mollification in `L²`, density of the sums `∑ c_i(t) e_i(x)` |
| `Curves`, `Slab` | `L²(ℝ × ℝⁿ)` and `L²(ℝ; L²(ℝⁿ))`; uniqueness on `ℝ × ℝⁿ` from `OsgoodDuality` |
| `Change`, `Flux` | the equation in other coordinates of class `C¹`; `√|det G| G⁻¹` |
| `Local` | uniqueness across a hypersurface for `∂_i (A^{ij} ∂_j u) = 0` |
| `Bridge` | « unique across the hypersurfaces ⇒ dominates » modulo null sets |
| `Equation`, `Classical` | the equation on a manifold, independent of the chart; for a metric `C¹` and `u` of class `C²` it is the equation |
| `Theorems`, `Corollaries`, `Examples`, `Plane` | the theorems above |
| `Instance` | `wMetric`, in dimension `1 + 2`, and its solutions |

## Which class of functions

A function of `H¹_loc` in dimension `n ≥ 2` has no continuous representative in general. **The solutions of `waveEquation g` are functions modulo null sets**: `u` and a weak derivative `D` are in `L²` near each point, in the charts, and
« equal near `y` » is « equal almost everywhere in a neighbourhood of `y` » (`DominatesAE`, from `Causal.PdeNegative.DeterminedByPastAE`). `waveEquationC g` has the continuous ones, and there `Causal.Causality.DominatesEquation` is used
as it is; in dimension 2 it is `RoughWaves.weakWaveEquation g (.sobolev 2)` (`waveEquationC_sol_eq`).

## Hypothesis checklist

| the target | here |
|---|---|
| every dimension | ✓ any real normed space `E` of finite dimension as a model, on a manifold |
| a continuous metric | ✓ `Lorentz.Metric` |
| modulus along one time-like direction | ✓ `Metric.HasTimeModulusAt`: near each point, in some chart of the `C¹` maximal atlas, with a constant vector; `ω`, `C`, the chart and the vector depend on the point; `ω` is nondecreasing, not concave |
| solutions in `H¹` | ✓ `H¹_loc`, modulo null sets; not asked to be continuous |
| across a hypersurface `φ = φ(p)` | ✓ `φ` is `C^∞` in the bridge, and only differentiable at `p` in `WaveNear.eventually_eq_zero` |
| `M` a manifold | `C^∞`, Hausdorff, σ-compact, as in the bridge; `C¹` for the equation and for the uniqueness across hypersurfaces |
| the measure on `M` | ✓ any measure whose null sets are, in the charts, those of Lebesgue (`IsLebesgueClass`); there is one (`exists_isLebesgueClass`) |

## SCOPE (disclosed)

* No term of lower order. No system. No source term.
* The metric is continuous in all directions, as `Lorentz.Metric` is. Coefficients which are only measurable across `T` are not treated.
* `osgood_contrast` says nothing when `∫₀ ds/ω < ∞ = ∫₀ ds/ω²`; it is about moduli, not about one metric; and the counterexample is in dimension `1 + 1` only.
* `waveNear_iff_waveDiv` is about `div (√|g| g⁻¹ du)`. That it is `√|g| □_g u`, for the `□_g` of `Lorentz.Dominating` (`linearWaveEquation`), is in Lean in dimension `2` only, through `Plane` and `RoughWaves`; in dimension
  `n ≥ 3` it is not proved.
* The coefficients of `wMetric` depend on the time only, where uniqueness is expected with no modulus: it shows that the equation has many solutions and that the theorem applies, and not that Osgood's condition is needed.
* No existence of solutions is claimed, apart from those of `wMetric`.
* That a weak solution in `H¹` exists which is not continuous is not shown.
* The name `HasTimeModulusAt` asks a modulus for the coefficients `g_{ij}` in one chart; the modulus of `√|g| g^{ij}` follows, as it is a function of class `C¹` of them.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
