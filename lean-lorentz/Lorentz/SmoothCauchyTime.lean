import Lorentz.SmoothCauchyTime.Order
import Lorentz.SmoothCauchyTime.Level
import Lorentz.SmoothCauchyTime.Theorem
import Lorentz.SmoothCauchyTime.Examples

/-!
# Smooth Cauchy time functions of globally hyperbolic Lorentzian metrics, continuous or better

Programme target `T-loc-c0-smooth-cauchy-time` (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked.**
Source: P. Bernard, S. Suhr, *Lyapounov functions of closed cone fields*, arXiv 1512.08410, Theorem 3 and Corollary 1.7, in lean-causal
(`Causal.Cone.Time.Theorem`, `Causal.Cone.Stable`), for the cone field of a metric. For smooth metrics the existence of a smooth Cauchy time function with
timelike gradient, and so of smooth spacelike Cauchy hypersurfaces, is due to A. N. Bernal and M. Sánchez (2003, 2005; not used here).
Cited: ETT `theo:geroch_mr` (`ETT.tex:1002–1008`); Sbierski 1507.00601, Definition 2.12.

`M` is a manifold of finite dimension, Hausdorff, second countable; `g` a time-oriented **continuous** metric; `C = τ.causality` the causality by
piecewise C¹ curves (the package's), `D = τ.coneCausality` that by locally Lipschitz curves. Which `≤` is of record is open (OQ-180); each statement
names its own.

| file | what |
|---|---|
| `SmoothCauchyTime.Order` | `C` and `D` under global hyperbolicity |
| `SmoothCauchyTime.Level` | the gradient of a function with `dT > 0` on the causal cones; its levels; Sbierski's Cauchy hypersurfaces |
| `SmoothCauchyTime.Theorem` | the theorems |
| `SmoothCauchyTime.Examples` | the spiral metric, only continuous; Minkowski space; closed FLRW |

## What is proved

* **`exists_isSmoothCauchyTime_cone`, `g` continuous, `D` globally hyperbolic**: there is a Cauchy time function `T` for `D`, of the class of the manifold
  (C^∞ on a smooth one), with `dT > 0` on the future causal vectors, strictly increasing along `≤`, each level a Cauchy surface of `D`
  (`IsSmoothCauchyTime`). Its gradient is timelike and past-directed (`IsSmoothCauchyTime.exists_hasGradient`); each level is a smooth embedded
  spacelike hypersurface (`IsSmoothCauchyTime.level`): the image of a C^∞ embedding `ι` of a smooth manifold of dimension `dim M - 1`, with `ι^* g`
  positive definite at every point.
* **`exists_isSmoothCauchyTime`, `g` locally Lipschitz, `C` globally hyperbolic**: the same for `C`. Then `C = D`
  (`causality_eq_coneCausality_of_globallyHyperbolic`).
* `geroch_mr_smooth`: for `g` locally Lipschitz and `C` globally hyperbolic, all together, with `M ≅ {T = s} × ℝ` (a homeomorphism).
* `hasCauchyHypersurface_of_coneCausality`: a Cauchy hypersurface in the sense of Sbierski, for `g` continuous and `D` globally hyperbolic, dimension
  at least 2.
* **`exists_stable`**: global hyperbolicity of `D` is stable: it holds for every continuous metric whose causal vectors are in some open cone field
  around those of `g`, and one `T` serves all of them.
* **`Spiral.spiral_isSmoothCauchyTime`, `Spiral.spiral_not_globallyHyperbolic`, `Spiral.spiral_slice_not_isCauchySurface`**: a continuous metric on
  `ℝ × ℂ` whose `D` is globally hyperbolic and whose `C` is not; `{t = 0}` is a Cauchy surface of `D`, and not of `C`.

## The three classes

| `g` | `C` globally hyperbolic | `D` globally hyperbolic |
|---|---|---|
| C² | the same thing, `C = D` (`Lorentz.TimeOrientation.causality_eq_coneCausality`) | |
| locally Lipschitz | gives `C = D`, and the theorem for both | gives the theorem for `D`; then `C` is globally hyperbolic if and only if `C = D` |
| continuous | not treated: it is not known here whether it gives `D` globally hyperbolic | gives the theorem for `D`; not for `C` in general |

## What it adds to `Lorentz.SmoothGeroch`

`TimeOrientation.geroch_mr_of_isLocallyLipschitz` has, for the same metrics and `C`, a **continuous** Cauchy time function by admissible measures, and
Cauchy surfaces that are topological hypersurfaces. Here `T` is smooth with a timelike gradient, and there are Cauchy surfaces that are smooth and spacelike. The
splitting is still a homeomorphism, and (ii) ⇒ (i) of `theo:geroch_mr` is not here.

## Hypothesis checklist

| Bernal–Sánchez; Bernard–Suhr | here |
|---|---|
| smooth metric | ⚠ weakened: continuous for `D`, locally Lipschitz for `C` |
| smooth, Hausdorff, second countable | ✓; class C^n, `1 ≤ n ≤ ∞`, for `T` alone (C² besides for `C`) |
| globally hyperbolic | ✓ ETT's: causal and `J(p, q)` compact, for the `≤` named |
| connected | not asked |

## SCOPE (disclosed)

* Of the theorems of Bernal and Sánchez, not here: **the smooth product** `M ≅ S × ℝ`, orthogonal, with `g = -β dt² + h_t`; a `T` one of whose
  levels is a given smooth spacelike Cauchy hypersurface.
* **`g` continuous and not locally Lipschitz, `C` globally hyperbolic: not decided here.** It would be enough that `≤` of `D` is in the closure of `≤` of
  `C`. For a locally Lipschitz metric push-up gives it. By hand, `C = D` for a Hölder metric too, from Lange, Lytchak and Sämann, arXiv 2009.08834,
  Proposition 1.3, so the question is about metrics that are not Hölder.
* `TimeOrientation.IsCauchyTime` (`Lorentz.ChartTwoEnds.Slices`) is another notion: `T` positive, with levels met once by the timelike curves. In
  dimension at least 2, `exp ∘ T` is one, for the `T` here (by hand).
* The gradient is given at each point; it is as regular as `g`, so not smooth in general. This is by hand.
* `exists_stable` is about cones. That a metric has strictly wider ones with cones in `Ω`, such as `g - ε g(∂, ·)²` for a small positive function `ε`, is
  by hand.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
