import Lorentz.SmoothCauchyCausal.Theorem
import Lorentz.SmoothCauchyCausal.Circle
import Lorentz.WarpedProduct.Sphere
import Lorentz.SmoothCausal.TimelikeSlabs

/-!
# Instances: products of the timelike circle have no Cauchy surface; Minkowski space

Programme target T-loc-smooth-cauchy-causal (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/labeled/ETT.tex`, `theo:geroch_mr`, `:1002–1008`.
**No label is marked.**

* **`circleProduct_not_isCauchySurface`**: `(ℝ/ℤ × F, -dt² + h)`, `(F, h)` any non-empty, second countable, smooth Riemannian manifold of dimension at least 1: it has closed timelike curves, so by the theorem no subset is a Cauchy surface.
  With `F` a point there is one (`exists_circle_isCauchySurface_not_isCausal`): the dimension makes the difference.
* `circleSphere_not_isCauchySurface`: `F = S^n`, `n ≥ 1`, a compact example with no hypothesis left.
* `minkowskiTime_splitting`: the theorem on Minkowski space `ℝ × F`, `dim F ≥ 1`, with `S = {t = 0}`.

## Hypothesis checklist

| hypothesis of `isCausal_of_isCauchySurface` | here |
|---|---|
| all but the Cauchy surface | ✓ satisfied by `ℝ/ℤ × F` and `ℝ × F` |
| a Cauchy surface | ✗ for `ℝ/ℤ × F`, that is the conclusion; ✓ for `ℝ × F` |

## SCOPE (disclosed)

* Instances only. That Minkowski space is causal is known without the theorem.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

open WarpedProduct

universe u u' v'

attribute [local instance] circleChartedSpace circle_isManifold circle_isManifold_one

section Product

open scoped Lorentz.WarpedProduct

variable {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v'} [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') 1 F] {n : ℕ∞ω}
  (h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x))

/-- `-dt² + h` on `ℝ/ℤ × F`, time-oriented by `∂_t`. -/
def circleProductTime : TimeOrientation (warpedMetric circleMetric h (fun _ ↦ 1) continuous_const fun _ ↦ one_pos) := warpedTime h _ _ circleTime

/-- Every point of `ℝ/ℤ × F` is on a closed timelike curve. -/
theorem circleProductTime_lt_self (x : UnitAddCircle × F) : (circleProductTime h).causality.lt ⊤ x x := by
  have h1 : circleTime.causality.lt ⊤ x.1 x.1 := by rw [circleTime_causality]; exact Causal.timelikeCircle_lt_top _ _
  refine Relation.TransGen.lift (p := (circleProductTime h).TimelikeStep ⊤) (fun b ↦ (b, x.2)) (fun a b ⟨γ, hγ⟩ ↦ ?_) h1
  exact TimeOrientation.TimelikeStep.mono (V := cylOpens ⊤) le_top ⟨_, (isArc_timelike_slice_iff (h := h) (τ := circleTime) x.2).2 hγ⟩

/-- **No Cauchy surface on `(ℝ/ℤ × F, -dt² + h)`**, `F` non-empty of dimension at least 1, second countable, `h` locally Lipschitz: the product has closed timelike curves. -/
theorem circleProduct_not_isCauchySurface [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') 2 F] [T1Space F] [SecondCountableTopology F] [Nonempty F] (hF : 1 ≤ finrank ℝ E')
    (hh : IsLocallyLipschitzForm h.inner) (S : Set (UnitAddCircle × F)) : ¬ (circleProductTime h).causality.IsCauchySurface S := by
  intro hS
  haveI : IsManifold 𝓘(ℝ, ℝ) 2 UnitAddCircle := .of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hg : (warpedMetric circleMetric h (fun _ ↦ 1) continuous_const fun _ ↦ one_pos).IsLocallyLipschitz :=
    warpedMetric_isLocallyLipschitz _ _ (circleMetric_isCkMetric.isLocallyLipschitz_of_one_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hh (isLocallyLipschitzInCharts_of_contMDiff contMDiff_const)
  have hc := (circleProductTime h).isCausal_of_isCauchySurface hg (by rw [finrank_prod, finrank_self]; omega) hS
  exact TimeOrientation.not_lt_self_of_isCausal hc _ (circleProductTime_lt_self h (0, Classical.arbitrary F))

end Product

open scoped Lorentz.WarpedProduct in
/-- **A compact example with no hypothesis left**: `(ℝ/ℤ × S^n, -dt² + g_{S^n})`, `n ≥ 1`, has no Cauchy surface. -/
theorem circleSphere_not_isCauchySurface (n : ℕ) (hn : 1 ≤ n) : haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
    ∀ S, ¬ (circleProductTime (roundMetric (EuclideanSpace ℝ (Fin (n + 1))) n)).causality.IsCauchySurface S := by
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  haveI : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact circleProduct_not_isCauchySurface _ (by rwa [finrank_euclideanSpace_fin]) isLocallyLipschitzForm_roundMetric

/-- **An instance with a Cauchy surface**: Minkowski space `ℝ × F`, `dim F ≥ 1`, and `S = {t = 0}`; causality and the splitting `ℝ × F ≅ S × ℝ` from the Cauchy surface alone. -/
theorem minkowskiTime_splitting (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (hF : 1 ≤ finrank ℝ F) :
    (minkowskiTime F).causality.IsCausal ∧ ∃ ψ : {z : ℝ × F | z.1 = 0} × ℝ ≃ₜ ℝ × F, (minkowskiTime F).causality.IsCauchySplitting {z : ℝ × F | z.1 = 0} ψ := by
  haveI : SecondCountableTopology F := haveI : ProperSpace F := FiniteDimensional.proper ℝ F; inferInstance
  exact (minkowskiTime F).splitting_of_isCauchySurface ((minkowski_isCkMetric F 1).isLocallyLipschitz_of_one_le le_rfl) (by rw [finrank_prod, finrank_self]; omega) minkowskiTime_isCauchySurface

end Lorentz
