import Lorentz.Curves
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Minkowski space `ℝ × F`, the first instance of the representation

`F` is a real inner product space, the spatial part. The metric is `-dt² + |dx|²`, constant, and
the time orientation is `∂_t`. This shows that `Lorentz.Metric` and `Lorentz.TimeOrientation` are
inhabited, and it is the model the causality is checked on.

## SCOPE (disclosed)

* The comparison with lean-causal's `Causal.minkowski` is not here: the two causalities are equal,
  `Lorentz.MinkowskiComparison`. `Lorentz.MetricCausality` bounds the relations by the light cone.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The inner product of `F`, as a real bilinear form. -/
def innerForm : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ

@[simp] theorem innerForm_apply (x y : F) : innerForm F x y = inner ℝ x y := rfl

/-- The Minkowski form `-t t' + ⟨x, x'⟩` on `ℝ × F`. -/
def minkowskiForm : (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ :=
  -((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (fst ℝ ℝ F) (fst ℝ ℝ F)) +
    (innerForm F).bilinearComp (snd ℝ ℝ F) (snd ℝ ℝ F)

@[simp] theorem minkowskiForm_apply (v w : ℝ × F) :
    minkowskiForm F v w = -(v.1 * w.1) + inner ℝ v.2 w.2 := by
  simp [minkowskiForm]

set_option backward.isDefEq.respectTransparency false in
/-- A constant field of bilinear forms on a vector space is an analytic section. -/
theorem contMDiff_const_form {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x : E ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : E ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x B) := by
  intro x
  rw [contMDiffAt_section]
  convert! contMDiffAt_const (c := B)
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

/-- **Minkowski space** `ℝ × F`, with `g = -dt² + |dx|²`. -/
def minkowski : Metric (ℝ × F) (ℝ × F) where
  val _ := minkowskiForm F
  symm _ v w := by
    change minkowskiForm F v w = minkowskiForm F w v
    simp [mul_comm, real_inner_comm]
  signature _ := by
    refine ⟨((1, 0) : ℝ × F), ?_, fun v hv hv0 ↦ ?_⟩
    · change minkowskiForm F (1, 0) (1, 0) < 0
      simp
    · change minkowskiForm F (1, 0) v = 0 at hv
      change 0 < minkowskiForm F v v
      obtain ⟨t, x⟩ := v
      have ht : t = 0 := by simpa using hv
      subst ht
      have hx : x ≠ 0 := fun h ↦ hv0 (by rw [h]; rfl)
      simpa using pow_pos (norm_pos_iff.2 hx) 2
  contMDiff_zero := contMDiff_const_form _ 0

/-- Minkowski space is analytic. -/
theorem minkowski_isCkMetric (n : ℕ∞ω) : (minkowski F).IsCkMetric n :=
  contMDiff_const_form _ n

/-- The time orientation of Minkowski space by `∂_t`. -/
def minkowskiTime : TimeOrientation (minkowski F) where
  field _ := ((1, 0) : ℝ × F)
  continuous_field :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × F)).symm.continuous.comp
      (f := fun x : ℝ × F ↦ ((x, (1, 0)) : ModelProd (ℝ × F) (ℝ × F)))
      (continuous_id.prodMk continuous_const)
  timelike _ := by
    change minkowskiForm F (1, 0) (1, 0) < 0
    simp

end Lorentz
