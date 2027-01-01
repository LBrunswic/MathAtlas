import Lorentz.RoughWaves.Lipschitz
import Lorentz.RoughWaves.ProfileWave
import Lorentz.C0ConeSandwich.Examples

/-!
# Solutions for a metric which is not locally Lipschitz

Programme target `T-lor-waves-lipschitz`, the instance. **No label is marked.**

For `rootMetric = -(1 + √|x|) dt² + dx²`, continuous and not locally Lipschitz, and each `h` of class `C¹`, `h(t - ∫₀ˣ ds/√(1 + √|s|))` is a weak solution of class `C¹` (`rootWave_isSolution`), and the
closed light cones dominate the equation there (`rootTime_dominates`). So the hypotheses of `coneCausality_dominates_contDiff` hold for a solution which is not constant and a metric for which
`coneCausality_dominates_linearWaveEquation` does not apply.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory TopologicalSpace
open scoped Manifold ContDiff NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.RoughWaves

local notation "ℝ²" => ℝ × ℝ

/-- `1/√(1 + √|x|)`, the inverse of the speed of light in the coordinates `(t, x)`. -/
def rootSpeed (x : ℝ) : ℝ := (√(1 + √|x|))⁻¹

theorem continuous_rootSpeed : Continuous rootSpeed := by
  refine Continuous.inv₀ (by fun_prop) fun x ↦ (Real.sqrt_pos.2 ?_).ne'
  positivity

/-- `∫₀ˣ ds/√(1 + √|s|)`. -/
def rootSlide (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, rootSpeed s

theorem hasDerivAt_rootSlide (x : ℝ) : HasDerivAt rootSlide (rootSpeed x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_rootSpeed.intervalIntegrable _ _) (continuous_rootSpeed.stronglyMeasurableAtFilter _ _)
    continuous_rootSpeed.continuousAt

theorem contDiff_rootSlide : ContDiff ℝ 1 rootSlide := by
  refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_rootSlide x).differentiableAt, ?_⟩
  rw [show deriv rootSlide = rootSpeed from funext fun x ↦ (hasDerivAt_rootSlide x).deriv]
  exact continuous_rootSpeed

/-- On a form which is zero on `(1, √a)`, the operator `*` of `-a dt² + dx²` is the identity. -/
theorem apply_star_diagForm {a : ℝ} (ha : 0 < a) {α : ℝ² →L[ℝ] ℝ} (hα : α (1, √a) = 0) (z : ℝ²) : α (star (diagForm a 1) z) = α z := by
  have hd : formDet (diagForm a 1) = -a := by simp [formDet]
  have e1 : ∀ v : ℝ², α v = v.1 * α (1, 0) + v.2 * α (0, 1) := fun v ↦ by
    conv_lhs => rw [eq_smul_add v, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h0 := (Real.sqrt_pos.2 ha).ne'
  have h1 := Real.mul_self_sqrt ha.le
  rw [e1] at hα
  rw [star_apply, hd, abs_neg, abs_of_pos ha, e1, e1 z]
  simp only [diagForm_apply, mul_zero, mul_one, one_mul, add_zero, zero_add] at hα ⊢
  have h2 : (√a)⁻¹ * (-a * z.1) = -√a * z.1 := by
    field_simp; linear_combination z.1 * h1
  rw [h2]
  have h3 : α (1, 0) = -(√a * α (0, 1)) := by linarith
  rw [h3]
  field_simp
  ring

/-- **Solutions for a metric which is not locally Lipschitz**: for `-(1 + √|x|) dt² + dx²` and each `h` of class `C¹`, `h(t - ∫₀ˣ ds/√(1 + √|s|))` is a weak solution of class `C¹`. -/
theorem rootWave_isSolution {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) : (weakWaveEquation rootMetric (.contDiff 1)).IsSolution (profileWave h rootSlide) := by
  have hc := contDiff_rootSlide.continuous
  refine weakWaveEquation_plane_iff.2 fun p ↦ ⟨?_, _, _, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
    isWeakWaveOn_of_star_eq (fun x _ ↦ rootMetric.isLorentzForm_form x) (continuous_profileWave hh hc).continuousOn
      (isWeakDeriv_profileWave (Ψ' := rootSpeed) hh hc countable_empty (fun x _ ↦ hasDerivAt_rootSlide x) (fun r ↦ continuous_rootSpeed.continuousOn.integrableOn_Icc)
        Metric.isBounded_ball) (Eventually.of_forall fun q _ z ↦ ?_)⟩
  · exact (hh.comp (contDiff_fst.sub (contDiff_rootSlide.comp contDiff_snd))).contDiffAt
  · have ha : 0 < 1 + √|q.2| := by positivity
    refine apply_star_diagForm ha ?_ z
    rw [profileDiff_apply, rootSpeed, inv_mul_cancel₀ (Real.sqrt_pos.2 ha).ne', sub_self, mul_zero]

/-- **An instance with a metric which is not locally Lipschitz and a solution which is not constant**: the closed light cones of `-(1 + √|x|) dt² + dx²` dominate the equation at
`t - ∫₀ˣ ds/√(1 + √|s|)`. -/
theorem rootTime_dominates : ¬ rootMetric.IsLocallyLipschitz ∧ (weakWaveEquation rootMetric (.contDiff 1)).IsSolution (profileWave (fun s ↦ s) rootSlide) ∧
    profileWave (fun s ↦ s) rootSlide (1, 0) ≠ profileWave (fun s ↦ s) rootSlide (0, 0) ∧
    rootTime.coneCausality.Dominates (weakWaveEquation rootMetric (.contDiff 1)) (profileWave (fun s ↦ s) rootSlide) := by
  have h := rootWave_isSolution (h := fun s ↦ s) contDiff_id
  exact ⟨rootMetric_not_isLocallyLipschitz.1, h, by simp [profileWave], coneCausality_dominates_contDiff rootTime le_rfl _ h⟩

end Lorentz.RoughWaves
