import Lorentz.Osgood.Modulus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The mean in time at a moving scale

Programme target `T-lor-osgood-duality`, step 2. For `a : ℝ → E` continuous with the modulus `ω`, and `δ > 0` of class `C¹`, the mean `movingMean a δ t`
of `a` on `[t - δ t / 2, t + δ t / 2]` is of class `C¹` in `t`, is at distance `≤ ω(δ)` of `a`, and its derivative is at most `(1 + |δ'|) ω(δ)/δ`. No
smooth kernel and no doubling property of `ω` are needed. Affine inequalities satisfied by `a` are satisfied by the mean.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory

noncomputable section

namespace Lorentz.OsgoodDuality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The mean at a moving scale.** -/
def movingMean (a : ℝ → E) (δ : ℝ → ℝ) (t : ℝ) : E := (δ t)⁻¹ • ∫ s in (t - δ t / 2)..(t + δ t / 2), a s

variable {a : ℝ → E} {δ : ℝ → ℝ} {ω : ℝ → ℝ}

/-- The time clamped to `[0, T]`. -/
def clampTime {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : ℝ := projIcc 0 T hT t

theorem clampTime_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampTime hT t ∈ Icc 0 T := (projIcc 0 T hT t).2

theorem clampTime_of_mem {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) : clampTime hT t = t := by
  simp [clampTime, projIcc_of_mem hT ht]

omit [NormedSpace ℝ E] in
/-- A modulus on `[0, T]` passes to the function of the clamped time. -/
theorem norm_comp_clampTime_sub_le {T : ℝ} (hT : 0 ≤ T) (hω : IsModulus ω) (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖a t - a s‖ ≤ ω |t - s|) (s t : ℝ) :
    ‖a (clampTime hT t) - a (clampTime hT s)‖ ≤ ω |t - s| :=
  (h _ (clampTime_mem hT s) _ (clampTime_mem hT t)).trans
    (hω.monotoneOn (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 (abs_nonneg _)) (abs_projIcc_sub_projIcc hT))

omit [NormedSpace ℝ E] in
/-- A function with a modulus is continuous. -/
theorem continuous_of_modulus (hω : IsModulus ω) (h : ∀ s t, ‖a t - a s‖ ≤ ω |t - s|) : Continuous a := by
  refine continuous_iff_continuousAt.2 fun s ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ h s t) ?_
  have := (hω.continuous_abs.comp (continuous_id.sub (continuous_const (y := s)))).tendsto s
  simpa [hω.zero, Function.comp_def] using this

theorem movingMean_sub_const [CompleteSpace E] (ha : Continuous a) {t : ℝ} (h0 : 0 < δ t) (x : E) :
    movingMean a δ t - x = (δ t)⁻¹ • ∫ s in (t - δ t / 2)..(t + δ t / 2), (a s - x) := by
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (by simp), intervalIntegral.integral_const, smul_sub, smul_smul,
    show t + δ t / 2 - (t - δ t / 2) = δ t by ring, inv_mul_cancel₀ h0.ne', one_smul, movingMean]

theorem norm_movingMean_sub_le [CompleteSpace E] (ha : Continuous a) {t : ℝ} (h0 : 0 < δ t) {x : E} {C : ℝ}
    (h : ∀ s ∈ Icc (t - δ t / 2) (t + δ t / 2), ‖a s - x‖ ≤ C) : ‖movingMean a δ t - x‖ ≤ C := by
  rw [movingMean_sub_const ha h0, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - δ t / 2) (b := t + δ t / 2) (f := fun s ↦ a s - x) (C := C)
    fun s hs ↦ h s (uIoc_subset_uIcc.trans (uIcc_of_le (by linarith)).subset hs)
  rwa [show t + δ t / 2 - (t - δ t / 2) = δ t by ring, abs_of_pos h0, mul_comm] at this

section Modulus

variable [CompleteSpace E] (hω : IsModulus ω) (ha : Continuous a) (hm : ∀ s t, ‖a t - a s‖ ≤ ω |t - s|)
include hω ha hm

/-- The mean is near each value taken on the segment. -/
theorem norm_movingMean_sub_le_modulus {t x : ℝ} (h0 : 0 < δ t) (hx : x ∈ Icc (t - δ t / 2) (t + δ t / 2)) :
    ‖movingMean a δ t - a x‖ ≤ ω (δ t) := by
  refine norm_movingMean_sub_le ha h0 fun s hs ↦ (hm x s).trans (hω.monotoneOn (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 h0.le) ?_)
  rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hx.1, hx.2]

omit hω hm in
theorem hasDerivAt_movingMean {t d : ℝ} (h0 : 0 < δ t) (hd : HasDerivAt δ d t) :
    HasDerivAt (movingMean a δ) ((δ t)⁻¹ • ((a (t + δ t / 2) - a (t - δ t / 2)) +
      (d / 2) • ((a (t + δ t / 2) - movingMean a δ t) + (a (t - δ t / 2) - movingMean a δ t)))) t := by
  have hF : ∀ x, HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, a s) (a x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _) (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  have h1 : HasDerivAt (fun t ↦ t + δ t / 2) (1 + d / 2) t := (hasDerivAt_id t).add (hd.div_const 2)
  have h2 : HasDerivAt (fun t ↦ t - δ t / 2) (1 - d / 2) t := (hasDerivAt_id t).sub (hd.div_const 2)
  have h3 := ((hF _).scomp t h1).sub ((hF _).scomp t h2)
  have h4 := (hd.inv h0.ne').smul h3
  refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [movingMean, Pi.smul_apply', Pi.inv_apply, Pi.sub_apply, Function.comp_apply]
    rw [intervalIntegral.integral_interval_sub_left (ha.intervalIntegrable _ _) (ha.intervalIntegrable _ _)]
  · simp only [movingMean, Pi.inv_apply, Pi.sub_apply, Function.comp_apply]
    rw [intervalIntegral.integral_interval_sub_left (ha.intervalIntegrable _ _) (ha.intervalIntegrable _ _)]
    have h5 := h0.ne'
    module

/-- **The derivative of the mean.** -/
theorem norm_deriv_movingMean_le {t d : ℝ} (h0 : 0 < δ t) (hd : HasDerivAt δ d t) :
    ‖deriv (movingMean a δ) t‖ ≤ (1 + |d|) * ω (δ t) / δ t := by
  rw [(hasDerivAt_movingMean ha h0 hd).deriv, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_div]
  gcongr
  have h1 := norm_movingMean_sub_le_modulus hω ha hm (δ := δ) h0 (x := t + δ t / 2) ⟨by linarith, le_rfl⟩
  have h2 := norm_movingMean_sub_le_modulus hω ha hm (δ := δ) h0 (x := t - δ t / 2) ⟨le_rfl, by linarith⟩
  rw [norm_sub_rev] at h1 h2
  have h3 : ‖a (t + δ t / 2) - a (t - δ t / 2)‖ ≤ ω (δ t) := by
    refine (hm _ _).trans_eq ?_
    rw [show t + δ t / 2 - (t - δ t / 2) = δ t by ring, abs_of_pos h0]
  calc _ ≤ ω (δ t) + |d| / 2 * (ω (δ t) + ω (δ t)) := by
        refine (norm_add_le _ _).trans (add_le_add h3 ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

end Modulus

theorem contDiff_movingMean [CompleteSpace E] (ha : Continuous a) (hδ : ContDiff ℝ 1 δ) (h0 : ∀ t, 0 < δ t) :
    ContDiff ℝ 1 (movingMean a δ) := by
  have hd := contDiff_one_iff_deriv.1 hδ
  have h1 := fun t ↦ hasDerivAt_movingMean ha (h0 t) (hd.1 t).hasDerivAt
  have hc : Continuous (movingMean a δ) := continuous_iff_continuousAt.2 fun t ↦ (h1 t).continuousAt
  refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (h1 t).differentiableAt, ?_⟩
  rw [show deriv (movingMean a δ) = _ from funext fun t ↦ (h1 t).deriv]
  have hc' := hδ.continuous
  have hdc := hd.2
  exact (hc'.inv₀ fun t ↦ (h0 t).ne').smul (((ha.comp (by fun_prop)).sub (ha.comp (by fun_prop))).add
    ((hdc.div_const 2).smul (((ha.comp (by fun_prop)).sub hc).add ((ha.comp (by fun_prop)).sub hc))))

/-- **Linear inequalities pass to the mean.** -/
theorem apply_movingMean_le [CompleteSpace E] (ha : Continuous a) {t : ℝ} (h0 : 0 < δ t) (l : E →L[ℝ] ℝ) {m : ℝ} (h : ∀ s, l (a s) ≤ m) :
    l (movingMean a δ t) ≤ m := by
  rw [movingMean, map_smul, smul_eq_mul, inv_mul_le_iff₀ h0, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (ha.intervalIntegrable _ _)]
  have := intervalIntegral.integral_mono_on (a := t - δ t / 2) (b := t + δ t / 2) (by linarith)
    ((l.continuous.comp ha).intervalIntegrable _ _) (intervalIntegrable_const (μ := volume) (c := m)) fun s _ ↦ h s
  rw [intervalIntegral.integral_const, smul_eq_mul, show t + δ t / 2 - (t - δ t / 2) = δ t by ring] at this
  exact this

theorem apply_movingMean_eq [CompleteSpace E] (ha : Continuous a) {t : ℝ} (h0 : 0 < δ t) (l : E →L[ℝ] ℝ) (h : ∀ s, l (a s) = 0) :
    l (movingMean a δ t) = 0 :=
  le_antisymm (apply_movingMean_le ha h0 l fun s ↦ (h s).le)
    (by simpa using apply_movingMean_le ha h0 (-l) (m := 0) fun s ↦ by simp [h s])

end Lorentz.OsgoodDuality
