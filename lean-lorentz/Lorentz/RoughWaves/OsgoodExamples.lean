import Lorentz.RoughWaves.Osgood

/-!
# A solution which is not locally Lipschitz, for a log-Lipschitz metric

Programme target `T-lor-waves-log-lipschitz`, the instance. **No label is marked.**

For a modulus `ω` which satisfies Osgood's condition, and the metric `-(du + (1 - φ(u)) dx)² + dx²` of `Lorentz.OsgoodBubble`, `φ(u) = min(ω(|u|), 1)`, in the coordinates `(u, x)`:

* `slowWave ω (u, x) = e^{-x} Ψ(u)`, `Ψ(u) = exp(-∫_u^1 ds/φ)` for `u > 0` and `0` for `u ≤ 0` (`slowProfile`). For `ω(s) = s log(1/s)`, `Ψ(u)` is `C/log(1/u)` near `0`, by hand.
* **`slowWave_isSolution`**: it is a continuous weak solution, with a weak derivative in `L¹_loc`. It is continuous at `u = 0` because of Osgood's condition.
* `slowWave_not_lipschitz`: if `ω(s)/s → ∞` it is not Lipschitz near any point `(0, x)`.
* **`logTime_dominates`**: so for the log-Lipschitz metric of `Lorentz.logTime` the closed light cones dominate at a solution to which `coneCausality_dominates_lipschitz` does not apply, for a metric which is not locally Lipschitz.
* `isWeakDeriv_of_lines`: the weak derivative of a continuous function which is differentiable on the lines, off a countable set of values of the first variable.

## SCOPE (disclosed)

* One solution, for the metric of `Lorentz.OsgoodBubble`. The equivalent `C/log(1/u)` of `Ψ` is by hand; in Lean, `Ψ(u) ≥ c √u`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory TopologicalSpace
open scoped Manifold NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.RoughWaves

local notation "ℝ²" => ℝ × ℝ

open OsgoodBubble (profile profile_nonneg profile_le_one profile_pos profile_zero continuous_profile modulusMetric modulusTime modulusMetric_form
  modulusMetric_form_sub_le modulusMetric_not_isLocallyLipschitz)
open CausalBubble (bubbleForm bubbleForm_apply isLorentzForm_bubbleForm)

/-! ### Weak derivatives, line by line -/

/-- **The weak derivative, line by line**: `v` is continuous, `D` is integrable on `W`, and `D` gives the derivatives of `v` on the lines, off a countable set of values of the first variable. -/
theorem isWeakDeriv_of_lines {v : ℝ² → ℝ} {D : ℝ² → ℝ² →L[ℝ] ℝ} {W : Set ℝ²} {N : Set ℝ} (hN : N.Countable) (hv : Continuous v) (hD : IntegrableOn D W)
    (h1 : ∀ s ∉ N, ∀ x, HasDerivAt (fun s ↦ v (s, x)) (D (s, x) (1, 0)) s) (h2 : ∀ s x, HasDerivAt (fun x ↦ v (s, x)) (D (s, x) (0, 1)) x) : IsWeakDeriv v D W := by
  refine ⟨hD, fun ψ hψ z ↦ ?_⟩
  have i1 : ∀ z : ℝ², Integrable fun p ↦ ψ p * D p z := fun z ↦
    (integrable_mul_of_compact hψ.compact ((hD.mono_set hψ.subset).apply_continuousLinearMap z) hψ.contDiff.continuous
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx).congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  have i2 : ∀ z : ℝ², Integrable fun p ↦ v p * fderiv ℝ ψ p z := fun z ↦ integrable_mul_fderiv hv.continuousOn hψ z
  have hψd : ∀ p, HasFDerivAt ψ (fderiv ℝ ψ p) p := fun p ↦ ((hψ.contDiff.differentiable (by simp)) p).hasFDerivAt
  have hc : HasCompactSupport fun p ↦ ψ p * v p := hψ.compact.mul_right
  have hcont : Continuous fun p ↦ ψ p * v p := hψ.contDiff.continuous.mul hv
  have a1 : ∫ p, (ψ p * D p (1, 0) + v p * fderiv ℝ ψ p (1, 0)) = 0 := by
    have hi1 := (i1 (1, 0)).add (i2 (1, 0))
    refine (integral_prod_symm _ hi1).trans (integral_eq_zero_of_ae ?_)
    filter_upwards [hi1.prod_left_ae] with x hx
    have e : IsClosedEmbedding fun t : ℝ ↦ ((t, x) : ℝ²) :=
      (isometry_iff_dist_eq.2 fun a b ↦ by simp [Prod.dist_eq]).isClosedEmbedding
    refine integral_eq_zero_of_hasDerivAt_off (g := fun t ↦ ψ (t, x) * v (t, x)) hN (hcont.comp e.continuous) (hc.comp_isClosedEmbedding e) (fun t ht ↦ ?_) hx
    have h3 := (hψd (t, x)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    refine (h3.mul (h1 t ht x)).congr_deriv ?_
    simp only [Pi.add_apply, Function.comp_apply, id]
    ring
  have a2 : ∫ p, (ψ p * D p (0, 1) + v p * fderiv ℝ ψ p (0, 1)) = 0 := by
    have hi1 := (i1 (0, 1)).add (i2 (0, 1))
    refine (integral_prod _ hi1).trans (integral_eq_zero_of_ae ?_)
    filter_upwards [hi1.prod_right_ae] with t ht
    have e : IsClosedEmbedding fun x : ℝ ↦ ((t, x) : ℝ²) :=
      (isometry_iff_dist_eq.2 fun a b ↦ by simp [Prod.dist_eq]).isClosedEmbedding
    refine integral_eq_zero_of_hasDerivAt_off (g := fun x ↦ ψ (t, x) * v (t, x)) countable_empty (hcont.comp e.continuous) (hc.comp_isClosedEmbedding e) (fun x _ ↦ ?_) ht
    have h3 := (hψd (t, x)).comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    refine (h3.mul (h2 t x)).congr_deriv ?_
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  rw [integral_add (i1 _) (i2 _)] at a1 a2
  have e1 : ∀ L : ℝ² →L[ℝ] ℝ, L z = z.1 * L (1, 0) + z.2 * L (0, 1) := fun L ↦ by
    conv_lhs => rw [eq_smul_add z, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have e2 : ∫ p, ψ p * D p z = z.1 * (∫ p, ψ p * D p (1, 0)) + z.2 * ∫ p, ψ p * D p (0, 1) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((i1 _).const_mul _) ((i1 _).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [e1 (D p)]; ring
  have e3 : ∫ p, v p * fderiv ℝ ψ p z = z.1 * (∫ p, v p * fderiv ℝ ψ p (1, 0)) + z.2 * ∫ p, v p * fderiv ℝ ψ p (0, 1) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((i2 _).const_mul _) ((i2 _).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [e1 (fderiv ℝ ψ p)]; ring
  rw [e2, e3]
  linear_combination z.1 * a1 + z.2 * a2

/-! ### The profile `exp(-∫_u^1 ds/φ)` -/

variable {ω : ℝ → ℝ}

/-- On a form `α` which is zero on `(f, 1)`, the operator `*` of `-(du + (1 - f) dx)² + dx²` is the identity. -/
theorem apply_star_bubbleForm {f : ℝ} {α : ℝ² →L[ℝ] ℝ} (hα : α (f, 1) = 0) (z : ℝ²) : α (star (bubbleForm f) z) = α z := by
  have hd : formDet (bubbleForm f) = -1 := by simp only [formDet, bubbleForm_apply]; ring
  have e1 : ∀ v : ℝ², α v = v.1 * α (1, 0) + v.2 * α (0, 1) := fun v ↦ by
    conv_lhs => rw [eq_smul_add v, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [e1] at hα
  rw [star_apply, hd, e1, e1 z, bubbleForm_apply, bubbleForm_apply]
  simp only [abs_neg, abs_one, Real.sqrt_one, inv_one, one_mul, mul_zero, mul_one, zero_add, add_zero] at hα ⊢
  linear_combination (-(z.1 + (1 - f) * z.2) - z.2) * hα

/-- `Ψ(u) = exp(-∫_u^1 ds/φ(s))` for `u > 0`, and `0` for `u ≤ 0`. -/
def slowProfile (ω : ℝ → ℝ) (u : ℝ) : ℝ := if 0 < u then Real.exp (-∫ s in u..1, (profile ω s)⁻¹) else 0

theorem slowProfile_of_pos {u : ℝ} (hu : 0 < u) : slowProfile ω u = Real.exp (-∫ s in u..1, (profile ω s)⁻¹) := if_pos hu
theorem slowProfile_of_nonpos {u : ℝ} (hu : u ≤ 0) : slowProfile ω u = 0 := if_neg (not_lt.2 hu)
theorem slowProfile_nonneg (u : ℝ) : 0 ≤ slowProfile ω u := by unfold slowProfile; split_ifs <;> positivity
theorem slowProfile_one : slowProfile ω 1 = 1 := by rw [slowProfile_of_pos one_pos]; simp

section Profile

variable (h : IsModulus ω)
include h

theorem isModulus_profile : IsModulus (profile ω) :=
  ⟨(continuous_profile h).continuousOn, fun a ha b hb hab ↦ min_le_min (h.monotoneOn (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 (abs_nonneg _)) (by
    rw [abs_of_nonneg (show (0 : ℝ) ≤ a from ha), abs_of_nonneg (show (0 : ℝ) ≤ b from hb)]; exact hab)) le_rfl, profile_zero h, fun _ hs ↦ profile_pos h hs.ne'⟩

theorem osgood_profile (hO : Osgood ω) : Osgood (profile ω) := fun hI ↦ hO <| by
  refine Integrable.mono' hI ?_ ?_
  · exact ContinuousOn.aestronglyMeasurable (fun s hs ↦ (((h.continuousOn s hs.1.le).mono fun _ hs ↦ hs.1.le).inv₀ (h.pos s hs.1).ne')) measurableSet_Ioc
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.2 (h.pos s hs.1).le)]
    refine inv_anti₀ (profile_pos h hs.1.ne') ?_
    rw [profile, abs_of_pos hs.1]; exact min_le_left _ _

theorem hasDerivAt_slowProfile {u : ℝ} (hu : u ≠ 0) : HasDerivAt (slowProfile ω) (slowProfile ω u / profile ω u) u := by
  rcases lt_or_gt_of_ne hu with h0 | h0
  · rw [slowProfile_of_nonpos h0.le, zero_div]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h0] with s hs using slowProfile_of_nonpos (le_of_lt hs)
  · have hm := isModulus_profile h
    have hc : ContinuousOn (fun s ↦ (profile ω s)⁻¹) (Ioi 0) := fun s hs ↦
      ((continuous_profile h).continuousWithinAt).inv₀ (profile_pos h (ne_of_gt hs)).ne'
    have hi : IntervalIntegrable (fun s ↦ (profile ω s)⁻¹) volume u 1 :=
      (hc.mono fun s hs ↦ (lt_min h0 one_pos).trans_le hs.1).intervalIntegrable
    have h1 := (intervalIntegral.integral_hasDerivAt_left hi (hc.stronglyMeasurableAtFilter isOpen_Ioi u h0) (hc.continuousAt (Ioi_mem_nhds h0))).neg.exp
    have h2 : slowProfile ω =ᶠ[𝓝 u] fun u ↦ Real.exp (-∫ s in u..1, (profile ω s)⁻¹) := by
      filter_upwards [Ioi_mem_nhds h0] with s hs using slowProfile_of_pos hs
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    rw [slowProfile_of_pos h0, neg_neg]; rfl

/-- **It is continuous**, by Osgood's condition. -/
theorem continuous_slowProfile (hO : Osgood ω) : Continuous (slowProfile ω) := by
  refine continuous_iff_continuousAt.2 fun u ↦ ?_
  rcases eq_or_ne u 0 with rfl | hu
  · have h1 := ((isModulus_profile h).osgood_iff_tendsto.1 (osgood_profile h hO))
    have h2 : Tendsto (slowProfile ω) (𝓝[≤] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (slowProfile_of_nonpos hs).symm)
    have h3 : Tendsto (slowProfile ω) (𝓝[>] 0) (𝓝 0) := by
      refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (slowProfile_of_pos hs).symm
    have h4 := h2.sup h3
    rw [nhdsLE_sup_nhdsGT] at h4
    rwa [ContinuousAt, slowProfile_of_nonpos le_rfl]
  · exact (hasDerivAt_slowProfile h hu).continuousAt

theorem integrableOn_slowProfile' (hO : Osgood ω) (r : ℝ) : IntegrableOn (fun u ↦ slowProfile ω u / profile ω u) (Icc (-r) r) := by
  have h1 : IntegrableOn (fun u ↦ slowProfile ω u / profile ω u) (Iic 0) :=
    integrableOn_zero.congr_fun (fun u hu ↦ by rw [slowProfile_of_nonpos hu, zero_div]) measurableSet_Iic
  have h2 : IntegrableOn (fun u ↦ slowProfile ω u / profile ω u) (Ioc 0 r) :=
    intervalIntegral.integrableOn_deriv_of_nonneg (continuous_slowProfile h hO).continuousOn (fun u hu ↦ hasDerivAt_slowProfile h hu.1.ne')
      fun u _ ↦ div_nonneg (slowProfile_nonneg u) (profile_nonneg h u)
  refine (h1.union h2).mono_set fun u hu ↦ ?_
  rcases le_or_gt u 0 with h3 | h3
  exacts [Or.inl h3, Or.inr ⟨h3, hu.2⟩]

/-! ### The solution -/

omit h in
/-- **The solution** `e^{-x} Ψ(u)`. -/
def slowWave (ω : ℝ → ℝ) (p : ℝ²) : ℝ := Real.exp (-p.2) * slowProfile ω p.1

omit h in
/-- Its differential `e^{-x} (Ψ(u)/φ(u) du - Ψ(u) dx)`. -/
def slowDiff (ω : ℝ → ℝ) (p : ℝ²) : ℝ² →L[ℝ] ℝ :=
  Real.exp (-p.2) • ((slowProfile ω p.1 / profile ω p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ - slowProfile ω p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

omit h in
theorem slowDiff_apply (p v : ℝ²) : slowDiff ω p v = Real.exp (-p.2) * (slowProfile ω p.1 / profile ω p.1 * v.1 - slowProfile ω p.1 * v.2) := by
  simp [slowDiff]

theorem continuous_slowWave (hO : Osgood ω) : Continuous (slowWave ω) :=
  (Real.continuous_exp.comp continuous_snd.neg).mul ((continuous_slowProfile h hO).comp continuous_fst)

theorem integrableOn_slowDiff (hO : Osgood ω) {W : Set ℝ²} (hW : Bornology.IsBounded W) : IntegrableOn (slowDiff ω) W := by
  obtain ⟨r, hr⟩ := hW.subset_closedBall 0
  set Q : Set ℝ² := Icc (-r) r ×ˢ Icc (-r) r with hQ
  have hWQ : W ⊆ Q := fun p hp ↦ by
    have h1 := hr hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at h1
    exact h1
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  refine IntegrableOn.mono_set ?_ hWQ
  have hP : IntegrableOn (fun p : ℝ² ↦ slowProfile ω p.1 / profile ω p.1) Q := by
    have hμ : (volume.restrict Q : Measure ℝ²) = (volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (-r) r)) := by
      rw [Measure.prod_restrict]; rfl
    rw [IntegrableOn, hμ]
    exact (integrableOn_slowProfile' h hO r).comp_fst _
  have h1 : IntegrableOn (fun p : ℝ² ↦ (slowProfile ω p.1 / profile ω p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ - slowProfile ω p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) Q := by
    refine (hP.smul_const _).sub (ContinuousOn.integrableOn_compact hQc ?_)
    exact (((continuous_slowProfile h hO).comp continuous_fst).smul continuous_const).continuousOn
  exact h1.continuousOn_smul (Real.continuous_exp.comp continuous_snd.neg).continuousOn hQc

/-- **It is a weak solution on each bounded set.** -/
theorem isWeakWaveOn_slowWave (hO : Osgood ω) {W : Set ℝ²} (hW : Bornology.IsBounded W) : IsWeakWaveOn (modulusMetric h).form (slowWave ω) (slowDiff ω) W := by
  refine isWeakWaveOn_of_star_eq (fun x _ ↦ isLorentzForm_bubbleForm _) (continuous_slowWave h hO).continuousOn
    (isWeakDeriv_of_lines (countable_singleton (0 : ℝ)) (continuous_slowWave h hO) (integrableOn_slowDiff h hO hW) (fun s hs x ↦ ?_) fun s x ↦ ?_)
    (Eventually.of_forall fun p _ z ↦ ?_)
  · refine ((hasDerivAt_slowProfile h hs).const_mul (Real.exp (-x))).congr_deriv ?_
    rw [slowDiff_apply]; simp
  · have h1 : HasDerivAt (fun x ↦ Real.exp (-x)) (Real.exp (-x) * -1) x := (hasDerivAt_neg x).exp
    refine (h1.mul_const (slowProfile ω s)).congr_deriv ?_
    rw [slowDiff_apply]; simp
  · refine apply_star_bubbleForm ?_ z
    rw [slowDiff_apply]
    rcases eq_or_ne p.1 0 with h0 | h0
    · rw [slowProfile_of_nonpos h0.le]; simp
    · rw [div_mul_cancel₀ _ (profile_pos h h0).ne']; simp

/-- **`e^{-x} Ψ(u)` is a weak solution on `ℝ²`**, in the class of the continuous functions of `W^{1,1}_loc`. -/
theorem slowWave_isSolution (hO : Osgood ω) : (weakWaveEquation (modulusMetric h) .all).IsSolution (slowWave ω) :=
  weakWaveEquation_plane_iff.2 fun _ ↦ ⟨trivial, _, _, Metric.isOpen_ball, Metric.mem_ball_self one_pos, isWeakWaveOn_slowWave h hO Metric.isBounded_ball⟩

/-- `Ψ(u) ≥ c √u` near `0`, if `ω(s)/s → ∞`. -/
theorem exists_sqrt_le_slowProfile (hlim : Tendsto (fun s ↦ ω s / s) (𝓝[>] 0) atTop) : ∃ c > 0, ∃ r > 0, ∀ u ∈ Ioo 0 r, c * √u ≤ slowProfile ω u := by
  obtain ⟨r₁, hr₁, hr₂⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hlim.eventually_ge_atTop 2)
  have hr₁ : 0 < r₁ := hr₁
  set r := min (r₁ / 2) (1 / 2) with hr
  have hr0 : 0 < r := by positivity
  have hrr : r < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hr1 : r ≤ 1 / 2 := min_le_right _ _
  have hφ : ∀ s, 0 < s → s ≤ r → 2 * s ≤ profile ω s := fun s hs hsr ↦ by
    have h1 : 2 ≤ ω s / s := hr₂ ⟨hs, hsr.trans_lt hrr⟩
    rw [le_div_iff₀ hs] at h1
    rw [profile, abs_of_pos hs]
    exact le_min h1 (by linarith)
  have hm := isModulus_profile h
  set I := ∫ s in r..1, (profile ω s)⁻¹ with hI
  refine ⟨Real.exp (-I) / √r, by positivity, r, hr0, fun u hu ↦ ?_⟩
  rw [slowProfile_of_pos hu.1]
  have hi : ∀ a b, 0 < a → a ≤ b → IntervalIntegrable (fun s ↦ (profile ω s)⁻¹) volume a b := fun a b ha hab ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hm.integrableOn_inv ha b)
  have h1 : ∫ s in u..1, (profile ω s)⁻¹ = (∫ s in u..r, (profile ω s)⁻¹) + I :=
    (intervalIntegral.integral_add_adjacent_intervals (hi u r hu.1 hu.2.le) (hi r 1 hr0 (by linarith))).symm
  have h2 : ∫ s in u..r, (profile ω s)⁻¹ ≤ Real.log (r / u) / 2 := by
    have h3 : ∫ s in u..r, s⁻¹ * 2⁻¹ = Real.log (r / u) / 2 := by
      rw [intervalIntegral.integral_mul_const, integral_inv_of_pos hu.1 hr0]; rfl
    rw [← h3]
    refine intervalIntegral.integral_mono_on hu.2.le (hi u r hu.1 hu.2.le) ?_ fun s hs ↦ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hu.2.le]
      exact (continuousOn_id.inv₀ fun s hs ↦ (hu.1.trans_le hs.1).ne').mul continuousOn_const
    · have hs0 := hu.1.trans_le hs.1
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) (by rw [mul_comm]; exact hφ s hs0 hs.2)
  have h3 : √u / √r = Real.exp (-(Real.log (r / u) / 2)) := by
    rw [← Real.sqrt_div hu.1.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hu.1 hr0), Real.log_div hu.1.ne' hr0.ne', Real.log_div hr0.ne' hu.1.ne']
    congr 1; ring
  have h4 : Real.exp (-I) / √r * √u = Real.exp (-I) * Real.exp (-(Real.log (r / u) / 2)) := by rw [← h3]; ring
  rw [h4, ← Real.exp_add, h1]
  exact Real.exp_le_exp.2 (by linarith)

/-- **It is not Lipschitz near any point `(0, x)`**, if `ω(s)/s → ∞` at `0`. -/
theorem slowWave_not_lipschitz (hlim : Tendsto (fun s ↦ ω s / s) (𝓝[>] 0) atTop) (x : ℝ) : ¬ GermClass.lipschitz.mem (slowWave ω) (0, x) := by
  rintro ⟨K, s, hs, hK⟩
  obtain ⟨c, hc, r, hr, hΨ⟩ := exists_sqrt_le_slowProfile h hlim
  have hcont : ContinuousAt (fun u : ℝ ↦ ((u, x) : ℝ²)) 0 := by fun_prop
  have h1 : ∀ᶠ u : ℝ in 𝓝[>] 0, (u, x) ∈ s := nhdsWithin_le_nhds (hcont.eventually hs)
  have hcx : 0 < Real.exp (-x) * c := by positivity
  have h2 : ∀ᶠ u : ℝ in 𝓝[>] 0, K * √u < Real.exp (-x) * c := by
    have h3 : Tendsto (fun u : ℝ ↦ K * √u) (𝓝 0) (𝓝 0) := by
      have : Continuous fun u : ℝ ↦ K * √u := by fun_prop
      simpa using this.tendsto 0
    exact nhdsWithin_le_nhds (h3.eventually (gt_mem_nhds hcx))
  obtain ⟨u, hus, hu2, hu⟩ := (h1.and (h2.and (Ioo_mem_nhdsGT hr))).exists
  have h3 := hK.dist_le_mul _ hus _ (mem_of_mem_nhds hs)
  have h4 : slowWave ω (0, x) = 0 := by rw [slowWave, slowProfile_of_nonpos le_rfl, mul_zero]
  have h5 : dist ((u, x) : ℝ²) (0, x) = u := by simp [Prod.dist_eq, abs_of_pos hu.1, hu.1.le]
  rw [h4, h5, Real.dist_eq, sub_zero] at h3
  have h6 : Real.exp (-x) * (c * √u) ≤ slowWave ω (u, x) := mul_le_mul_of_nonneg_left (hΨ u hu) (Real.exp_pos _).le
  have h7 := (le_abs_self _).trans h3
  have h8 := Real.mul_self_sqrt hu.1.le
  have h9 := Real.sqrt_pos.2 hu.1
  have h10 := mul_lt_mul_of_pos_right hu2 h9
  have h11 : K * √u * √u = K * u := by rw [mul_assoc, h8]
  linarith

end Profile

/-- **The instance.** For the log-Lipschitz metric of `Lorentz.logTime`, which is not locally Lipschitz: `e^{-x} Ψ(u)` is a continuous weak solution with a weak derivative in `L¹_loc`, it is not constant, and it is not Lipschitz
near any point `(0, x)`; and the closed light cones dominate the equation at this solution, as at all the others. -/
theorem logTime_dominates : ¬ (modulusMetric isConcaveModulus_logModulus.isModulus).IsLocallyLipschitz ∧
    (modulusMetric isConcaveModulus_logModulus.isModulus).HasGlobalModulus logModulus ∧
    (weakWaveEquation (modulusMetric isConcaveModulus_logModulus.isModulus) .all).IsSolution (slowWave logModulus) ∧
    slowWave logModulus (0, 0) ≠ slowWave logModulus (1, 0) ∧ (∀ x, ¬ GermClass.lipschitz.mem (slowWave logModulus) (0, x)) ∧
    (modulusTime isConcaveModulus_logModulus.isModulus).coneCausality.Dominates (weakWaveEquation (modulusMetric isConcaveModulus_logModulus.isModulus) .all) (slowWave logModulus) ∧
    (modulusTime isConcaveModulus_logModulus.isModulus).coneCausality.DominatesEquation (weakWaveEquation (modulusMetric isConcaveModulus_logModulus.isModulus) .all) := by
  have h := isConcaveModulus_logModulus
  have hg : (modulusMetric h.isModulus).HasGlobalModulus logModulus := modulusMetric_form_sub_le h
  have hs := slowWave_isSolution h.isModulus osgood_logModulus
  have hdom := coneCausality_dominates_of_logLipschitz (modulusTime h.isModulus) hg.hasLocalModulus .all
  refine ⟨modulusMetric_not_isLocallyLipschitz _ tendsto_logModulus_div, hg, hs, ?_, slowWave_not_lipschitz h.isModulus tendsto_logModulus_div, hdom _ hs, hdom⟩
  simp [slowWave, slowProfile_one, slowProfile_of_nonpos]

end Lorentz.RoughWaves
