import Lorentz.CausalBubble.Relations
import Lorentz.MetricCone.Lipschitz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A continuous metric in dimension 3 for which the two `≤` differ

Programme target `T-cone-metric-instance` (DEC-343); it bears on OQ-180, which is not ruled. No label.

On `ℝ × ℂ` take `-dt² + |A_z dz|²`, where `A_z v = v + κ ⟨z, v⟩ i z` is a small shear, `κ = 2 θ'(|z|²)`, `θ(q) = log log (2 + 1/q)`. Off `z = 0` it is
the pull-back of Minkowski's metric by `(t, z) ↦ (t, z e^{iθ(|z|²)})`; `|A_z - 1| → 0` when `z → 0`, because the spiral turns so slowly, so the metric
is **continuous**, and equal to Minkowski's at `z = 0`. The straight null line through the axis becomes the spiral
`t ↦ (t, t e^{-iθ(t²)})`, which is Lipschitz and has no tangent at `t = 0`.

* `spiral_coneLe`: it is a causal curve of the cones: `(-ρ, c(-ρ)) ≤ (ρ, c(ρ))` for the locally Lipschitz curves, inside any open set that contains it.
* `spiral_not_le`: **no chain of C¹ causal arcs joins these two points**, in the whole space. An arc is C¹ over `[0, 1]`, one-sided at the ends, and
  its velocity is causal, so not zero, at every point, the ends included; the proof uses the velocity from the left where the arc meets the axis.
* `spiral_causality_ne`: the two causalities differ.
* `spiral_not_closed`, `spiral_not_isLocallyClosedLE`: about the point `(0, 0)` of the axis **the `≤` of piecewise C¹ curves is closed on no open set**. The limit
  pair of `≤_V` is not even in `≤` of the whole space, so local causal closedness (DEC-148) fails in each of its readings: `≤_V` closed in `V × V`,
  `≤_M` closed near every point, limits in `≤_V` related in `M`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Relation MeasureTheory Complex
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Spiral

/-! ### The angle -/

/-- The angle `log log (2 + 1/q)`, `q = |z|²`. -/
def angle (q : ℝ) : ℝ := Real.log (Real.log (2 + q⁻¹))

/-- Twice its derivative. -/
def kap (q : ℝ) : ℝ := -2 / (q * (2 * q + 1) * Real.log (2 + q⁻¹))

theorem log_two_add_pos {q : ℝ} (hq : 0 < q) : 0 < Real.log (2 + q⁻¹) :=
  Real.log_pos (by have := inv_pos.2 hq; linarith)

theorem hasDerivAt_angle {q : ℝ} (hq : 0 < q) : HasDerivAt angle (kap q / 2) q := by
  have h0 : 0 < 2 + q⁻¹ := by have := inv_pos.2 hq; linarith
  have h1 := ((hasDerivAt_inv hq.ne').const_add 2).log h0.ne'
  have h2 := h1.log (log_two_add_pos hq).ne'
  refine h2.congr_deriv ?_
  have h3 := (log_two_add_pos hq).ne'
  have h4 : (2 * q + 1) ≠ 0 := by positivity
  rw [kap]
  field_simp

/-- The angle takes every large value at a small `q`. -/
theorem exists_angle_eq {r : ℝ} (hr : 0 < r) : ∃ x₀ : ℝ, ∀ x ≥ x₀, ∃ q, 0 < q ∧ q < r ∧ angle q = x := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (((Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop).eventually_gt_atTop (2 + r⁻¹)))
  refine ⟨x₀, fun x hx ↦ ?_⟩
  have h1 : 2 + r⁻¹ < Real.exp (Real.exp x) := hx₀ x hx
  have h2 : r⁻¹ < Real.exp (Real.exp x) - 2 := by linarith
  have h3 : 0 < Real.exp (Real.exp x) - 2 := (inv_pos.2 hr).trans h2
  refine ⟨(Real.exp (Real.exp x) - 2)⁻¹, inv_pos.2 h3, by simpa using inv_strictAnti₀ (inv_pos.2 hr) h2, ?_⟩
  rw [angle, inv_inv, add_sub_cancel, Real.log_exp, Real.log_exp]

/-! ### The shear -/

/-- The scalar product of the plane. -/
def dot (z : ℂ) : ℂ →L[ℝ] ℝ := z.re • Complex.reCLM + z.im • Complex.imCLM

theorem dot_apply (z v : ℂ) : dot z v = z.re * v.re + z.im * v.im := by simp [dot]

/-- `A_z v = v + κ ⟨z, v⟩ i z`. -/
def shear (z : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ + kap (normSq z) • (dot z).smulRight (I * z)

theorem shear_apply (z v : ℂ) : shear z v = v + (kap (normSq z) * dot z v : ℝ) * (I * z) := by
  simp [shear, mul_assoc]

theorem shear_zero : shear 0 = ContinuousLinearMap.id ℝ ℂ := by ext v; simp [shear_apply]

/-- A rotation commutes with the shears. -/
theorem shear_mul {e : ℂ} (he : normSq e = 1) (z v : ℂ) : shear (e * z) (e * v) = e * shear z v := by
  have h : dot (e * z) (e * v) = dot z v := by
    rw [normSq_apply] at he
    simp only [dot_apply, mul_re, mul_im]
    linear_combination (z.re * v.re + z.im * v.im) * he
  rw [shear_apply, shear_apply, h, normSq_mul, he, one_mul]
  ring

/-- The inverse shear. -/
theorem shear_unshear (z v : ℂ) : shear z (v - (kap (normSq z) * dot z v : ℝ) * (I * z)) = v := by
  have h : dot z (v - (kap (normSq z) * dot z v : ℝ) * (I * z)) = dot z v := by
    simp only [dot_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  rw [shear_apply, h]; ring

theorem shear_injective {z v : ℂ} (h : shear z v = 0) : v = 0 := by
  have h1 : dot z (shear z v) = dot z v := by
    rw [shear_apply]
    simp only [dot_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  rw [h, map_zero] at h1
  rw [shear_apply, ← h1] at h
  simpa using h

/-- `|A_z - 1| ≤ 2 / log (2 + 1/|z|²)`. -/
theorem norm_shear_sub_le {z : ℂ} (hz : z ≠ 0) : ‖shear z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 2 / Real.log (2 + (normSq z)⁻¹) := by
  have hq := normSq_pos.2 hz
  have hL := log_two_add_pos hq
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 : (shear z - ContinuousLinearMap.id ℝ ℂ) v = (kap (normSq z) * dot z v : ℝ) * (I * z) := by
    rw [_root_.sub_apply, shear_apply]; simp
  have h2 : |dot z v| ≤ ‖z‖ * ‖v‖ := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, dot_apply]
    nlinarith [sq_nonneg (z.re * v.im - z.im * v.re)]
  rw [h1, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_mul]
  have h3 : |kap (normSq z)| * normSq z ≤ 2 / Real.log (2 + (normSq z)⁻¹) := by
    rw [kap, abs_div, abs_neg, abs_two, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hL]
    nlinarith [mul_pos hq hL, mul_pos (mul_pos hq hq) hL]
  calc |kap (normSq z)| * |dot z v| * ‖z‖ ≤ |kap (normSq z)| * (‖z‖ * ‖v‖) * ‖z‖ := by gcongr
    _ = |kap (normSq z)| * normSq z * ‖v‖ := by rw [normSq_eq_norm_sq]; ring
    _ ≤ _ := by gcongr

theorem continuousOn_kap : ContinuousOn kap (Ioi 0) := by
  intro q hq
  have hq : 0 < q := hq
  have h0 : 2 + q⁻¹ ≠ 0 := by have := inv_pos.2 hq; positivity
  have h1 : ContinuousAt (fun q : ℝ ↦ Real.log (2 + q⁻¹)) q := (continuousAt_const.add (continuousAt_inv₀ hq.ne')).log h0
  exact (continuousAt_const.div ((continuousAt_id.mul (by fun_prop)).mul h1)
    (by have := log_two_add_pos hq; change q * (2 * q + 1) * _ ≠ 0; positivity)).continuousWithinAt

/-- **The shears depend continuously on the point**, the axis included. -/
theorem continuous_shear : Continuous shear := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  rcases eq_or_ne z 0 with rfl | hz
  · have h1 : Tendsto (fun z : ℂ ↦ 2 / Real.log (2 + (normSq z)⁻¹)) (𝓝[≠] 0) (𝓝 0) := by
      have h2 : Tendsto (fun z : ℂ ↦ normSq z) (𝓝[≠] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := continuous_normSq.tendsto (0 : ℂ)
          rw [map_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz using normSq_pos.2 hz
      have h3 := tendsto_inv_nhdsGT_zero.comp h2
      exact Tendsto.const_div_atTop (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 h3)) 2
    rw [ContinuousAt, ← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
    refine ⟨?_, tendsto_pure_nhds _ _⟩
    rw [shear_zero, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1
    filter_upwards [self_mem_nhdsWithin] with z hz using norm_shear_sub_le hz
  · have h1 : ContinuousAt (fun z : ℂ ↦ kap (normSq z)) z :=
      ContinuousAt.comp (f := fun z : ℂ ↦ normSq z) (continuousOn_kap.continuousAt (Ioi_mem_nhds (normSq_pos.2 hz)))
        continuous_normSq.continuousAt
    have h2 : Continuous dot := by unfold dot; fun_prop
    have h3 : Continuous fun z : ℂ ↦ (dot z).smulRight (I * z) :=
      ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ).continuous.comp h2).clm_apply (by fun_prop)
    exact continuousAt_const.add (h1.smul h3.continuousAt)

/-! ### The metric -/

/-- `(t, v) ↦ (t, A_z v)`. -/
def frame (p : ℝ × ℂ) : (ℝ × ℂ) →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap (shear p.2)

theorem frame_apply (p v : ℝ × ℂ) : frame p v = (v.1, shear p.2 v.2) := rfl

/-- The form `-dt² + |A_z dz|²`. -/
def spiralField (p : ℝ × ℂ) : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ := (minkowskiForm ℂ).bilinearComp (frame p) (frame p)

theorem spiralField_apply (p v w : ℝ × ℂ) :
    spiralField p v w = -(v.1 * w.1) + inner ℝ (shear p.2 v.2) (shear p.2 w.2) := by
  change minkowskiForm ℂ (frame p v) (frame p w) = _
  rw [minkowskiForm_apply, frame_apply, frame_apply]

theorem isLorentzForm_spiralField (p : ℝ × ℂ) : IsLorentzForm (spiralField p) :=
  IsLorentzForm.bilinearComp ((minkowski ℂ).isLorentzForm_form p)
    (Q := fun v ↦ (v.1, v.2 - (kap (normSq p.2) * dot p.2 v.2 : ℝ) * (I * p.2)))
    (fun v ↦ by rw [frame_apply, shear_unshear])
    fun v hv ↦ by
      rw [frame_apply] at hv
      have h1 : v.1 = 0 := congrArg Prod.fst hv
      have h2 : shear p.2 v.2 = 0 := congrArg Prod.snd hv
      exact Prod.ext h1 (shear_injective h2)

theorem continuous_spiralField : Continuous spiralField := by
  have h1 : Continuous frame := by
    have h : ∀ p, frame p = (ContinuousLinearMap.inl ℝ ℝ ℂ).comp (ContinuousLinearMap.fst ℝ ℝ ℂ) +
        (ContinuousLinearMap.inr ℝ ℝ ℂ).comp ((shear p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) := fun p ↦ by
      ext v <;> simp [frame_apply]
    simp only [show frame = _ from funext h]
    exact continuous_const.add (continuous_const.clm_comp ((continuous_shear.comp continuous_snd).clm_comp continuous_const))
  have h2 : ∀ p, spiralField p = ((((minkowskiForm ℂ).comp (frame p)).flip).comp (frame p)).flip := fun _ ↦ rfl
  simp only [show spiralField = _ from funext h2]
  have hf : Continuous (ContinuousLinearMap.flip : ((ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ) → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (ℝ × ℂ) (ℝ × ℂ) ℝ).continuous
  exact hf.comp ((hf.comp (continuous_const.clm_comp h1)).clm_comp h1)

/-- **The metric**: continuous. -/
def spiralMetric : Metric (ℝ × ℂ) (ℝ × ℂ) := Metric.ofFormSpace spiralField isLorentzForm_spiralField continuous_spiralField

/-- Time-oriented by `∂_t`. -/
def spiralTime : TimeOrientation spiralMetric :=
  TimeOrientation.ofFieldSpace (fun _ ↦ ((1, 0) : ℝ × ℂ)) continuous_const fun x ↦ by
    change spiralField x (1, 0) (1, 0) < 0
    rw [spiralField_apply]; simp

theorem isFutureCausal_iff {p : ℝ × ℂ} (v : TangentSpace 𝓘(ℝ, ℝ × ℂ) p) : spiralTime.IsFutureCausal v ↔
    0 < (v : ℝ × ℂ).1 ∧ ‖shear p.2 (v : ℝ × ℂ).2‖ ≤ (v : ℝ × ℂ).1 := by
  change ((v : ℝ × ℂ) ≠ 0 ∧ spiralField p (v : ℝ × ℂ) (v : ℝ × ℂ) ≤ 0) ∧ spiralField p (1, 0) (v : ℝ × ℂ) < 0 ↔ _
  obtain ⟨t, z⟩ := (v : ℝ × ℂ)
  simp only [spiralField_apply, map_zero, inner_zero_left, one_mul, add_zero, neg_lt_zero, real_inner_self_eq_norm_sq]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨h2, abs_le_of_sq_le_sq' (by nlinarith) h2.le |>.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun h ↦ h1.ne' (congrArg Prod.fst h), by nlinarith [norm_nonneg (shear p.2 z)]⟩, h1⟩

/-! ### Twisting -/

/-- `z e^{iσθ(|z|²)}`. -/
def twist (σ : ℝ) (z : ℂ) : ℂ := exp ((σ * angle (normSq z) : ℝ) * I) * z

theorem normSq_exp (x : ℝ) : normSq (exp (x * I)) = 1 := by rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]

theorem normSq_twist (σ : ℝ) (z : ℂ) : normSq (twist σ z) = normSq z := by rw [twist, normSq_mul, normSq_exp, one_mul]

theorem norm_twist (σ : ℝ) (z : ℂ) : ‖twist σ z‖ = ‖z‖ := by rw [twist, norm_mul, norm_exp_ofReal_mul_I, one_mul]

@[simp] theorem twist_zero (σ : ℝ) : twist σ 0 = 0 := by simp [twist]

theorem twist_neg (σ : ℝ) (z : ℂ) : twist σ (-z) = -twist σ z := by simp [twist]

theorem twist_twist (z : ℂ) : twist (-1) (twist 1 z) = z := by
  rw [twist, normSq_twist, twist, ← mul_assoc, ← exp_add]
  simp

theorem twist_twist' (z : ℂ) : twist 1 (twist (-1) z) = z := by
  rw [twist, normSq_twist, twist, ← mul_assoc, ← exp_add]
  simp

/-- The derivative of a twisted curve. -/
theorem hasDerivWithinAt_twist (σ : ℝ) {z : ℝ → ℂ} {v : ℂ} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt z v s t) (hz : z t ≠ 0) :
    HasDerivWithinAt (fun t ↦ twist σ (z t)) (exp ((σ * angle (normSq (z t)) : ℝ) * I) *
      (v + (σ * (kap (normSq (z t)) * dot (z t) v) : ℝ) * (I * z t))) s t := by
  have h1 : HasDerivWithinAt (fun t ↦ normSq (z t)) (2 * dot (z t) v) s t := by
    have hr := (Complex.reCLM.hasFDerivAt (x := z t)).comp_hasDerivWithinAt t h
    have hi := (Complex.imCLM.hasFDerivAt (x := z t)).comp_hasDerivWithinAt t h
    have := (hr.mul hr).add (hi.mul hi)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) ?_
    · simp only [Function.comp_apply, reCLM_apply, imCLM_apply, dot_apply]; ring
    · simp [normSq_apply]
    · simp [normSq_apply]
  have h2 := ((hasDerivAt_angle (normSq_pos.2 hz)).comp_hasDerivWithinAt t h1).const_mul σ
  have h3 := ((h2.ofReal_comp).mul_const I).cexp
  refine (h3.mul h).congr_deriv ?_
  simp only [Function.comp_apply]
  push_cast
  ring

/-- **The untwisting is an isometry off the axis.** -/
theorem norm_deriv_twist (z v : ℂ) : ‖exp ((1 * angle (normSq z) : ℝ) * I) *
    (v + (1 * (kap (normSq z) * dot z v) : ℝ) * (I * z))‖ = ‖shear z v‖ := by
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, one_mul, shear_apply]

/-- **The twist of a curve with velocity `d` has a velocity of `g`-length `|d|`.** -/
theorem norm_shear_deriv_twist (w d : ℂ) : ‖shear (twist (-1) w) (exp ((-1 * angle (normSq w) : ℝ) * I) *
    (d + (-1 * (kap (normSq w) * dot w d) : ℝ) * (I * w)))‖ = ‖d‖ := by
  rw [show d + (-1 * (kap (normSq w) * dot w d) : ℝ) * (I * w) = d - (kap (normSq w) * dot w d : ℝ) * (I * w) by push_cast; ring,
    twist, shear_mul (normSq_exp _), shear_unshear, norm_mul, norm_exp_ofReal_mul_I, one_mul]

/-! ### The spiral is a causal curve of the cones -/

/-- The spiral `c(t) = t e^{-iθ(t²)}`. -/
def spiral (t : ℝ) : ℂ := twist (-1) t

theorem norm_spiral (t : ℝ) : ‖spiral t‖ = |t| := by rw [spiral, norm_twist, norm_real, Real.norm_eq_abs]

theorem spiral_neg (t : ℝ) : spiral (-t) = -spiral t := by rw [spiral, ofReal_neg, twist_neg]; rfl

/-- The velocity of the spiral at `t ≠ 0`. -/
theorem exists_hasDerivAt_spiral {t : ℝ} (ht : t ≠ 0) :
    ∃ v, HasDerivAt spiral v t ∧ ‖shear (spiral t) v‖ = 1 ∧ ‖v‖ ≤ 1 + 2 / Real.log 2 := by
  have h1 := hasDerivWithinAt_twist (-1) (z := fun t : ℝ ↦ (t : ℂ)) (s := univ) (t := t)
    (ofRealCLM.hasDerivAt.hasDerivWithinAt) (ofReal_ne_zero.2 ht)
  rw [hasDerivWithinAt_univ] at h1
  refine ⟨_, h1, (norm_shear_deriv_twist t (ofRealCLM 1)).trans (by simp), ?_⟩
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have h2 := norm_shear_sub_le (ofReal_ne_zero.2 ht)
  have h3 := (shear t - ContinuousLinearMap.id ℝ ℂ).le_opNorm (ofRealCLM 1)
  have h4 : (shear t - ContinuousLinearMap.id ℝ ℂ) (ofRealCLM 1) = (kap (normSq t) * dot t (ofRealCLM 1) : ℝ) * (I * t) := by
    rw [_root_.sub_apply, shear_apply]; simp
  have h5 : ‖(ofRealCLM 1 : ℂ)‖ = 1 := by simp
  have h6 : 2 / Real.log (2 + (normSq (t : ℂ))⁻¹) ≤ 2 / Real.log 2 := by
    have : 0 < (normSq (t : ℂ))⁻¹ := inv_pos.2 (normSq_pos.2 (ofReal_ne_zero.2 ht))
    exact div_le_div_of_nonneg_left zero_le_two (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two (by linarith))
  rw [h4, h5, mul_one] at h3
  refine (norm_add_le _ _).trans ?_
  rw [h5]
  have h7 : ‖((-1 * (kap (normSq (t : ℂ)) * dot t (ofRealCLM 1)) : ℝ) : ℂ) * (I * t)‖ =
      ‖((kap (normSq (t : ℂ)) * dot t (ofRealCLM 1) : ℝ) : ℂ) * (I * t)‖ := by
    rw [neg_one_mul, ofReal_neg, neg_mul, norm_neg]
  rw [h7]
  linarith

/-- **The spiral is Lipschitz.** -/
theorem norm_spiral_sub_le (s t : ℝ) : ‖spiral t - spiral s‖ ≤ (1 + 2 / Real.log 2) * |t - s| := by
  have hK : 1 ≤ 1 + 2 / Real.log 2 := by have := Real.log_pos one_lt_two; have : 0 < 2 / Real.log 2 := by positivity
                                         linarith
  have hpos : ∀ s t : ℝ, 0 < s → 0 < t → ‖spiral t - spiral s‖ ≤ (1 + 2 / Real.log 2) * |t - s| := fun s t hs ht ↦ by
    have h : ∀ x ∈ Ioi (0 : ℝ), ∃ v, HasDerivWithinAt spiral v (Ioi 0) x ∧ ‖v‖ ≤ 1 + 2 / Real.log 2 := fun x hx ↦ by
      obtain ⟨v, h1, -, h2⟩ := exists_hasDerivAt_spiral (ne_of_gt hx)
      exact ⟨v, h1.hasDerivWithinAt, h2⟩
    choose! f' h1 h2 using h
    simpa [Real.norm_eq_abs] using (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 hs ht
  -- `s < 0 < t` through `0`
  have hmix : ∀ s t : ℝ, s ≤ 0 → 0 ≤ t → ‖spiral t - spiral s‖ ≤ (1 + 2 / Real.log 2) * |t - s| := fun s t hs ht ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_spiral, norm_spiral, abs_of_nonneg ht, abs_of_nonpos hs, abs_of_nonneg (by linarith)]
    nlinarith
  rcases le_or_gt s 0 with hs | hs <;> rcases le_or_gt t 0 with ht | ht
  · rcases hs.eq_or_lt with rfl | hs
    · have := hmix t 0 ht le_rfl
      rwa [norm_sub_rev, abs_sub_comm] at this
    rcases ht.eq_or_lt with rfl | ht
    · exact hmix s 0 hs.le le_rfl
    have := hpos (-s) (-t) (by linarith) (by linarith)
    rwa [spiral_neg, spiral_neg, neg_sub_neg, neg_sub_neg, norm_sub_rev, abs_sub_comm] at this
  · exact hmix s t hs ht.le
  · have := hmix t s ht hs.le
    rwa [norm_sub_rev, abs_sub_comm] at this
  · exact hpos s t hs ht

/-- **The spiral `t ↦ (t, c(t))` is a causal curve of the cones.** -/
theorem spiral_isLipCurve {U : Set (ℝ × ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) (hU : ∀ t ∈ Icc (-ρ) ρ, (t, spiral t) ∈ U) :
    Causal.IsLipCurve spiralTime.conePair.causal.withZero U (fun t ↦ (t, spiral t)) (-ρ) ρ := by
  refine ⟨by linarith, hU, fun t ht ↦ ?_, ?_⟩
  · have h1 : LipschitzWith (max 1 (Real.toNNReal (1 + 2 / Real.log 2))) fun t : ℝ ↦ ((t, spiral t) : ℝ × ℂ) := by
      refine LipschitzWith.id.prodMk (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by have := Real.log_pos one_lt_two; positivity)]
      exact norm_spiral_sub_le y x
    exact ⟨h1.continuous.continuousWithinAt, _, univ, univ_mem, h1.lipschitzOnWith⟩
  · have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht _
    obtain ⟨v, h1, h2, -⟩ := exists_hasDerivAt_spiral ht
    have h3 : HasDerivAt (fun t ↦ ((t, spiral t) : ℝ × ℂ)) (1, v) t := (hasDerivAt_id t).prodMk h1
    refine ⟨h3.differentiableAt.mdifferentiableAt, Or.inl ?_⟩
    rw [Causal.vel_eq_of_hasDerivAt h3]
    exact (isFutureCausal_iff (p := (t, spiral t)) _).2 ⟨one_pos, h2.le⟩

/-- **`(-ρ, c(-ρ)) ≤_U (ρ, c(ρ))` by a locally Lipschitz curve.** -/
theorem spiral_coneLe {U : Opens (ℝ × ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) (hU : ∀ t ∈ Icc (-ρ) ρ, (t, spiral t) ∈ U) :
    spiralTime.coneCausality.le U (-ρ, spiral (-ρ)) (ρ, spiral ρ) :=
  ⟨_, _, _, spiral_isLipCurve hρ hU, rfl, rfl⟩

/-! ### No chain of C¹ arcs -/

section Arc

variable {U : Opens (ℝ × ℂ)} {p q : ℝ × ℂ} {γ : ℝ → ℝ × ℂ}

/-- What a C¹ causal arc is. -/
theorem arc_deriv (h : TimeOrientation.IsArc (fun v ↦ spiralTime.IsFutureCausal v) U γ p q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ v : ℝ × ℂ, HasDerivWithinAt (fun s ↦ (γ s).1) v.1 (Icc 0 1) t ∧ HasDerivWithinAt (fun s ↦ (γ s).2) v.2 (Icc 0 1) t ∧
      0 < v.1 ∧ ‖shear (γ t).2 v.2‖ ≤ v.1 := by
  have h1 := CausalBubble.hasDerivWithinAt_of_contMDiffOn h.contMDiffOn ht
  exact ⟨_, h1.fst, h1.snd, (isFutureCausal_iff _).1 (h.velocity t ht)⟩

theorem arc_strictMonoOn (h : TimeOrientation.IsArc (fun v ↦ spiralTime.IsFutureCausal v) U γ p q) :
    StrictMonoOn (fun s ↦ (γ s).1) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · obtain ⟨v, h1, -⟩ := arc_deriv h ht
    exact h1.continuousWithinAt
  · rw [interior_Icc] at ht
    obtain ⟨v, h1, -, h2, -⟩ := arc_deriv h (Ioo_subset_Icc_self ht)
    rw [(h1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
    exact h2

/-- **The untwisted distance is bounded by the time**, along a C¹ causal arc, whether it meets the axis or not. -/
theorem arc_norm_le (h : TimeOrientation.IsArc (fun v ↦ spiralTime.IsFutureCausal v) U γ p q) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) : ‖twist 1 (γ t).2 - twist 1 (γ s).2‖ ≤ (γ t).1 - (γ s).1 := by
  have hI : Icc s t ⊆ Icc 0 1 := Icc_subset_Icc hs ht
  have hex : ∀ x ∈ Icc (0 : ℝ) 1, ∃ v : ℝ × ℂ, HasDerivWithinAt (fun s ↦ (γ s).1) v.1 (Icc 0 1) x ∧
    HasDerivWithinAt (fun s ↦ (γ s).2) v.2 (Icc 0 1) x ∧ 0 < v.1 ∧ ‖shear (γ x).2 v.2‖ ≤ v.1 := fun x hx ↦ arc_deriv h hx
  choose! v hv1 hv2 hv3 hv4 using hex
  have hici : ∀ x ∈ Ico s t, Icc (0 : ℝ) 1 ∈ 𝓝[Ici x] x := fun x hx ↦
    Icc_mem_nhdsGE_of_mem ⟨hs.trans hx.1, hx.2.trans_le ht⟩
  -- near each point the untwisted curve moves at most at the speed of the time
  have hslope : ∀ x ∈ Ico s t, ∀ r, (v x).1 < r → ∀ᶠ y in 𝓝[>] x, ‖y - x‖⁻¹ * ‖twist 1 (γ y).2 - twist 1 (γ x).2‖ < r := by
    intro x hx r hr
    have hx' := hI (Ico_subset_Icc_self hx)
    have hle : 𝓝[>] x ≤ 𝓝[Ici x] x := nhdsWithin_mono _ Ioi_subset_Ici_self
    have hz := (hv2 x hx').mono_of_mem_nhdsWithin (hici x hx)
    rcases eq_or_ne (γ x).2 0 with h0 | h0
    · have h4 := hv4 x hx'
      rw [h0, shear_zero] at h4
      have := hz.limsup_norm_slope_le (r := r) (lt_of_le_of_lt h4 hr)
      filter_upwards [hle this] with y hy
      rwa [h0, twist_zero, sub_zero, norm_twist, ← sub_zero (γ y).2, ← h0]
    · have h4 := hasDerivWithinAt_twist 1 hz h0
      refine hle (h4.limsup_norm_slope_le (r := r) ?_)
      rw [norm_deriv_twist]
      exact (hv4 x hx').trans_lt hr
  have hcont : ContinuousOn (fun y ↦ twist 1 (γ y).2) (Icc s t) := by
    intro x hx
    have hz := (hv2 x (hI hx)).continuousWithinAt.mono hI
    rcases eq_or_ne (γ x).2 0 with h0 | h0
    · rw [ContinuousWithinAt, h0, twist_zero, tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_twist]
      have := hz.norm
      rw [ContinuousWithinAt, h0, norm_zero] at this
      exact this
    · exact (hasDerivWithinAt_twist 1 ((hv2 x (hI hx)).mono hI) h0).continuousWithinAt
  refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun y ↦ ‖twist 1 (γ y).2 - twist 1 (γ s).2‖)
    (B := fun y ↦ (γ y).1 - (γ s).1) (B' := fun x ↦ (v x).1) (a := s) (b := t) (hcont.sub continuousOn_const).norm (by simp)
    (fun x hx ↦ ((hv1 x (hI hx)).continuousWithinAt.mono hI).sub continuousWithinAt_const)
    (fun x hx ↦ ((hv1 x (hI (Ico_subset_Icc_self hx))).mono_of_mem_nhdsWithin (hici x hx)).sub_const _)
    (fun x hx r hr ↦ ?_) ⟨hst, le_rfl⟩
  refine Eventually.frequently ?_
  filter_upwards [hslope x hx r hr, self_mem_nhdsWithin] with y hy hxy
  have hxy : 0 < y - x := sub_pos.2 hxy
  refine lt_of_le_of_lt ?_ hy
  rw [slope_def_field, Real.norm_of_nonneg hxy.le, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hxy).le
  have := norm_sub_norm_le (twist 1 (γ y).2 - twist 1 (γ s).2) (twist 1 (γ x).2 - twist 1 (γ s).2)
  rwa [sub_sub_sub_cancel_right] at this

/-- The same along `≤` of the package. -/
theorem norm_le_of_le (h : spiralTime.causality.le U p q) : ‖twist 1 q.2 - twist 1 p.2‖ ≤ q.1 - p.1 := by
  have hs : ∀ {p q}, spiralTime.CausalStep U p q → ‖twist 1 q.2 - twist 1 p.2‖ ≤ q.1 - p.1 := by
    rintro p q ⟨γ, h⟩
    have := arc_norm_le h le_rfl zero_le_one le_rfl
    rwa [h.source, h.target] at this
  rcases h with ⟨rfl, -⟩ | h
  · simp
  · induction h with
    | single h => exact hs h
    | @tail b c _ h ih =>
      have h1 := hs h
      have h2 := norm_sub_le_norm_sub_add_norm_sub (twist 1 c.2) (twist 1 b.2) (twist 1 p.2)
      linarith

/-- A chain from `t < 0` to `t ≥ 0` has an arc that crosses `t = 0`. -/
theorem exists_crossing (h : TransGen (spiralTime.CausalStep ⊤) p q) (hp : p.1 < 0) (hq : 0 ≤ q.1) :
    ∃ x y, spiralTime.causality.le ⊤ p x ∧ spiralTime.CausalStep ⊤ x y ∧ spiralTime.causality.le ⊤ y q ∧ x.1 < 0 ∧ 0 ≤ y.1 := by
  have hr : ∀ z, spiralTime.causality.le ⊤ z z := fun z ↦ spiralTime.causality.le_refl trivial
  induction h with
  | @single b h => exact ⟨p, b, hr p, h, hr b, hp, hq⟩
  | @tail b c hpb h ih =>
    rcases le_or_gt 0 b.1 with hb | hb
    · obtain ⟨x, y, h1, h2, h3, h4, h5⟩ := ih hb
      exact ⟨x, y, h1, h2, spiralTime.causality.le_trans h3 (Or.inr (.single h)), h4, h5⟩
    · exact ⟨b, c, Or.inr hpb, h, hr c, hb, hq⟩

/-- The direction of the spiral has no limit at the axis. -/
theorem not_forall_near {r : ℝ} (hr : 0 < r) (L : ℂ) :
    ¬ ∀ q : ℝ, 0 < q → q < r → ‖exp ((-1 * angle q : ℝ) * I) - L‖ < 1 / 2 := by
  intro H
  obtain ⟨x₀, hx₀⟩ := exists_angle_eq hr
  obtain ⟨n, hn⟩ := exists_nat_gt x₀
  have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by have := Real.two_le_pi; linarith
  have hpi := Real.pi_pos
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨q₁, h1, h2, h3⟩ := hx₀ (n * (2 * Real.pi)) (by nlinarith)
  obtain ⟨q₂, k1, k2, k3⟩ := hx₀ (n * (2 * Real.pi) + Real.pi) (by nlinarith)
  have e1 : exp ((-1 * angle q₁ : ℝ) * I) = 1 := by
    rw [h3, show ((-1 * (n * (2 * Real.pi)) : ℝ) : ℂ) * I = -(n * (2 * Real.pi * I)) by push_cast; ring, exp_neg, exp_nat_mul_two_pi_mul_I, inv_one]
  have e2 : exp ((-1 * angle q₂ : ℝ) * I) = -1 := by
    rw [k3, show ((-1 * (n * (2 * Real.pi) + Real.pi) : ℝ) : ℂ) * I = -(n * (2 * Real.pi * I) + Real.pi * I) by push_cast; ring,
      exp_neg, exp_add, exp_nat_mul_two_pi_mul_I, exp_pi_mul_I]
    norm_num
  have m1 := H q₁ h1 h2
  have m2 := H q₂ k1 k2
  rw [e1] at m1
  rw [e2] at m2
  have := norm_sub_le (1 - L) (-1 - L)
  rw [show (1 - L) - (-1 - L) = 2 by ring, norm_ofNat] at this
  linarith

/-- **No chain of C¹ causal arcs goes from `(-ρ, c(-ρ))` to `(ρ, c(ρ))`**, in the whole space. -/
theorem spiral_not_le {ρ : ℝ} (hρ : 0 < ρ) : ¬ spiralTime.causality.le ⊤ (-ρ, spiral (-ρ)) (ρ, spiral ρ) := by
  rintro (⟨h, -⟩ | h)
  · have := congrArg Prod.fst h
    simp only at this; linarith
  obtain ⟨x, y, h1, ⟨γ, hγ⟩, h2, hx, hy⟩ := exists_crossing h (neg_lt_zero.2 hρ) hρ.le
  have k1 := norm_le_of_le h1
  have k2 := norm_le_of_le h2
  have hw : ∀ s, twist 1 (spiral s) = s := fun s ↦ twist_twist' _
  simp only [hw] at k1 k2
  have hmono := arc_strictMonoOn hγ
  -- the untwisted arc is the straight line
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, twist 1 (γ t).2 = (γ t).1 := by
    intro t ht
    have m1 := arc_norm_le hγ le_rfl ht.1 ht.2
    have m2 := arc_norm_le hγ ht.1 ht.2 le_rfl
    rw [hγ.source] at m1
    rw [hγ.target] at m2
    set w := twist 1 (γ t).2
    set T := (γ t).1
    have n1 : ‖w - (-ρ : ℝ)‖ ≤ T + ρ := by
      have := norm_sub_le_norm_sub_add_norm_sub w (twist 1 x.2) ((-ρ : ℝ) : ℂ); linarith
    have n2 : ‖(ρ : ℂ) - w‖ ≤ ρ - T := by
      have := norm_sub_le_norm_sub_add_norm_sub (ρ : ℂ) (twist 1 y.2) w; linarith
    have r1 := (re_le_norm _).trans n1
    have r2 := (re_le_norm _).trans n2
    simp only [sub_re, ofReal_re] at r1 r2
    have hre : w.re = T := by linarith
    have hT : 0 ≤ T + ρ := (norm_nonneg _).trans n1
    have h3 := mul_self_le_mul_self (norm_nonneg _) n1
    rw [← sq, ← normSq_eq_norm_sq, normSq_apply] at h3
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, hre, sub_zero] at h3
    have him : w.im = 0 := by nlinarith
    exact Complex.ext (by simp [hre]) (by simp [him])
  -- it crosses the axis at `t₀`
  have hc1 : ContinuousOn (fun s ↦ (γ s).1) (Icc 0 1) := fun t ht ↦ by
    obtain ⟨v, h, -⟩ := arc_deriv hγ ht; exact h.continuousWithinAt
  obtain ⟨t₀, ht₀, hT0⟩ := intermediate_value_Icc zero_le_one hc1 (show (0 : ℝ) ∈ Icc _ _ by
    simp only [hγ.source, hγ.target]; exact ⟨hx.le, hy⟩)
  have hT0 : (γ t₀).1 = 0 := hT0
  have h0t : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h ↦ by rw [← h, hγ.source] at hT0; linarith
  have hz0 : (γ t₀).2 = 0 := by
    have := hline t₀ ht₀
    rw [hT0, ofReal_zero] at this
    rw [← twist_twist (γ t₀).2, this, twist_zero]
  obtain ⟨v, d1, d2, hv, -⟩ := arc_deriv hγ ht₀
  -- `z / t` has a limit there, from the left
  have hsub : Icc 0 t₀ ⊆ Icc 0 1 := Icc_subset_Icc_right ht₀.2
  have hleft : 𝓝[<] t₀ ≤ 𝓝[Icc 0 1 \ {t₀}] t₀ := by
    refine nhdsWithin_le_iff.2 ?_
    filter_upwards [Ioo_mem_nhdsLT h0t] with s hs using ⟨hsub ⟨hs.1.le, hs.2.le⟩, hs.2.ne⟩
  have l1 := (hasDerivWithinAt_iff_tendsto_slope.1 d1).mono_left hleft
  have l2 := (hasDerivWithinAt_iff_tendsto_slope.1 d2).mono_left hleft
  have l3 : Tendsto (fun s ↦ ((slope (fun s ↦ (γ s).1) t₀ s : ℝ) : ℂ)⁻¹ * slope (fun s ↦ (γ s).2) t₀ s) (𝓝[<] t₀) (𝓝 ((v.1 : ℂ)⁻¹ * v.2)) :=
    ((continuous_ofReal.tendsto _).comp l1 |>.inv₀ (ofReal_ne_zero.2 hv.ne')).mul l2
  set L := (v.1 : ℂ)⁻¹ * v.2
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (inter_mem (l3 (_root_.Metric.ball_mem_nhds L one_half_pos)) (Ioo_mem_nhdsLT h0t))
  have hδ : δ < t₀ := hδ
  set s₀ := (max δ 0 + t₀) / 2 with hs₀
  have hm : max δ 0 < t₀ := max_lt hδ h0t
  have hs1 : δ < s₀ := by have := le_max_left δ 0; linarith
  have hs2 : 0 < s₀ := by have := le_max_right δ 0; linarith
  have hs3 : s₀ < t₀ := by linarith
  have hneg : (γ s₀).1 < 0 := by
    have := hmono (hsub ⟨hs2.le, hs3.le⟩) ht₀ hs3
    simp only [hT0] at this; exact this
  refine not_forall_near (r := (γ s₀).1 ^ 2) (by nlinarith) L fun q hq hqr ↦ ?_
  -- `q = (t(s))²` for some `s` in `]δ, t₀[`
  have hsq : -(Real.sqrt q) ∈ Icc ((γ s₀).1) ((γ t₀).1) := by
    refine ⟨?_, by rw [hT0]; linarith [Real.sqrt_nonneg q]⟩
    have := Real.sqrt_lt_sqrt hq.le hqr
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hneg] at this
    linarith
  obtain ⟨s, hs, hsq⟩ := intermediate_value_Icc hs3.le (hc1.mono (Icc_subset_Icc hs2.le ht₀.2)) hsq
  have hsq : (γ s).1 = -Real.sqrt q := hsq
  have hsqpos := Real.sqrt_pos.2 hq
  have hst : s < t₀ := lt_of_le_of_ne hs.2 fun h ↦ by rw [h, hT0] at hsq; linarith
  have hsI : s ∈ Icc (0 : ℝ) 1 := hsub ⟨hs2.le.trans hs.1, hst.le⟩
  have hball := (hδs ⟨hs1.trans_le hs.1, hst⟩).1
  have hTs : ((γ s).1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hsq]; linarith)
  have hz : (γ s).2 = exp ((-1 * angle q : ℝ) * I) * (γ s).1 := by
    rw [← twist_twist (γ s).2, hline s hsI, twist]
    congr 5
    rw [normSq_ofReal, hsq, neg_mul_neg, Real.mul_self_sqrt hq.le]
  have hdir : ((slope (fun s ↦ (γ s).1) t₀ s : ℝ) : ℂ)⁻¹ * slope (fun s ↦ (γ s).2) t₀ s = exp ((-1 * angle q : ℝ) * I) := by
    have hst' : ((s - t₀ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    rw [slope_def_module, slope_def_module, hT0, hz0, sub_zero, sub_zero, hz, smul_eq_mul, real_smul]
    push_cast at hst' ⊢
    field_simp
  have hball : ‖((slope (fun s ↦ (γ s).1) t₀ s : ℝ) : ℂ)⁻¹ * slope (fun s ↦ (γ s).2) t₀ s - L‖ < 1 / 2 := by
    rw [← dist_eq_norm]; exact hball
  rwa [hdir] at hball

end Arc

/-- **For this continuous metric the piecewise C¹ curves and the locally Lipschitz ones do not have the same causality.** -/
theorem spiral_causality_ne : spiralTime.causality ≠ spiralTime.coneCausality := fun h ↦ by
  have h1 := spiral_coneLe (U := ⊤) zero_le_one fun _ _ ↦ trivial
  rw [← h] at h1
  exact spiral_not_le one_pos h1

/-! ### The piecewise C¹ `≤` is not locally closed -/

/-- A segment that avoids the axis, twisted, is a C¹ causal arc. -/
theorem segment_le {V : Opens (ℝ × ℂ)} {T : ℝ} {w₀ w₁ : ℂ} (hne : w₁ ≠ w₀) (h0 : ∀ s ∈ Icc (0 : ℝ) 1, w₀ + s * (w₁ - w₀) ≠ 0)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, (T + s * ‖w₁ - w₀‖, twist (-1) (w₀ + s * (w₁ - w₀))) ∈ V) :
    spiralTime.causality.le V (T, twist (-1) w₀) (T + ‖w₁ - w₀‖, twist (-1) w₁) := by
  set d := w₁ - w₀ with hd
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hw : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ w₀ + s * d) d s := fun s ↦ by
    simpa using ((ofRealCLM.hasDerivAt (x := s)).mul_const d).const_add w₀
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ ↦ ((T + s * ‖d‖, twist (-1) (w₀ + s * d)) : ℝ × ℂ))
      (‖d‖, exp ((-1 * angle (normSq (w₀ + s * d)) : ℝ) * I) *
        (d + (-1 * (kap (normSq (w₀ + s * d)) * dot (w₀ + s * d) d) : ℝ) * (I * (w₀ + s * d)))) (Icc 0 1) s := fun s hs ↦ by
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ T + s * ‖d‖) ‖d‖ (Icc 0 1) s := by
      simpa using (((hasDerivAt_id s).mul_const ‖d‖).const_add T).hasDerivWithinAt
    exact h1.prodMk (hasDerivWithinAt_twist (-1) (hw s).hasDerivWithinAt (h0 s hs))
  have hcont : ContinuousOn (fun s : ℝ ↦ ((‖d‖, exp ((-1 * angle (normSq (w₀ + s * d)) : ℝ) * I) *
        (d + (-1 * (kap (normSq (w₀ + s * d)) * dot (w₀ + s * d) d) : ℝ) * (I * (w₀ + s * d)))) : ℝ × ℂ)) (Icc 0 1) := by
    have hq : ContinuousOn (fun s : ℝ ↦ normSq (w₀ + s * d)) (Icc 0 1) := (continuous_normSq.comp (by fun_prop)).continuousOn
    have hq0 : MapsTo (fun s : ℝ ↦ normSq (w₀ + s * d)) (Icc 0 1) (Ioi 0) := fun s hs ↦ normSq_pos.2 (h0 s hs)
    have h1 := continuousOn_kap.comp hq hq0
    have ha : ContinuousOn angle (Ioi 0) := fun q hq ↦ (hasDerivAt_angle hq).continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun s : ℝ ↦ angle (normSq (w₀ + s * d))) (Icc 0 1) :=
      ha.comp hq hq0
    have h3 : ContinuousOn (fun s : ℝ ↦ dot (w₀ + s * d) d) (Icc 0 1) := by
      simp only [dot_apply]
      exact ((((continuous_re.comp (by fun_prop)).mul continuous_const).add ((continuous_im.comp (by fun_prop)).mul continuous_const))).continuousOn
    refine continuousOn_const.prodMk (ContinuousOn.mul ?_ (continuousOn_const.add (ContinuousOn.mul ?_ (by fun_prop))))
    · exact ((continuous_ofReal.comp_continuousOn (continuousOn_const.mul h2)).mul continuousOn_const).cexp
    · exact continuous_ofReal.comp_continuousOn (continuousOn_const.mul (h1.mul h3))
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  refine Or.inr (.single ⟨fun s : ℝ ↦ (T + s * ‖d‖, twist (-1) (w₀ + s * d)), ?_, hV, fun s hs ↦ ?_, by simp, by simp [hd]⟩)
  · refine contMDiffOn_iff_contDiffOn.2 ((contDiffOn_one_iff_derivWithin hu).2
      ⟨fun s hs ↦ (hder s hs).differentiableWithinAt, hcont.congr fun s hs ↦ (hder s hs).derivWithin (hu s hs)⟩)
  · have h1 := velocity_eq_of_hasDerivWithinAt hs (hder s hs)
    refine (isFutureCausal_iff _).2 ?_
    rw [h1]
    exact ⟨hd0, (norm_shear_deriv_twist _ _).le⟩

/-- **About a point of the axis the `≤` of piecewise C¹ curves is not closed**: in every open set `V ∋ (0, 0)` there is a limit of pairs in `≤_V` which
is not in `≤` of the whole space. So `≤_V` is not closed in `V × V`. -/
theorem spiral_not_closed {V : Opens (ℝ × ℂ)} (hV : (0, 0) ∈ V) :
    ∃ a ∈ V, ∃ b ∈ V, (a, b) ∈ closure {p : (ℝ × ℂ) × (ℝ × ℂ) | spiralTime.causality.le V p.1 p.2} ∧ ¬ spiralTime.causality.le ⊤ a b := by
  obtain ⟨ε, hε, hball⟩ := _root_.Metric.isOpen_iff.1 V.isOpen _ hV
  set ρ := ε / 8 with hρ'
  have hρ : 0 < ρ := by positivity
  have hin : ∀ (T : ℝ) (w : ℂ), |T| ≤ 4 * ρ → ‖w‖ ≤ 4 * ρ → (T, twist (-1) w) ∈ V := fun T w h1 h2 ↦ hball (by
    rw [_root_.Metric.mem_ball, dist_eq_norm, Prod.norm_def]
    refine max_lt ?_ ?_
    · simp only [Prod.fst_sub, sub_zero, Real.norm_eq_abs]; linarith
    · simp only [Prod.snd_sub, sub_zero, norm_twist]; linarith)
  have hP : ((-ρ, spiral (-ρ)) : ℝ × ℂ) ∈ V := hin _ _ (by rw [abs_neg, abs_of_pos hρ]; linarith) (by
    rw [norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hρ]; linarith)
  have hQ : ((ρ, spiral ρ) : ℝ × ℂ) ∈ V := hin _ _ (by rw [abs_of_pos hρ]; linarith) (by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hρ]; linarith)
  refine ⟨_, hP, _, hQ, ?_, spiral_not_le hρ⟩
  -- a broken line that avoids the axis by `η`
  set ℓ : ℝ → ℝ := fun η ↦ ‖((η : ℂ) * I) - ((-ρ : ℝ) : ℂ)‖ with hℓ
  have hℓ' : ∀ η : ℝ, ‖(ρ : ℂ) - (η : ℂ) * I‖ = ℓ η := fun η ↦ by
    simp only [hℓ]
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    simp [normSq_apply]
  have hℓc : Continuous ℓ := by fun_prop
  have hℓ0 : ℓ 0 = ρ := by simp [hℓ, abs_of_pos hρ]
  have hkey : ∀ᶠ η : ℝ in 𝓝[>] 0, spiralTime.causality.le V (-ρ, spiral (-ρ)) (-ρ + ℓ η + ℓ η, spiral ρ) := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ℓ η < 2 * ρ := nhdsWithin_le_nhds (hℓc.continuousAt.eventually_lt continuousAt_const (by rw [hℓ0]; linarith))
    filter_upwards [h1, self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hρ)] with η h1 (h2 : 0 < η) h3
    have hℓn : 0 ≤ ℓ η := norm_nonneg _
    have g1 : ((η : ℂ) * I) ≠ ((-ρ : ℝ) : ℂ) := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have g2 : (ρ : ℂ) ≠ (η : ℂ) * I := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have a1 : ∀ s ∈ Icc (0 : ℝ) 1, ((-ρ : ℝ) : ℂ) + s * ((η : ℂ) * I - ((-ρ : ℝ) : ℂ)) ≠ 0 := fun s hs h ↦ by
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp at hr hi
      rcases hi with hi | hi
      · rw [hi] at hr; linarith
      · linarith
    have a2 : ∀ s ∈ Icc (0 : ℝ) 1, (η : ℂ) * I + s * ((ρ : ℂ) - (η : ℂ) * I) ≠ 0 := fun s hs h ↦ by
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp at hr hi
      rcases hr with hr | hr
      · rw [hr] at hi; linarith
      · linarith
    have s1 := segment_le (V := V) (T := -ρ) g1 a1 fun s hs ↦ hin _ _ (by
        change |-ρ + s * ℓ η| ≤ _
        rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]) (by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hρ, abs_of_nonneg hs.1]
        change ρ + s * ℓ η ≤ _
        nlinarith [hs.1, hs.2])
    have s2 := segment_le (V := V) (T := -ρ + ℓ η) g2 a2 fun s hs ↦ hin _ _ (by
        rw [hℓ', abs_le]; constructor <;> nlinarith [hs.1, hs.2]) (by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2, abs_of_nonneg hs.1, hℓ']
        nlinarith [hs.1, hs.2])
    rw [hℓ'] at s2
    exact spiralTime.causality.le_trans s1 s2
  have hlim : Tendsto (fun η : ℝ ↦ (((-ρ, spiral (-ρ)), (-ρ + ℓ η + ℓ η, spiral ρ)) : (ℝ × ℂ) × (ℝ × ℂ))) (𝓝[>] 0)
      (𝓝 ((-ρ, spiral (-ρ)), (ρ, spiral ρ))) := by
    have h1 : Continuous fun η : ℝ ↦ (((-ρ, spiral (-ρ)), (-ρ + ℓ η + ℓ η, spiral ρ)) : (ℝ × ℂ) × (ℝ × ℂ)) := by fun_prop
    have := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [hℓ0, show -ρ + ρ + ρ = ρ by ring] at this
  exact mem_closure_of_tendsto hlim hkey

/-- **The `≤` of piecewise C¹ curves of a continuous metric need not be locally closed**, in the sense of `Lorentz.IsLocallyClosedLE`; the `≤` of the
cones is (`TimeOrientation.coneCausality_isLocallyClosedLE`). -/
theorem spiral_not_isLocallyClosedLE : ¬ IsLocallyClosedLE spiralTime.causality := fun h ↦ by
  obtain ⟨V, hV, hcl⟩ := h (0, 0)
  obtain ⟨a, ha, b, hb, h1, h2⟩ := spiral_not_closed hV
  exact h2 (spiralTime.causality.le_mono le_top (hcl a ha b hb h1))

end Lorentz.Spiral
