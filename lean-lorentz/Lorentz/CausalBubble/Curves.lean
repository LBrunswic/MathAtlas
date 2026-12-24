import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Curves in the cones of the metric of Example 1.11, and the function that bounds them

Programme target `T-loc-c0-causal-bubble`. Pure analysis of one variable, for an exponent `0 < a < 1`.

* `slide a u = u |u|^(-a) / (1 - a)`, the odd primitive of `|u|^(-a)`, and its inverse
  `climb a s = (1 - a) s |(1 - a) s|^(a/(1-a))`, which solves `y' = |y|^a`, `y(0) = 0`
  (`hasDerivAt_climb`): for `x ≥ x₀` it is the bifurcating solution (1.21),
  `u_{x₀}(x) = ((1 - a) (x - x₀))^{1/(1-a)}` (`climb_of_nonneg`).
* `wave a (u, x) = slide a u - x`.
* `IsConeCurve`, `IsTimeCurve`: curves `(u, x)` over `[l, r]` with `|x'| ≤ u' + (1 - |u|^a) x'`
  (with `<`).
* Along a timelike one `wave` increases strictly (`IsTimeCurve.wave_lt`), whatever the signs of `u`.
* Along a causal one: `u ≥ m` is kept, for `|m| < 1` (`IsConeCurve.le_of_le`); `wave` does not decrease
  while `u > 0` (`IsConeCurve.wave_le`) nor while `u < 0`. It decreases along the axis `u = 0`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter

noncomputable section

namespace Lorentz.CausalBubble

/-! ### Odd powers -/

/-- `s |s|^q`. -/
def oddPow (q s : ℝ) : ℝ := s * |s| ^ q

theorem oddPow_neg (q s : ℝ) : oddPow q (-s) = -oddPow q s := by simp [oddPow]

@[simp] theorem oddPow_zero (q : ℝ) : oddPow q 0 = 0 := by simp [oddPow]

theorem abs_oddPow {q : ℝ} (hq : -1 < q) (s : ℝ) : |oddPow q s| = |s| ^ (q + 1) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [oddPow_zero, abs_zero, Real.zero_rpow (by linarith)]
  · rw [oddPow, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) q),
      Real.rpow_add_one (abs_ne_zero.2 hs), mul_comm]

theorem oddPow_pos {q s : ℝ} (hs : 0 < s) : 0 < oddPow q s :=
  mul_pos hs (Real.rpow_pos_of_pos (abs_pos.2 hs.ne') q)

theorem oddPow_oddPow {p q : ℝ} (hq : -1 < q) (h : q + (q + 1) * p = 0) (s : ℝ) :
    oddPow p (oddPow q s) = s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have h0 := abs_pos.2 hs
    rw [oddPow, abs_oddPow hq, ← Real.rpow_mul h0.le, oddPow, mul_assoc, ← Real.rpow_add h0, h,
      Real.rpow_zero, mul_one]

theorem hasDerivAt_oddPow_of_ne (q : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (oddPow q) ((q + 1) * |s| ^ q) s := by
  have key : ∀ s : ℝ, 0 < s → HasDerivAt (oddPow q) ((q + 1) * |s| ^ q) s := by
    intro s hs
    have h1 := Real.hasDerivAt_rpow_const (x := s) (p := q + 1) (Or.inl hs.ne')
    rw [add_sub_cancel_right, ← abs_of_pos hs] at h1
    rw [abs_of_pos hs] at h1 ⊢
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with y hy
    rw [oddPow, abs_of_pos hy, Real.rpow_add_one hy.ne', mul_comm]
  rcases hs.lt_or_gt with hs | hs
  · have h1 := (key (-s) (by linarith)).comp s (hasDerivAt_neg s)
    have h2 := h1.neg
    rw [abs_neg, mul_neg_one, neg_neg] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [oddPow_neg]
  · exact key s hs

theorem hasDerivAt_oddPow {q : ℝ} (hq : 0 < q) (s : ℝ) :
    HasDerivAt (oddPow q) ((q + 1) * |s| ^ q) s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [abs_zero, Real.zero_rpow hq.ne', mul_zero, hasDerivAt_iff_tendsto_slope]
    have h1 : Tendsto (fun y : ℝ ↦ |y| ^ q) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_abs.rpow_const fun _ ↦ Or.inr hq.le : Continuous fun y : ℝ ↦ |y| ^ q).tendsto 0
      rw [abs_zero, Real.zero_rpow hq.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : y ≠ 0 := hy
    rw [slope_def_field, oddPow_zero, oddPow]
    field_simp
    ring
  · exact hasDerivAt_oddPow_of_ne q hs

theorem continuous_oddPow {q : ℝ} (hq : -1 < q) : Continuous (oddPow q) := by
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  rcases eq_or_ne s 0 with rfl | hs
  · rw [ContinuousAt, oddPow_zero, tendsto_zero_iff_abs_tendsto_zero]
    have h : Continuous fun y : ℝ ↦ |y| ^ (q + 1) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have := h.tendsto 0
    rw [abs_zero, Real.zero_rpow (by linarith)] at this
    exact this.congr fun y ↦ (abs_oddPow hq y).symm
  · exact (hasDerivAt_oddPow_of_ne q hs).continuousAt

/-! ### The primitive of `|u|^(-a)` and its inverse -/

variable {a : ℝ}

/-- The odd primitive `u |u|^(-a) / (1 - a)` of `|u|^(-a)`; for `u > 0` it is `u^{1-a}/(1-a)`. -/
def slide (a u : ℝ) : ℝ := oddPow (-a) u / (1 - a)

/-- The inverse of `slide`: the odd solution of `y' = |y|^a`. -/
def climb (a s : ℝ) : ℝ := oddPow (a / (1 - a)) ((1 - a) * s)

/-- `slide a u - x`. The null curves `u' = |u|^a x'` off the axis are its level sets. -/
def wave (a : ℝ) (p : ℝ × ℝ) : ℝ := slide a p.1 - p.2

theorem slide_neg (a u : ℝ) : slide a (-u) = -slide a u := by rw [slide, oddPow_neg, neg_div]; rfl

@[simp] theorem slide_zero (a : ℝ) : slide a 0 = 0 := by simp [slide]

@[simp] theorem climb_zero (a : ℝ) : climb a 0 = 0 := by simp [climb]

theorem wave_neg (a : ℝ) (p : ℝ × ℝ) : wave a (-p) = -wave a p := by
  simp only [wave, Prod.fst_neg, Prod.snd_neg, slide_neg]; ring

theorem slide_of_pos {u : ℝ} (hu : 0 < u) : slide a u = u ^ (1 - a) / (1 - a) := by
  rw [slide, oddPow, abs_of_pos hu, sub_eq_neg_add, Real.rpow_add_one hu.ne', mul_comm]

/-- The bifurcating solution (1.21) of Chruściel and Grant. -/
theorem climb_of_nonneg (ha : 0 < a) (ha1 : a < 1) {s : ℝ} (hs : 0 ≤ s) :
    climb a s = ((1 - a) * s) ^ (1 / (1 - a)) := by
  have h1 : 0 < 1 - a := by linarith
  have h2 : 0 ≤ (1 - a) * s := mul_nonneg h1.le hs
  have h3 := abs_oddPow (q := a / (1 - a)) (by have := div_pos ha h1; linarith) ((1 - a) * s)
  have h4 : 0 ≤ oddPow (a / (1 - a)) ((1 - a) * s) := mul_nonneg h2 (Real.rpow_nonneg (abs_nonneg _) _)
  rw [abs_of_nonneg h4, abs_of_nonneg h2] at h3
  rw [climb, h3]
  congr 1
  field_simp
  ring

theorem slide_pos (ha1 : a < 1) {u : ℝ} (hu : 0 < u) : 0 < slide a u :=
  div_pos (oddPow_pos hu) (by linarith)

theorem slide_neg_of_neg (ha1 : a < 1) {u : ℝ} (hu : u < 0) : slide a u < 0 := by
  have := slide_pos ha1 (neg_pos.2 hu)
  rw [slide_neg] at this; linarith

theorem climb_pos (ha1 : a < 1) {s : ℝ} (hs : 0 < s) : 0 < climb a s :=
  oddPow_pos (mul_pos (by linarith) hs)

theorem climb_slide (ha1 : a < 1) (u : ℝ) : climb a (slide a u) = u := by
  have h1 : 1 - a ≠ 0 := by linarith
  rw [climb, slide, mul_div_cancel₀ _ h1]
  exact oddPow_oddPow (by linarith) (by field_simp; ring) u

theorem slide_climb (ha : 0 < a) (ha1 : a < 1) (s : ℝ) : slide a (climb a s) = s := by
  have h1 : 0 < 1 - a := by linarith
  have := div_pos ha h1
  rw [slide, climb, oddPow_oddPow (by linarith) (by field_simp; ring), mul_div_cancel_left₀ _ h1.ne']

theorem continuous_slide (ha1 : a < 1) : Continuous (slide a) :=
  (continuous_oddPow (by linarith)).div_const _

theorem continuous_wave (ha1 : a < 1) : Continuous (wave a) :=
  ((continuous_slide ha1).comp continuous_fst).sub continuous_snd

theorem hasDerivAt_slide (ha1 : a < 1) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (slide a) (|u| ^ (-a)) u := by
  have h := (hasDerivAt_oddPow_of_ne (-a) hu).div_const (1 - a)
  rwa [neg_add_eq_sub, mul_div_cancel_left₀ _ (by linarith : (1 : ℝ) - a ≠ 0)] at h

/-- `climb` solves `y' = |y|^a`. -/
theorem hasDerivAt_climb (ha : 0 < a) (ha1 : a < 1) (s : ℝ) :
    HasDerivAt (climb a) (|climb a s| ^ a) s := by
  have h1 : 0 < 1 - a := by linarith
  have hq := div_pos ha h1
  have h := (hasDerivAt_oddPow hq ((1 - a) * s)).comp s ((hasDerivAt_id s).const_mul (1 - a))
  refine h.congr_deriv ?_
  rw [climb, abs_oddPow (by linarith), ← Real.rpow_mul (abs_nonneg _),
    show (a / (1 - a) + 1) * a = a / (1 - a) by field_simp; ring]
  field_simp
  ring

theorem continuous_climb (ha : 0 < a) (ha1 : a < 1) : Continuous (climb a) :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_climb ha ha1 s).continuousAt

/-! ### Curves of the causal cones -/

/-- `(u, x)` is a curve over `[l, r]` with velocity in the closed future cone. -/
structure IsConeCurve (a l r : ℝ) (u x u' x' : ℝ → ℝ) : Prop where
  du : ∀ t ∈ Icc l r, HasDerivWithinAt u (u' t) (Icc l r) t
  dx : ∀ t ∈ Icc l r, HasDerivWithinAt x (x' t) (Icc l r) t
  cone : ∀ t ∈ Icc l r, |x' t| ≤ u' t + (1 - |u t| ^ a) * x' t

/-- `(u, x)` is a curve over `[l, r]` with velocity in the open future cone. -/
structure IsTimeCurve (a l r : ℝ) (u x u' x' : ℝ → ℝ) : Prop where
  du : ∀ t ∈ Icc l r, HasDerivWithinAt u (u' t) (Icc l r) t
  dx : ∀ t ∈ Icc l r, HasDerivWithinAt x (x' t) (Icc l r) t
  cone : ∀ t ∈ Icc l r, |x' t| < u' t + (1 - |u t| ^ a) * x' t

variable {l r : ℝ} {u x u' x' : ℝ → ℝ}

theorem hasDerivWithinAt_reflect {f f' : ℝ → ℝ} (h : ∀ t ∈ Icc l r, HasDerivWithinAt f (f' t) (Icc l r) t) :
    ∀ t ∈ Icc (-r) (-l), HasDerivWithinAt (fun s ↦ -f (-s)) (f' (-t)) (Icc (-r) (-l)) t := by
  intro t ht
  have h1 := (h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t
    ((hasDerivAt_neg t).hasDerivWithinAt (s := Icc (-r) (-l)))
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine h1.neg.congr_deriv ?_
  simp

theorem IsConeCurve.reflect (h : IsConeCurve a l r u x u' x') :
    IsConeCurve a (-r) (-l) (fun s ↦ -u (-s)) (fun s ↦ -x (-s)) (fun s ↦ u' (-s)) fun s ↦ x' (-s) :=
  ⟨hasDerivWithinAt_reflect h.du, hasDerivWithinAt_reflect h.dx, fun t ht ↦ by
    rw [abs_neg]; exact h.cone (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

theorem IsTimeCurve.reflect (h : IsTimeCurve a l r u x u' x') :
    IsTimeCurve a (-r) (-l) (fun s ↦ -u (-s)) (fun s ↦ -x (-s)) (fun s ↦ u' (-s)) fun s ↦ x' (-s) :=
  ⟨hasDerivWithinAt_reflect h.du, hasDerivWithinAt_reflect h.dx, fun t ht ↦ by
    rw [abs_neg]; exact h.cone (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

theorem IsTimeCurve.mono (h : IsTimeCurve a l r u x u' x') {l' r' : ℝ} (hl : l ≤ l') (hr : r' ≤ r) :
    IsTimeCurve a l' r' u x u' x' :=
  have hs := Icc_subset_Icc hl hr
  ⟨fun t ht ↦ (h.du t (hs ht)).mono hs, fun t ht ↦ (h.dx t (hs ht)).mono hs,
    fun t ht ↦ h.cone t (hs ht)⟩

theorem IsTimeCurve.isConeCurve (h : IsTimeCurve a l r u x u' x') : IsConeCurve a l r u x u' x' :=
  ⟨h.du, h.dx, fun t ht ↦ (h.cone t ht).le⟩

namespace IsConeCurve

theorem continuousOn_u (h : IsConeCurve a l r u x u' x') : ContinuousOn u (Icc l r) :=
  fun t ht ↦ (h.du t ht).continuousWithinAt

theorem continuousOn_x (h : IsConeCurve a l r u x u' x') : ContinuousOn x (Icc l r) :=
  fun t ht ↦ (h.dx t ht).continuousWithinAt

/-- `u' ≥ 0` where `|u| < 1`. -/
theorem du_nonneg (ha : 0 < a) (h : IsConeCurve a l r u x u' x') {t : ℝ} (ht : t ∈ Icc l r)
    (hu : |u t| < 1) : 0 ≤ u' t := by
  have h1 := h.cone t ht
  have h2 : |u t| ^ a ≤ 1 := Real.rpow_le_one (abs_nonneg _) hu.le ha.le
  have h3 : 0 ≤ |u t| ^ a := Real.rpow_nonneg (abs_nonneg _) a
  rcases abs_cases (x' t) with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4] at h1 <;> nlinarith

/-- **Along a causal curve `u ≥ m` is kept**, for `|m| < 1`. -/
theorem le_of_le (ha : 0 < a) (h : IsConeCurve a l r u x u' x') {m : ℝ} (hm : |m| < 1) (h0 : m ≤ u l) :
    ∀ t ∈ Icc l r, m ≤ u t := by
  have hc := h.continuousOn_u
  have hs : IsClosed ({t | m ≤ u t} ∩ Icc l r) := by
    rw [inter_comm]; exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  refine hs.Icc_subset_of_forall_exists_gt h0 ?_
  rintro t ⟨htm, ht⟩ y (hy : t < y)
  have htm : m ≤ u t := htm
  have hts := Ico_subset_Icc_self ht
  -- near `t` on the right: `m < u`, or `|u| < 1`
  have hev : ∀ {S : Set ℝ}, S ∈ 𝓝 (u t) → ∃ z ∈ Ioc t y, z ≤ r ∧ ∀ s ∈ Icc t z, u s ∈ S := by
    intro S hS
    have h1 : u ⁻¹' S ∈ 𝓝[Icc t r] t :=
      (hc t hts).mono (Icc_subset_Icc_left hts.1) hS
    rw [nhdsWithin_Icc_eq_nhdsGE ht.2] at h1
    obtain ⟨z, hz, hzs⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 h1
    have hz : t < z := hz
    exact ⟨min z (min y r), ⟨lt_min hz (lt_min hy ht.2), (min_le_right _ _).trans (min_le_left _ _)⟩,
      (min_le_right _ _).trans (min_le_right _ _), fun s hs ↦ hzs ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
  rcases htm.lt_or_eq with hlt | heq
  · obtain ⟨z, hz, -, hzs⟩ := hev (Ioi_mem_nhds hlt)
    have h1 : m < u z := hzs z ⟨hz.1.le, le_rfl⟩
    exact ⟨z, h1.le, hz⟩
  · obtain ⟨z, hz, hzr, hzs⟩ := hev (S := {y | |y| < 1})
      ((isOpen_lt continuous_abs continuous_const).mem_nhds (by change |u t| < 1; rwa [← heq]))
    refine ⟨z, ?_, hz⟩
    have hsub : Icc t z ⊆ Icc l r := Icc_subset_Icc hts.1 hzr
    have hmon : MonotoneOn u (Icc t z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t z) (hc.mono hsub) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (((h.du s (hsub (Ioo_subset_Icc_self hs))).mono hsub).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(((h.du s (hsub (Ioo_subset_Icc_self hs))).mono hsub).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)).deriv]
        exact h.du_nonneg ha (hsub (Ioo_subset_Icc_self hs)) (hzs s (Ioo_subset_Icc_self hs))
    exact htm.trans (hmon ⟨le_rfl, hz.1.le⟩ ⟨hz.1.le, le_rfl⟩ hz.1.le)

theorem nonneg (ha : 0 < a) (h : IsConeCurve a l r u x u' x') (h0 : 0 ≤ u l) :
    ∀ t ∈ Icc l r, 0 ≤ u t := h.le_of_le ha (by simp) h0

theorem pos (ha : 0 < a) (h : IsConeCurve a l r u x u' x') (h0 : 0 < u l) :
    ∀ t ∈ Icc l r, 0 < u t := fun t ht ↦ by
  have h1 : 0 < min (u l) (1 / 2) := lt_min h0 (by norm_num)
  exact h1.trans_le (h.le_of_le ha (by rw [abs_of_pos h1]; linarith [min_le_right (u l) (1 / 2 : ℝ)])
    (min_le_left _ _) t ht)

theorem hasDerivAt_wave (ha1 : a < 1) (h : IsConeCurve a l r u x u' x') {t : ℝ} (ht : t ∈ Ioo l r)
    (hu : u t ≠ 0) :
    HasDerivAt (fun s ↦ slide a (u s) - x s) (|u t| ^ (-a) * u' t - x' t) t := by
  have ht' := Ioo_subset_Icc_self ht
  have hn := Icc_mem_nhds ht.1 ht.2
  exact ((hasDerivAt_slide ha1 hu).comp t ((h.du t ht').hasDerivAt hn)).sub ((h.dx t ht').hasDerivAt hn)

theorem continuousOn_wave (ha1 : a < 1) (h : IsConeCurve a l r u x u' x') :
    ContinuousOn (fun s ↦ slide a (u s) - x s) (Icc l r) :=
  ((continuous_slide ha1).comp_continuousOn h.continuousOn_u).sub h.continuousOn_x

/-- `u' - |u|^a x' ≥ |x'| - x'`, divided by `|u|^a`. -/
theorem wave_deriv_ge {f v y : ℝ} (hu : v ≠ 0) (h : |y| ≤ f + (1 - |v| ^ a) * y) :
    |v| ^ (-a) * (|y| - y) ≤ |v| ^ (-a) * f - y := by
  have h1 : 0 < |v| ^ (-a) := Real.rpow_pos_of_pos (abs_pos.2 hu) _
  have h2 : |v| ^ (-a) * |v| ^ a = 1 := by
    rw [← Real.rpow_add (abs_pos.2 hu), neg_add_cancel, Real.rpow_zero]
  have h3 : |v| ^ (-a) * (|y| - y) ≤ |v| ^ (-a) * (f - |v| ^ a * y) :=
    mul_le_mul_of_nonneg_left (by linarith) h1.le
  calc _ ≤ _ := h3
    _ = |v| ^ (-a) * f - (|v| ^ (-a) * |v| ^ a) * y := by ring
    _ = _ := by rw [h2, one_mul]

/-- **While `u ≠ 0` the function `wave` does not decrease along a causal curve.** -/
theorem monotoneOn_wave (ha1 : a < 1) (h : IsConeCurve a l r u x u' x')
    (hu : ∀ t ∈ Ioo l r, u t ≠ 0) : MonotoneOn (fun s ↦ slide a (u s) - x s) (Icc l r) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc l r) (h.continuousOn_wave ha1) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (h.hasDerivAt_wave ha1 ht (hu t ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(h.hasDerivAt_wave ha1 ht (hu t ht)).deriv]
    refine le_trans ?_ (wave_deriv_ge (hu t ht) (h.cone t (Ioo_subset_Icc_self ht)))
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by linarith [le_abs_self (x' t)])

/-- A strictly increasing `x`, from a positive derivative. -/
theorem x_lt (h : IsConeCurve a l r u x u' x') (hlr : l < r) (hx : ∀ t ∈ Ioo l r, 0 < x' t) :
    x l < x r := by
  refine strictMonoOn_of_deriv_pos (convex_Icc l r) h.continuousOn_x ?_ ⟨le_rfl, hlr.le⟩
    ⟨hlr.le, le_rfl⟩ hlr
  intro t ht
  rw [interior_Icc] at ht
  rw [((h.dx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
  exact hx t ht

/-- **While `u ≠ 0`, `(wave, x)` increases lexicographically** along a causal curve whose velocity does
not vanish. -/
theorem lex_lt (ha1 : a < 1) (h : IsConeCurve a l r u x u' x') (hlr : l < r)
    (hu : ∀ t ∈ Ioo l r, u t ≠ 0) (hv : ∀ t ∈ Icc l r, u' t ≠ 0 ∨ x' t ≠ 0) :
    slide a (u l) - x l < slide a (u r) - x r ∨
      (slide a (u l) - x l = slide a (u r) - x r ∧ x l < x r) := by
  have hmon := h.monotoneOn_wave ha1 hu
  have hl : l ∈ Icc l r := ⟨le_rfl, hlr.le⟩
  have hr : r ∈ Icc l r := ⟨hlr.le, le_rfl⟩
  refine (hmon hl hr hlr.le).lt_or_eq.imp_right fun heq ↦ ⟨heq, h.x_lt hlr fun t ht ↦ ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  -- `wave` is constant, so its derivative vanishes
  have h1 : (fun s ↦ slide a (u s) - x s) =ᶠ[𝓝 t] fun _ ↦ slide a (u l) - x l := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact le_antisymm ((hmon hs hr hs.2).trans heq.symm.le) (hmon hl hs hs.1)
  have h2 : |u t| ^ (-a) * u' t - x' t = 0 :=
    (h.hasDerivAt_wave ha1 ht (hu t ht)).unique ((hasDerivAt_const t _).congr_of_eventuallyEq h1)
  have h3 := wave_deriv_ge (hu t ht) (h.cone t ht')
  have h4 : 0 < |u t| ^ (-a) := Real.rpow_pos_of_pos (abs_pos.2 (hu t ht)) _
  rw [h2] at h3
  have h5 : |x' t| - x' t ≤ 0 := by
    by_contra h6
    exact absurd (mul_pos h4 (not_le.1 h6)) (not_lt.2 h3)
  have h6 : 0 ≤ x' t := (abs_nonneg _).trans (by linarith)
  refine lt_of_le_of_ne h6 fun h7 ↦ ?_
  rw [← h7, sub_zero] at h2
  rcases hv t ht' with h8 | h8
  · exact h8 ((mul_eq_zero.1 h2).resolve_left h4.ne')
  · exact h8 h7.symm

/-- **On the axis**, a causal curve whose velocity does not vanish goes towards increasing `x`. -/
theorem x_lt_of_axis (ha : 0 < a) (h : IsConeCurve a l r u x u' x') (hlr : l < r)
    (hl : u l = 0) (hr : u r = 0) (hv : ∀ t ∈ Icc l r, u' t ≠ 0 ∨ x' t ≠ 0) : x l < x r := by
  -- the curve stays on the axis
  have h0 : ∀ t ∈ Icc l r, u t = 0 := by
    intro t ht
    refine le_antisymm (not_lt.1 fun hpos ↦ ?_) (h.nonneg ha hl.ge t ht)
    have hs : Icc t r ⊆ Icc l r := Icc_subset_Icc_left ht.1
    have h1 : IsConeCurve a t r u x u' x' := ⟨fun s hs' ↦ (h.du s (hs hs')).mono hs,
      fun s hs' ↦ (h.dx s (hs hs')).mono hs, fun s hs' ↦ h.cone s (hs hs')⟩
    exact absurd hr (h1.pos ha hpos r ⟨ht.2, le_rfl⟩).ne'
  refine h.x_lt hlr fun t ht ↦ ?_
  have ht' := Ioo_subset_Icc_self ht
  have h1 : u =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using h0 s hs
  have h2 : u' t = 0 := ((h.du t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)).unique
    ((hasDerivAt_const t _).congr_of_eventuallyEq h1)
  have h3 := h.cone t ht'
  rw [h0 t ht', h2, abs_zero, Real.zero_rpow ha.ne', sub_zero, one_mul, zero_add] at h3
  exact lt_of_le_of_ne ((abs_nonneg _).trans h3) fun h4 ↦ (hv t ht').elim (· h2) (· h4.symm)

end IsConeCurve

namespace IsTimeCurve

/-- A timelike curve crosses the axis upwards. -/
theorem pos (ha : 0 < a) (h : IsTimeCurve a l r u x u' x') (h0 : 0 ≤ u l) :
    ∀ t ∈ Ioc l r, 0 < u t := by
  intro t ht
  have ht' := Ioc_subset_Icc_self ht
  have hn := h.isConeCurve.nonneg ha h0
  refine lt_of_le_of_ne (hn t ht') fun h1 ↦ ?_
  -- at a zero `u' > 0`, so `u < 0` just before
  have h2 := h.cone t ht'
  rw [← h1, abs_zero, Real.zero_rpow ha.ne', sub_zero, one_mul] at h2
  have h3 : 0 < u' t := by linarith [le_abs_self (x' t)]
  have h4 : HasDerivWithinAt u (u' t) (Iic t) t := (h.du t ht').mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsLE_of_mem (a := l) (b := t) ⟨ht.1, le_rfl⟩) (Icc_subset_Icc_right ht.2))
  have h5 := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Iio.2 le_rfl)).1
    (hasDerivWithinAt_Iio_iff_Iic.2 h4)
  obtain ⟨s, ⟨hs, hsl⟩, hst⟩ := ((h5.eventually (lt_mem_nhds h3)).and
    (nhdsWithin_le_nhds (lt_mem_nhds ht.1))).and self_mem_nhdsWithin |>.exists
  have hst : s < t := hst
  rw [slope_def_field, ← h1, sub_zero] at hs
  have := hn s ⟨hsl.le, hst.le.trans ht.2⟩
  exact absurd hs (not_lt.2 (div_nonpos_of_nonneg_of_nonpos this (by linarith)))

private theorem wave_lt_of_nonneg (ha : 0 < a) (ha1 : a < 1) (h : IsTimeCurve a l r u x u' x')
    (hlr : l < r) (h0 : 0 ≤ u l) : slide a (u l) - x l < slide a (u r) - x r := by
  refine strictMonoOn_of_deriv_pos (convex_Icc l r) (h.isConeCurve.continuousOn_wave ha1) ?_
    ⟨le_rfl, hlr.le⟩ ⟨hlr.le, le_rfl⟩ hlr
  intro t ht
  rw [interior_Icc] at ht
  have hu : 0 < u t := h.pos ha h0 t (Ioo_subset_Ioc_self ht)
  rw [(h.isConeCurve.hasDerivAt_wave ha1 ht hu.ne').deriv]
  have h1 := h.cone t (Ioo_subset_Icc_self ht)
  have h2 : 0 < |u t| ^ (-a) := Real.rpow_pos_of_pos (abs_pos.2 hu.ne') _
  have h3 : |u t| ^ (-a) * |u t| ^ a = 1 := by
    rw [← Real.rpow_add (abs_pos.2 hu.ne'), neg_add_cancel, Real.rpow_zero]
  have h4 : |u t| ^ (-a) * u' t - x' t = |u t| ^ (-a) * (u' t - |u t| ^ a * x' t) := by
    linear_combination (x' t) * h3
  rw [h4]
  exact mul_pos h2 (by linarith [le_abs_self (x' t)])

private theorem wave_lt_of_nonpos (ha : 0 < a) (ha1 : a < 1) (h : IsTimeCurve a l r u x u' x')
    (hlr : l < r) (h0 : u r ≤ 0) : slide a (u l) - x l < slide a (u r) - x r := by
  have := h.reflect.wave_lt_of_nonneg ha ha1 (neg_lt_neg hlr) (by simpa using h0)
  simp only [neg_neg, slide_neg] at this
  linarith

/-- **Along a timelike curve `wave` increases strictly.** -/
theorem wave_lt (ha : 0 < a) (ha1 : a < 1) (h : IsTimeCurve a l r u x u' x') (hlr : l < r) :
    slide a (u l) - x l < slide a (u r) - x r := by
  rcases le_or_gt 0 (u l) with h0 | h0
  · exact h.wave_lt_of_nonneg ha ha1 hlr h0
  rcases le_or_gt (u r) 0 with h1 | h1
  · exact h.wave_lt_of_nonpos ha ha1 hlr h1
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo hlr.le h.isConeCurve.continuousOn_u ⟨h0, h1⟩
  exact ((h.mono le_rfl ht.2.le).wave_lt_of_nonpos ha ha1 ht.1 ht0.le).trans
    ((h.mono ht.1.le le_rfl).wave_lt_of_nonneg ha ha1 ht.2 ht0.ge)

end IsTimeCurve

end Lorentz.CausalBubble
