import Lorentz.CausalBubble
import Lorentz.MetricCone.Lipschitz

/-!
# The bubbling metric of Chruściel and Grant: the two `≤` are equal

Programme target `T-cone-metric-instance` (DEC-343). No label. The metric is `Lorentz.CausalBubble.holderMetric`, Hölder of exponent
`0 < a < 1` and not Lipschitz, without push-up.

* `causality_eq_coneCausality`: **the piecewise C¹ curves and the locally Lipschitz ones have the same causality, on every open set.**

So the bubble does not come from the choice of the curves. Off the axis `u = 0` the metric is smooth (`MetricCone.Lipschitz`). At a point of
the axis, in the boxes of the coordinates `(u, y)`, `y = x + G(u)`, where the lines `y = const` are the left-going null curves: a causal
curve from `p` to `q` does not decrease `u` nor `y`, and `q` is above the lowest right-going null curve from `p` (`wave`). So a C¹ path goes from
`p` to `q`: the lowest right-going null curve, then a left-going one. This is an argument of dimension 2.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Relation MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.CausalBubble

variable {a : ℝ} {p q : ℝ × ℝ}

/-! ### The left-going null curves near the axis -/

/-- The slope of the left-going null curves, `1 / (2 - |u|^a)`, for `|u| ≤ 1`. -/
def leftSlope (a s : ℝ) : ℝ := (2 - min (|s| ^ a) 1)⁻¹

/-- Its primitive. -/
def leftG (a u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, leftSlope a s

/-- The coordinate that is constant along the left-going null curves. -/
def leftY (a : ℝ) (p : ℝ × ℝ) : ℝ := p.2 + leftG a p.1

theorem leftSlope_pos (a s : ℝ) : 0 < leftSlope a s := inv_pos.2 (by linarith [min_le_right (|s| ^ a) 1])

theorem leftSlope_le (a s : ℝ) : leftSlope a s ≤ 1 := inv_le_one_of_one_le₀ (by linarith [min_le_right (|s| ^ a) 1])

theorem continuous_leftSlope (ha : 0 < a) : Continuous (leftSlope a) :=
  (continuous_const.sub ((continuous_profile ha).min continuous_const)).inv₀ fun s ↦ by linarith [min_le_right (|s| ^ a) 1]

theorem hasDerivAt_leftG (ha : 0 < a) (u : ℝ) : HasDerivAt (leftG a) (leftSlope a u) u :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_leftSlope ha).intervalIntegrable _ _)
    (continuous_leftSlope ha).aestronglyMeasurable.stronglyMeasurableAtFilter (continuous_leftSlope ha).continuousAt

theorem contDiff_leftG (ha : 0 < a) : ContDiff ℝ 1 (leftG a) := by
  refine contDiff_one_iff_deriv.2 ⟨fun u ↦ (hasDerivAt_leftG ha u).differentiableAt, ?_⟩
  rw [show deriv (leftG a) = leftSlope a from funext fun u ↦ (hasDerivAt_leftG ha u).deriv]
  exact continuous_leftSlope ha

@[simp] theorem leftG_zero (a : ℝ) : leftG a 0 = 0 := by simp [leftG]

theorem strictMono_leftG (ha : 0 < a) : StrictMono (leftG a) :=
  strictMono_of_deriv_pos fun u ↦ by rw [(hasDerivAt_leftG ha u).deriv]; exact leftSlope_pos a u

theorem abs_leftG_le (ha : 0 < a) (u : ℝ) : |leftG a u| ≤ |u| := by
  have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := leftG a) (C := 1) (x := 0) (y := u)
    (fun s _ ↦ (hasDerivAt_leftG ha s).hasDerivWithinAt)
    (fun s _ ↦ by rw [Real.norm_of_nonneg (leftSlope_pos a s).le]; exact leftSlope_le a s) trivial trivial
  simpa using this

theorem continuous_leftY (ha : 0 < a) : Continuous (leftY a) :=
  continuous_snd.add ((contDiff_leftG ha).continuous.comp continuous_fst)

/-- **A left-going null curve**: `y` is constant and `u` increases. -/
theorem le_left (ha : 0 < a) {U : Opens (ℝ × ℝ)} {u v y : ℝ} (h : u ≤ v) (hu : -1 ≤ u) (hv : v ≤ 1)
    (hU : ∀ s ∈ Icc u v, (s, y - leftG a s) ∈ U) : (holderTime ha).causality.le U (u, y - leftG a u) (v, y - leftG a v) := by
  rcases h.eq_or_lt with rfl | h
  · exact (holderTime ha).causality.le_refl (hU u ⟨le_rfl, le_rfl⟩)
  refine Or.inr (TransGen.single ⟨_, isArc_of_hasDerivAt (c := fun s ↦ (s, y - leftG a s)) (c' := fun s ↦ (1, -leftSlope a s)) h
    (continuous_const.prodMk (continuous_leftSlope ha).neg) (fun s ↦ ?_) hU fun s hs ↦ ?_⟩)
  · exact (hasDerivAt_id s).prodMk ((hasDerivAt_leftG ha s).const_sub y)
  refine (isFutureCausal_iff ha _).2 ?_
  have h1 : 0 < v - u := sub_pos.2 h
  change (v - u) • ((1, -leftSlope a s) : ℝ × ℝ) ≠ 0 ∧ |((v - u) • ((1, -leftSlope a s) : ℝ × ℝ)).2| ≤
    ((v - u) • ((1, -leftSlope a s) : ℝ × ℝ)).1 + (1 - |s| ^ a) * ((v - u) • ((1, -leftSlope a s) : ℝ × ℝ)).2
  refine ⟨smul_ne_zero h1.ne' (by simp), ?_⟩
  have h2 : |s| ^ a ≤ 1 := Real.rpow_le_one (abs_nonneg _) (abs_le.2 ⟨hu.trans hs.1, hs.2.trans hv⟩) ha.le
  have h3 : leftSlope a s * (2 - |s| ^ a) = 1 := by
    rw [leftSlope, min_eq_left h2]; exact inv_mul_cancel₀ (by linarith)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, abs_mul, abs_of_pos h1, abs_neg, abs_of_pos (leftSlope_pos a s)]
  have : (v - u) + (1 - |s| ^ a) * ((v - u) * -leftSlope a s) - (v - u) * leftSlope a s =
    (v - u) * (1 - leftSlope a s * (2 - |s| ^ a)) := by ring
  rw [h3, sub_self, mul_zero] at this
  linarith

/-! ### `slide` and `climb` are increasing -/

theorem strictMono_slide (ha1 : a < 1) : StrictMono (slide a) := by
  intro u v huv
  rcases le_or_gt 0 u with hu | hu
  · exact slide_lt_slide ha1 hu huv
  rcases le_or_gt v 0 with hv | hv
  · have := slide_lt_slide ha1 (neg_nonneg.2 hv) (neg_lt_neg huv)
    rw [slide_neg, slide_neg] at this; linarith
  · exact (slide_neg_of_neg ha1 hu).trans (slide_pos ha1 hv)

theorem monotone_climb (ha : 0 < a) (ha1 : a < 1) : Monotone (climb a) :=
  monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_climb ha ha1 s).differentiableAt) fun s ↦ by
    rw [(hasDerivAt_climb ha ha1 s).deriv]; exact Real.rpow_nonneg (abs_nonneg _) _

theorem contDiffAt_slide {u : ℝ} (hu : u ≠ 0) : ContDiffAt ℝ 1 (slide a) u :=
  (contDiffAt_id.mul ((contDiffAt_abs hu).rpow_const_of_ne (abs_ne_zero.2 hu))).div_const _

/-! ### Locally Lipschitz causal curves near the axis -/

section Curve

variable {U : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} {l r : ℝ}

/-- The velocity of a causal curve of the cones, almost everywhere. -/
theorem ae_cone (ha : 0 < a) (h : Causal.IsLipCurve (holderTime ha).conePair.causal.withZero U γ l r) :
    ∀ᵐ t : ℝ, t ∈ Ioo l r → ∃ v : ℝ × ℝ, HasDerivAt γ v t ∧ |v.2| ≤ v.1 + (1 - |(γ t).1| ^ a) * v.2 := by
  filter_upwards [h.vel_mem] with t ht hts
  obtain ⟨h1, h2⟩ := ht hts
  have h3 := (mdifferentiableAt_iff_differentiableAt.1 h1).hasDerivAt
  refine ⟨_, h3, ?_⟩
  rw [Causal.vel_eq_of_hasDerivAt h3] at h2
  rcases h2 with h2 | h2
  · exact ((isFutureCausal_iff ha (p := γ t) _).1 h2).2
  · have h2 : deriv γ t = 0 := h2
    rw [h2]; simp

/-- A function `f` of class C¹ along a causal curve does not decrease if its derivative is non-negative on the cones. -/
theorem monotoneOn_comp (ha : 0 < a) (h : Causal.IsLipCurve (holderTime ha).conePair.causal.withZero U γ l r) {f : ℝ × ℝ → ℝ}
    {f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ} (hf : ∀ t ∈ Icc l r, ContDiffAt ℝ 1 f (γ t)) (hf' : ∀ t ∈ Icc l r, HasFDerivAt f (f' (γ t)) (γ t))
    (hpos : ∀ t ∈ Icc l r, ∀ v : ℝ × ℝ, |v.2| ≤ v.1 + (1 - |(γ t).1| ^ a) * v.2 → 0 ≤ f' (γ t) v) :
    MonotoneOn (fun t ↦ f (γ t)) (Icc l r) := by
  refine Causal.monotoneOn_of_ae_deriv_nonneg (fun t ht ↦ (h.lip t ht).comp_vec (contMDiffAt_iff_contDiffAt.2 (hf t ht))) ?_
  filter_upwards [ae_cone ha h] with t ht hts
  obtain ⟨v, h1, h2⟩ := ht hts
  have ht' := Ioo_subset_Icc_self hts
  have h3 : HasDerivAt (fun t ↦ f (γ t)) (f' (γ t) v) t := (hf' t ht').comp_hasDerivAt t h1
  rw [h3.deriv]
  exact hpos t ht' v h2

open ContinuousLinearMap in
theorem monotoneOn_fst (ha : 0 < a) (h : Causal.IsLipCurve (holderTime ha).conePair.causal.withZero U γ l r)
    (hU : ∀ t ∈ Icc l r, |(γ t).1| ≤ 1) : MonotoneOn (fun t ↦ (γ t).1) (Icc l r) := by
  refine monotoneOn_comp ha h (f := Prod.fst) (f' := fun _ ↦ fst ℝ ℝ ℝ) (fun _ _ ↦ contDiffAt_fst) (fun _ _ ↦ hasFDerivAt_fst)
    fun t ht v hv ↦ ?_
  have h2 : |(γ t).1| ^ a ≤ 1 := Real.rpow_le_one (abs_nonneg _) (hU t ht) ha.le
  have h3 : 0 ≤ |(γ t).1| ^ a := Real.rpow_nonneg (abs_nonneg _) a
  change 0 ≤ v.1
  rcases abs_cases v.2 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4] at hv <;> nlinarith

open ContinuousLinearMap in
theorem monotoneOn_leftY (ha : 0 < a) (h : Causal.IsLipCurve (holderTime ha).conePair.causal.withZero U γ l r)
    (hU : ∀ t ∈ Icc l r, |(γ t).1| ≤ 1) : MonotoneOn (fun t ↦ leftY a (γ t)) (Icc l r) := by
  refine monotoneOn_comp ha h (f := leftY a) (f' := fun p ↦ snd ℝ ℝ ℝ + leftSlope a p.1 • fst ℝ ℝ ℝ)
    (fun _ _ ↦ contDiffAt_snd.add ((contDiff_leftG ha).contDiffAt.comp _ contDiffAt_fst))
    (fun t _ ↦ hasFDerivAt_snd.add ((hasDerivAt_leftG ha (γ t).1).comp_hasFDerivAt (γ t) hasFDerivAt_fst)) fun t ht v hv ↦ ?_
  have h2 : |(γ t).1| ^ a ≤ 1 := Real.rpow_le_one (abs_nonneg _) (hU t ht) ha.le
  have h0 : 0 ≤ |(γ t).1| ^ a := Real.rpow_nonneg (abs_nonneg _) a
  have h3 : leftSlope a (γ t).1 * (2 - |(γ t).1| ^ a) = 1 := by
    rw [leftSlope, min_eq_left h2]; exact inv_mul_cancel₀ (by linarith)
  have hk := leftSlope_pos a (γ t).1
  change 0 ≤ v.2 + leftSlope a (γ t).1 * v.1
  generalize leftSlope a (γ t).1 = k at h3 hk
  generalize |(γ t).1| ^ a = f at h0 h2 h3 hv
  rcases abs_cases v.2 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4] at hv
  · have : 0 ≤ v.1 := by nlinarith
    have := mul_nonneg hk.le this
    linarith
  · have h6 : -(2 - f) * v.2 ≤ v.1 := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 hk.le
    have h8 : k * (-(2 - f) * v.2) = -v.2 := by linear_combination (-v.2) * h3
    linarith

open ContinuousLinearMap in
theorem monotoneOn_wave (ha : 0 < a) (ha1 : a < 1) (h : Causal.IsLipCurve (holderTime ha).conePair.causal.withZero U γ l r)
    (hU : ∀ t ∈ Icc l r, (γ t).1 ≠ 0) : MonotoneOn (fun t ↦ wave a (γ t)) (Icc l r) := by
  refine monotoneOn_comp ha h (f := wave a) (f' := fun p ↦ (|p.1| ^ (-a)) • fst ℝ ℝ ℝ - snd ℝ ℝ ℝ)
    (fun t ht ↦ ((contDiffAt_slide (hU t ht)).comp _ contDiffAt_fst).sub contDiffAt_snd)
    (fun t ht ↦ ((hasDerivAt_slide ha1 (hU t ht)).comp_hasFDerivAt (γ t) hasFDerivAt_fst).sub hasFDerivAt_snd) fun t ht v hv ↦ ?_
  refine le_trans ?_ (IsConeCurve.wave_deriv_ge (hU t ht) hv)
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sub_nonneg.2 (le_abs_self v.2))

end Curve

/-! ### The boxes about a point of the axis -/

/-- The box `|u| < ρ`, `|y - c| < ρ`. -/
def leftBox (ha : 0 < a) (c ρ : ℝ) : Opens (ℝ × ℝ) :=
  ⟨{p | |p.1| < ρ ∧ |leftY a p - c| < ρ}, (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt ((continuous_leftY ha).sub continuous_const).abs continuous_const)⟩

theorem mem_leftBox_of_between (ha : 0 < a) {c ρ : ℝ} {z : ℝ × ℝ} (hp : p ∈ leftBox ha c ρ) (hq : q ∈ leftBox ha c ρ)
    (h1 : p.1 ≤ z.1) (h2 : z.1 ≤ q.1) (h3 : leftY a p ≤ leftY a z) (h4 : leftY a z ≤ leftY a q) : z ∈ leftBox ha c ρ := by
  obtain ⟨p1, p2⟩ := hp
  obtain ⟨q1, q2⟩ := hq
  rw [abs_lt] at p1 p2 q1 q2
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- **In a box about a point of the axis, a locally Lipschitz causal curve can be replaced by two or three C¹ null curves.** -/
theorem le_of_coneCausality_le_leftBox (ha : 0 < a) (ha1 : a < 1) {c ρ : ℝ} (hρ : ρ ≤ 1)
    (h : (holderTime ha).coneCausality.le (leftBox ha c ρ) p q) : (holderTime ha).causality.le (leftBox ha c ρ) p q := by
  have hpO := (holderTime ha).coneCausality.le_mem_left h
  have hqO := (holderTime ha).coneCausality.le_mem_right h
  obtain ⟨γ, l, r, hγ, rfl, rfl⟩ := h
  set p := γ l
  set q := γ r
  have hl : l ∈ Icc l r := ⟨le_rfl, hγ.le⟩
  have hr : r ∈ Icc l r := ⟨hγ.le, le_rfl⟩
  have hU : ∀ t ∈ Icc l r, |(γ t).1| ≤ 1 := fun t ht ↦ (hγ.mem t ht).1.le.trans hρ
  have hu := monotoneOn_fst ha hγ hU
  have hupq : p.1 ≤ q.1 := hu hl hr hγ.le
  have hypq : leftY a p ≤ leftY a q := monotoneOn_leftY ha hγ hU hl hr hγ.le
  have hS := strictMono_slide ha1
  have hG := strictMono_leftG ha
  have hC := monotone_climb ha ha1
  -- it is enough to find a point `z` with the `y` of `q`, reached from `p`, and not above `q`
  have hend : ∀ z : ℝ × ℝ, leftY a z = leftY a q → p.1 ≤ z.1 → z.1 ≤ q.1 →
      (holderTime ha).causality.le (leftBox ha c ρ) p z → (holderTime ha).causality.le (leftBox ha c ρ) p q := by
    intro z hz h1 h2 h3
    refine (holderTime ha).causality.le_trans h3 ?_
    have h4 := le_left ha (U := leftBox ha c ρ) (y := leftY a q) h2 (by linarith [(abs_lt.1 hpO.1).1]) (by linarith [(abs_lt.1 hqO.1).2])
      fun s hs ↦ mem_leftBox_of_between ha hpO hqO (h1.trans hs.1) hs.2 (by simpa [leftY] using hypq) (by simp [leftY])
    rwa [show (z.1, leftY a q - leftG a z.1) = z from Prod.ext rfl (by rw [← hz]; simp [leftY]),
      show (q.1, leftY a q - leftG a q.1) = q from Prod.ext rfl (by simp [leftY])] at h4
  -- the right-going null curve of `p`
  set b := -wave a p with hb
  have hbp : p.2 - b = slide a p.1 := by simp only [hb, wave]; ring
  set c' : ℝ → ℝ × ℝ := fun x ↦ (climb a (x - b), x) with hc'
  have hcp : c' p.2 = p := climb_wave ha1 p
  have hYm : Monotone fun x ↦ leftY a (c' x) := fun x x' hx ↦
    add_le_add hx (hG.monotone (hC (by linarith)))
  have hYc : Continuous fun x ↦ leftY a (c' x) :=
    (continuous_leftY ha).comp (((continuous_climb ha ha1).comp (by fun_prop)).prodMk continuous_id)
  have hclimb : ∀ x, p.2 ≤ x → (c' x).1 ≤ q.1 → leftY a (c' x) ≤ leftY a q → (holderTime ha).causality.le (leftBox ha c ρ) p (c' x) := by
    intro x hx h1 h2
    have := le_climb ha ha1 (U := leftBox ha c ρ) b hx fun s hs ↦ by
      refine mem_leftBox_of_between ha (z := c' s) hpO hqO ?_ ?_ ?_ ?_
      · have : (c' p.2).1 ≤ (c' s).1 := hC (by linarith [hs.1])
        rwa [hcp] at this
      · exact (hC (by linarith [hs.2]) : (c' s).1 ≤ (c' x).1).trans h1
      · have := hYm hs.1
        simp only [hcp] at this; exact this
      · exact (hYm hs.2).trans h2
    change (holderTime ha).causality.le _ (c' p.2) (c' x) at this
    rwa [hcp] at this
  -- where `wave` does not decrease, the point of the null curve is not above `q`
  have hbelow : ∀ x, leftY a (c' x) = leftY a q → wave a p ≤ wave a q → (c' x).1 ≤ q.1 := by
    intro x hx hw
    by_contra hcon
    have h1 := hS (not_le.1 hcon)
    have h2 := hG (not_le.1 hcon)
    have h3 : slide a (c' x).1 = x - b := slide_climb ha ha1 _
    have h4 : leftY a (c' x) = x + leftG a (c' x).1 := rfl
    simp only [leftY, wave] at hx hw h4 hb
    linarith
  -- a point of the axis
  have haxis : ∀ s t, s ≤ t → p.1 ≤ 0 → 0 ≤ q.1 → leftY a p ≤ s → t ≤ leftY a q →
      (holderTime ha).causality.le (leftBox ha c ρ) (0, s) (0, t) := fun s t hst h1 h2 h3 h4 ↦
    le_axis ha hst fun y hy ↦ mem_leftBox_of_between ha hpO hqO h1 h2 (by simpa [leftY] using h3.trans hy.1)
      (by simpa [leftY] using hy.2.trans h4)
  rcases lt_trichotomy p.1 0 with hp0 | hp0 | hp0
  · have hpb : p.2 ≤ b := by linarith [slide_neg_of_neg ha1 hp0]
    have hcb : c' b = (0, b) := by simp [hc']
    have hYb : leftY a (c' b) = b := by rw [hcb]; simp [leftY]
    rcases le_or_gt (leftY a q) b with hqb | hqb
    · obtain ⟨x, hx, hxY⟩ := intermediate_value_Icc hpb hYc.continuousOn (show leftY a q ∈ Icc _ _ by
        rw [hYb]; exact ⟨by simpa only [hcp] using hypq, hqb⟩)
      have hxY : leftY a (c' x) = leftY a q := hxY
      have hx0 : (c' x).1 ≤ 0 := by
        have : (c' x).1 ≤ (c' b).1 := hC (by linarith [hx.2])
        rwa [hcb] at this
      have hxq : (c' x).1 ≤ q.1 := by
        rcases le_or_gt 0 q.1 with h | h
        · exact hx0.trans h
        · refine hbelow x hxY (monotoneOn_wave ha ha1 hγ (fun t ht ↦ ?_) hl hr hγ.le)
          exact ((hu ht hr ht.2).trans_lt h).ne
      refine hend _ hxY ?_ hxq (hclimb x hx.1 hxq hxY.le)
      have : (c' p.2).1 ≤ (c' x).1 := hC (by linarith [hx.1])
      rwa [hcp] at this
    · have hq0 : 0 ≤ q.1 := by
        by_contra h
        have h := not_le.1 h
        have h1 : wave a p ≤ wave a q := monotoneOn_wave ha ha1 hγ (fun t ht ↦ ((hu ht hr ht.2).trans_lt h).ne) hl hr hγ.le
        have h2 := slide_neg_of_neg ha1 h
        have h3 := hG h
        rw [leftG_zero] at h3
        simp only [leftY, wave] at hqb h1 hb
        linarith
      have h1 := hclimb b hpb (by rw [hcb]; exact hq0) (by rw [hYb]; exact hqb.le)
      rw [hcb] at h1
      have h2 := haxis b (leftY a q) hqb.le hp0.le hq0 (by have := hYm hpb; simp only [hcp, hYb] at this; exact this) le_rfl
      exact hend (0, leftY a q) (by simp [leftY]) hp0.le hq0 ((holderTime ha).causality.le_trans h1 h2)
  · have hpp : p = (0, leftY a p) := Prod.ext hp0 (by simp [leftY, hp0])
    have h1 := haxis (leftY a p) (leftY a q) hypq hp0.le (hp0 ▸ hupq) le_rfl le_rfl
    rw [← hpp] at h1
    exact hend (0, leftY a q) (by simp [leftY]) hp0.le (hp0 ▸ hupq) h1
  · have hpb : b < p.2 := by linarith [slide_pos ha1 hp0]
    have hpy : p.2 ≤ leftY a q := by
      have := hG hp0
      rw [leftG_zero] at this
      have h1 : leftY a p = p.2 + leftG a p.1 := rfl
      linarith
    obtain ⟨x, hx, hxY⟩ := intermediate_value_Icc hpy hYc.continuousOn (show leftY a q ∈ Icc _ _ by
      refine ⟨by simpa only [hcp] using hypq, ?_⟩
      have h1 : 0 < climb a (leftY a q - b) := climb_pos ha1 (by linarith)
      have h2 := hG h1
      rw [leftG_zero] at h2
      have h3 : leftY a (c' (leftY a q)) = leftY a q + leftG a (climb a (leftY a q - b)) := rfl
      change _ ≤ leftY a (c' (leftY a q))
      linarith)
    have hxY : leftY a (c' x) = leftY a q := hxY
    have hxq := hbelow x hxY (monotoneOn_wave ha ha1 hγ (fun t ht ↦ (hp0.trans_le (hu hl ht ht.1)).ne') hl hr hγ.le)
    refine hend _ hxY ?_ hxq (hclimb x hx.1 hxq hxY.le)
    have : (c' p.2).1 ≤ (c' x).1 := hC (by linarith [hx.1])
    rwa [hcp] at this

/-! ### Equality -/

/-- Off the axis the metric is smooth, and the two causalities agree. -/
theorem le_of_coneCausality_le_offAxis (ha : 0 < a) {O : Opens (ℝ × ℝ)} (hO : O ≤ offAxis) (h : (holderTime ha).coneCausality.le O p q) :
    (holderTime ha).causality.le O p q := by
  have hp := hO ((holderTime ha).coneCausality.le_mem_left h)
  have hq := hO ((holderTime ha).coneCausality.le_mem_right h)
  have h1 := TimeOrientation.causality_eq_coneCausality (holderMetric_restrict_isCkMetric ha 2) ((holderTime ha).restrict offAxis)
  rw [(holderTime ha).restrict_causality, (holderTime ha).restrict_coneCausality] at h1
  have h2 : Causal.imageOpens (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ offAxis))) O) = O := by
    rw [imageOpens_preimageOpens, inf_eq_left.2 hO]
  have h3 := congrArg (fun C : Causal.Causality offAxis ↦
    C.le (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ offAxis))) O) ⟨p, hp⟩ ⟨q, hq⟩) h1
  change (holderTime ha).causality.le (Causal.imageOpens _) p q = (holderTime ha).coneCausality.le (Causal.imageOpens _) p q at h3
  rw [h2] at h3
  exact h3.mpr h

/-- **The bubbling metric has one causality**: the piecewise C¹ curves and the locally Lipschitz ones have the same `≤`, on every open
set, although the metric is not locally Lipschitz and push-up fails. -/
theorem causality_eq_coneCausality (ha : 0 < a) (ha1 : a < 1) : (holderTime ha).causality = (holderTime ha).coneCausality := by
  refine TimeOrientation.causality_eq_of_basis fun z N hN ↦ ?_
  rcases eq_or_ne z.1 0 with hz | hz
  · obtain ⟨ε, hε, hball⟩ := _root_.Metric.mem_nhds_iff.1 hN
    have hρ : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    refine ⟨leftBox ha z.2 (min (ε / 2) 1), ⟨by rw [hz, abs_zero]; exact hρ, by simp [leftY, hz, hρ]⟩, fun w hw ↦ hball ?_,
      fun p q h ↦ le_of_coneCausality_le_leftBox ha ha1 (min_le_right _ _) h⟩
    have h1 : |w.1| < ε / 2 := hw.1.trans_le (min_le_left _ _)
    have h2 : |leftY a w - z.2| < ε / 2 := hw.2.trans_le (min_le_left _ _)
    have h3 := (abs_leftG_le ha w.1).trans_lt h1
    rw [_root_.Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hz, sub_zero]
    refine max_lt (by linarith) ?_
    have h4 : w.2 - z.2 = (leftY a w - z.2) - leftG a w.1 := by simp only [leftY]; ring
    rw [h4]
    exact (abs_sub _ _).trans_lt (by linarith)
  · exact ⟨⟨interior N, isOpen_interior⟩ ⊓ offAxis, ⟨mem_interior_iff_mem_nhds.2 hN, hz⟩, fun w hw ↦ interior_subset hw.1,
      fun p q h ↦ le_of_coneCausality_le_offAxis ha inf_le_right h⟩

/-- So the `≤` of piecewise C¹ curves is locally closed for this metric. -/
theorem causality_isLocallyClosedLEBasis (ha : 0 < a) (ha1 : a < 1) : IsLocallyClosedLEBasis (holderTime ha).causality :=
  causality_eq_coneCausality ha ha1 ▸ (holderTime ha).coneCausality_isLocallyClosedLEBasis

end Lorentz.CausalBubble
