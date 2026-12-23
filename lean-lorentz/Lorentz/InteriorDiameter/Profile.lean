import Lorentz.Schwarzschild
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The radius as a function of `r^*_int`, and a plateau of slope at most 2

Programme target T-loc-schw-interior-infinite-diameter (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, the proof of Theorem 4.11, Step 2, `:1864–1921`. **No label is marked.**

* `radiusInt`: the inverse of `r^*_int : ]0, r₊[ → ]-∞, 0[`, a bijection (`surjOn_rStarInt`), smooth, with derivative `D(r)`.
* `plateauFn`: a smooth function, `1` for `|s| ≤ 1/4`, `0` for `|s| ≥ 7/8`, with values in `[0, 1]` and `|slope| ≤ 2`. It gives the functions `f_n` of the paper (`:1881–1887`).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried, for `radiusInt`; `plateauFn` has no parameter |

## SCOPE (disclosed)

* The bound `2` on the slope is enough for `r^*_int(r₁) > -λ/2`; it is not claimed to be the best one.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped ContDiff

noncomputable section

namespace Lorentz

namespace Schwarzschild

/-! ### The radius as a function of `r^*_int` -/

section Radius

variable (d : ℕ) (m : ℝ)

/-- The radius as a function of `r^*_int`, the inverse of `r^*_int` on `]0, r₊[`. -/
def radiusInt (x : ℝ) : ℝ := Function.invFunOn (rStarInt d m) (Ioo 0 (rPlus d m)) x

variable {d m} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

/-- `r^*_int` maps `]0, r₊[` onto `]-∞, 0[`. -/
theorem surjOn_rStarInt : SurjOn (rStarInt d m) (Ioo 0 (rPlus d m)) (Iio 0) := by
  intro y hy
  have h0 := rPlus_pos (d := d) (m := m)
  -- a radius near the horizon with `r^*_int < y`
  obtain ⟨r, hr, hry⟩ : ∃ r ∈ Ioo 0 (rPlus d m), rStarInt d m r < y := by
    have h1 : Tendsto (rStar d m 0) (𝓝[<] (rPlus d m)) atBot := (tendsto_rStar_rPlus le_rfl).mono_left (nhdsWithin_mono _ fun x hx ↦ ne_of_lt hx)
    have h2 := (h1.eventually (eventually_lt_atBot (y + rStar d m 0 0))).and (Ioo_mem_nhdsLT h0)
    obtain ⟨r, h3, h4⟩ := h2.exists
    refine ⟨r, h4, ?_⟩
    rw [rStar_eq_rStarInt_add le_rfl h4.1.le h4.2] at h3
    linarith
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Ioo' hr.1.le (continuousOn_rStarInt.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hr.2⟩)
    (show y ∈ Ioo (rStarInt d m r) (rStarInt d m 0) from ⟨hry, by rw [rStarInt_zero]; exact hy⟩)
  exact ⟨s, ⟨hs.1, hs.2.trans hr.2⟩, hsy⟩

theorem radiusInt_mem {x : ℝ} (hx : x < 0) : radiusInt d m x ∈ Ioo 0 (rPlus d m) := Function.invFunOn_mem (surjOn_rStarInt hx)

theorem rStarInt_radiusInt {x : ℝ} (hx : x < 0) : rStarInt d m (radiusInt d m x) = x := Function.invFunOn_eq (surjOn_rStarInt hx)

theorem radiusInt_rStarInt {r : ℝ} (hr : r ∈ Ioo 0 (rPlus d m)) : radiusInt d m (rStarInt d m r) = r := by
  have h := rStarInt_neg hr.1 hr.2
  exact strictAntiOn_rStarInt.injOn (Ioo_subset_Ico_self (radiusInt_mem h)) (Ioo_subset_Ico_self hr) (rStarInt_radiusInt h)

theorem strictAntiOn_radiusInt : StrictAntiOn (radiusInt d m) (Iio 0) := fun x hx y hy hxy ↦ by
  rw [← strictAntiOn_rStarInt.lt_iff_gt (Ioo_subset_Ico_self (radiusInt_mem hx)) (Ioo_subset_Ico_self (radiusInt_mem hy)), rStarInt_radiusInt hx, rStarInt_radiusInt hy]
  exact hxy

theorem continuousAt_radiusInt {x : ℝ} (hx : x < 0) : ContinuousAt (radiusInt d m) x := by
  have h1 : StrictMonoOn (fun x ↦ -radiusInt d m x) (Iio 0) := fun x hx y hy hxy ↦ neg_lt_neg (strictAntiOn_radiusInt hx hy hxy)
  have h2 : ContinuousAt (fun x ↦ -radiusInt d m x) x := by
    refine h1.continuousAt_of_image_mem_nhds (Iio_mem_nhds hx) ?_
    have h3 := radiusInt_mem (d := d) (m := m) hx
    refine mem_of_superset (Ioo_mem_nhds (neg_lt_neg h3.2) (neg_lt_zero.2 h3.1)) fun r hr ↦ ?_
    have h4 : -r ∈ Ioo 0 (rPlus d m) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    exact ⟨rStarInt d m (-r), rStarInt_neg h4.1 h4.2, by simp only [radiusInt_rStarInt h4, neg_neg]⟩
  simpa using h2.neg

/-- `dr/dr^*_int = D(r)`. -/
theorem hasDerivAt_radiusInt {x : ℝ} (hx : x < 0) : HasDerivAt (radiusInt d m) (D d m (radiusInt d m x)) x := by
  have h1 := radiusInt_mem (d := d) (m := m) hx
  have h2 := HasDerivAt.of_local_left_inverse (f := rStarInt d m) (continuousAt_radiusInt hx) (hasDerivAt_rStarInt h1.1 h1.2)
    (inv_ne_zero (D_neg h1.1 h1.2).ne) (by filter_upwards [Iio_mem_nhds hx] with y hy using rStarInt_radiusInt hy)
  rwa [inv_inv] at h2

theorem contDiffOn_radiusInt : ContDiffOn ℝ ∞ (radiusInt d m) (Iio 0) := by
  refine contDiffOn_infty.2 fun j ↦ ?_
  induction j with
  | zero => exact contDiffOn_zero.2 fun x hx ↦ (continuousAt_radiusInt hx).continuousWithinAt
  | succ j ih =>
    rw [show ((j + 1 : ℕ) : ℕ∞ω) = j + 1 from rfl]
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio).2 ⟨fun x hx ↦ (hasDerivAt_radiusInt hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr (f := fun x ↦ D d m (radiusInt d m x)) ?_ fun x hx ↦ (hasDerivAt_radiusInt hx).deriv
    exact (contDiffOn_D (d := d) (m := m) j).comp ih fun x hx ↦ (radiusInt_mem hx).1.ne'

end Radius

/-! ### A plateau with a bounded slope -/

/-- A bump function of integral 1 with support `[1/4, 7/8]`. -/
def slopeBump : ContDiffBump (9 / 16 : ℝ) := ⟨1 / 4, 5 / 16, by norm_num, by norm_num⟩

/-- A smooth step, `0` before `1/4` and `1` after `7/8`, with slope in `[0, 2]`. -/
def slopeStep (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, slopeBump.normed volume s

theorem hasDerivAt_slopeStep (x : ℝ) : HasDerivAt slopeStep (slopeBump.normed volume x) x :=
  (slopeBump.continuous_normed (μ := volume)).integral_hasStrictDerivAt 0 x |>.hasDerivAt

theorem contDiff_slopeStep : ContDiff ℝ ∞ slopeStep := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_slopeStep x).differentiableAt, ?_⟩
  rw [show deriv slopeStep = slopeBump.normed volume from funext fun x ↦ (hasDerivAt_slopeStep x).deriv]
  exact slopeBump.contDiff_normed

theorem slopeBump_normed_le (x : ℝ) : slopeBump.normed volume x ≤ 2 := by
  refine (slopeBump.normed_le_div_measure_closedBall_rIn volume x).trans ?_
  rw [Real.closedBall_eq_Icc, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal] <;> norm_num [slopeBump]

theorem slopeBump_normed_eq_zero {x : ℝ} (hx : x ≤ 1 / 4 ∨ 7 / 8 ≤ x) : slopeBump.normed volume x = 0 := by
  by_contra h
  have h1 : x ∈ Function.support (slopeBump.normed volume) := h
  rw [slopeBump.support_normed_eq, Real.ball_eq_Ioo] at h1
  norm_num [slopeBump] at h1
  rcases hx with h | h <;> linarith [h1.1, h1.2]

theorem slopeStep_eq_zero {x : ℝ} (hx : x ≤ 1 / 4) : slopeStep x = 0 := by
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs ↦ slopeBump_normed_eq_zero (.inl ?_))
  exact hs.2.trans (max_le (by norm_num) hx)

theorem slopeStep_eq_one {x : ℝ} (hx : 7 / 8 ≤ x) : slopeStep x = 1 := by
  rw [← slopeBump.integral_normed (μ := volume), slopeStep, intervalIntegral.integral_eq_integral_of_support_subset]
  intro s hs
  constructor <;> by_contra h
  · exact hs (slopeBump_normed_eq_zero (.inl (by linarith [not_lt.1 h])))
  · exact hs (slopeBump_normed_eq_zero (.inr (by linarith [not_le.1 h])))

theorem monotone_slopeStep : Monotone slopeStep :=
  monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_slopeStep x).differentiableAt) fun x ↦ by
    rw [(hasDerivAt_slopeStep x).deriv]; exact slopeBump.nonneg_normed x

theorem slopeStep_mem (x : ℝ) : slopeStep x ∈ Icc 0 1 := by
  constructor
  · have := monotone_slopeStep (min_le_left x (1 / 4)); rwa [slopeStep_eq_zero (min_le_right _ _)] at this
  · have := monotone_slopeStep (le_max_left x (7 / 8)); rwa [slopeStep_eq_one (le_max_right _ _)] at this

/-- **The plateau**: smooth, `1` for `|s| ≤ 1/4`, `0` for `|s| ≥ 7/8`, with values in `[0, 1]` and slope at most `2` in absolute value. -/
def plateauFn (s : ℝ) : ℝ := 1 - slopeStep s - slopeStep (-s)

theorem contDiff_plateauFn : ContDiff ℝ ∞ plateauFn :=
  (contDiff_const.sub contDiff_slopeStep).sub (contDiff_slopeStep.comp contDiff_neg)

theorem plateauFn_eq_one {s : ℝ} (hs : |s| ≤ 1 / 4) : plateauFn s = 1 := by
  have := abs_le.1 hs
  rw [plateauFn, slopeStep_eq_zero this.2, slopeStep_eq_zero (by linarith [this.1])]; norm_num

theorem plateauFn_eq_zero {s : ℝ} (hs : 7 / 8 ≤ |s|) : plateauFn s = 0 := by
  rcases le_abs.1 hs with h | h
  · rw [plateauFn, slopeStep_eq_one h, slopeStep_eq_zero (by linarith)]; norm_num
  · rw [plateauFn, slopeStep_eq_zero (x := s) (by linarith), slopeStep_eq_one h]; norm_num

theorem plateauFn_mem (s : ℝ) : plateauFn s ∈ Icc 0 1 := by
  have h1 := slopeStep_mem s
  have h2 := slopeStep_mem (-s)
  refine ⟨?_, by unfold plateauFn; linarith [h1.1, h2.1]⟩
  rcases le_total s 0 with h | h
  · rw [plateauFn, slopeStep_eq_zero (x := s) (by linarith)]; linarith [h2.2]
  · rw [plateauFn, slopeStep_eq_zero (x := -s) (by linarith)]; linarith [h1.2]

theorem abs_deriv_plateauFn_le (s : ℝ) : |deriv plateauFn s| ≤ 2 := by
  have h1 : HasDerivAt plateauFn (-slopeBump.normed volume s + slopeBump.normed volume (-s)) s := by
    refine (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_slopeStep s)).sub ((hasDerivAt_slopeStep (-s)).comp s (hasDerivAt_neg s))).congr_deriv ?_
    ring
  have a1 := slopeBump.nonneg_normed (μ := volume) s
  have a2 := slopeBump.nonneg_normed (μ := volume) (-s)
  rw [h1.deriv, abs_le]
  constructor <;> linarith [slopeBump_normed_le s, slopeBump_normed_le (-s)]

end Schwarzschild

end Lorentz
