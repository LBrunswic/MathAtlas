import Lorentz.TimelikeDiameter.Minkowski

/-!
# The Lorentzian distance: examples

Target T-loc-minkowski-timelike-diameter (`programme/roadmap.toml`; layer 3). No label is marked. Tests of Definition 2.9 and of
Step 2.2 of Theorem 3.1 of Sbierski, arXiv 1507.00601 (`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`,
`:349–359`, `:586–603`).

* `exists_bounded_length_tendsto_lorentzDist`: a future inextendible timelike curve `λ : [0, ∞) → ℝ × F` with `λ(s)` at distance at
  most `1/2` from `(s, s e)` on a null line, in the maximum norm of `ℝ × F`, with length less than `2` over each `[0, s]`, and `d(λ(0), λ(s)) = √(2s (1 - e^{-2s}))`, which tends to `∞`. So
  Step 2.2 holds for the distance of the points of `λ`, and is false for the length of `λ`.
* `minkowski_lorentzDist_null`: `d((0, 0), (s, s e)) = 0` for every `s`: along a null line the distance does not grow.
* `minkowski_lorentzDist_two_one`: `d((0, 0), (2, e)) = √3`.
* `slab_timelikeDiam`: the timelike diameter of `{0 < t < a}` with Minkowski's metric is `a`.
* `funnel_lorentzDist_eq_top`: for the smooth metric `-e^{2y} dt² + dy²` on `ℝ × ℝ`, `d((-2, 0), (2, 0)) = ∞`: the value `∞` of
  Definition 2.9 is taken at two points.

## Hypothesis checklist

| hypothesis tested | here |
|---|---|
| a continuous metric | ✓ Minkowski's, its restriction to a slab, `funnelMetric`; all three are smooth |
| `λ` over `[0, ∞)`, future-directed, without a limit | ✓ `nullHug e`, `e` of norm 1, so `F ≠ 0` |

## SCOPE (disclosed)

* No example has a metric that is only continuous, or a curve with a corner.
* `funnel_lorentzDist_eq_top` is for two given points; the other values of this distance are not computed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ∞ω}

/-! ## 1. A timelike curve close to a null line -/

/-- `s ↦ (s + (1 - e^{-2s}) / 2, (s - (1 - e^{-2s}) / 2) e)`. -/
def nullHug (e : F) (s : ℝ) : ℝ × F := (s + (1 - Real.exp (-2 * s)) / 2, (s - (1 - Real.exp (-2 * s)) / 2) • e)

theorem contDiff_nullHug (e : F) : ContDiff ℝ n (nullHug e) := by unfold nullHug; fun_prop

theorem hasDerivAt_nullHug (e : F) (s : ℝ) :
    HasDerivAt (nullHug e) (1 + Real.exp (-2 * s), (1 - Real.exp (-2 * s)) • e) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2) (Real.exp (-2 * s)) s := by
    have h2 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) s := by simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
    have h3 := ((h2.exp).const_sub 1).div_const 2
    exact h3.congr_deriv (by ring)
  exact ((hasDerivAt_id s).add h1).prodMk (((hasDerivAt_id s).sub h1).smul_const e)

theorem nullHug_isFutureDirectedCurve (hn : n ≠ 0) {e : F} (he : ‖e‖ = 1) {I : Set ℝ} (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (h0 : I ⊆ Ici 0) : (minkowskiTime F).IsFutureDirectedCurve n I (nullHug e) := by
  refine minkowski_isFutureDirectedCurve (contDiff_nullHug e) hn hI hI' fun t ht ↦ ?_
  rw [(hasDerivAt_nullHug e t).deriv]
  have h1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mem_Ici.1 (h0 ht)])
  have h2 := Real.exp_pos (-2 * t)
  simp only [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

theorem nullHug_lorentzLength {e : F} (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) :
    (minkowski F).lorentzLength (nullHug e) 0 s = 2 * (1 - Real.exp (-s)) := by
  have h : ∀ t ∈ uIcc 0 s, (minkowski F).speedOn (nullHug e) (Icc 0 s) t = 2 * Real.exp (-t) := by
    intro t ht
    rw [uIcc_of_le hs.le] at ht
    rw [minkowski_speedOn, (hasDerivAt_nullHug e t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hs t ht),
      minkowskiForm_self]
    simp only [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    have e1 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e1, show -(-(1 + Real.exp (-t) ^ 2) ^ 2 + (1 - Real.exp (-t) ^ 2) ^ 2) = (2 * Real.exp (-t)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [Metric.lorentzLength, intervalIntegral.integral_congr h]
  have h1 : ∀ t ∈ uIcc 0 s, HasDerivAt (fun t : ℝ ↦ -2 * Real.exp (-t)) (2 * Real.exp (-t)) t := fun t _ ↦ by
    have h2 := ((hasDerivAt_neg t).exp).const_mul (-2 : ℝ)
    exact h2.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  ring

/-- **The distance tends to `∞` although the length stays bounded.** For `|e| = 1` the curve `λ = nullHug e` over `[0, ∞)` is a smooth
future-directed timelike curve of Minkowski space, without a limit; `λ(s)` is at distance at most `1/2`, in the
maximum norm, from the point `(s, s e)` of a null line; its length over `[0, s]` is less than `2`; `d(λ(0), λ(s)) = √(2s (1 - e^{-2s}))`, and it tends to `∞`. -/
theorem exists_bounded_length_tendsto_lorentzDist [CompleteSpace F] (hn : n ≠ 0) {e : F} (he : ‖e‖ = 1) :
    (minkowskiTime F).IsFutureDirectedCurve n (Ici 0) (nullHug e) ∧ (¬ ∃ y, Tendsto (nullHug e) atTop (𝓝 y)) ∧
    (∀ s, 0 ≤ s → ‖nullHug e s - (s, s • e)‖ ≤ 1 / 2) ∧
    (∀ s, 0 < s → (minkowski F).lorentzLength (nullHug e) 0 s < 2) ∧
    (∀ s, 0 < s → (minkowskiTime F).lorentzDist n (nullHug e 0) (nullHug e s) =
      ENNReal.ofReal √(2 * s * (1 - Real.exp (-2 * s)))) ∧
    Tendsto (fun s ↦ (minkowskiTime F).lorentzDist n (nullHug e 0) (nullHug e s)) atTop (𝓝 ⊤) := by
  have h1 := nullHug_isFutureDirectedCurve hn he ordConnected_Ici ⟨0, by simp, 1, by simp, zero_ne_one⟩ subset_rfl
  have hexp : ∀ s : ℝ, 0 ≤ s → Real.exp (-2 * s) ≤ 1 := fun s hs ↦ Real.exp_le_one_iff.2 (by linarith)
  have h2 : ¬ ∃ y, Tendsto (nullHug e) atTop (𝓝 y) := by
    rintro ⟨y, hy⟩
    have h3 : Tendsto (fun s ↦ (nullHug e s).1) atTop (𝓝 y.1) := (continuous_fst.tendsto y).comp hy
    refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' atTop ?_ tendsto_id) _ h3
    filter_upwards [eventually_ge_atTop 0] with s hs
    simp only [nullHug, id]
    linarith [hexp s hs]
  refine ⟨h1, h2, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, minkowski_tendsto_lorentzDist_atTop hn h1 h2⟩
  · have h3 := hexp s hs
    have h4 := Real.exp_pos (-2 * s)
    have e1 : nullHug e s - (s, s • e) = ((1 - Real.exp (-2 * s)) / 2, (-((1 - Real.exp (-2 * s)) / 2)) • e) := by
      refine Prod.ext ?_ ?_
      · simp [nullHug]
      · simp only [nullHug, Prod.snd_sub, ← sub_smul]
        congr 1; ring
    rw [e1, Prod.norm_def, norm_smul, he, mul_one, norm_neg, max_self, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · rw [nullHug_lorentzLength he hs]
    linarith [Real.exp_pos (-s)]
  · rw [(minkowski_lorentzDist_eq hn _ _).1 ⟨0, s, _, hs, nullHug_isFutureDirectedCurve hn he ordConnected_Icc
      ⟨0, left_mem_Icc.2 hs.le, s, right_mem_Icc.2 hs.le, hs.ne⟩ fun t ht ↦ ht.1, rfl, rfl⟩, minkowskiForm_self]
    congr 2
    simp only [nullHug, mul_zero, Real.exp_zero, sub_self, zero_div, add_zero, zero_smul, Prod.fst_sub, Prod.snd_sub,
      sub_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    ring

/-! ## 2. Values in Minkowski space -/

/-- Along a null line the distance is `0`. -/
theorem minkowski_lorentzDist_null (hn : n ≠ 0) {e : F} (he : ‖e‖ = 1) (s : ℝ) :
    (minkowskiTime F).lorentzDist n ((0 : ℝ), (0 : F)) (s, s • e) = 0 := by
  refine (minkowski_lorentzDist_eq hn _ _).2 fun h ↦ ?_
  have h1 := (minkowski_curveLt_iff hn).1 h
  simp only [sub_zero, norm_smul, he, mul_one, Real.norm_eq_abs] at h1
  exact absurd (le_abs_self s) (not_le.2 h1)

theorem minkowski_lorentzDist_two_one (hn : n ≠ 0) {e : F} (he : ‖e‖ = 1) :
    (minkowskiTime F).lorentzDist n ((0 : ℝ), (0 : F)) (2, e) = ENNReal.ofReal √3 := by
  rw [(minkowski_lorentzDist_eq hn _ _).1 ((minkowski_curveLt_iff hn).2 (by simp [he])), minkowskiForm_self]
  congr 2
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, he]
  norm_num

/-! ## 3. The timelike diameter of a slab -/

variable (F) in
/-- The slab `{0 < t < a}`. -/
def slab (a : ℝ) : Opens (ℝ × F) :=
  ⟨{z | 0 < z.1 ∧ z.1 < a}, (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)⟩

/-- **The timelike diameter of `{0 < t < a}`**, with Minkowski's metric, is `a`. -/
theorem slab_timelikeDiam (hn : n ≠ 0) {a : ℝ} (ha : 0 < a) :
    ((minkowskiTime F).restrict (slab F a)).timelikeDiam n = ENNReal.ofReal a := by
  refine le_antisymm (TimeOrientation.timelikeDiam_le_iff.2 fun p q ↦ ?_) ?_
  · exact (TimeOrientation.restrict_lorentzDist_le hn p q).trans ((minkowski_lorentzDist_le hn _ _).trans
      (ENNReal.ofReal_le_ofReal (by linarith [p.2.1, q.2.2])))
  · by_contra hcon
    have h0 := not_le.1 hcon
    set D := ((minkowskiTime F).restrict (slab F a)).timelikeDiam n
    have h1 : D.toReal < a := (ENNReal.lt_ofReal_iff_toReal_lt h0.ne_top).1 h0
    have h2 : 0 ≤ D.toReal := ENNReal.toReal_nonneg
    set δ := (a - D.toReal) / 4 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have h3 := minkowski_line_isFutureDirectedCurve (F := F) (n := n) (p := (δ, 0)) (q := (a - δ, 0)) hn (by
      simp only [sub_zero, norm_zero]; linarith)
    have hU : MapsTo (fun s : ℝ ↦ ((δ, 0) : ℝ × F) + s • ((a - δ, 0) - (δ, 0))) (Icc 0 1) (slab F a) := by
      intro s hs
      change 0 < δ + s * (a - δ - δ) ∧ δ + s * (a - δ - δ) < a
      have h4 : 0 < a - δ - δ := by linarith
      constructor <;> nlinarith [hs.1, hs.2]
    have h4 := (TimeOrientation.ofReal_lorentzLength_le_restrict hn zero_lt_one h3 hU).trans
      (TimeOrientation.lorentzDist_le_timelikeDiam _ _)
    rw [minkowski_lorentzLength_line, minkowskiForm_self] at h4
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, norm_zero] at h4
    rw [show -(-(a - δ - δ) ^ 2 + 0 ^ 2) = (a - δ - δ) ^ 2 by ring, Real.sqrt_sq (by linarith),
      ENNReal.ofReal_le_iff_le_toReal h0.ne_top] at h4
    linarith

/-! ## 4. The value `∞` -/

/-- The form `-e^{2y} dt² + dy²` at `(t, y)`. -/
def funnelForm (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  -(Real.exp (2 * p.2) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem funnelForm_apply (p v w : ℝ × ℝ) : funnelForm p v w = -(Real.exp (2 * p.2) * (v.1 * w.1)) + v.2 * w.2 := by
  simp [funnelForm]

theorem contDiff_funnelForm : ContDiff ℝ ∞ funnelForm := by unfold funnelForm; fun_prop

theorem isLorentzForm_funnelForm (p : ℝ × ℝ) : IsLorentzForm (funnelForm p) := by
  refine ⟨fun v w ↦ by rw [funnelForm_apply, funnelForm_apply]; ring, (1, 0), ?_, fun v hv hv0 ↦ ?_⟩
  · rw [funnelForm_apply]; simpa using Real.exp_pos _
  · rw [funnelForm_apply] at hv ⊢
    have h1 : v.1 = 0 := by simpa using hv
    have h2 : v.2 ≠ 0 := fun h ↦ hv0 (Prod.ext h1 h)
    rw [h1]
    simpa using mul_self_pos.2 h2

/-- The metric `-e^{2y} dt² + dy²` on `ℝ × ℝ`. -/
def funnelMetric : Metric (ℝ × ℝ) (ℝ × ℝ) :=
  Metric.ofFormSpace funnelForm isLorentzForm_funnelForm contDiff_funnelForm.continuous

theorem funnelMetric_isCkMetric : funnelMetric.IsCkMetric ∞ :=
  (Metric.ofFormSpace_isCkMetric_iff _ _ _ _).2 contDiff_funnelForm

/-- Its time orientation by `∂_t`. -/
def funnelTime : TimeOrientation funnelMetric :=
  TimeOrientation.ofFieldSpace (fun _ ↦ (1, 0)) continuous_const fun x ↦ by
    change funnelForm x (1, 0) (1, 0) < 0
    rw [funnelForm_apply]; simpa using Real.exp_pos _

/-- `ε² + (1 - ε²) t² / 4`. -/
def funnelQ (ε t : ℝ) : ℝ := ε ^ 2 + (1 - ε ^ 2) * t ^ 2 / 4

/-- The curve `t ↦ (t, -log(ε² + (1 - ε²) t² / 4) / 2)`, from `(-2, 0)` to `(2, 0)`. -/
def funnelCurve (ε t : ℝ) : ℝ × ℝ := (t, -(Real.log (funnelQ ε t) / 2))

section Funnel

variable {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
include h0 h1

theorem funnelQ_pos (t : ℝ) : 0 < funnelQ ε t := by
  have : 0 ≤ 1 - ε ^ 2 := by nlinarith
  unfold funnelQ; positivity

theorem contDiff_funnelCurve : ContDiff ℝ n (funnelCurve ε) := by
  have h2 : ContDiff ℝ n (funnelQ ε) := by unfold funnelQ; fun_prop
  exact contDiff_id.prodMk ((h2.log fun t ↦ (funnelQ_pos h0 h1 t).ne').div_const 2).neg

theorem hasDerivAt_funnelCurve (t : ℝ) :
    HasDerivAt (funnelCurve ε) (1, -((1 - ε ^ 2) * t / 2 / funnelQ ε t / 2)) t := by
  have h2 : HasDerivAt (funnelQ ε) ((1 - ε ^ 2) * t / 2) t := by
    have h3 := ((((hasDerivAt_pow 2 t).const_mul (1 - ε ^ 2)).div_const 4).const_add (ε ^ 2))
    exact h3.congr_deriv (by norm_num; ring)
  exact (hasDerivAt_id t).prodMk ((h2.log (funnelQ_pos h0 h1 t).ne').div_const 2).neg

/-- `-g(c', c') ≥ 3 / (4 q)` along the curve. -/
theorem funnel_speed (t : ℝ) : 3 / (4 * funnelQ ε t) ≤ -funnelForm (funnelCurve ε t)
    (1, -((1 - ε ^ 2) * t / 2 / funnelQ ε t / 2)) (1, -((1 - ε ^ 2) * t / 2 / funnelQ ε t / 2)) := by
  have hq := funnelQ_pos h0 h1 t
  rw [funnelForm_apply]
  have e1 : Real.exp (2 * (funnelCurve ε t).2) = (funnelQ ε t)⁻¹ := by
    rw [show 2 * (funnelCurve ε t).2 = -Real.log (funnelQ ε t) by simp only [funnelCurve]; ring, Real.exp_neg,
      Real.exp_log hq]
  rw [e1]
  have h2 : ((1 - ε ^ 2) * t / 2) ^ 2 ≤ funnelQ ε t := by
    have h3 : 0 ≤ 1 - ε ^ 2 := by nlinarith
    have h4 : (1 - ε ^ 2) ^ 2 ≤ 1 - ε ^ 2 := by nlinarith [sq_nonneg ε]
    unfold funnelQ
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg t), sq_nonneg ε]
  set q := funnelQ ε t
  set k := (1 - ε ^ 2) * t / 2
  have e2 : -(-(q⁻¹ * (1 * 1)) + -(k / q / 2) * -(k / q / 2)) = (4 * q - k ^ 2) / (4 * q ^ 2) := by
    field_simp; ring
  rw [e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hq hq, mul_le_mul_of_nonneg_left h2 hq.le]

theorem funnelCurve_isPiecewiseTimelike (hn : n ≠ 0) :
    funnelTime.IsPiecewiseTimelike n (Icc (-2) 2) (funnelCurve ε) := by
  refine TimeOrientation.IsTimelikeSegment.isPiecewiseTimelike hn
    ⟨contMDiffOn_iff_contDiffOn.2 (contDiff_funnelCurve h0 h1).contDiffOn, fun t ht ↦ ?_⟩
  have h2 : (Metric.velocityOn (E := ℝ × ℝ) (funnelCurve ε) (Icc (-2) 2) t : ℝ × ℝ) =
      (1, -((1 - ε ^ 2) * t / 2 / funnelQ ε t / 2)) := by
    rw [velocityOn_eq_derivWithin]
    exact (hasDerivAt_funnelCurve h0 h1 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)
  rw [h2]
  constructor
  · change funnelForm _ _ _ < 0
    have h3 := funnel_speed h0 h1 t
    have h4 : 0 < 3 / (4 * funnelQ ε t) := div_pos three_pos (mul_pos four_pos (funnelQ_pos h0 h1 t))
    linarith
  · change funnelForm _ (1, 0) _ < 0
    rw [funnelForm_apply]
    simpa using Real.exp_pos _

theorem funnel_log_le_lorentzLength : Real.log (2 / ε) / 4 ≤ funnelMetric.lorentzLength (funnelCurve ε) (-2) 2 := by
  have hp : IsPiecewiseContMDiff (ℝ × ℝ) 1 (Icc (-2) 2) (funnelCurve ε) :=
    (funnelCurve_isPiecewiseTimelike h0 h1 one_ne_zero).isPiecewiseContMDiff
  have h2 := Metric.lorentzLength_add (g := funnelMetric) one_ne_zero hp (m := ε) ⟨by linarith, by linarith⟩
  have h3 := Metric.lorentzLength_nonneg (g := funnelMetric) (c := funnelCurve ε) (show -2 ≤ ε by linarith)
  have hlt : ε < 2 := by linarith
  have h4 : ∫ t in ε..2, 1 / 4 * t⁻¹ ≤ funnelMetric.lorentzLength (funnelCurve ε) ε 2 := by
    refine intervalIntegral.integral_mono_on hlt.le ?_
      (Metric.intervalIntegrable_speedOn one_ne_zero hlt.le (hp.mono (Icc_subset_Icc (by linarith) le_rfl)))
      fun t ht ↦ ?_
    · refine (ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun t ht ↦ ?_)).const_mul _
      rw [uIcc_of_le hlt.le] at ht
      exact (h0.trans_le ht.1).ne'
    · have h5 : (Metric.velocityOn (E := ℝ × ℝ) (funnelCurve ε) (Icc ε 2) t : ℝ × ℝ) =
          (1, -((1 - ε ^ 2) * t / 2 / funnelQ ε t / 2)) := by
        rw [velocityOn_eq_derivWithin]
        exact (hasDerivAt_funnelCurve h0 h1 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt t ht)
      rw [Metric.speedOn_of_velocityOn h5]
      have ht0 : 0 < t := h0.trans_le ht.1
      refine Real.le_sqrt_of_sq_le (le_trans ?_ (funnel_speed h0 h1 t))
      have h6 : funnelQ ε t ≤ 5 / 4 * t ^ 2 := by
        have h7 : ε ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ h0.le ht.1 2
        unfold funnelQ
        nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg t)]
      rw [show (1 / 4 * t⁻¹) ^ 2 = 1 / (16 * t ^ 2) by field_simp; norm_num,
        div_le_div_iff₀ (by positivity) (mul_pos four_pos (funnelQ_pos h0 h1 t))]
      nlinarith
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h0 two_pos] at h4
  linarith

omit h0 h1 in
theorem funnelCurve_two (t : ℝ) (ht : t ^ 2 = 4) : funnelCurve ε t = (t, 0) := by
  have : funnelQ ε t = 1 := by unfold funnelQ; rw [ht]; ring
  simp [funnelCurve, this]

end Funnel

/-- **`d(p, q) = ∞` for two points**: `(-2, 0)` and `(2, 0)`, for the smooth metric `-e^{2y} dt² + dy²` on `ℝ × ℝ`. The curves
go up to `y = -log ε` at `t = 0` and come back to `y = 0` at `t = 2`; their length is at least `log(2/ε) / 4`. -/
theorem funnel_lorentzDist_eq_top (hn : n ≠ 0) : funnelTime.lorentzDist n ((-2 : ℝ), (0 : ℝ)) (2, 0) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  have h0 : 0 < Real.exp (-(4 * r)) := Real.exp_pos _
  have h1 : Real.exp (-(4 * r)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  have h2 := TimeOrientation.ofReal_lorentzLength_le hn (show (-2 : ℝ) < 2 by norm_num)
    ((TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨⟨-2, by simp, 2, by simp, by norm_num⟩,
      funnelCurve_isPiecewiseTimelike h0 h1 hn⟩)
  rw [funnelCurve_two (-2) (by norm_num), funnelCurve_two 2 (by norm_num)] at h2
  refine le_trans ?_ h2
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (funnel_log_le_lorentzLength h0 h1))
  rw [Real.log_div two_ne_zero h0.ne', Real.log_exp]
  linarith [Real.log_pos one_lt_two]

end Lorentz
