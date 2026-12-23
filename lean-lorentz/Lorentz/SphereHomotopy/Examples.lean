import Lorentz.SphereHomotopy.Theorem
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Instances: the parameter of Step 2.3 is not always piecewise smooth; two orbits of the Schwarzschild exterior

Programme target T-lor-warped-sphere-homotopy (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), part 5. **No label is marked.**

* **`exists_printed_slice_not_piecewise`**: Sbierski 1507.00601, Step 2.3 of the proof of Proposition 4.12 (`InexSchwarzschild2.tex:932–955`), and the same formula in Step 2.4 (`:958–966`) and in the proof of
  Proposition 6.5 (`:1519–1527`), run the shortest arc with the parameter `f(t, u) = ∫ |ω'| / ∫ |ω'|`. For a smooth curve of the sphere `|ω'|` need not be piecewise smooth where `ω'` vanishes: here is a
  smooth curve `W` over `[-1, 1]`, which does not meet `-W(-1)`, for which the arc with the printed parameter is not piecewise of class C². So the last curve of the printed homotopy is piecewise C¹ only,
  where Definition 2.1 and (i), `:869`, say piecewise smooth. This is a matter of the class of the curves: with piecewise C¹ curves in the definitions, or with `√(|ω'|² + η²)`, `η` small, in place of `|ω'|`,
  the printed argument stands. The proofs of `SphereHomotopy/Theorem.lean` use a clock. Shown for the formula alone, not after Steps 2.1 and 2.2.
* `schwSphere_orbits_homotopic`: in the exterior of dimension `3 + 1`, `m = 1`, two half circles over the curve `t ↦ (100 t, r = 3)`, between the same antipodal points, are future timelike, different, and
  timelike homotopic.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Module Polynomial
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

/-! ### A smooth function whose absolute value is not piecewise C¹ -/

/-- `(p(1/x) sin(1/x) + q(1/x) cos(1/x)) e^{-1/x}` for `x > 0`, and `0` for `x ≤ 0`. -/
def flatWave (p q : ℝ[X]) (x : ℝ) : ℝ := p.eval x⁻¹ * expNegInvGlue x * Real.sin x⁻¹ + q.eval x⁻¹ * expNegInvGlue x * Real.cos x⁻¹

theorem hasDerivAt_flatWave (p q : ℝ[X]) (x : ℝ) :
    HasDerivAt (flatWave p q) (flatWave (X ^ 2 * (p - derivative p) + X ^ 2 * q) (X ^ 2 * (q - derivative q) - X ^ 2 * p) x) x := by
  have hp := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x
  have hq := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul q x
  by_cases hx : x = 0
  · subst hx
    -- a function with derivative `0` and value `0`, times a bounded function
    have key : ∀ (p : ℝ[X]) (s : ℝ → ℝ), (∀ y, |s y| ≤ 1) → HasDerivAt (fun x ↦ p.eval x⁻¹ * expNegInvGlue x * s x) 0 0 := fun p s hs ↦ by
      have h1 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p 0
      rw [expNegInvGlue.zero, mul_zero, hasDerivAt_iff_isLittleO] at h1
      rw [hasDerivAt_iff_isLittleO]
      refine Asymptotics.IsLittleO.congr_left (f₁ := fun y ↦ (p.eval y⁻¹ * expNegInvGlue y - p.eval 0⁻¹ * expNegInvGlue 0 - (y - 0) • (0 : ℝ)) * s y) ?_ fun y ↦ by simp
      refine (Asymptotics.isBigO_of_le _ fun y ↦ ?_).trans_isLittleO h1
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hs y)
    have h1 := (key p (fun x ↦ Real.sin x⁻¹) fun y ↦ Real.abs_sin_le_one _).add (key q (fun x ↦ Real.cos x⁻¹) fun y ↦ Real.abs_cos_le_one _)
    have h2 : ∀ p q : ℝ[X], flatWave p q 0 = 0 := fun p q ↦ by simp [flatWave]
    rw [h2]
    exact h1.congr_deriv (add_zero 0)
  · have hi := hasDerivAt_inv hx
    have h1 := (hp.mul (hi.sin)).add (hq.mul (hi.cos))
    refine h1.congr_deriv ?_
    simp only [flatWave, eval_add, eval_sub, eval_mul, eval_pow, eval_X]
    field_simp
    ring

theorem contDiff_flatWave (p q : ℝ[X]) : ContDiff ℝ ∞ (flatWave p q) := by
  refine contDiff_infty.2 fun k ↦ ?_
  induction k generalizing p q with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_flatWave p q x).continuousAt)
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = k + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_flatWave p q x).differentiableAt, by simp, ?_⟩
    rw [show deriv (flatWave p q) = _ from funext fun x ↦ (hasDerivAt_flatWave p q x).deriv]
    exact ih _ _

/-- The speed of the curve: `e^{1/t}` for `t < 0`, and `e^{-1/t} sin(1/t) / 2` for `t > 0`. -/
def waveSpeed (t : ℝ) : ℝ := expNegInvGlue (-t) + flatWave (C (1 / 2)) 0 t

theorem contDiff_waveSpeed : ContDiff ℝ ∞ waveSpeed := (expNegInvGlue.contDiff.comp contDiff_neg).add (contDiff_flatWave _ _)

theorem expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  unfold expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))

theorem waveSpeed_of_pos {t : ℝ} (ht : 0 < t) : waveSpeed t = 1 / 2 * expNegInvGlue t * Real.sin t⁻¹ := by
  simp [waveSpeed, flatWave, expNegInvGlue.zero_of_nonpos (by linarith : -t ≤ 0)]

theorem waveSpeed_of_nonpos {t : ℝ} (ht : t ≤ 0) : waveSpeed t = expNegInvGlue (-t) := by
  simp [waveSpeed, flatWave, expNegInvGlue.zero_of_nonpos ht]

theorem abs_waveSpeed_le (t : ℝ) : |waveSpeed t| ≤ 1 := by
  rcases le_or_gt t 0 with h | h
  · rw [waveSpeed_of_nonpos h, abs_of_nonneg (expNegInvGlue.nonneg _)]; exact expNegInvGlue_le_one _
  · rw [waveSpeed_of_pos h, abs_mul, abs_of_nonneg (by have := expNegInvGlue.nonneg t; positivity)]
    have h1 := expNegInvGlue.nonneg t
    have h2 := expNegInvGlue_le_one t
    have h3 := Real.abs_sin_le_one t⁻¹
    have h4 := abs_nonneg (Real.sin t⁻¹)
    nlinarith

/-- Arbitrarily close to `0`, `|waveSpeed|` has a corner. -/
theorem exists_not_differentiableAt_abs_waveSpeed {b : ℝ} (hb : 0 < b) : ∃ t ∈ Ioo 0 b, ¬ DifferentiableAt ℝ (fun t ↦ |waveSpeed t|) t := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (b * Real.pi))
  have hk0 : (0 : ℝ) < k := (by positivity : (0 : ℝ) < 1 / (b * Real.pi)).trans hk
  have hpi := Real.pi_pos
  set t : ℝ := (k * Real.pi)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have htb : t < b := by
    rw [ht, inv_lt_comm₀ (by positivity) hb]
    rw [div_lt_iff₀ (by positivity)] at hk
    rw [inv_lt_iff_one_lt_mul₀ hb]
    linarith
  refine ⟨t, ⟨ht0, htb⟩, fun hd ↦ ?_⟩
  have hi : t⁻¹ = k * Real.pi := by rw [ht, inv_inv]
  have h0 : waveSpeed t = 0 := by rw [waveSpeed_of_pos ht0, hi, Real.sin_nat_mul_pi, mul_zero]
  -- the derivative of `|waveSpeed|` at its minimum is `0`, so that of `waveSpeed` is
  have h1 : HasDerivAt (fun t ↦ |waveSpeed t|) 0 t := by
    have h2 : IsLocalMin (fun t ↦ |waveSpeed t|) t := Eventually.of_forall fun y ↦ by simp only [h0, abs_zero]; exact abs_nonneg _
    rw [← h2.deriv_eq_zero]
    exact hd.hasDerivAt
  have h2 : HasDerivAt waveSpeed 0 t := by
    rw [hasDerivAt_iff_isLittleO] at h1 ⊢
    refine h1.norm_left.congr_left (fun y ↦ ?_) |>.of_norm_left
    simp [h0]
  have h3 : HasDerivAt waveSpeed (flatWave (X ^ 2 * (C (1 / 2) - derivative (C (1 / 2))) + X ^ 2 * 0) (X ^ 2 * (0 - derivative 0) - X ^ 2 * C (1 / 2)) t) t := by
    have h4 : (fun x : ℝ ↦ expNegInvGlue (-x)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds ht0] with y hy using expNegInvGlue.zero_of_nonpos (neg_nonpos.2 (le_of_lt hy))
    have h5 := ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h4).add (hasDerivAt_flatWave (C (1 / 2)) 0 t)
    rwa [zero_add] at h5
  have h4 := h2.unique h3
  simp only [flatWave, hi, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi] at h4
  have h5 := expNegInvGlue.pos_of_pos ht0
  have h6 : ((-1 : ℝ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [h5.ne', hk0.ne', hpi.ne'] at h4

/-! ### The printed parameter -/

open intervalIntegral in
/-- **The arc with the parameter of the paper is not always piecewise smooth.** `p`, `e` are orthogonal unit vectors. There is a smooth curve `W` of the unit sphere, that does not meet `-W(-1)` over
`[-1, 1]`, such that the arc `t ↦ exp_{W(-1)}(f(t) exp_{W(-1)}⁻¹(W(1)))`, `f(t) = ∫_{-1}^t |W'| / ∫_{-1}^1 |W'|`, is not piecewise of class C² over `[-1, 1]`: `|W'|` has corners that accumulate at `0`. It is
the formula of Step 2.3 for the last parameter, `u = T`, with `[-1, 1]` for `[εδ/2, T]`. -/
theorem exists_printed_slice_not_piecewise {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p e : V} (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hpe : inner ℝ p e = 0) :
    ∃ W : ℝ → V, ContDiff ℝ ∞ W ∧ (∀ t, ‖W t‖ = 1) ∧ (∀ t ∈ Icc (-1 : ℝ) 1, W t ≠ -W (-1)) ∧
      ¬ IsPiecewiseContMDiff V 2 (Icc (-1) 1) fun t ↦ slerp (W (-1)) (W 1) ((∫ s in (-1)..t, ‖deriv W s‖) / ∫ s in (-1)..1, ‖deriv W s‖) := by
  have hc : Continuous waveSpeed := contDiff_waveSpeed.continuous
  have hci : ∀ a b, IntervalIntegrable waveSpeed MeasureTheory.volume a b := fun a b ↦ hc.intervalIntegrable a b
  set φ : ℝ → ℝ := fun t ↦ ∫ s in (-1)..t, waveSpeed s with hφ
  have hφd : ∀ t, HasDerivAt φ (waveSpeed t) t := fun t ↦ integral_hasDerivAt_right (hci _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hφc : ContDiff ℝ ∞ φ := contDiff_infty_iff_deriv.2 ⟨fun t ↦ (hφd t).differentiableAt, by
    rw [show deriv φ = waveSpeed from funext fun t ↦ (hφd t).deriv]; exact contDiff_waveSpeed⟩
  have hφ0 : φ (-1) = 0 := integral_same
  have hφ2 : ∀ t ∈ Icc (-1 : ℝ) 1, |φ t| ≤ 2 := fun t ht ↦ by
    have h1 := norm_integral_le_of_norm_le_const (a := -1) (b := t) (f := waveSpeed) (C := 1) fun x _ ↦ abs_waveSpeed_le x
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ t - -1)] at h1
    exact h1.trans (by linarith [ht.2])
  have hφ1 : 0 < φ 1 := by
    have h1 : φ 1 = ∫ s in (0 : ℝ)..1, (waveSpeed (-s) + waveSpeed s) := by
      have h2 := integral_add (μ := MeasureTheory.volume) ((hc.comp continuous_neg).intervalIntegrable 0 1) (hci 0 1)
      refine Eq.trans ?_ h2.symm
      simp only [Function.comp_apply]
      rw [integral_comp_neg, neg_zero]
      exact (integral_add_adjacent_intervals (hci _ _) (hci _ _)).symm
    rw [h1]
    refine intervalIntegral_pos_of_pos_on (((hc.comp continuous_neg).add hc).intervalIntegrable _ _) (fun s hs ↦ ?_) zero_lt_one
    rw [waveSpeed_of_nonpos (by linarith [hs.1]), waveSpeed_of_pos hs.1, neg_neg]
    have h2 := expNegInvGlue.pos_of_pos hs.1
    nlinarith [Real.neg_one_le_sin s⁻¹]
  have hpi := Real.pi_gt_three
  have hφ1' : φ 1 < Real.pi := by linarith [(abs_le.1 (hφ2 1 (by simp))).2]
  refine ⟨fun t ↦ greatCircle p e (φ t), contDiff_greatCircle.comp hφc, fun t ↦ norm_greatCircle hp he hpe _, fun t ht h ↦ ?_, fun h ↦ ?_⟩
  · -- the cosine of the angle would be `-1`
    have h1 := inner_greatCircle hp he hpe 0 (φ t)
    dsimp only at h
    rw [h, hφ0, greatCircle_zero, inner_neg_right, real_inner_self_eq_norm_sq, hp, zero_sub, Real.cos_neg] at h1
    have h2 := abs_le.1 (hφ2 t ht)
    have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (φ t)) le_rfl (by linarith [hφ2 t ht] : |φ t| < Real.pi)
    rw [Real.cos_pi, Real.cos_abs, ← h1] at h3
    norm_num at h3
  · have hW' : ∀ s, ‖deriv (fun t ↦ greatCircle p e (φ t)) s‖ = |waveSpeed s| := fun s ↦ by
      have h1 : deriv (fun t ↦ greatCircle p e (φ t)) s = _ := ((hasDerivAt_greatCircle (p := p) (e := e) (φ s)).scomp s (hφd s)).deriv
      rw [h1, norm_smul, norm_deriv_greatCircle hp he hpe, mul_one, Real.norm_eq_abs]
    simp only [hW'] at h
    set L := ∫ s in (-1)..1, |waveSpeed s| with hL
    have hL0 : 0 < L := by
      have h1 := norm_integral_le_integral_norm (f := waveSpeed) (μ := MeasureTheory.volume) (show (-1 : ℝ) ≤ 1 by norm_num)
      exact (hφ1.trans_le (le_abs_self _)).trans_le h1
    set F : ℝ → ℝ := fun t ↦ (∫ s in (-1)..t, |waveSpeed s|) / L * φ 1 with hF
    have hFd : ∀ t, HasDerivAt F (|waveSpeed t| / L * φ 1) t := fun t ↦
      ((integral_hasDerivAt_right (hc.abs.intervalIntegrable _ _) (hc.abs.stronglyMeasurableAtFilter _ _) hc.abs.continuousAt).div_const L).mul_const _
    have hs : (fun t ↦ slerp (greatCircle p e (φ (-1))) (greatCircle p e (φ 1)) ((∫ s in (-1)..t, |waveSpeed s|) / L)) = fun t ↦ greatCircle p e (F t) := funext fun t ↦ by
      rw [hφ0, greatCircle_zero, slerp_greatCircle hp he hpe hφ1.le hφ1']
    rw [hs] at h
    obtain ⟨b, hb, h1⟩ := h.right 0 (by simp) 1 (by simp) zero_lt_one
    obtain ⟨t, ht, hnd⟩ := exists_not_differentiableAt_abs_waveSpeed hb.1
    refine hnd ?_
    have hN : Icc 0 b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    set Y : ℝ → V := fun t ↦ greatCircle p e (F t) with hY
    have h2 : ContDiffAt ℝ 2 Y t := (contMDiffOn_iff_contDiffOn.1 h1).contDiffAt hN
    have h3 : DifferentiableAt ℝ (deriv Y) t := by
      have h6 := (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact h6.clm_apply (differentiableAt_const (1 : ℝ))
    -- the speed is read off `Y` and `Y'`
    have hYd : ∀ s, deriv Y s = (|waveSpeed s| / L * φ 1) • (-Real.sin (F s) • p + Real.cos (F s) • e) := fun s ↦
      ((hasDerivAt_greatCircle (p := p) (e := e) (F s)).scomp s (hFd s)).deriv
    have hep : inner ℝ e p = 0 := by rw [real_inner_comm, hpe]
    have h4 : ∀ s, |waveSpeed s| = L / φ 1 * (Real.cos (F s) * inner ℝ (deriv Y s) e - Real.sin (F s) * inner ℝ (deriv Y s) p) := fun s ↦ by
      rw [hYd, real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, he, hpe, hep]
      have h5 := Real.sin_sq_add_cos_sq (F s)
      field_simp
      linear_combination (-|waveSpeed s|) * h5
    rw [show (fun t ↦ |waveSpeed t|) = _ from funext h4]
    have h5 : DifferentiableAt ℝ F t := (hFd t).differentiableAt
    exact ((h5.cos.mul (h3.inner ℝ (differentiableAt_const e))).sub (h5.sin.mul (h3.inner ℝ (differentiableAt_const p)))).const_mul _

/-! ### Two half circles in the Schwarzschild exterior -/

namespace WarpedProduct

attribute [local instance] fact_finrank_three

/-- The curve `t ↦ (100 t, 3)` of the plane `(t, r)` of the exterior, `m = 1`. -/
def orbitBase (t : ℝ) : schwExterior 1 := ⟨(100 * t, 3), by norm_num, by norm_num⟩

theorem contMDiffOn_orbitBase {m : ℕ∞ω} : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) m orbitBase (Icc 0 1) :=
contMDiffOn_curve_opens_iff.1 (contMDiffOn_iff_contDiffOn.2 (by change ContDiffOn ℝ m (fun t : ℝ ↦ ((100 * t, 3) : ℝ × ℝ)) _; fun_prop))

theorem velocityOn_orbitBase {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (Metric.velocityOn (E := ℝ × ℝ) orbitBase (Icc 0 1) t : ℝ × ℝ) = (100, 0) := by
  rw [Metric.velocityOn_Icc, ← velocity_opens contMDiffOn_orbitBase ht]
  unfold velocity
  rw [mfderivWithin_eq_fderivWithin]
  have h1 : HasDerivAt (fun s : ℝ ↦ 100 * s) 100 t := by simpa using (hasDerivAt_id t).const_mul 100
  exact (h1.prodMk (hasDerivAt_const t (3 : ℝ))).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)

theorem schwF_one_three : schwF 1 3 = 1 / 3 := by unfold schwF; norm_num

/-- The half circle from `p` in the direction `e`, run in the time `[0, 1]` over `orbitBase`, is a future timelike curve of the exterior. -/
theorem orbit_isFutureDirectedCurve {m : ℕ∞ω} (hm : m ≠ 0) (p : S2) {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (hpe : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) e = 0) :
    (schwSphereTime 1).IsFutureDirectedCurve m (Icc 0 1) fun t ↦ (orbitBase t, circlePoint p he hpe (Real.pi * t)) := by
  have hθ : ContDiffOn ℝ m (fun t : ℝ ↦ Real.pi * t) (Icc 0 1) := by fun_prop
  refine (TimeOrientation.isFutureDirectedCurve_iff hm).2 ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, TimeOrientation.IsTimelikeSegment.isPiecewiseTimelike hm ?_⟩
  refine (isTimelikeSegment_circle_iff p he hpe hm zero_lt_one hθ).2 ((isTimelikeSegment_line_iff hm zero_lt_one).2 ⟨⟨contMDiffOn_orbitBase, fun t ht ↦ ?_⟩, hθ, fun t ht ↦ ?_⟩)
  · refine (iff_of_eq (congrArg (fun q : ℝ × ℝ ↦ (schwTime 1).IsFutureTimelike (x := orbitBase t) q) (velocityOn_orbitBase ht))).2 ⟨?_, ?_⟩
    · change diagForm (schwF 1 3) (schwF 1 3)⁻¹ ((100, 0) : ℝ × ℝ) (100, 0) < 0
      rw [schwF_one_three]; norm_num
    · change diagForm (schwF 1 3) (schwF 1 3)⁻¹ ((1, 0) : ℝ × ℝ) (100, 0) < 0
      rw [schwF_one_three]; norm_num
  · have h1 : derivWithin (fun t : ℝ ↦ Real.pi * t) (Icc 0 1) t = Real.pi := by
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by simpa using (hasDerivAt_id t).const_mul Real.pi
      exact h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
    rw [h1, velocityOn_orbitBase ht]
    change (3 : ℝ) ^ 2 * Real.pi ^ 2 < -diagForm (schwF 1 3) (schwF 1 3)⁻¹ ((100, 0) : ℝ × ℝ) (100, 0)
    rw [schwF_one_three]
    have h2 := Real.pi_pos
    have h3 := Real.pi_lt_four
    norm_num
    nlinarith

/-- **Two half circles in the Schwarzschild exterior of dimension `3 + 1`**, `m = 1`, over `t ↦ (100 t, r = 3)`, between the antipodal points `(1, 0, 0)` and `(-1, 0, 0)` of `S²`, through `(0, 1, 0)` and
`(0, 0, 1)`: they are future-directed timelike curves with the same ends, they are different, and they are timelike homotopic. -/
theorem schwSphere_orbits_homotopic {m : ℕ∞ω} (hm : m ≠ 0) : ∃ c₀ c₁ : ℝ → schwExterior 1 × S2, (schwSphereTime 1).IsFutureDirectedCurve m (Icc 0 1) c₀ ∧
    (schwSphereTime 1).IsFutureDirectedCurve m (Icc 0 1) c₁ ∧ c₀ (1 / 2) ≠ c₁ (1 / 2) ∧ ((c₀ 1).2 : EuclideanSpace ℝ (Fin 3)) = -(c₀ 0).2 ∧
      (schwSphereTime 1).TimelikeHomotopic m c₀ c₁ := by
  let ε : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  have hn : ∀ i, ‖ε i‖ = 1 := fun i ↦ by simp [ε]
  have hi : ∀ i j, i ≠ j → inner ℝ (ε i) (ε j) = 0 := fun i j hij ↦ by simp [ε, EuclideanSpace.inner_single_left, hij]
  let p : S2 := ⟨ε 0, mem_sphere_zero_iff_norm.2 (hn 0)⟩
  have h01 : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) (ε 1) = 0 := hi 0 1 (by decide)
  have h02 : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) (ε 2) = 0 := hi 0 2 (by decide)
  have k0 := orbit_isFutureDirectedCurve hm p (hn 1) h01
  have k1 := orbit_isFutureDirectedCurve hm p (hn 2) h02
  refine ⟨_, _, k0, k1, fun h ↦ ?_, ?_, (timelikeHomotopic_of_fst_eq le_rfl hm k0 k1 ?_ ?_).1⟩
  · have h1 := congrArg (fun x : schwExterior 1 × S2 ↦ (x.2 : EuclideanSpace ℝ (Fin 3))) h
    simp only [coe_circlePoint, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add] at h1
    have h2 := hi 1 2 (by decide)
    rw [← h1, real_inner_self_eq_norm_sq, hn] at h2
    norm_num at h2
  · simp [coe_circlePoint]
  · simp
  · exact Subtype.ext (by simp [coe_circlePoint])

end WarpedProduct

end Lorentz
