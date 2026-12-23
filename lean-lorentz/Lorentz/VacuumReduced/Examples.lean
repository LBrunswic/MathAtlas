import Lorentz.VacuumReduced.Gaussian
import Lorentz.SecondBianchi.Examples

/-!
# The reduced system on Kasner's metric in proper time

Target T-loc-vacuum-reduced-system (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

`timeForm p q r` is `-dt² + (1+t)^{2p} dx² + (1+t)^{2q} dy² + (1+t)^{2r} dz²`, the pull-back of the metric of `Ricci/Kasner` by `s = log(1+t)`
(`timeForm_eq_pullField`).

* `isGaussianForm_timeForm`, `ricciTrace_timeForm`: it satisfies the hypotheses of `VacuumReduced/Uniqueness`, for the Ricci-flat exponents.
* `isParallelFrame_timeFrame`: its parallel frame is `∂_t, (1+t)^{-p} ∂_x, …`. `frameConn_timeFrame`: `ω(∂_x)∂_t = p (1+t)⁻¹ ∂_x`.
* `transport_frameConn_timeFrame`: **the two sides of the transport equation of `ω` on one component, computed apart**: `-p` and `p (p - 1) - p²`.
* `eventuallyEq_timeForm`: the uniqueness theorem for its data.
* `timeForm_not_eventuallyEq`: `∂_t h` is needed in the data: the exponents `(1, 0, 0)` and `(2/3, 2/3, -1/3)`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| none printed: these are instances | any real exponents where `Ric = 0` is not used |

## SCOPE (disclosed)

* The components of the curvature depend on `t` only: the terms `∂_{X_i}` of the reduced system are `0` on this instance, and are not tested by it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Kasner

variable (p q r : ℝ)

/-- **Kasner's metric in proper time**, `-dt² + (1+t)^{2p} dx² + (1+t)^{2q} dy² + (1+t)^{2r} dz²`, with `(1+t)^c = e^{c log(1+t)}`; the singularity is at
`t = -1`. -/
def timeForm (a : Space) : Space →L[ℝ] Space →L[ℝ] ℝ :=
  (-1 : ℝ) • tensor ds ds + Real.exp (2 * p * Real.log (1 + a.1)) • tensor dx dx + Real.exp (2 * q * Real.log (1 + a.1)) • tensor dy dy +
    Real.exp (2 * r * Real.log (1 + a.1)) • tensor dz dz

theorem timeForm_apply (a v w : Space) : timeForm p q r a v w = -1 * (v.1 * w.1) + Real.exp (2 * p * Real.log (1 + a.1)) * (v.2.1 * w.2.1) +
    Real.exp (2 * q * Real.log (1 + a.1)) * (v.2.2.1 * w.2.2.1) + Real.exp (2 * r * Real.log (1 + a.1)) * (v.2.2.2 * w.2.2.2) := rfl

/-- The change of time `(t, x, y, z) ↦ (log(1+t), x, y, z)`. -/
def logTime (a : Space) : Space := (Real.log (1 + a.1), a.2)

variable {p q r} {a : Space}

theorem contDiffAt_exp_log (c : ℝ) {n : ℕ∞ω} (ha : -1 < a.1) : ContDiffAt ℝ n (fun a : Space ↦ Real.exp (c * Real.log (1 + a.1))) a :=
  (contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_fst).log (by linarith))).exp

theorem hasFDerivAt_exp_log (c : ℝ) (ha : -1 < a.1) : HasFDerivAt (fun a : Space ↦ Real.exp (c * Real.log (1 + a.1)))
    ((c * (1 + a.1)⁻¹ * Real.exp (c * Real.log (1 + a.1))) • ds) a := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := a)).const_add 1).log (by linarith)).const_mul c |>.exp
  refine h.congr_fderiv ?_
  rw [smul_smul, smul_smul]
  congr 1; ring

theorem contDiffAt_timeForm {n : ℕ∞ω} (ha : -1 < a.1) : ContDiffAt ℝ n (timeForm p q r) a :=
  ((contDiffAt_const.add ((contDiffAt_exp_log _ ha).smul contDiffAt_const)).add ((contDiffAt_exp_log _ ha).smul contDiffAt_const)).add
    ((contDiffAt_exp_log _ ha).smul contDiffAt_const)

theorem eventually_time (y : ℝ × ℝ × ℝ) : ∀ᶠ a : Space in 𝓝 ((0 : ℝ), y), -1 < a.1 :=
  (continuousAt_fst (p := ((0 : ℝ), y))).eventually (lt_mem_nhds (by norm_num))

/-- It is of the form `-dt² + h(t, y)`. -/
theorem isGaussianForm_timeForm (y : ℝ × ℝ × ℝ) : IsGaussianForm (timeForm p q r) y where
  symm := .of_forall fun a v w ↦ by rw [timeForm_apply, timeForm_apply]; ring
  time := .of_forall fun a v ↦ by rw [timeForm_apply]; simp
  pos := fun w hw ↦ by
    rw [timeForm_apply]
    simp only [mul_zero, add_zero, Real.log_one, Real.exp_zero, one_mul, zero_add]
    by_contra h
    have h1 : w.1 = 0 := by nlinarith [mul_self_nonneg w.1, mul_self_nonneg w.2.1, mul_self_nonneg w.2.2]
    have h2 : w.2.1 = 0 := by nlinarith [mul_self_nonneg w.1, mul_self_nonneg w.2.1, mul_self_nonneg w.2.2]
    have h3 : w.2.2 = 0 := by nlinarith [mul_self_nonneg w.1, mul_self_nonneg w.2.1, mul_self_nonneg w.2.2]
    exact hw (Prod.ext h1 (Prod.ext h2 h3))

theorem hasFDerivAt_logTime (ha : -1 < a.1) : HasFDerivAt logTime (((1 + a.1)⁻¹ • ds).prod (snd ℝ ℝ (ℝ × ℝ × ℝ))) a :=
  (((hasFDerivAt_fst (𝕜 := ℝ) (p := a)).const_add 1).log (by linarith)).prodMk hasFDerivAt_snd

theorem isInvertible_fderiv_logTime (ha : -1 < a.1) : (fderiv ℝ logTime a).IsInvertible := by
  have h : 1 + a.1 ≠ 0 := by linarith
  rw [(hasFDerivAt_logTime ha).fderiv]
  refine .of_inverse (g := ((1 + a.1) • ds).prod (snd ℝ ℝ (ℝ × ℝ × ℝ))) (ContinuousLinearMap.ext fun v ↦ ?_) (ContinuousLinearMap.ext fun v ↦ ?_)
  · exact Prod.ext (by simp [ds_apply, h]) rfl
  · exact Prod.ext (by simp [ds_apply, h]) rfl

/-- It is the pull-back of the metric of `Ricci/Kasner`. -/
theorem timeForm_eq_pullField (ha : -1 < a.1) : timeForm p q r a = pullField (Kasner.form p q r) logTime a := by
  have h : 0 < 1 + a.1 := by linarith
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  have e : Real.exp (2 * Real.log (1 + a.1)) = (1 + a.1) * (1 + a.1) := by rw [two_mul, Real.exp_add, Real.exp_log h]
  rw [pullField_apply, (hasFDerivAt_logTime ha).fderiv, Kasner.form_apply, timeForm_apply]
  simp only [logTime, e, ContinuousLinearMap.prod_apply, smul_apply, ds_apply, smul_eq_mul, coe_snd']
  field_simp

theorem christoffel_timeForm_congr (ha : -1 < a.1) :
    christoffel (timeForm p q r) =ᶠ[𝓝 a] christoffel (pullField (Kasner.form p q r) logTime) := by
  have h : timeForm p q r =ᶠ[𝓝 a] pullField (Kasner.form p q r) logTime :=
    (continuousAt_fst.eventually (lt_mem_nhds ha)).mono fun b hb ↦ timeForm_eq_pullField hb
  exact h.eventuallyEq_nhds.mono fun b hb ↦ christoffel_congr hb

theorem contDiffAt_logTime {n : ℕ∞ω} (ha : -1 < a.1) : ContDiffAt ℝ n logTime a :=
  ((contDiffAt_const.add contDiffAt_fst).log (by linarith)).prodMk contDiffAt_snd

/-- **It is Ricci-flat** for `p + q + r = 1`, `p² + q² + r² = 1`. -/
theorem ricciTrace_timeForm (h1 : p + q + r = 1) (h2 : p ^ 2 + q ^ 2 + r ^ 2 = 1) (ha : -1 < a.1) :
    ricciTrace (curvature (christoffel (timeForm p q r)) a) = 0 := by
  rw [curvature_congr (christoffel_timeForm_congr ha)]
  exact ricciTrace_pullField_eq_zero ((kasnerForm_data p q r _).1.of_le (by norm_num)) (kasnerForm_symm p q r) (.of_forall (isInvertible_kasnerForm p q r))
    (contDiffAt_logTime ha) ((continuousAt_fst.eventually (lt_mem_nhds ha)).mono fun b hb ↦ isInvertible_fderiv_logTime hb)
    (kasner_ricciTrace_eq_zero h1 h2 _)

/-! ### The parallel frame, the connection and the curvature -/

theorem isInvertible_timeForm (ha : -1 < a.1) : (timeForm p q r a).IsInvertible := by
  rw [timeForm_eq_pullField ha]
  exact isInvertible_pullField (isInvertible_kasnerForm p q r _) (isInvertible_fderiv_logTime ha)

theorem fderiv_timeForm (ha : -1 < a.1) (u v w : Space) : fderiv ℝ (timeForm p q r) a u v w =
    2 * (1 + a.1)⁻¹ * u.1 * (p * Real.exp (2 * p * Real.log (1 + a.1)) * (v.2.1 * w.2.1) + q * Real.exp (2 * q * Real.log (1 + a.1)) * (v.2.2.1 * w.2.2.1) +
      r * Real.exp (2 * r * Real.log (1 + a.1)) * (v.2.2.2 * w.2.2.2)) := by
  have h : HasFDerivAt (timeForm p q r) _ a := (((hasFDerivAt_const ((-1 : ℝ) • tensor ds ds) a).add
    ((hasFDerivAt_exp_log (2 * p) ha).smul_const (tensor dx dx))).add ((hasFDerivAt_exp_log (2 * q) ha).smul_const (tensor dy dy))).add
      ((hasFDerivAt_exp_log (2 * r) ha).smul_const (tensor dz dz))
  rw [h.fderiv]
  simp [tensor_apply, ds_apply, dx_apply, dy_apply, dz_apply]
  ring

/-- `Γ(∂_t, w) = (1+t)⁻¹ (0, p w_x, q w_y, r w_z)`. -/
theorem christoffel_timeForm_time (ha : -1 < a.1) (w : Space) : christoffel (timeForm p q r) a (1, 0) w =
    (0, (1 + a.1)⁻¹ * p * w.2.1, (1 + a.1)⁻¹ * q * w.2.2.1, (1 + a.1)⁻¹ * r * w.2.2.2) := by
  refine ((eq_christoffel_iff (isInvertible_timeForm ha) _ _ _).2 fun u ↦ ?_).symm
  rw [fderiv_timeForm ha, fderiv_timeForm ha, fderiv_timeForm ha, timeForm_apply]
  simp
  ring

/-- The frame `∂_t, (1+t)^{-p} ∂_x, (1+t)^{-q} ∂_y, (1+t)^{-r} ∂_z`. -/
def timeFrame (p q r : ℝ) (a : Space) : Space →L[ℝ] Space :=
  ds.smulRight (1, 0, 0, 0) + Real.exp (-p * Real.log (1 + a.1)) • dx.smulRight (0, 1, 0, 0) +
    Real.exp (-q * Real.log (1 + a.1)) • dy.smulRight (0, 0, 1, 0) + Real.exp (-r * Real.log (1 + a.1)) • dz.smulRight (0, 0, 0, 1)

theorem timeFrame_apply (v : Space) : timeFrame p q r a v = (v.1, Real.exp (-p * Real.log (1 + a.1)) * v.2.1,
    Real.exp (-q * Real.log (1 + a.1)) * v.2.2.1, Real.exp (-r * Real.log (1 + a.1)) * v.2.2.2) := by
  ext <;> simp [timeFrame, ds_apply, dx_apply, dy_apply, dz_apply]

/-- **It is the parallel frame** of Kasner's metric in proper time. -/
theorem isParallelFrame_timeFrame (y : ℝ × ℝ × ℝ) (n : ℕ∞ω) : IsParallelFrame (christoffel (timeForm p q r)) n (timeFrame p q r) y where
  contDiffAt := (eventually_time y).mono fun a ha ↦
    ((contDiffAt_const.add ((contDiffAt_exp_log _ ha).smul contDiffAt_const)).add ((contDiffAt_exp_log _ ha).smul contDiffAt_const)).add
      ((contDiffAt_exp_log _ ha).smul contDiffAt_const)
  zero := .of_forall fun z ↦ ContinuousLinearMap.ext fun v ↦ by rw [timeFrame_apply]; simp
  parallel := (eventually_time y).mono fun a ha v ↦ by
    have h : HasFDerivAt (timeFrame p q r) _ a := (((hasFDerivAt_const (ds.smulRight ((1, 0, 0, 0) : Space)) a).add
      ((hasFDerivAt_exp_log (-p) ha).smul_const (dx.smulRight ((0, 1, 0, 0) : Space)))).add
        ((hasFDerivAt_exp_log (-q) ha).smul_const (dy.smulRight ((0, 0, 1, 0) : Space)))).add
          ((hasFDerivAt_exp_log (-r) ha).smul_const (dz.smulRight ((0, 0, 0, 1) : Space)))
    rw [christoffel_timeForm_time ha, h.fderiv, timeFrame_apply]
    ext <;> simp [ds_apply, dx_apply, dy_apply, dz_apply] <;> ring

variable (y : ℝ × ℝ × ℝ)

/-- What the general theorems give for `Γ`. -/
theorem christoffel_timeForm_spec : ContDiffAt ℝ 2 (christoffel (timeForm p q r)) ((0 : ℝ), y) ∧
    (∀ᶠ a in 𝓝 ((0 : ℝ), y), ∀ v w, christoffel (timeForm p q r) a v w = christoffel (timeForm p q r) a w v) ∧
      ∀ᶠ a in 𝓝 ((0 : ℝ), y), christoffel (timeForm p q r) a (1, 0) (1, 0) = 0 :=
  (isGaussianForm_timeForm y).christoffel_spec (contDiffAt_timeForm (by simp))

/-- **`ω(∂_x)∂_t = p (1+t)⁻¹ ∂_x`**, from the definition. -/
theorem frameConn_timeFrame : ∀ᶠ a in 𝓝 ((0 : ℝ), y), frameConn (christoffel (timeForm p q r)) (timeFrame p q r) a (0, 1, 0, 0) (1, 0) =
    (0, p * (1 + a.1)⁻¹, 0, 0) := by
  have hA := isParallelFrame_timeFrame (p := p) (q := q) (r := r) y 1
  filter_upwards [hA.isInvertible, hA.contDiffAt, (christoffel_timeForm_spec (p := p) (q := q) (r := r) y).2.1, eventually_time y] with a h1 h2 h3 ha
  refine h1.injective ?_
  have d := ((h2.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : Space) a)).unique
    ((hasFDerivAt_const ((1, 0) : Space) a).congr_of_eventuallyEq (.of_forall fun b ↦ by beta_reduce; rw [timeFrame_apply]; ext <;> simp))
  have d' : fderiv ℝ (timeFrame p q r) a (timeFrame p q r a (0, 1, 0, 0)) (1, 0) = 0 := by
    simpa using congrArg (fun L : Space →L[ℝ] Space ↦ L (timeFrame p q r a (0, 1, 0, 0))) d
  rw [frame_conn_spec h1, d', zero_add, h3]
  have e : timeFrame p q r a (1, 0) = (1, 0) := by rw [timeFrame_apply]; ext <;> simp
  rw [e, christoffel_timeForm_time ha, timeFrame_apply, timeFrame_apply]
  ext <;> simp
  ring

/-- **`R(∂_t, ∂_x)∂_t = p (p - 1) ∂_x` at `t = 0`**, from the curvature of the metric of `Ricci/Kasner` and the change of time: no equation of the reduced
system is used. -/
theorem curvature_timeForm : curvature (christoffel (timeForm p q r)) ((0 : ℝ), y) (1, 0) (0, 1, 0, 0) (1, 0) = (0, p * (p - 1), 0, 0) := by
  have h0 : -1 < ((0 : ℝ), y).1 := by simp
  have hΓ : ContDiffAt ℝ 1 (christoffel (pullField (Kasner.form p q r) logTime)) ((0 : ℝ), y) :=
    ((christoffel_timeForm_spec (p := p) (q := q) (r := r) y).1.of_le (by norm_num)).congr_of_eventuallyEq (christoffel_timeForm_congr h0).symm
  have hK := kasnerForm_data p q r
  have key := curvature_pullback (contDiffAt_logTime h0) hΓ ((christoffel_data (hK _).1 (hK _).2.1 (hK _).2.2.self_of_nhds).1.of_le (by norm_num)) (by
    filter_upwards [eventually_time y] with b hb v w
    have hd : ∀ z, DifferentiableAt ℝ (Kasner.form p q r) z := fun z ↦ (hK z).1.differentiableAt three_ne_zero
    exact christoffel_pullback_of_differentiableAt (contDiffAt_logTime hb) (differentiableAt_pullField (hd _) (contDiffAt_logTime hb)) (hd _)
      (kasnerForm_symm p q r _) (.of_forall fun _ _ _ ↦ rfl) (by rw [← timeForm_eq_pullField hb]; exact isInvertible_timeForm hb)
      (isInvertible_kasnerForm p q r _) (isInvertible_fderiv_logTime hb).surjective v w) (1, 0) (0, 1, 0, 0) (1, 0)
  have hD : fderiv ℝ logTime ((0 : ℝ), y) = .id ℝ Space := by
    rw [(hasFDerivAt_logTime h0).fderiv]
    exact ContinuousLinearMap.ext fun v ↦ Prod.ext (by simp [ds_apply]) rfl
  rw [hD] at key
  rw [curvature_congr (christoffel_timeForm_congr h0)]
  refine key.trans ?_
  change curvature (christoffel (Kasner.form p q r)) (logTime (0, y)) (1, 0, 0, 0) (0, 1, 0, 0) (1, 0, 0, 0) = _
  rw [christoffel_kasnerForm, curvature_apply, Kasner.fderiv_christoffelMap]
  ext <;> simp [Kasner.christoffelMap, Kasner.christoffelConst, tensorVec_apply, ds_apply, dx_apply, dy_apply, dz_apply]
  ring

/-- **The two sides of the transport equation of `ω`, computed apart**, at `t = 0`, on `(∂_x, ∂_t)`, for all exponents: the left is the derivative of `p (1+t)⁻¹`,
that is `-p`; the right is `𝓡(∂_t, ∂_x)∂_t - ω(ω(∂_x)∂_t)∂_t = p (p - 1) - p²`. The theorem `IsParallelFrame.fderiv_frameConn_time` is not used. -/
theorem transport_frameConn_timeFrame :
    fderiv ℝ (frameConn (christoffel (timeForm p q r)) (timeFrame p q r)) ((0 : ℝ), y) (1, 0) (0, 1, 0, 0) (1, 0) = (0, -p, 0, 0) ∧
      frameCurvature (christoffel (timeForm p q r)) (timeFrame p q r) ((0 : ℝ), y) (1, 0) (0, 1, 0, 0) (1, 0) -
        frameConn (christoffel (timeForm p q r)) (timeFrame p q r) ((0 : ℝ), y)
          (frameConn (christoffel (timeForm p q r)) (timeFrame p q r) ((0 : ℝ), y) (0, 1, 0, 0) (1, 0)) (1, 0) = (0, p * (p - 1) - p ^ 2, 0, 0) := by
  have hA := isParallelFrame_timeFrame (p := p) (q := q) (r := r) y 2
  have hω := (contDiffAt_frameConn (m := 1) (n := 2) (by norm_num) ((christoffel_timeForm_spec (p := p) (q := q) (r := r) y).1.of_le (by norm_num))
    hA.contDiffAt.self_of_nhds hA.isInvertible.self_of_nhds).differentiableAt one_ne_zero
  have hv := frameConn_timeFrame (p := p) (q := q) (r := r) y
  constructor
  · have h1 := (((hω.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1, 0, 0) : Space) _)).clm_apply
      (hasFDerivAt_const ((1, 0) : Space) _)).congr_of_eventuallyEq (hv.mono fun b hb ↦ hb.symm)).comp_hasDerivAt (0 : ℝ) (hasDerivAt_line 0 y)
    have h2 : HasDerivAt (fun s : ℝ ↦ ((0, p * (1 + s)⁻¹, 0, 0) : Space)) (0, -p, 0, 0) 0 := by
      have h3 : HasDerivAt (fun s : ℝ ↦ p * (1 + s)⁻¹) (-p) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).inv (by simp)).const_mul p
      exact (hasDerivAt_const _ _).prodMk (h3.prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)))
    simpa using h1.unique h2
  · have h1 := hv.self_of_nhds
    have h2 : ((0, p * (1 + (0 : ℝ))⁻¹, 0, 0) : Space) = p • (0, 1, 0, 0) := by simp
    rw [h1, h2, map_smul, smul_apply, h1, h2, hA.frameCurvature_zero.self_of_nhds, curvature_timeForm]
    ext <;> simp
    ring

/-! ### The uniqueness theorem on this metric -/

/-- **A Ricci-flat metric `-dt² + h(t, y)` of class C³ with the data of Kasner's metric at `t = 0` near `y` is Kasner's metric near `(0, y)`.** -/
theorem eventuallyEq_timeForm (h1 : p + q + r = 1) (h2 : p ^ 2 + q ^ 2 + r ^ 2 = 1) {B : Space → Space →L[ℝ] Space →L[ℝ] ℝ}
    (hG : IsGaussianForm B y) (hB : ContDiffAt ℝ 3 B (0, y)) (hRic : ∀ᶠ a in 𝓝 ((0 : ℝ), y), ricciTrace (curvature (christoffel B) a) = 0)
    (hJ : ∀ᶠ z in 𝓝 y, B (0, z) = timeForm p q r (0, z))
    (hJ' : ∀ᶠ z in 𝓝 y, fderiv ℝ B (0, z) (1, 0) = fderiv ℝ (timeForm p q r) (0, z) (1, 0)) : B =ᶠ[𝓝 ((0 : ℝ), y)] timeForm p q r :=
  hG.eventuallyEq_of_slice (isGaussianForm_timeForm y) hB (contDiffAt_timeForm (by simp)) hRic
    ((eventually_time y).mono fun _ ha ↦ ricciTrace_timeForm h1 h2 ha) hJ hJ'

/-- **The time derivative of the data cannot be dropped**: the metrics of exponents `(1, 0, 0)` and `(2/3, 2/3, -1/3)` are both Ricci-flat, of the form
`-dt² + h(t, y)`, equal on the slice `t = 0`, and they are not equal near any point of it. -/
theorem timeForm_not_eventuallyEq : (∀ z, timeForm 1 0 0 (0, z) = timeForm (2 / 3) (2 / 3) (-1 / 3) (0, z)) ∧
    (∀ a : Space, -1 < a.1 → ricciTrace (curvature (christoffel (timeForm 1 0 0)) a) = 0 ∧
      ricciTrace (curvature (christoffel (timeForm (2 / 3) (2 / 3) (-1 / 3))) a) = 0) ∧
        ¬ timeForm 1 0 0 =ᶠ[𝓝 ((0 : ℝ), y)] timeForm (2 / 3) (2 / 3) (-1 / 3) := by
  refine ⟨fun z ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by rw [timeForm_apply, timeForm_apply]; simp,
    fun a ha ↦ ⟨ricciTrace_timeForm (by norm_num) (by norm_num) ha, ricciTrace_timeForm (by norm_num) (by norm_num) ha⟩, fun h ↦ ?_⟩
  have h1 := congrArg (fun L : Space →L[ℝ] Space →L[ℝ] Space →L[ℝ] ℝ ↦ L (1, 0) (0, 0, 1, 0) (0, 0, 1, 0)) h.fderiv_eq
  simp only [fderiv_timeForm (a := ((0 : ℝ), y)) (by simp)] at h1
  norm_num at h1

end Kasner

end Lorentz
