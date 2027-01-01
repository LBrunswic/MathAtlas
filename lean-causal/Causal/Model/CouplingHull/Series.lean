import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The series of Riemann for two coupled transports, and integrals with a parameter

Target `T-loc-coupling-hull` (`programme/roadmap.toml`); the tools, which use mathlib only. **No label is marked**: no label of `ETT.tex`.

> *Let R(ξ,η) = Σ (kξη)^j/(j!)² […] R is not 0 on a dense set.* (the roadmap, by hand)

* `ser m z = Σ z^j/(j! (j+m)!)`, the function `Φ_m`; `R(ξ,η) = Φ₀(kξη)`. `hasDerivAt_ser`: `Φ_m' = Φ_{m+1}`; `ser_ode`: `Φ₁ + zΦ₂ = Φ₀`;
  `contDiff_ser`, `analyticAt_ser`.
* **`riemann_pde`**: `∂_η R = kξ Φ₁(kξη)` and `∂_ξ` of this is `kR`. **`dense_riemann_ne_zero`**: `R` is not `0` on a dense set, for every `k`, negative or `0` too.
  `frequently_ser_ne_zero`: the same along `ξ = tθ`, `η = t(1-θ)`.
* `contDiff_integral`: `∫₀¹ F(p, θ) dθ` is of class `C^∞` if `F` is; `fderiv_integral_eq`: its derivative in a direction, when the one of `F` is `A + ∂_θB`.

## Hypothesis checklist

| the roadmap | here |
|---|---|
| `k = αβ` | ⚠ weakened: any real number |

## SCOPE (disclosed)

* The parameter is in a space of finite dimension, the interval is `[0,1]`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter
open scoped ContDiff Nat

noncomputable section

namespace Causal.CouplingHull

/-! ### The series -/

/-- The coefficient `1/(j! (j+m)!)`. -/
def coef (m j : ℕ) : ℝ := ((j ! : ℝ) * ((j + m)! : ℝ))⁻¹

theorem coef_pos (m j : ℕ) : 0 < coef m j := by unfold coef; positivity

theorem coef_le (m j : ℕ) : coef m j ≤ ((j ! : ℝ))⁻¹ := by
  unfold coef
  have h1 : (1 : ℝ) ≤ ((j + m)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (0 : ℝ) < (j ! : ℝ) := by positivity
  exact inv_anti₀ h2 (by nlinarith)

/-- `(j+1) · 1/((j+1)! (j+1+m)!) = 1/(j! (j+m+1)!)`. -/
theorem succ_mul_coef (m j : ℕ) : coef m (j + 1) * ((j + 1 : ℕ) : ℝ) = coef (m + 1) j := by
  unfold coef
  rw [show j + 1 + m = j + (m + 1) by ring, Nat.factorial_succ j]
  push_cast
  field_simp

/-- `coef 1 (j+1) + coef 2 j = coef 0 (j+1)`. -/
theorem coef_add (j : ℕ) : coef 1 (j + 1) + coef 2 j = coef 0 (j + 1) := by
  unfold coef
  rw [show j + 1 + 1 = (j + 1) + 1 by ring, show j + 2 = (j + 1) + 1 by ring, add_zero, Nat.factorial_succ (j + 1), Nat.factorial_succ j]
  push_cast
  field_simp
  ring

/-- **The series** `Φ_m(z) = Σ z^j / (j! (j+m)!)`: for `m = 0` and `z = kξη`, this is the function of Riemann of `∂_ξ∂_η U = kU`. -/
def ser (m : ℕ) (z : ℝ) : ℝ := ∑' j, coef m j * z ^ j

theorem summable_ser (m : ℕ) (z : ℝ) : Summable fun j ↦ coef m j * z ^ j := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |z|) fun j ↦ ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (coef_pos m j), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (coef_le m j) (by positivity)

theorem ser_zero : ser 0 0 = 1 := by
  rw [ser, tsum_eq_single 0 fun j hj ↦ by rw [zero_pow hj, mul_zero]]
  simp [coef]

/-- `Φ_m' = Φ_{m+1}`. -/
theorem hasDerivAt_ser (m : ℕ) (z : ℝ) : HasDerivAt (ser m) (ser (m + 1) z) z := by
  set R := |z| + 1
  have hR : 0 ≤ R := by positivity
  have hs : Summable fun j : ℕ ↦ ((j ! : ℝ))⁻¹ * ((j : ℝ) * R ^ (j - 1)) := by
    refine (summable_nat_add_iff 1).1 ((Real.summable_pow_div_factorial R).congr fun j ↦ ?_)
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
  have h := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) R) (y₀ := z) (y := z)
    (g := fun j y ↦ coef m j * y ^ j) (g' := fun j y ↦ coef m j * ((j : ℝ) * y ^ (j - 1))) hs Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun j y _ ↦ (hasDerivAt_pow j y).const_mul _) (fun j y hy ↦ ?_)
    (by simp [R]) (summable_ser m z) (by simp [R])
  · refine h.congr_deriv ?_
    have h1 : Summable fun j : ℕ ↦ coef m j * ((j : ℝ) * z ^ (j - 1)) := by
      refine (summable_nat_add_iff 1).1 ((summable_ser (m + 1) z).congr fun j ↦ ?_)
      rw [← succ_mul_coef, Nat.add_sub_cancel, mul_assoc]
    rw [h1.tsum_eq_zero_add, ser]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    exact tsum_congr fun j ↦ by rw [← succ_mul_coef, Nat.add_sub_cancel, mul_assoc]
  · rw [mem_ball_zero_iff] at hy
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (coef_pos m j), Real.norm_natCast]
    gcongr
    exact coef_le m j

/-- `Φ₁ + z Φ₂ = Φ₀`: this is `∂_ξ∂_η R = kR` for `R = Φ₀(kξη)`. -/
theorem ser_ode (z : ℝ) : ser 1 z + z * ser 2 z = ser 0 z := by
  have h1 := (summable_ser 1 z).tsum_eq_zero_add
  have h0 := (summable_ser 0 z).tsum_eq_zero_add
  have h2 : Summable fun j ↦ coef 1 (j + 1) * z ^ (j + 1) := (summable_nat_add_iff 1).2 (summable_ser 1 z)
  have h3 : Summable fun j ↦ z * (coef 2 j * z ^ j) := (summable_ser 2 z).mul_left z
  rw [ser, h1, ser, ser, h0, ← tsum_mul_left, add_assoc, ← h2.tsum_add h3]
  exact congrArg₂ (· + ·) (by simp [coef]) (tsum_congr fun j ↦ by rw [← coef_add]; ring)

theorem contDiff_ser (m : ℕ) : ContDiff ℝ ∞ (ser m) := by
  refine contDiff_infty.2 fun n ↦ ?_
  induction n generalizing m with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_ser m z).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_deriv.2 ⟨fun z ↦ (hasDerivAt_ser m z).differentiableAt, ?_, ?_⟩
    · intro h; exact absurd h (by simp)
    rw [show deriv (ser m) = ser (m + 1) from funext fun z ↦ (hasDerivAt_ser m z).deriv]
    exact ih (m + 1)

/-- The series is analytic on the line. -/
theorem analyticAt_ser (m : ℕ) (z : ℝ) : AnalyticAt ℝ (ser m) z := by
  have hr : (FormalMultilinearSeries.ofScalars ℝ (coef m)).radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ _ (Eventually.of_forall fun j ↦ (coef_pos m j).ne') ?_
    refine squeeze_zero (fun _ ↦ by positivity) (fun j ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (coef_pos _ _), abs_of_pos (coef_pos _ _), div_le_div_iff₀ (coef_pos _ _) (by positivity),
      one_mul]
    have h := succ_mul_coef m j
    push_cast at h
    rw [Nat.succ_eq_add_one, h]
    unfold coef
    have h1 : ((j + m)! : ℝ) ≤ ((j + (m + 1))! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
    gcongr
  have h := (FormalMultilinearSeries.ofScalars ℝ (coef m)).hasFPowerSeriesOnBall (by rw [hr]; exact ENNReal.zero_lt_top)
  rw [hr] at h
  have h2 : (FormalMultilinearSeries.ofScalars ℝ (coef m)).sum = ser m := by
    funext y
    exact FormalMultilinearSeries.ofScalars_sum_eq (coef m) y
  rw [h2] at h
  exact h.analyticAt_of_mem (by simp)

/-- **The function of Riemann is not `0` on a dense set**, along each segment of feet; `a` of any sign. -/
theorem frequently_ser_ne_zero (a θ₀ : ℝ) : ∃ᶠ θ in 𝓝 θ₀, ser 0 (a * θ * (1 - θ)) ≠ 0 := by
  intro h
  have ha : AnalyticOnNhd ℝ (fun θ : ℝ ↦ ser 0 (a * θ * (1 - θ))) univ := fun θ _ ↦
    (analyticAt_ser 0 _).comp_of_eq (g := ser 0) (f := fun θ : ℝ ↦ a * θ * (1 - θ)) (by fun_prop) rfl
  have h1 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ θ₀)
    (h.mono fun θ hθ ↦ not_not.1 hθ) (mem_univ 0)
  simp [ser_zero] at h1

/-- On `ℝ × ℝ`: `R(ξ,η) = Φ₀(kξη)` is not `0` on a dense set. -/
theorem dense_riemann_ne_zero (k : ℝ) : Dense {q : ℝ × ℝ | ser 0 (k * q.1 * q.2) ≠ 0} := by
  rw [← compl_compl {q : ℝ × ℝ | ser 0 (k * q.1 * q.2) ≠ 0}, ← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
  intro p hp
  have ha : AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ ser 0 (k * q.1 * q.2)) univ := fun q _ ↦
    (analyticAt_ser 0 _).comp_of_eq (g := ser 0) (f := fun q : ℝ × ℝ ↦ k * q.1 * q.2)
      ((analyticAt_const.mul analyticAt_fst).mul analyticAt_snd) rfl
  have h1 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ p)
    (by filter_upwards [mem_interior_iff_mem_nhds.1 hp] with q hq using not_not.1 hq) (mem_univ 0)
  simp [ser_zero] at h1

/-- **`∂_ξ∂_η R = kR`** for `R = Φ₀(kξη)`, and `∂_η R = kξ Φ₁(kξη)`. -/
theorem riemann_pde (k ξ η : ℝ) : HasDerivAt (fun y ↦ ser 0 (k * ξ * y)) (k * ξ * ser 1 (k * ξ * η)) η ∧
    HasDerivAt (fun x ↦ k * x * ser 1 (k * x * η)) (k * ser 0 (k * ξ * η)) ξ := by
  constructor
  · have h := (hasDerivAt_ser 0 (k * ξ * η)).comp η ((hasDerivAt_id η).const_mul (k * ξ))
    exact h.congr_deriv (by simp; ring)
  · have h0 : HasDerivAt (fun x : ℝ ↦ k * x * η) (k * η) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul k).mul_const η
    have h := ((hasDerivAt_id ξ).const_mul k).mul ((hasDerivAt_ser 1 (k * ξ * η)).comp ξ h0)
    refine h.congr_deriv ?_
    rw [← ser_ode]
    simp only [id, Function.comp_apply]
    ring

/-! ### Integrals which depend on a parameter -/

section Param

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E × ℝ → ℝ}

theorem hasFDerivAt_integral (hF : ContDiff ℝ ∞ F) (p : E) :
    HasFDerivAt (fun q ↦ ∫ θ in (0 : ℝ)..1, F (q, θ)) (∫ θ in (0 : ℝ)..1, (fderiv ℝ F (p, θ)).comp (.inl ℝ E ℝ)) p := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  have hc : Continuous fun z : E × ℝ ↦ (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hc.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun q θ ↦ F (q, θ)) (bound := fun _ ↦ C)
    (F' := fun q θ ↦ (fderiv ℝ F (q, θ)).comp (ContinuousLinearMap.inl ℝ E ℝ)) (Metric.closedBall_mem_nhds p one_pos)
    (Eventually.of_forall fun q ↦ ?_) ?_ ?_ (Eventually.of_forall fun θ hθ q hq ↦ hC (q, θ) ⟨hq, ?_⟩) (by simp)
    (Eventually.of_forall fun θ _ q _ ↦ ?_)
  · exact (hF.continuous.comp (by fun_prop : Continuous fun θ : ℝ ↦ (q, θ))).aestronglyMeasurable
  · exact (hF.continuous.comp (by fun_prop : Continuous fun θ : ℝ ↦ (p, θ))).intervalIntegrable _ _
  · exact (hc.comp (by fun_prop : Continuous fun θ : ℝ ↦ (p, θ))).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one] at hθ; exact Ioc_subset_Icc_self hθ
  · exact (hF.differentiable (by simp) (q, θ)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q θ)

theorem fderiv_integral_apply (hF : ContDiff ℝ ∞ F) (p d : E) :
    fderiv ℝ (fun q ↦ ∫ θ in (0 : ℝ)..1, F (q, θ)) p d = ∫ θ in (0 : ℝ)..1, fderiv ℝ F (p, θ) (d, 0) := by
  have hc : Continuous fun θ : ℝ ↦ (fderiv ℝ F (p, θ)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    ((hF.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun θ : ℝ ↦ (p, θ))).clm_comp continuous_const
  rw [(hasFDerivAt_integral hF p).fderiv, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  simp

/-- An integral over `[0,1]` of a function of class `C^∞` of the parameter and of the variable is of class `C^∞`. -/
theorem contDiff_integral (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ fun q ↦ ∫ θ in (0 : ℝ)..1, F (q, θ) := by
  refine contDiff_infty.2 fun n ↦ ?_
  induction n generalizing F with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p ↦ (hasFDerivAt_integral hF p).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_fderiv_apply.2 ⟨fun p ↦ (hasFDerivAt_integral hF p).differentiableAt, ?_, fun d ↦ ?_⟩
    · intro h; exact absurd h (by simp)
    simp only [fderiv_integral_apply hF]
    exact ih (F := fun z ↦ fderiv ℝ F z (d, 0)) ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

/-- The derivative in the direction `d`, when the derivative of the integrand is `A + B'`. -/
theorem fderiv_integral_eq (hF : ContDiff ℝ ∞ F) {p d : E} {A B B' : ℝ → ℝ} (hA : Continuous A) (hB' : Continuous B')
    (hB : ∀ θ, HasDerivAt B (B' θ) θ) (h : ∀ θ, HasDerivAt (fun s : ℝ ↦ F (p + s • d, θ)) (A θ + B' θ) 0) :
    fderiv ℝ (fun q ↦ ∫ θ in (0 : ℝ)..1, F (q, θ)) p d = (∫ θ in (0 : ℝ)..1, A θ) + (B 1 - B 0) := by
  rw [fderiv_integral_apply hF, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hB θ) (hB'.intervalIntegrable _ _),
    ← intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hB'.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have h1 : HasDerivAt (fun s : ℝ ↦ (p + s • d, θ)) (d, (0 : ℝ)) 0 := by
    have h2 : HasDerivAt (fun s : ℝ ↦ p + s • d) d 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
    exact h2.prodMk (hasDerivAt_const _ _)
  have h3 := (hF.differentiable (by simp) (p + (0 : ℝ) • d, θ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h4 := h3.unique (h θ)
  simpa using h4

end Param

end Causal.CouplingHull
