import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mollification at a variable scale

Programme target `T-lor-osgood-classical` (`programme/roadmap.toml`). **No label is marked.** Pure analysis on a real normed space `V` of finite dimension `N`.

`mollify μ f d x = ∫ d^{-N} η((x - y)/d) f(y) dy`, for a smooth `η ≥ 0` of integral `1` with support in the ball of radius `1/2`.

* `contDiffOn_mollify`: for `f` locally integrable it is of class `C¹` in `(d, x)`, `0 < d < 1`.
* `norm_mollify_sub_le`: if `‖f - v‖ ≤ M` on the ball `B(x, d)`, then `‖mollify f d x - v‖ ≤ M`.
* **`exists_norm_fderiv_mollify_le`**: if `‖f - f x‖ ≤ M` on `B(x, d)`, the derivative in `(d, x)` is at most `C M / d`, with `C` which depends only on `V`.
* `map_mollify_eq_zero`: a linear condition which `f` satisfies on `B(x, d)` passes to `mollify f d x`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory Module
open scoped ContDiff NNReal Convolution

noncomputable section

namespace Lorentz.OsgoodClassical

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E} {d M : ℝ} {x : V}

/-- The bump function, of radius `1/2`. -/
def bump (V : Type*) [NormedAddCommGroup V] : ContDiffBump (0 : V) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- **The kernel** `d^{-N} η(u / d)`. -/
def kernel (d : ℝ) (u : V) : ℝ := (d ^ finrank ℝ V)⁻¹ * (bump V).normed μ (d⁻¹ • u)

/-- **The mean value of `f` at the scale `d` around `x`.** -/
def mollify (f : V → E) (d : ℝ) (x : V) : E := ∫ y, kernel μ d (x - y) • f y ∂μ

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem kernel_nonneg (hd : 0 < d) (u : V) : 0 ≤ kernel μ d u := mul_nonneg (by positivity) ((bump V).nonneg_normed _)

theorem kernel_eq_zero (hd : 0 < d) {u : V} (hu : d / 2 ≤ ‖u‖) : kernel μ d u = 0 := by
  have h1 : d⁻¹ • u ∉ Function.support ((bump V).normed μ) := by
    rw [(bump V).support_normed_eq, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hd.le, not_lt]
    change (1 / 2 : ℝ) ≤ _
    rw [inv_mul_eq_div, le_div_iff₀ hd]; linarith
  rw [kernel, Function.notMem_support.1 h1, mul_zero]

theorem integral_kernel (hd : 0 < d) (x : V) : ∫ y, kernel μ d (x - y) ∂μ = 1 := by
  rw [integral_sub_left_eq_self (fun u ↦ kernel μ d u) μ x]
  simp only [kernel]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ _ hd.le, (bump V).integral_normed, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by positivity)

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem contDiffOn_kernel : ContDiffOn ℝ 1 (fun q : ℝ × V ↦ kernel μ q.1 q.2) (Ioi 0 ×ˢ univ) := by
  have h1 : ContDiffOn ℝ 1 (fun q : ℝ × V ↦ q.1⁻¹) (Ioi 0 ×ˢ univ) := contDiff_fst.contDiffOn.inv fun q hq ↦ (show 0 < q.1 from hq.1).ne'
  have h2 : ContDiffOn ℝ 1 (fun q : ℝ × V ↦ (q.1 ^ finrank ℝ V)⁻¹) (Ioi 0 ×ˢ univ) := (contDiff_fst.pow _).contDiffOn.inv fun q hq ↦ (pow_pos (show 0 < q.1 from hq.1) _).ne'
  exact h2.mul (((bump V).contDiff_normed (n := 1)).comp_contDiffOn (h1.smul contDiff_snd.contDiffOn))

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem continuous_kernel (d : ℝ) (x : V) : Continuous fun y ↦ kernel μ d (x - y) :=
  continuous_const.mul (((bump V).contDiff_normed (n := 1) (μ := μ)).continuous.comp (by fun_prop))

theorem hasCompactSupport_kernel (hd : 0 < d) (x : V) : HasCompactSupport fun y ↦ kernel μ d (x - y) := by
  refine HasCompactSupport.intro (K := Metric.closedBall x d) (isCompact_closedBall x d) fun y hy ↦ kernel_eq_zero μ hd ?_
  rw [Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at hy
  linarith

theorem integrable_kernel_smul (hf : LocallyIntegrable f μ) (hd : 0 < d) (x : V) : Integrable (fun y ↦ kernel μ d (x - y) • f y) μ :=
  hf.integrable_smul_left_of_hasCompactSupport (continuous_kernel μ d x) (hasCompactSupport_kernel μ hd x)

/-- **The mollified map is of class `C¹` in the scale and the point.** -/
theorem contDiffOn_mollify (hf : LocallyIntegrable f μ) : ContDiffOn ℝ 1 (fun q : ℝ × V ↦ mollify μ f q.1 q.2) (Ioo 0 1 ×ˢ univ) := by
  have h1 := contDiffOn_convolution_right_with_param (μ := μ) (n := 1) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip (g := fun d u ↦ kernel μ d u)
    (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) (isCompact_closedBall (0 : V) 1) (fun d u hd hu ↦ kernel_eq_zero μ hd.1 ?_) hf
    ((contDiffOn_kernel μ).mono (prod_mono Ioo_subset_Ioi_self Subset.rfl))
  · exact h1
  · rw [mem_closedBall_zero_iff, not_le] at hu
    linarith [hd.2]

variable [CompleteSpace E]

theorem mollify_sub (hf : LocallyIntegrable f μ) (hd : 0 < d) (x : V) (v : E) : mollify μ f d x - v = ∫ y, kernel μ d (x - y) • (f y - v) ∂μ := by
  have h1 : Integrable (fun y ↦ kernel μ d (x - y)) μ := (continuous_kernel μ d x).integrable_of_hasCompactSupport (hasCompactSupport_kernel μ hd x)
  simp only [smul_sub]
  rw [integral_sub (integrable_kernel_smul μ hf hd x) (h1.smul_const v), integral_smul_const, integral_kernel μ hd, one_smul]
  rfl

/-- **The mean value is as near to `v` as `f` is on the ball.** -/
theorem norm_mollify_sub_le (hf : LocallyIntegrable f μ) (hd : 0 < d) {v : E} (h : ∀ y ∈ Metric.ball x d, ‖f y - v‖ ≤ M) : ‖mollify μ f d x - v‖ ≤ M := by
  have h1 : Integrable (fun y ↦ kernel μ d (x - y)) μ := (continuous_kernel μ d x).integrable_of_hasCompactSupport (hasCompactSupport_kernel μ hd x)
  rw [mollify_sub μ hf hd]
  refine (norm_integral_le_of_norm_le (h1.mul_const M) (Eventually.of_forall fun y ↦ ?_)).trans_eq (by rw [integral_mul_const, integral_kernel μ hd, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (kernel_nonneg μ hd _)]
  by_cases hy : y ∈ Metric.ball x d
  · exact mul_le_mul_of_nonneg_left (h y hy) (kernel_nonneg μ hd _)
  · rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
    rw [kernel_eq_zero μ hd (by linarith)]; simp

/-- **Linear conditions are kept.** -/
theorem map_mollify_eq_zero (l : E →L[ℝ] ℝ) (hf : LocallyIntegrable f μ) (hd : 0 < d) (h : ∀ y ∈ Metric.ball x d, l (f y) = 0) : l (mollify μ f d x) = 0 := by
  rw [mollify, ← l.integral_comp_comm (integrable_kernel_smul μ hf hd x)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  change l (kernel μ d (x - y) • f y) = 0
  rw [map_smul]
  by_cases hy : y ∈ Metric.ball x d
  · rw [h y hy, smul_zero]
  · rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
    rw [kernel_eq_zero μ hd (by linarith), zero_smul]

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- The kernel is Lipschitz near the scale `1`. -/
theorem exists_kernel_lipschitz : ∃ L : ℝ≥0, LipschitzOnWith L (fun q : ℝ × V ↦ kernel μ q.1 q.2) (Icc (1 / 2) 2 ×ˢ Metric.closedBall 0 2) := by
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set V)) := isOpen_Ioi.prod isOpen_univ
  have hsub : Icc (1 / 2 : ℝ) 2 ×ˢ Metric.closedBall (0 : V) 2 ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set V) := prod_mono (fun t ht ↦ lt_of_lt_of_le (by norm_num) ht.1) (subset_univ _)
  have hk := contDiffOn_kernel (V := V) μ
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : V) 2)).exists_bound_of_continuousOn ((hk.continuousOn_fderiv_of_isOpen hO le_rfl).mono hsub)
  refine ⟨L.toNNReal, Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun q hq ↦ (hk.contDiffAt (hO.mem_nhds (hsub hq))).differentiableAt one_ne_zero) (fun q hq ↦ ?_)
    ((convex_Icc _ _).prod (convex_closedBall _ _))⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hL q hq).trans (Real.le_coe_toNNReal L)

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem kernel_scale (hd : 0 < d) (d' : ℝ) (u : V) : kernel μ d' u = (d ^ finrank ℝ V)⁻¹ * kernel μ (d' / d) (d⁻¹ • u) := by
  have hd' := hd.ne'
  rw [kernel, kernel, smul_smul, inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ hd', one_div, div_pow, inv_div, ← mul_assoc]
  congr 1
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **The derivative of the mollified map in the scale and the point** is at most `C M / d`, if `f` varies by at most `M` on the ball `B(x, d)`. -/
theorem exists_norm_fderiv_mollify_le (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] : ∃ C, 0 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : V → E} {d M : ℝ} {x : V},
      LocallyIntegrable f μ → 0 < d → (∀ y ∈ Metric.ball x d, ‖f y - f x‖ ≤ M) →
        ‖fderiv ℝ (fun q : ℝ × V ↦ mollify μ f q.1 q.2) (d, x)‖ ≤ C * M / d := by
  obtain ⟨L, hL⟩ := exists_kernel_lipschitz (V := V) μ
  refine ⟨L * μ.real (Metric.ball 0 1), by positivity, fun {E _ _ _ f d M x} hf hd h ↦ ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (h x (Metric.mem_ball_self hd))
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  have hev : ∀ᶠ q : ℝ × V in 𝓝 (d, x), ‖q - (d, x)‖ < d / 4 := by
    have : Tendsto (fun q : ℝ × V ↦ ‖q - (d, x)‖) (𝓝 (d, x)) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
    exact this.eventually_lt_const (by positivity)
  filter_upwards [hev] with q hq
  have h1 : |q.1 - d| ≤ ‖q - (d, x)‖ := norm_fst_le (q - (d, x))
  have h2 : ‖q.2 - x‖ ≤ ‖q - (d, x)‖ := norm_snd_le (q - (d, x))
  have h1' := abs_le.1 h1
  have hq0 : 0 < q.1 := by linarith
  have e1 : mollify μ f q.1 q.2 - mollify μ f d x = ∫ y, (kernel μ q.1 (q.2 - y) - kernel μ d (x - y)) • (f y - f x) ∂μ := by
    have a1 := mollify_sub μ hf hq0 q.2 (f x)
    have a2 := mollify_sub μ hf hd x (f x)
    have i1 : ∀ {d'} (_ : 0 < d') (x' : V), Integrable (fun y ↦ kernel μ d' (x' - y) • (f y - f x)) μ := fun hd' x' ↦
      integrable_kernel_smul μ (hf.sub (locallyIntegrable_const (f x))) hd' x'
    simp only [sub_smul]
    rw [integral_sub (i1 hq0 _) (i1 hd _), ← a1, ← a2]; abel
  have hpt : ∀ y ∈ Metric.ball x d, ‖(kernel μ q.1 (q.2 - y) - kernel μ d (x - y)) • (f y - f x)‖ ≤ (d ^ finrank ℝ V)⁻¹ * (L * (‖q - (d, x)‖ / d)) * M := fun y hy ↦ by
    have hy' : ‖x - y‖ < d := by rwa [← dist_eq_norm, dist_comm]
    rw [norm_smul]
    refine mul_le_mul ?_ (h y hy) (norm_nonneg _) (by positivity)
    rw [kernel_scale μ hd q.1, kernel_scale μ hd d, ← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have m1 : (q.1 / d, d⁻¹ • (q.2 - y)) ∈ Icc (1 / 2 : ℝ) 2 ×ˢ Metric.closedBall (0 : V) 2 := by
      refine ⟨⟨by rw [le_div_iff₀ hd]; linarith, by rw [div_le_iff₀ hd]; linarith⟩, ?_⟩
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_le_iff₀ hd]
      have := norm_sub_le_norm_sub_add_norm_sub q.2 x y
      linarith
    have m2 : (d / d, d⁻¹ • (x - y)) ∈ Icc (1 / 2 : ℝ) 2 ×ˢ Metric.closedBall (0 : V) 2 := by
      rw [div_self hd.ne']
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_le_iff₀ hd]
      linarith
    have h3 := hL.dist_le_mul _ m1 _ m2
    rw [dist_eq_norm, dist_eq_norm] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) L.2)
    have h4 : ((q.1 / d, d⁻¹ • (q.2 - y)) : ℝ × V) - (d / d, d⁻¹ • (x - y)) = d⁻¹ • (q - (d, x)) := by
      refine Prod.ext ?_ ?_
      · change q.1 / d - d / d = d⁻¹ * (q.1 - d); ring
      · change d⁻¹ • (q.2 - y) - d⁻¹ • (x - y) = d⁻¹ • (q.2 - x)
        rw [← smul_sub]; congr 1; abel
    rw [h4, norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_eq_div]
  have hoff : ∀ y ∉ Metric.ball x d, (kernel μ q.1 (q.2 - y) - kernel μ d (x - y)) • (f y - f x) = 0 := fun y hy ↦ by
    rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
    have := norm_sub_le_norm_sub_add_norm_sub x q.2 y
    rw [norm_sub_rev x q.2] at this
    rw [kernel_eq_zero μ hq0 (by linarith), kernel_eq_zero μ hd (by linarith), sub_zero, zero_smul]
  have hv : μ.real (Metric.ball x d) = d ^ finrank ℝ V * μ.real (Metric.ball 0 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos μ x hd, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl
  change ‖mollify μ f q.1 q.2 - mollify μ f d x‖ ≤ _
  rw [e1, ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  refine (norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hpt).trans_eq ?_
  rw [hv]
  field_simp

end Lorentz.OsgoodClassical
