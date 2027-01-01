import Lorentz.OsgoodWavesN.Weak
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Disjointed

/-!
# Mollification in `H¹`, and sums of translates of a kernel

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`), the density. **No label is marked.**

* `IsKernel μ ρ δ`: `ρ ≥ 0` is smooth, zero off the ball of radius `δ`, with integral `1`. `moll μ ρ f x = ∫ ρ(x - y) f(y) dy`.
* `eLpNorm_moll_le`: `‖ρ * f‖₂ ≤ ‖f‖₂`. **`exists_eLpNorm_moll_sub_le`**: `ρ * f` is near `f` in `L²`, for every kernel of small radius.
* `IsH1On.fderiv_moll`: `d(ρ * u) = ρ * D`, for `u` in `H¹` of the whole space.
* `exists_sum_translates`: if `w` is integrable and zero off a compact set `K`, the integral `∫ w(y) k(x - y) dy` is near a finite sum `∑ a_i k(x - y_i)`, `y_i ∈ K`, uniformly in `x`, for a uniformly continuous `k`.
* **`exists_translates`**: a function of `H¹` which is zero off a compact set is near, in `H¹`, to a finite sum of translates of one kernel, of any small radius.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped ContDiff NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodWavesN

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **A kernel of radius `δ`**: smooth, nonnegative, zero off the ball of radius `δ`, of integral `1`. -/
structure IsKernel (μ : Measure E) (ρ : E → ℝ) (δ : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  nonneg : ∀ x, 0 ≤ ρ x
  eq_zero : ∀ x, δ ≤ ‖x‖ → ρ x = 0
  integral_eq : ∫ x, ρ x ∂μ = 1

/-- The mollified function. -/
def moll (μ : Measure E) (ρ : E → ℝ) (f : E → Y) (x : E) : Y := ∫ y, ρ (x - y) • f y ∂μ

namespace IsKernel

variable {ρ : E → ℝ} {δ : ℝ} (h : IsKernel μ ρ δ)
include h

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem compact : HasCompactSupport ρ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  exact .of_support_subset_isCompact (isCompact_closedBall (0 : E) δ) fun x hx ↦ by
    rw [mem_closedBall_zero_iff]
    by_contra hc
    exact hx (h.eq_zero x (not_le.1 hc).le)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem eq_zero_sub {x y : E} (hy : y ∉ Metric.closedBall x δ) : ρ (x - y) = 0 := by
  refine h.eq_zero _ ?_
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
  exact (not_le.1 hy).le

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem continuous_sub (x : E) : Continuous fun y ↦ ρ (x - y) := h.contDiff.continuous.comp (continuous_const.sub continuous_id)

theorem integral_sub (x : E) : ∫ y, ρ (x - y) ∂μ = 1 := by rw [integral_sub_left_eq_self (fun y ↦ ρ y) μ x, h.integral_eq]

theorem integrable : Integrable ρ μ := h.contDiff.continuous.integrable_of_hasCompactSupport h.compact

theorem integrable_sub (x : E) : Integrable (fun y ↦ ρ (x - y)) μ := h.integrable.comp_sub_left x

theorem lintegral_eq : ∫⁻ x, ENNReal.ofReal (ρ x) ∂μ = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal h.integrable (Eventually.of_forall h.nonneg), h.integral_eq, ENNReal.ofReal_one]

theorem integrable_smul {f : E → Y} (hf : MemLp f 2 μ) (x : E) : Integrable (fun y ↦ ρ (x - y) • f y) μ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  refine OsgoodWavesN.integrable_smul (isCompact_closedBall x δ) ?_ (h.continuous_sub x).continuousOn fun y hy ↦ h.eq_zero_sub hy
  exact integrableOn_of_memLp (W := univ) (by rwa [Measure.restrict_univ]) (isCompact_closedBall x δ) (subset_univ _)

/-- **Young's inequality**: `‖ρ * f‖₂ ≤ ‖f‖₂`. -/
theorem eLpNorm_moll_le {f : E → Y} (hf : AEStronglyMeasurable f μ) : eLpNorm (moll μ ρ f) 2 μ ≤ eLpNorm f 2 μ := by
  have hρm : Measurable fun x ↦ ENNReal.ofReal (ρ x) := h.contDiff.continuous.measurable.ennreal_ofReal
  have h1 : ∀ x, ‖moll μ ρ f x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ y, ENNReal.ofReal (ρ (x - y)) * ‖f y‖ₑ ^ (2 : ℝ) ∂μ := fun x ↦ by
    have hr : Measurable fun y ↦ ENNReal.ofReal (ρ (x - y)) := (h.continuous_sub x).measurable.ennreal_ofReal
    have hr1 : ∫⁻ y, ENNReal.ofReal (ρ (x - y)) ∂μ = 1 := by rw [lintegral_sub_left_eq_self (fun y ↦ ENNReal.ofReal (ρ y)) x, h.lintegral_eq]
    have a1 : ‖moll μ ρ f x‖ₑ ≤ ∫⁻ y, ((fun y ↦ ENNReal.ofReal (ρ (x - y)) ^ (1 / 2 : ℝ)) * fun y ↦ ENNReal.ofReal (ρ (x - y)) ^ (1 / 2 : ℝ) * ‖f y‖ₑ) y ∂μ := by
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y ↦ le_of_eq ?_)
      rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), enorm_smul, Real.enorm_of_nonneg (h.nonneg _)]
      norm_num
    have a2 := a1.trans (ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) (Real.HolderConjugate.two_two) (hr.pow_const _).aemeasurable ((hr.pow_const _).aemeasurable.mul hf.enorm))
    have a3 : ∀ y, (ENNReal.ofReal (ρ (x - y)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = ENNReal.ofReal (ρ (x - y)) := fun y ↦ by rw [← ENNReal.rpow_mul]; norm_num
    simp only [a3, hr1, ENNReal.one_rpow, one_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at a2
    refine (ENNReal.rpow_le_rpow a2 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    rw [← ENNReal.rpow_mul]; norm_num
  have h2 : ∫⁻ x, ‖moll μ ρ f x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ := by
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_lintegral_swap]
    · refine lintegral_mono fun y ↦ ?_
      dsimp only
      rw [lintegral_mul_const _ (show Measurable fun x ↦ ENNReal.ofReal (ρ (x - y)) from hρm.comp (measurable_id.sub_const y)), lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (ρ x)) y, h.lintegral_eq, one_mul]
    · refine (hρm.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul ?_
      exact (hf.enorm.pow_const _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  simpa using h2

/-- The mollified function is near `a` where the function is near `a` in a ball. -/
theorem norm_moll_sub_le [CompleteSpace Y] {f : E → Y} (hf : Integrable (fun y ↦ f y) μ) {x : E} {a : Y} {ε : ℝ} (hε : ∀ y ∈ Metric.closedBall x δ, ‖f y - a‖ ≤ ε) : ‖moll μ ρ f x - a‖ ≤ ε := by
  obtain ⟨C, hC⟩ := h.contDiff.continuous.bounded_above_of_compact_support h.compact
  have h1 : Integrable (fun y ↦ ρ (x - y) • f y) μ := hf.bdd_smul C (h.continuous_sub x).aestronglyMeasurable (Eventually.of_forall fun y ↦ hC _)
  have h2 : moll μ ρ f x - a = ∫ y, ρ (x - y) • (f y - a) ∂μ := by
    simp only [smul_sub]
    rw [MeasureTheory.integral_sub h1 ((h.integrable_sub x).smul_const a), integral_smul_const, h.integral_sub, one_smul]; rfl
  rw [h2]
  have h3 : ∫ y, ρ (x - y) * ε ∂μ = ε := by rw [integral_mul_const, h.integral_sub, one_mul]
  refine (norm_integral_le_of_norm_le ((h.integrable_sub x).mul_const ε) (Eventually.of_forall fun y ↦ ?_)).trans_eq h3
  rw [norm_smul, Real.norm_of_nonneg (h.nonneg _)]
  by_cases hy : y ∈ Metric.closedBall x δ
  · exact mul_le_mul_of_nonneg_left (hε y hy) (h.nonneg _)
  · rw [h.eq_zero_sub hy, zero_mul, zero_mul]

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem moll_eq_zero {f : E → Y} {K : Set E} (hf : ∀ x ∉ K, f x = 0) {x : E} (hx : x ∉ Metric.cthickening δ K) : moll μ ρ f x = 0 := by
  rw [moll, ← integral_zero E Y (μ := μ)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ K
  · have : y ∉ Metric.closedBall x δ := fun hc ↦ hx (Metric.mem_cthickening_of_dist_le x y δ K hy (by rw [dist_comm]; exact hc))
    simp only [h.eq_zero_sub this, zero_smul]
  · simp only [hf y hy, smul_zero]

/-- `d(ρ * u) = ρ * D`. -/
theorem hasFDerivAt_moll {u : E → ℝ} {D : E → E →L[ℝ] ℝ} (hu : IsH1On μ u D univ) (x : E) : HasFDerivAt (moll μ ρ u) (moll μ ρ D x) x := by
  have hu2 : MemLp u 2 μ := by simpa [Measure.restrict_univ] using hu.memLp
  have hD2 : MemLp D 2 μ := by simpa [Measure.restrict_univ] using hu.memLp_deriv
  have hl : LocallyIntegrable u μ := hu2.locallyIntegrable (by norm_num)
  have h1 := h.compact.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (h.contDiff.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)) hl x
  have h2 : (convolution ρ u (ContinuousLinearMap.lsmul ℝ ℝ) μ) = moll μ ρ u := by
    funext x; rw [convolution_eq_swap]; rfl
  rw [h2] at h1
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have h3 : ConvolutionExistsAt (fderiv ℝ ρ) u x ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E) μ :=
    (h.compact.fderiv ℝ).convolutionExists_left _ (h.contDiff.continuous_fderiv (by simp)) hl x
  rw [convolution_eq_swap, ContinuousLinearMap.integral_apply h3.integrable_swap, moll, ContinuousLinearMap.integral_apply (h.integrable_smul hD2 x)]
  have ht : IsTest ∞ (fun y ↦ ρ (x - y)) univ := ⟨h.contDiff.comp (contDiff_const.sub contDiff_id), h.compact.comp_homeomorph (Homeomorph.subLeft x), subset_univ _⟩
  have hd : ∀ y, fderiv ℝ (fun y ↦ ρ (x - y)) y v = -fderiv ℝ ρ (x - y) v := fun y ↦ by
    have a1 : HasFDerivAt ρ (fderiv ℝ ρ (x - y)) (x - y) := (h.contDiff.differentiable (by simp) _).hasFDerivAt
    have a2 := a1.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
    have a3 : fderiv ℝ (fun y ↦ ρ (x - y)) y = _ := a2.fderiv
    rw [a3]; simp
  have h4 := hu.integral_eq _ ht v
  refine Eq.trans ?_ (h4.symm.trans (integral_congr_ae (Eventually.of_forall fun y ↦ by simp)))
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [hd]
  change fderiv ℝ ρ (x - y) v * u y = _
  ring

end IsKernel

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A scale for an error on a set of finite measure. -/
theorem exists_scale {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ENNReal.ofReal η * μ K ^ (1 / (2 : ENNReal).toReal) ≤ ENNReal.ofReal ε := by
  have hfin : μ K ^ (1 / (2 : ENNReal).toReal) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne
  set m := (μ K ^ (1 / (2 : ENNReal).toReal)).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  refine ⟨ε / (m + 1), by positivity, ?_⟩
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **`ρ * f` is near `f` in `L²`**, for every kernel `ρ` of small radius. -/
theorem exists_eLpNorm_moll_sub_le [CompleteSpace Y] {f : E → Y} (hf : MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ ≤ δ₀, ∀ ρ, IsKernel μ ρ δ → eLpNorm (fun x ↦ moll μ ρ f x - f x) 2 μ ≤ ENNReal.ofReal ε := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨g, hgc, hfg, hg, hg2⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ε := ENNReal.ofReal (ε / 3)) (by simpa using hε)
  set K := Metric.cthickening 1 (tsupport g) with hK
  have hKc : IsCompact K := hgc.cthickening
  obtain ⟨η, hη, hηK⟩ := exists_scale (μ := μ) hKc (show 0 < ε / 3 by positivity)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuous_iff.1 (hg.uniformContinuous_of_tendsto_cocompact hgc.is_zero_at_infty) η hη
  refine ⟨min 1 (δ₁ / 2), lt_min one_pos (half_pos hδ₁), fun δ hδ ρ hρ ↦ ?_⟩
  have hgi : Integrable g μ := hg.integrable_of_hasCompactSupport hgc
  have h2 : eLpNorm (moll μ ρ g - g) 2 μ ≤ ENNReal.ofReal (ε / 3) := by
    refine (eLpNorm_sub_le_of_dist_bdd μ (by norm_num) hKc.measurableSet hη.le (fun x ↦ ?_) ?_ ?_).trans hηK
    · rw [dist_eq_norm]
      refine hρ.norm_moll_sub_le hgi fun y hy ↦ ?_
      rw [← dist_eq_norm]
      exact (h1 (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith [hδ.trans (min_le_right _ _)]))).le
    · intro x hx
      by_contra hc
      refine hx (hρ.moll_eq_zero (K := tsupport g) (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx) fun h3 ↦ hc ?_)
      exact Metric.cthickening_mono (hδ.trans (min_le_left _ _)) _ h3
    · exact (subset_tsupport _).trans (Metric.self_subset_cthickening _)
  have h3 : eLpNorm (moll μ ρ (f - g)) 2 μ ≤ ENNReal.ofReal (ε / 3) := (hρ.eLpNorm_moll_le (hf.1.sub hg2.1)).trans hfg
  have hm : ∀ {k : E → Y}, MemLp k 2 μ → AEStronglyMeasurable (moll μ ρ k) μ := fun {k} hk ↦ by
    have h4 : Continuous (moll μ ρ k) := by
      have := hρ.compact.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ.contDiff.continuous (hk.locallyIntegrable (by norm_num))
      refine this.congr fun x ↦ ?_
      rw [convolution_eq_swap]; rfl
    exact h4.aestronglyMeasurable
  have h5 : (fun x ↦ moll μ ρ f x - f x) = moll μ ρ (f - g) + ((moll μ ρ g - g) + (g - f)) := by
    funext x
    have : moll μ ρ (f - g) x = moll μ ρ f x - moll μ ρ g x := by
      simp only [moll, Pi.sub_apply, smul_sub]
      exact integral_sub (hρ.integrable_smul hf x) (hρ.integrable_smul hg2 x)
    simp only [Pi.add_apply, Pi.sub_apply, this]; abel
  rw [h5]
  refine (eLpNorm_add_le (hm (hf.sub hg2)) (((hm hg2).sub hg2.1).add (hg2.1.sub hf.1)) (by norm_num)).trans ?_
  refine (add_le_add h3 ((eLpNorm_add_le ((hm hg2).sub hg2.1) (hg2.1.sub hf.1) (by norm_num)).trans (add_le_add h2 ((eLpNorm_sub_comm _ _ _ _).trans_le hfg)))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-! ### Finite sums of translates -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem measurableSet_disjointed_fin {n : ℕ} {Q : Fin n → Set E} (h : ∀ i, MeasurableSet (Q i)) (i : Fin n) : MeasurableSet (disjointed Q i) := by
  rw [disjointed_eq_inter_compl]
  exact (h i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (h j).compl)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A finite partition of a compact set in measurable sets of small diameter. -/
theorem exists_partition {K : Set E} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) : ∃ (n : ℕ) (y : Fin n → E) (Q : Fin n → Set E), (∀ i, y i ∈ K) ∧ (∀ i, MeasurableSet (Q i)) ∧
    Pairwise (Function.onFun Disjoint Q) ∧ (∀ i, Q i ⊆ Metric.ball (y i) δ) ∧ K = ⋃ i, Q i := by
  obtain ⟨t, htK, ht, hKt⟩ := hK.finite_cover_balls hδ
  obtain ⟨n, y, rfl⟩ : ∃ (n : ℕ) (y : Fin n → E), range y = t := by
    obtain ⟨n, y, -, hy⟩ := ht.fin_param
    exact ⟨n, y, hy⟩
  refine ⟨n, y, fun i ↦ K ∩ disjointed (fun i ↦ Metric.ball (y i) δ) i, fun i ↦ htK ⟨i, rfl⟩,
    fun i ↦ hK.measurableSet.inter (measurableSet_disjointed_fin (fun i ↦ Metric.isOpen_ball.measurableSet) i), ?_, fun i ↦ inter_subset_right.trans (disjointed_subset _ _), ?_⟩
  · exact fun i j hij ↦ (disjoint_disjointed (fun i ↦ Metric.ball (y i) δ) hij).mono inter_subset_right inter_subset_right
  · rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2]
    simpa using hKt

omit [μ.IsAddHaarMeasure] in
theorem norm_integral_sub_sum_le [CompleteSpace Y] {w : E → ℝ} (hw : Integrable w μ) {K : Set E} (hw0 : ∀ x ∉ K, w x = 0) {n : ℕ} {y : Fin n → E} {Q : Fin n → Set E} (hQm : ∀ i, MeasurableSet (Q i))
    (hQd : Pairwise (Function.onFun Disjoint Q)) {δ : ℝ} (hQb : ∀ i, Q i ⊆ Metric.ball (y i) δ) (hKQ : K = ⋃ i, Q i) {k : E → Y} (hk : Continuous k) (hkc : HasCompactSupport k) {ε : ℝ} (hε : 0 < ε)
    (hkδ : ∀ a b : E, dist a b < δ → dist (k a) (k b) ≤ ε / ((∫ z, ‖w z‖ ∂μ) + 1)) (x : E) :
    ‖∫ z, w z • k (x - z) ∂μ - ∑ i, (∫ z in Q i, w z ∂μ) • k (x - y i)‖ ≤ ε := by
  have hI0 : 0 ≤ ∫ z, ‖w z‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  set I := ∫ z, ‖w z‖ ∂μ with hI
  set η := ε / (I + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨C, hC⟩ := hk.bounded_above_of_compact_support hkc
  have hi : ∀ F : E → E, Measurable F → Integrable (fun z ↦ w z • k (F z)) μ := fun F hF ↦ by
    refine Integrable.mono' (g := fun z ↦ ‖w z‖ * C) (hw.norm.mul_const C) (hw.1.smul (hk.stronglyMeasurable.comp_measurable hF).aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have e1 : ∫ z, w z • k (x - z) ∂μ = ∑ i, ∫ z in Q i, w z • k (x - z) ∂μ := by
    rw [← integral_iUnion_fintype hQm hQd fun i ↦ (hi (fun z ↦ x - z) (measurable_const.sub measurable_id)).integrableOn, ← hKQ]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hw0 z hz, zero_smul]).symm
  have e2 : ∑ i, ∫ z in Q i, ‖w z‖ * η ∂μ ≤ ε := by
    rw [← integral_iUnion_fintype hQm hQd fun i ↦ (hw.norm.mul_const η).integrableOn, ← hKQ,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hw0 z hz, norm_zero, zero_mul], integral_mul_const, ← hI, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [e1, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans e2)
  rw [← integral_smul_const, ← integral_sub (hi (fun z ↦ x - z) (measurable_const.sub measurable_id)).integrableOn (hi (fun _ ↦ x - y i) measurable_const).integrableOn]
  refine norm_integral_le_of_norm_le (hw.norm.mul_const η).integrableOn ((ae_restrict_iff' (hQm i)).2 (Eventually.of_forall fun z hz ↦ ?_))
  rw [← smul_sub, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← dist_eq_norm]
  refine hkδ _ _ ?_
  rw [dist_sub_left]
  exact Metric.mem_ball.1 (hQb i hz)

omit [μ.IsAddHaarMeasure] in
/-- **The integral of the translates of `k` is near a finite sum of translates**, uniformly, with one sum for two functions `k`, `k'`. -/
theorem exists_sum_translates {w : E → ℝ} (hw : Integrable w μ) {K : Set E} (hK : IsCompact K) (hw0 : ∀ x ∉ K, w x = 0) {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y] [CompleteSpace Y']
    {k : E → Y} {k' : E → Y'} (hk : Continuous k) (hkc : HasCompactSupport k) (hk' : Continuous k') (hkc' : HasCompactSupport k') {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (y : Fin n → E), (∀ i, y i ∈ K) ∧ (∀ x, ‖∫ z, w z • k (x - z) ∂μ - ∑ i, a i • k (x - y i)‖ ≤ ε) ∧
      ∀ x, ‖∫ z, w z • k' (x - z) ∂μ - ∑ i, a i • k' (x - y i)‖ ≤ ε := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  set I := ∫ z, ‖w z‖ ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  set η := ε / (I + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuous_iff.1 (hk.uniformContinuous_of_tendsto_cocompact hkc.is_zero_at_infty) η hη0
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuous_iff.1 (hk'.uniformContinuous_of_tendsto_cocompact hkc'.is_zero_at_infty) η hη0
  obtain ⟨n, y, Q, hyK, hQm, hQd, hQb, hKQ⟩ := exists_partition (E := E) hK (lt_min hδ₁ hδ₂)
  refine ⟨n, fun i ↦ ∫ z in Q i, w z ∂μ, y, hyK, ?_⟩
  exact ⟨norm_integral_sub_sum_le hw hw0 hQm hQd hQb hKQ hk hkc hε fun a b h ↦ (h1 (h.trans_le (min_le_left _ _))).le,
    norm_integral_sub_sum_le hw hw0 hQm hQd hQb hKQ hk' hkc' hε fun a b h ↦ (h2 (h.trans_le (min_le_right _ _))).le⟩

/-- `ρ * D` is the integral of the translates of `dρ`. -/
theorem IsKernel.moll_deriv_eq {ρ : E → ℝ} {δ : ℝ} (h : IsKernel μ ρ δ) {u : E → ℝ} {D : E → E →L[ℝ] ℝ} (hu : IsH1On μ u D univ) (x : E) : moll μ ρ D x = ∫ z, u z • fderiv ℝ ρ (x - z) ∂μ := by
  have hu2 : MemLp u 2 μ := by simpa [Measure.restrict_univ] using hu.memLp
  have h1 := (h.hasFDerivAt_moll hu x).fderiv
  have h2 := h.compact.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (h.contDiff.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)) (hu2.locallyIntegrable (by norm_num)) x
  have h3 : (convolution ρ u (ContinuousLinearMap.lsmul ℝ ℝ) μ) = moll μ ρ u := by
    funext x; rw [convolution_eq_swap]; rfl
  rw [h3] at h2
  rw [← h1, h2.fderiv, convolution_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ContinuousLinearMap.ext fun v ↦ ?_)
  change fderiv ℝ ρ (x - y) v * u y = u y * fderiv ℝ ρ (x - y) v
  ring

/-- **A function of `H¹` which is zero off a compact set `K` is near, in `H¹`, to a finite sum of translates `∑ a_i ρ(x - y_i)`, `y_i ∈ K`**, for every kernel `ρ` of small radius. -/
theorem IsH1On.exists_translates {w : E → ℝ} {D : E → E →L[ℝ] ℝ} (h : IsH1On μ w D univ) {K : Set E} (hK : IsCompact K) (hw0 : ∀ x ∉ K, w x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ ≤ δ₀, ∀ ρ, IsKernel μ ρ δ → ∃ (n : ℕ) (a : Fin n → ℝ) (y : Fin n → E), (∀ i, y i ∈ K) ∧
      eLpNorm (fun x ↦ w x - ∑ i, a i • ρ (x - y i)) 2 μ ≤ ENNReal.ofReal ε ∧ eLpNorm (fun x ↦ D x - ∑ i, a i • fderiv ℝ ρ (x - y i)) 2 μ ≤ ENNReal.ofReal ε := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  have hw2 : MemLp w 2 μ := by simpa [Measure.restrict_univ] using h.memLp
  have hD2 : MemLp D 2 μ := by simpa [Measure.restrict_univ] using h.memLp_deriv
  have hwi : Integrable w μ := (integrableOn_iff_integrable_of_support_subset fun x hx ↦ by by_contra hc; exact hx (hw0 x hc)).1 (integrableOn_of_memLp h.memLp hK (subset_univ _))
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_eLpNorm_moll_sub_le hw2 (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_eLpNorm_moll_sub_le hD2 (half_pos hε)
  set K' := Metric.cthickening 1 K with hK'
  have hKc : IsCompact K' := hK.cthickening
  obtain ⟨η, hη, hηK⟩ := exists_scale (μ := μ) hKc (half_pos hε)
  refine ⟨min 1 (min δ₁ δ₂), lt_min one_pos (lt_min hδ₁ hδ₂), fun δ hδ ρ hρ ↦ ?_⟩
  obtain ⟨n, a, y, hy, ha, hb⟩ := exists_sum_translates hwi hK hw0 hρ.contDiff.continuous hρ.compact (hρ.contDiff.continuous_fderiv (by simp)) (hρ.compact.fderiv ℝ) hη
  have hKδ : ∀ x ∉ K', x ∉ Metric.cthickening δ K := fun x hx hc ↦ hx (Metric.cthickening_mono (hδ.trans (min_le_left _ _)) _ hc)
  have hfar : ∀ x ∉ K', ∀ z ∈ K, δ < ‖x - z‖ := fun x hx z hz ↦ by
    by_contra hc
    exact hKδ x hx (Metric.mem_cthickening_of_dist_le x z δ K hz (by rw [dist_eq_norm]; exact not_lt.1 hc))
  have hdρ : ∀ x, δ < ‖x‖ → fderiv ℝ ρ x = 0 := fun x hx ↦ by
    have : ρ =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz using hρ.eq_zero z (le_of_lt hz)
    rw [this.fderiv_eq, fderiv_fun_const]; rfl
  refine ⟨n, a, y, hy, ?_, ?_⟩
  · have e1 : (fun x ↦ w x - ∑ i, a i • ρ (x - y i)) = (fun x ↦ w x - moll μ ρ w x) + (moll μ ρ w - fun x ↦ ∑ i, a i • ρ (x - y i)) := by funext x; simp
    have c1 : Continuous fun x ↦ ∑ i, a i • ρ (x - y i) := continuous_finsetSum _ fun i _ ↦ (hρ.contDiff.continuous.comp (continuous_id.sub continuous_const)).const_smul _
    have c2 : Continuous (moll μ ρ w) := continuous_iff_continuousAt.2 fun x ↦ (hρ.hasFDerivAt_moll h x).continuousAt
    rw [e1]
    refine (eLpNorm_add_le (hw2.1.sub c2.aestronglyMeasurable) (c2.sub c1).aestronglyMeasurable (by norm_num)).trans ?_
    have b1 : eLpNorm (fun x ↦ w x - moll μ ρ w x) 2 μ ≤ ENNReal.ofReal (ε / 2) := (eLpNorm_sub_comm w _ _ _).trans_le (h1 δ (hδ.trans ((min_le_right _ _).trans (min_le_left _ _))) ρ hρ)
    have b2 : eLpNorm (moll μ ρ w - fun x ↦ ∑ i, a i • ρ (x - y i)) 2 μ ≤ ENNReal.ofReal (ε / 2) := by
      refine (eLpNorm_sub_le_of_dist_bdd μ (by norm_num) hKc.measurableSet hη.le (fun x ↦ ?_) ?_ ?_).trans hηK
      · rw [dist_eq_norm]
        refine Eq.trans_le (congrArg (fun t ↦ ‖t - _‖) (integral_congr_ae (Eventually.of_forall fun z ↦ ?_))) (ha x)
        simp only [smul_eq_mul, mul_comm]
      · exact fun x hx ↦ by by_contra hc; exact hx (hρ.moll_eq_zero hw0 (hKδ x hc))
      · exact fun x hx ↦ by
          by_contra hc
          exact hx (Finset.sum_eq_zero fun i _ ↦ by rw [hρ.eq_zero _ (hfar x hc _ (hy i)).le, smul_zero])
    refine (add_le_add b1 b2).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · have hdc : Continuous (fderiv ℝ ρ) := hρ.contDiff.continuous_fderiv (by simp)
    have e1 : (fun x ↦ D x - ∑ i, a i • fderiv ℝ ρ (x - y i)) = (fun x ↦ D x - moll μ ρ D x) + (moll μ ρ D - fun x ↦ ∑ i, a i • fderiv ℝ ρ (x - y i)) := by funext x; simp
    have c1 : Continuous fun x ↦ ∑ i, a i • fderiv ℝ ρ (x - y i) := continuous_finsetSum _ fun i _ ↦ (hdc.comp (continuous_id.sub continuous_const)).const_smul _
    have c2 : Continuous (moll μ ρ D) := by
      have := hρ.compact.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ.contDiff.continuous (hD2.locallyIntegrable (by norm_num))
      refine this.congr fun x ↦ ?_
      rw [convolution_eq_swap]; rfl
    rw [e1]
    refine (eLpNorm_add_le (hD2.1.sub c2.aestronglyMeasurable) (c2.sub c1).aestronglyMeasurable (by norm_num)).trans ?_
    have b1 : eLpNorm (fun x ↦ D x - moll μ ρ D x) 2 μ ≤ ENNReal.ofReal (ε / 2) := (eLpNorm_sub_comm D _ _ _).trans_le (h2 δ (hδ.trans ((min_le_right _ _).trans (min_le_right _ _))) ρ hρ)
    have b2 : eLpNorm (moll μ ρ D - fun x ↦ ∑ i, a i • fderiv ℝ ρ (x - y i)) 2 μ ≤ ENNReal.ofReal (ε / 2) := by
      refine (eLpNorm_sub_le_of_dist_bdd μ (by norm_num) hKc.measurableSet hη.le (fun x ↦ ?_) ?_ ?_).trans hηK
      · rw [dist_eq_norm, hρ.moll_deriv_eq h]
        exact hb x
      · refine fun x hx ↦ by
          by_contra hc
          refine hx ?_
          rw [hρ.moll_deriv_eq h, ← integral_zero E (E →L[ℝ] ℝ) (μ := μ)]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ K
          · simp only [hdρ _ (hfar x hc z hz), smul_zero]
          · simp only [hw0 z hz, zero_smul]
      · exact fun x hx ↦ by
          by_contra hc
          exact hx (Finset.sum_eq_zero fun i _ ↦ by rw [hdρ _ (hfar x hc _ (hy i)), smul_zero])
    refine (add_le_add b1 b2).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- There are kernels of every radius. -/
theorem exists_isKernel (μ : Measure E) [μ.IsAddHaarMeasure] {δ : ℝ} (hδ : 0 < δ) : ∃ ρ, IsKernel μ ρ δ := by
  let ρ : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  refine ⟨ρ.normed μ, ρ.contDiff_normed, ρ.nonneg_normed, fun x hx ↦ ?_, ρ.integral_normed⟩
  by_contra hc
  have : x ∈ Function.support (ρ.normed μ) := hc
  rw [ρ.support_normed_eq, mem_ball_zero_iff] at this
  exact absurd hx (not_le.2 this)

/-! ### Separated variables -/

/-- The product of two kernels is a kernel on `ℝ × F`. -/
theorem IsKernel.prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] {ν : Measure F} [ν.IsAddHaarMeasure] {ρ : ℝ → ℝ} {ρ' : F → ℝ} {δ : ℝ}
    (h : IsKernel volume ρ δ) (h' : IsKernel ν ρ' δ) : IsKernel ((volume : Measure ℝ).prod ν) (fun z ↦ ρ z.1 * ρ' z.2) δ where
  contDiff := (h.contDiff.comp contDiff_fst).mul (h'.contDiff.comp contDiff_snd)
  nonneg z := mul_nonneg (h.nonneg _) (h'.nonneg _)
  eq_zero z hz := by
    rcases le_max_iff.1 (hz.trans_eq (Prod.norm_def z)) with h1 | h1
    · simp only [h.eq_zero _ h1, zero_mul]
    · simp only [h'.eq_zero _ h1, mul_zero]
  integral_eq := by rw [integral_prod_mul, h.integral_eq, h'.integral_eq, one_mul]

/-- **Density of the sums with separated variables**: a function of `H¹(ℝ × F)` which is zero off a compact set `K` is near, in `H¹`, to a finite sum `∑ c_i(t) e_i(x)`, with `c_i` and `e_i` smooth with compact support, and `c_i(t) = 0`
at the distance `δ` of the times of `K`. -/
theorem IsH1On.exists_separated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] {ν : Measure F} [ν.IsAddHaarMeasure] {w : ℝ × F → ℝ}
    {D : ℝ × F → ℝ × F →L[ℝ] ℝ} (h : IsH1On ((volume : Measure ℝ).prod ν) w D univ) {K : Set (ℝ × F)} (hK : IsCompact K) (hw0 : ∀ x ∉ K, w x = 0) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ → ℝ) (e : Fin n → F → ℝ), (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, ContDiff ℝ ∞ (e i)) ∧ (∀ i, HasCompactSupport (e i)) ∧
      (∀ i, ∃ y ∈ K, ∀ t, δ ≤ |t - y.1| → c i t = 0) ∧
      eLpNorm (fun z ↦ w z - ∑ i, c i z.1 * e i z.2) 2 ((volume : Measure ℝ).prod ν) ≤ ENNReal.ofReal ε ∧
      eLpNorm (fun z ↦ D z - ∑ i, fderiv ℝ (fun z : ℝ × F ↦ c i z.1 * e i z.2) z) 2 ((volume : Measure ℝ).prod ν) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ₀, hδ₀, h1⟩ := h.exists_translates hK hw0 hε
  have hm : 0 < min δ δ₀ := lt_min hδ hδ₀
  obtain ⟨ρ, hρ⟩ := exists_isKernel (volume : Measure ℝ) hm
  obtain ⟨ρ', hρ'⟩ := exists_isKernel ν hm
  obtain ⟨n, a, y, hy, h2, h3⟩ := h1 _ (min_le_right _ _) _ (hρ.prod hρ')
  refine ⟨n, fun i t ↦ a i * ρ (t - (y i).1), fun i x ↦ ρ' (x - (y i).2), fun i ↦ contDiff_const.mul (hρ.contDiff.comp (contDiff_id.sub contDiff_const)),
    fun i ↦ hρ'.contDiff.comp (contDiff_id.sub contDiff_const), fun i ↦ hρ'.compact.comp_homeomorph (Homeomorph.subRight (y i).2), fun i ↦ ⟨y i, hy i, fun t ht ↦ ?_⟩, ?_, ?_⟩
  · change a i * ρ (t - (y i).1) = 0
    rw [hρ.eq_zero _ ((min_le_left _ _).trans ht), mul_zero]
  · refine Eq.trans_le (congrArg (fun f ↦ eLpNorm f 2 _) (funext fun z ↦ ?_)) h2
    simp [mul_assoc]
  · refine Eq.trans_le (congrArg (fun f ↦ eLpNorm f 2 _) (funext fun z ↦ ?_)) h3
    refine congrArg (fun t ↦ D z - t) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hd : HasFDerivAt (fun z : ℝ × F ↦ ρ z.1 * ρ' z.2) (fderiv ℝ (fun z : ℝ × F ↦ ρ z.1 * ρ' z.2) (z - y i)) (z - y i) := ((hρ.prod hρ').contDiff.differentiable (by simp) _).hasFDerivAt
    have hd' := (hd.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (y i))).const_mul (a i)
    have e1 : (fun z : ℝ × F ↦ a i * ρ (z.1 - (y i).1) * ρ' (z.2 - (y i).2)) = fun z ↦ a i * ((fun z : ℝ × F ↦ ρ z.1 * ρ' z.2) ∘ fun z ↦ id z - y i) z := by
      funext z; simp [mul_assoc]
    rw [e1, hd'.fderiv]
    ext v <;> simp

end Lorentz.OsgoodWavesN
