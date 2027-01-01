import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Mollifying in `(t, x)`, with two widths

Programme target `T-loc-transport-holder`, the analysis. **No label is marked**: there is no paper and no ledger.

* `IsKernel k δ ε C`: `k ≥ 0` is smooth, of integral `1`, with support in `|s| ≤ δ`, `‖y‖ ≤ ε`, and `∫ ‖dk(0, ·)‖ ≤ C / ε`. **`exists_isKernel`**: there is one for all
  `δ`, `ε`, with the same `C`. The derivative in `t` is not estimated.
* `moll k F z = ∫ k(y) F(z - y) dy`, and its derivative (`hasFDerivAt_moll`); `adj k χ z = ∫ k(y) χ(z + y) dy`, and its derivative (`hasFDerivAt_adj`).
* **`integral_fderiv_moll`**: `∫ dχ(k * X) = ∫ d(adj k χ)(X)`, for a continuous vector field `X` and `χ` of class `C¹` with compact support. So `k * X` satisfies the weak equations
  that `X` satisfies, and no divergence is computed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory Measure
open scoped ContDiff Convolution

noncomputable section

namespace Causal.HolderTransport

/-! ### In a space of finite dimension -/

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : V → ℝ}

/-- `∫ k(y) F(z - y) dy`. -/
def moll (μ : Measure V) (k : V → ℝ) (F : V → X) (z : V) : X := ∫ y, k y • F (z - y) ∂μ

/-- `∫ k(y) χ(z + y) dy`: the adjoint. -/
def adj (μ : Measure V) (k : V → ℝ) (χ : V → X) (z : V) : X := ∫ y, k y • χ (z + y) ∂μ

omit [NormedSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure] in
theorem moll_eq_convolution (F : V → X) : moll μ k F = (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F) := rfl

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem integrable_kernel_smul (hk : Continuous k) (hc : HasCompactSupport k) {G : V → X} (hG : Continuous G) : Integrable (fun y ↦ k y • G y) μ :=
  (hk.smul hG).integrable_of_hasCompactSupport hc.smul_right

/-- **The derivative of a mollified function** is an integral with the derivative of the kernel. -/
theorem hasFDerivAt_moll (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) {F : V → X} (hF : Continuous F) (z : V) :
    ∃ A : V →L[ℝ] X, HasFDerivAt (moll μ k F) A z ∧ ∀ v, A v = ∫ y, fderiv ℝ k y v • F (z - y) ∂μ := by
  have h1 := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hk.of_le (by simp)) (hF.locallyIntegrable (μ := μ)) z
  refine ⟨_, h1, fun v ↦ ?_⟩
  have h3 : ConvolutionExistsAt (fderiv ℝ k) F z ((ContinuousLinearMap.lsmul ℝ ℝ).precompL V) μ :=
    (hc.fderiv ℝ).convolutionExists_left _ (hk.continuous_fderiv (by simp)) hF.locallyIntegrable z
  rw [convolution_def, ContinuousLinearMap.integral_apply h3.integrable]
  rfl

theorem contDiff_moll (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) {F : V → X} (hF : Continuous F) : ContDiff ℝ ∞ (moll μ k F) := by
  rw [moll_eq_convolution]
  exact hc.contDiff_convolution_left _ hk hF.locallyIntegrable

theorem adj_eq_moll (χ : V → X) : adj μ k χ = moll μ (fun y ↦ k (-y)) χ := by
  funext z
  unfold adj moll
  rw [← integral_neg_eq_self]
  simp [sub_eq_add_neg]

theorem contDiff_adj (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) {χ : V → X} (hχ : Continuous χ) : ContDiff ℝ ∞ (adj μ k χ) := by
  rw [adj_eq_moll]
  exact contDiff_moll (hk.comp contDiff_neg) (hc.comp_homeomorph (Homeomorph.neg V)) hχ

/-- **The derivative of the adjoint** is the adjoint of the derivative. -/
theorem hasFDerivAt_adj (hk : Continuous k) {χ : V → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (z : V) :
    HasFDerivAt (adj μ k χ) (adj μ k (fderiv ℝ χ) z) z := by
  have h1 : adj μ k χ = ((fun y ↦ k (-y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] χ) := by rw [adj_eq_moll]; rfl
  have h2 : Continuous fun y ↦ k (-y) := hk.comp continuous_neg
  have h3 := hχc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (h2.locallyIntegrable (μ := μ)) hχ z
  rw [h1]
  refine h3.congr_fderiv ?_
  rw [adj_eq_moll]
  rfl

omit [NormedSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure] in
theorem adj_eq_zero {χ : V → X} {z : V} (h : ∀ y, k y ≠ 0 → χ (z + y) = 0) : adj μ k χ z = 0 := by
  unfold adj
  refine (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)).trans (integral_zero _ _)
  by_cases hy : k y = 0
  · simp [hy]
  · simp [h y hy]

theorem hasCompactSupport_adj (hc : HasCompactSupport k) {χ : V → X} (hχc : HasCompactSupport χ) : HasCompactSupport (adj μ k χ) := by
  rw [adj_eq_moll, moll_eq_convolution]
  exact (hc.comp_homeomorph (Homeomorph.neg V)).convolution _ hχc

/-- **Fubini**: `∫ dχ(k * X) = ∫ d(adj k χ)(X)`. -/
theorem integral_fderiv_moll (hk : Continuous k) (hc : HasCompactSupport k) {χ : V → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) {Y : V → V}
    (hY : Continuous Y) : ∫ z, fderiv ℝ χ z (moll μ k Y z) ∂μ = ∫ z, fderiv ℝ (adj μ k χ) z (Y z) ∂μ := by
  have hd : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv one_ne_zero
  have hdc : HasCompactSupport (fderiv ℝ χ) := hχc.fderiv ℝ
  have h1 : ∀ z, fderiv ℝ χ z (moll μ k Y z) = ∫ y, k y * fderiv ℝ χ z (Y (z - y)) ∂μ := fun z ↦ by
    unfold moll
    rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_kernel_smul hk hc (G := fun y ↦ Y (z - y)) (by fun_prop))]
    simp
  have h2 : ∀ z, fderiv ℝ (adj μ k χ) z (Y z) = ∫ y, k y * fderiv ℝ χ (z + y) (Y z) ∂μ := fun z ↦ by
    rw [(hasFDerivAt_adj hk hχ hχc z).fderiv]
    unfold adj
    rw [ContinuousLinearMap.integral_apply (integrable_kernel_smul hk hc (G := fun y ↦ fderiv ℝ χ (z + y)) (by fun_prop))]
    rfl
  simp only [h1, h2]
  rw [integral_integral_swap_of_hasCompactSupport, integral_integral_swap_of_hasCompactSupport (f := fun z y ↦ k y * fderiv ℝ χ (z + y) (Y z))]
  · refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_add_right_eq_self (fun z ↦ k y * fderiv ℝ χ z (Y (z - y))) y]
    simp
  · exact (hk.comp continuous_snd).mul ((hd.comp (continuous_fst.add continuous_snd)).clm_apply (hY.comp continuous_fst))
  · refine HasCompactSupport.intro (((hdc.isCompact.prod hc.isCompact).image (f := fun p : V × V ↦ (p.1 - p.2, p.2)) (by fun_prop))) fun p hp ↦ ?_
    by_contra h
    have h3 := mul_ne_zero_iff.1 h
    refine hp ⟨(p.1 + p.2, p.2), ⟨subset_tsupport _ fun h4 ↦ h3.2 ?_, subset_tsupport _ h3.1⟩, by simp⟩
    dsimp only at h4 ⊢; rw [h4]; rfl
  · exact (hk.comp continuous_snd).mul ((hd.comp continuous_fst).clm_apply (hY.comp (continuous_fst.sub continuous_snd)))
  · refine HasCompactSupport.intro (hdc.isCompact.prod hc.isCompact) fun p hp ↦ ?_
    by_contra h
    have h3 := mul_ne_zero_iff.1 h
    refine hp ⟨subset_tsupport _ fun h4 ↦ h3.2 ?_, subset_tsupport _ h3.1⟩
    rw [h4]; rfl

/-- The derivative of a `C¹` function with compact support has the integral `0`, along each vector. -/
theorem integral_fderiv_eq_zero {χ : V → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (v : V) : ∫ z, fderiv ℝ χ z v ∂μ = 0 := by
  have h1 : Integrable (fun z ↦ fderiv ℝ χ z v) μ := ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    ((hχc.fderiv ℝ).mono fun z hz h ↦ hz (by simp only [h]; rfl))
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (𝕜 := ℝ) (f := fun _ ↦ (1 : ℝ)) (g := χ) (v := v) (by simp) (by simpa using h1)
    (by simpa using hχ.continuous.integrable_of_hasCompactSupport hχc) (fun x _ ↦ by fun_prop) fun x _ ↦ hχ.differentiable one_ne_zero x
  simpa using h

end General

/-! ### The kernels -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- **A kernel of widths `δ` in `t` and `ε` in `x`.** -/
structure IsKernel (μ : Measure (ℝ × E)) (k : ℝ × E → ℝ) (δ ε C : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ k
  compact : HasCompactSupport k
  nonneg : ∀ y, 0 ≤ k y
  integral_eq : ∫ y, k y ∂μ = 1
  small : ∀ y ∈ tsupport k, |y.1| ≤ δ ∧ ‖y.2‖ ≤ ε
  deriv_le : ∫ y, ‖(fderiv ℝ k y).comp (.inr ℝ ℝ E)‖ ∂μ ≤ C / ε

/-- **There are kernels of all widths, with the same constant `C`.** -/
theorem exists_isKernel (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure] : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ k, IsKernel μ k δ ε C := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  let K : ContDiffBump (0 : ℝ × E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set g : ℝ × E → ℝ := K.normed μ with hg
  have hgs : ContDiff ℝ ∞ g := K.contDiff_normed
  have hgc : HasCompactSupport g := K.hasCompactSupport_normed
  have hd : Continuous (fderiv ℝ g) := hgs.continuous_fderiv (by simp)
  have hdi : Integrable (fun y ↦ ‖fderiv ℝ g y‖) μ := hd.norm.integrable_of_hasCompactSupport (hgc.fderiv ℝ).norm
  refine ⟨∫ y, ‖fderiv ℝ g y‖ ∂μ, integral_nonneg fun _ ↦ norm_nonneg _, fun δ ε hδ hε ↦ ?_⟩
  -- the dilation
  let L : (ℝ × E) ≃L[ℝ] (ℝ × E) := (ContinuousLinearEquiv.smulLeft (Units.mk0 δ⁻¹ (inv_ne_zero hδ.ne'))).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 ε⁻¹ (inv_ne_zero hε.ne')))
  have hL : ∀ y, L y = (δ⁻¹ * y.1, ε⁻¹ • y.2) := fun y ↦ rfl
  set f : ℝ × E →ₗ[ℝ] ℝ × E := (L.toLinearEquiv : ℝ × E →ₗ[ℝ] ℝ × E) with hf
  have hfL : ∀ y, f y = L y := fun _ ↦ rfl
  have hdet : LinearMap.det f ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
  set c : ℝ := |LinearMap.det f| with hc
  have hc0 : 0 < c := abs_pos.2 hdet
  have hmap := map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have hint : ∀ F : ℝ × E → ℝ, Continuous F → ∫ y, F (L y) ∂μ = c⁻¹ * ∫ y, F y ∂μ := fun F hF ↦ by
    have h1 : ∫ y, F (L y) ∂μ = ∫ y, F y ∂(Measure.map f μ) :=
      (integral_map (L.continuous.aemeasurable) hF.aestronglyMeasurable).symm
    rw [h1, hmap, integral_smul_measure, abs_inv, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hder : ∀ y v, fderiv ℝ (fun y ↦ c * g (L y)) y v = c * fderiv ℝ g (L y) (L v) := fun y v ↦ by
    have h1 : HasFDerivAt g (fderiv ℝ g (L y)) (L y) := (hgs.differentiable (by simp) _).hasFDerivAt
    have h2 := (h1.comp y L.hasFDerivAt).const_mul c
    have h3 : fderiv ℝ (fun y ↦ c * g (L y)) y = _ := h2.fderiv
    rw [h3]; rfl
  refine ⟨fun y ↦ c * g (L y), contDiff_const.mul (hgs.comp L.contDiff), (hgc.comp_homeomorph L.toHomeomorph).mul_left,
    fun y ↦ mul_nonneg hc0.le (K.nonneg_normed _), ?_, fun y hy ↦ ?_, ?_⟩
  · rw [integral_const_mul, hint g hgs.continuous, hg, K.integral_normed, mul_one, mul_inv_cancel₀ hc0.ne']
  · have hcl : IsClosed {y : ℝ × E | |y.1| ≤ δ ∧ ‖y.2‖ ≤ ε} :=
      (isClosed_le continuous_fst.abs continuous_const).inter (isClosed_le continuous_snd.norm continuous_const)
    refine closure_minimal (fun y hy ↦ ?_) hcl hy
    have h1 : L y ∈ Function.support (K.normed μ) := fun h ↦ hy (by simp only [hg, h, mul_zero])
    rw [K.support_normed_eq, mem_ball_zero_iff, hL, Prod.norm_def, max_lt_iff, norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ),
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)] at h1
    have h2 : δ⁻¹ * |y.1| < 1 := h1.1
    have h3 : ε⁻¹ * ‖y.2‖ < 1 := h1.2
    rw [inv_mul_lt_iff₀ hδ, mul_one] at h2
    rw [inv_mul_lt_iff₀ hε, mul_one] at h3
    exact ⟨h2.le, h3.le⟩
  · have h1 : ∀ y, ‖(fderiv ℝ (fun y ↦ c * g (L y)) y).comp (.inr ℝ ℝ E)‖ = c * (ε⁻¹ * ‖(fderiv ℝ g (L y)).comp (.inr ℝ ℝ E)‖) := fun y ↦ by
      have h2 : (fderiv ℝ (fun y ↦ c * g (L y)) y).comp (.inr ℝ ℝ E) = (c * ε⁻¹) • (fderiv ℝ g (L y)).comp (.inr ℝ ℝ E) := by
        ext e
        have hLe : L (0, e) = ε⁻¹ • ((0 : ℝ), e) := by rw [hL]; simp
        change fderiv ℝ (fun y ↦ c * g (L y)) y (0, e) = c * ε⁻¹ * fderiv ℝ g (L y) (0, e)
        rw [hder, hLe, map_smul, smul_eq_mul, mul_assoc]
      rw [h2, norm_smul, Real.norm_of_nonneg (mul_nonneg hc0.le (inv_pos.2 hε).le), mul_assoc]
    have hd' : Continuous fun y ↦ ‖(fderiv ℝ g y).comp (.inr ℝ ℝ E)‖ := (hd.clm_comp continuous_const).norm
    simp only [h1]
    rw [integral_const_mul, integral_const_mul, hint (fun y ↦ ‖(fderiv ℝ g y).comp (.inr ℝ ℝ E)‖) hd']
    have h2 : ∫ y, ‖(fderiv ℝ g y).comp (.inr ℝ ℝ E)‖ ∂μ ≤ ∫ y, ‖fderiv ℝ g y‖ ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdi (Eventually.of_forall fun y ↦ ?_)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E))
    calc c * (ε⁻¹ * (c⁻¹ * ∫ y, ‖(fderiv ℝ g y).comp (.inr ℝ ℝ E)‖ ∂μ)) = ε⁻¹ * ∫ y, ‖(fderiv ℝ g y).comp (.inr ℝ ℝ E)‖ ∂μ := by field_simp
      _ ≤ ε⁻¹ * ∫ y, ‖fderiv ℝ g y‖ ∂μ := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hε).le
      _ = _ := by rw [div_eq_inv_mul]

end Causal.HolderTransport
