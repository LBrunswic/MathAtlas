import Lorentz.OsgoodWavesN.Mollify
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The weak equation in other coordinates of class `C¹`

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`), step 2 of the hand proof. **No label is marked.**

* `IsChange μ₁ μ₂ τ J`: `τ` is a `C¹` diffeomorphism between an open set of `E₁` and one of `E₂`, and `J > 0` is its Jacobian: the formula of change of variables holds. `isChange_of_det`: for `E₁ = E₂`, with `J = |det dτ|`.
* **`IsChange.isH1On`**: a function `u` of `H¹`, with the weak derivative `D`, composed with `τ` is in `H¹`, with the weak derivative `D(τ x) ∘ dτ_x`, on the open sets with compact closure.
* **`IsChange.isWeakOn`**: the equation with the coefficients `A` becomes the equation with coefficients `A₁`, if `(α ∘ dτ)(A₁ (β ∘ dτ)) = k J α(A β)` for a constant `k`.

## The proof

Near a compact set, `u` is a limit in `H¹` of smooth functions `u_k`. `u_k ∘ τ` is of class `C¹`, and the integration by parts holds for it. For the equation, `ψ ∘ τ⁻¹` is a test function of class `C¹`
(`IsWeakOn.integral_eq_C1`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodWavesN

universe w

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [FiniteDimensional ℝ E₂]
  {μ₁ : Measure E₁} [μ₁.IsAddHaarMeasure] {μ₂ : Measure E₂} [μ₂.IsAddHaarMeasure]

/-- **A change of variables of class `C¹`**, `τ`, with the Jacobian `J`. -/
structure IsChange (μ₁ : Measure E₁) (μ₂ : Measure E₂) (τ : OpenPartialHomeomorph E₁ E₂) (J : E₁ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 τ τ.source
  contDiffOn_symm : ContDiffOn ℝ 1 τ.symm τ.target
  continuousOn : ContinuousOn J τ.source
  pos : ∀ x ∈ τ.source, 0 < J x
  lintegral_eq : ∀ g : E₂ → ENNReal, ∫⁻ y in τ.target, g y ∂μ₂ = ∫⁻ x in τ.source, ENNReal.ofReal (J x) * g (τ x) ∂μ₁
  integral_eq : ∀ g : E₂ → ℝ, ∫ y in τ.target, g y ∂μ₂ = ∫ x in τ.source, J x * g (τ x) ∂μ₁

/-- On one space, the Jacobian is `|det dτ|`. -/
theorem isChange_of_det {τ : OpenPartialHomeomorph E₁ E₁} (h : ContDiffOn ℝ 1 τ τ.source) (h' : ContDiffOn ℝ 1 τ.symm τ.target) : IsChange μ₁ μ₁ τ fun x ↦ |(fderiv ℝ τ x).det| := by
  have hd : ∀ x ∈ τ.source, HasFDerivAt τ (fderiv ℝ τ x) x := fun x hx ↦ ((h.contDiffAt (τ.open_source.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hd' : ∀ y ∈ τ.target, HasFDerivAt τ.symm (fderiv ℝ τ.symm y) y := fun y hy ↦ ((h'.contDiffAt (τ.open_target.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  have himg : τ '' τ.source = τ.target := τ.image_source_eq_target
  refine ⟨h, h', ?_, fun x hx ↦ abs_pos.2 ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  · exact (ContinuousLinearMap.continuous_det.comp_continuousOn (h.continuousOn_fderiv_of_isOpen τ.open_source le_rfl)).abs
  · have h1 : (fderiv ℝ τ.symm (τ x)).comp (fderiv ℝ τ x) = ContinuousLinearMap.id ℝ E₁ := by
      have h2 := (hd' _ (τ.map_source hx)).comp x (hd x hx)
      refine h2.unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq ?_)
      filter_upwards [τ.open_source.mem_nhds hx] with z hz using τ.left_inv hz
    intro h0
    have h3 := congrArg ContinuousLinearMap.det h1
    have h4 : ((fderiv ℝ τ.symm (τ x)).comp (fderiv ℝ τ x)).det = (fderiv ℝ τ.symm (τ x)).det * (fderiv ℝ τ x).det := by
      change LinearMap.det _ = LinearMap.det _ * LinearMap.det _
      rw [← LinearMap.det_comp]; rfl
    rw [h4, h0, mul_zero] at h3
    have h5 : (ContinuousLinearMap.id ℝ E₁).det = 1 := by change LinearMap.det _ = 1; exact LinearMap.det_id
    rw [h5] at h3; exact zero_ne_one h3
  · rw [← himg]
    exact lintegral_image_eq_lintegral_abs_det_fderiv_mul μ₁ τ.open_source.measurableSet (fun x hx ↦ (hd x hx).hasFDerivWithinAt) τ.injOn g
  · rw [← himg]
    exact integral_image_eq_integral_abs_det_fderiv_smul μ₁ τ.open_source.measurableSet (fun x hx ↦ (hd x hx).hasFDerivWithinAt) τ.injOn g

omit [MeasurableSpace E₂] [BorelSpace E₂] in
/-- **A smooth cut-off**: `1` near a compact set, with compact support in a neighbourhood. -/
theorem exists_cutoff {K W : Set E₂} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) : ∃ χ : E₂ → ℝ, IsTest ∞ χ W ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) := by
  haveI : ProperSpace E₂ := FiniteDimensional.proper_real E₂
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK hW hKW
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, E₂) hK.isClosed hKL
  have h1 : tsupport (f : E₂ → ℝ) ⊆ L := closure_minimal (fun x hx ↦ by by_contra hc; exact hx (hf0 x hc)) hL.isClosed
  exact ⟨f, ⟨f.contMDiff.contDiff, hL.of_isClosed_subset (isClosed_tsupport _) h1, h1.trans hLW⟩, hf1⟩

omit [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [μ₁.IsAddHaarMeasure] in
theorem aemeasurable_source (τ : OpenPartialHomeomorph E₁ E₂) : AEMeasurable τ (μ₁.restrict τ.source) := τ.continuousOn.aemeasurable τ.open_source.measurableSet

namespace IsChange

variable {τ : OpenPartialHomeomorph E₁ E₂} {J : E₁ → ℝ} (h : IsChange μ₁ μ₂ τ J)
include h

omit [BorelSpace E₁] [FiniteDimensional ℝ E₁] [BorelSpace E₂] [FiniteDimensional ℝ E₂] [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
theorem hasFDerivAt {x : E₁} (hx : x ∈ τ.source) : HasFDerivAt τ (fderiv ℝ τ x) x :=
  ((h.contDiffOn.contDiffAt (τ.open_source.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt

omit [BorelSpace E₁] [FiniteDimensional ℝ E₁] [BorelSpace E₂] [FiniteDimensional ℝ E₂] [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
theorem continuousOn_fderiv : ContinuousOn (fderiv ℝ τ) τ.source := h.contDiffOn.continuousOn_fderiv_of_isOpen τ.open_source le_rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
/-- Null sets are sent to null sets. -/
theorem ae_comp {P : E₂ → Prop} (hP : ∀ᵐ y ∂μ₂, y ∈ τ.target → P y) : ∀ᵐ x ∂μ₁, x ∈ τ.source → P (τ x) := by
  set N := toMeasurable μ₂ {y | ¬ (y ∈ τ.target → P y)} with hN
  have hN0 : μ₂ N = 0 := by rw [hN, measure_toMeasurable]; exact hP
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have h1 := h.lintegral_eq (N.indicator 1)
  have h2 : ∫⁻ y in τ.target, N.indicator 1 y ∂μ₂ = 0 := by
    rw [lintegral_indicator_one hNm]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hN0.le) bot_le
  rw [h2] at h1
  have h3 : AEMeasurable (fun x ↦ ENNReal.ofReal (J x) * N.indicator 1 (τ x)) (μ₁.restrict τ.source) :=
    (h.continuousOn.aemeasurable τ.open_source.measurableSet).ennreal_ofReal.mul ((measurable_one.indicator hNm).comp_aemeasurable (aemeasurable_source (μ₁ := μ₁) τ))
  have h4 := (ae_restrict_iff' τ.open_source.measurableSet).1 ((lintegral_eq_zero_iff' h3).1 h1.symm)
  filter_upwards [h4] with x hx hxs
  by_contra hc
  have h5 : τ x ∈ N := subset_toMeasurable _ _ fun h6 ↦ hc (h6 (τ.map_source hxs))
  have h6 := hx hxs
  simp only [indicator_of_mem h5, Pi.one_apply, mul_one, Pi.zero_apply, ENNReal.ofReal_eq_zero] at h6
  exact absurd (h.pos x hxs) (not_lt.2 h6)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
theorem aestronglyMeasurable_comp {Y : Type*} [TopologicalSpace Y] {F : E₂ → Y} (hF : AEStronglyMeasurable F (μ₂.restrict τ.target)) :
    AEStronglyMeasurable (fun x ↦ F (τ x)) (μ₁.restrict τ.source) := by
  obtain ⟨g, hg, hFg⟩ := hF
  refine ⟨fun x ↦ g ((aemeasurable_source (μ₁ := μ₁) τ).mk τ x), hg.comp_measurable (aemeasurable_source (μ₁ := μ₁) τ).measurable_mk, ?_⟩
  have h1 := h.ae_comp ((ae_restrict_iff' τ.open_target.measurableSet).1 hFg)
  filter_upwards [(ae_restrict_iff' τ.open_source.measurableSet).2 h1, (aemeasurable_source (μ₁ := μ₁) τ).ae_eq_mk] with x h2 h3
  rw [h2, h3]

omit [FiniteDimensional ℝ E₁] [BorelSpace E₂] [FiniteDimensional ℝ E₂] [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
/-- **The `L²` norm of `F ∘ τ` on a compact set is bounded by that of `F`.** -/
theorem exists_eLpNorm_comp_le {K : Set E₁} (hK : IsCompact K) (hKs : K ⊆ τ.source) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type w} [NormedAddCommGroup Y] (F : E₂ → Y),
    eLpNorm (fun x ↦ F (τ x)) 2 (μ₁.restrict K) ≤ ENNReal.ofReal C * eLpNorm F 2 (μ₂.restrict τ.target) := by
  obtain ⟨j, hj, hJ⟩ : ∃ j > 0, ∀ x ∈ K, j ≤ J x := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (h.continuousOn.mono hKs)
      exact ⟨J x₀, h.pos _ (hKs hx₀), fun x hx ↦ hmin hx⟩
  refine ⟨(j⁻¹) ^ (1 / 2 : ℝ), by positivity, fun {Y} _ F ↦ ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.ofReal_rpow_of_pos (by positivity),
    show (2 : ENNReal).toReal = 2 by norm_num, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [h.lintegral_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' hK.measurableSet fun x hx ↦ ?_).trans (lintegral_mono_set hKs)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine le_mul_of_one_le_left' ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_eq_inv_mul, le_div_iff₀ hj, one_mul]
  exact hJ x hx

section Comp

variable {W₁ K : Set E₁} {W₂ : Set E₂}

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
theorem memLp_comp {Y : Type w} [NormedAddCommGroup Y] {F : E₂ → Y} (hF : MemLp F 2 (μ₂.restrict W₂)) (hW₂ : MeasurableSet W₂) (hK : IsCompact K) (hKs : K ⊆ τ.source) (hWK : W₁ ⊆ K)
    (hW₁ : MeasurableSet W₁) (hWW : ∀ x ∈ W₁, τ x ∈ W₂) : MemLp (fun x ↦ F (τ x)) 2 (μ₁.restrict W₁) := by
  obtain ⟨C, hC, hb⟩ := h.exists_eLpNorm_comp_le hK hKs
  have h1 : MemLp (W₂.indicator F) 2 μ₂ := (memLp_indicator_iff_restrict hW₂).2 hF
  have h2 : MemLp (fun x ↦ W₂.indicator F (τ x)) 2 (μ₁.restrict W₁) := by
    refine ⟨(h.aestronglyMeasurable_comp h1.1.restrict).mono_measure (Measure.restrict_mono (hWK.trans hKs) le_rfl), ?_⟩
    refine lt_of_le_of_lt ((eLpNorm_mono_measure _ (Measure.restrict_mono hWK le_rfl)).trans (hb _)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt h1.2
  refine h2.ae_eq ((ae_restrict_iff' hW₁).2 (Eventually.of_forall fun x hx ↦ indicator_of_mem (hWW x hx) _))

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [μ₂.IsAddHaarMeasure] in
/-- The integral on a compact set of `‖F ∘ τ‖`. -/
theorem exists_integral_comp_le (hK : IsCompact K) (hKs : K ⊆ τ.source) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type w} [NormedAddCommGroup Y] (F : E₂ → Y) (ε : ℝ), 0 ≤ ε → AEStronglyMeasurable F μ₂ →
    eLpNorm F 2 μ₂ ≤ ENNReal.ofReal ε → ∫ x in K, ‖F (τ x)‖ ∂μ₁ ≤ C * ε := by
  obtain ⟨C, hC, hb⟩ := h.exists_eLpNorm_comp_le hK hKs
  set m := (μ₁ K ^ (1 / 2 : ℝ)).toReal with hm
  have hfin : μ₁ K ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  refine ⟨C * m, by positivity, fun {Y} _ F ε hε hFm hF ↦ ?_⟩
  have hm1 : AEStronglyMeasurable (fun x ↦ F (τ x)) (μ₁.restrict K) := (h.aestronglyMeasurable_comp hFm.restrict).mono_measure (Measure.restrict_mono hKs le_rfl)
  have h1 : eLpNorm (fun x ↦ F (τ x)) 1 (μ₁.restrict K) ≤ ENNReal.ofReal (C * m * ε) := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ENNReal) ≤ 2) hm1).trans ?_
    rw [Measure.restrict_apply_univ]
    have h2 : (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal : ℝ) = 1 / 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_toReal hfin, ← hm, mul_right_comm, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left ((hb F).trans ?_) _
    rw [ENNReal.ofReal_mul hC]
    exact mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hF) _
  rw [integral_norm_eq_lintegral_enorm hm1, ← eLpNorm_one_eq_lintegral_enorm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [μ₂.IsAddHaarMeasure] in
theorem integrableOn_comp {Y : Type w} [NormedAddCommGroup Y] {F : E₂ → Y} (hF : MemLp F 2 μ₂) (hK : IsCompact K) (hKs : K ⊆ τ.source) : IntegrableOn (fun x ↦ F (τ x)) K μ₁ :=
  integrableOn_of_memLp (h.memLp_comp (W₂ := univ) (by rwa [Measure.restrict_univ]) MeasurableSet.univ hK hKs Subset.rfl hK.measurableSet fun _ _ ↦ trivial) hK Subset.rfl

omit [BorelSpace E₂] [FiniteDimensional ℝ E₂] [μ₂.IsAddHaarMeasure] in
/-- Integration by parts for `m ∘ τ`, `m` of class `C¹`. -/
theorem integral_eq_neg {m : E₂ → ℝ} {m' : E₂ → E₂ →L[ℝ] ℝ} (hm : ∀ y, HasFDerivAt m (m' y) y) (hm' : Continuous m') {ψ : E₁ → ℝ} (hψ : IsTest 1 ψ τ.source) (v : E₁) :
    ∫ x, ψ x * m' (τ x) (fderiv ℝ τ x v) ∂μ₁ = -∫ x, m (τ x) * fderiv ℝ ψ x v ∂μ₁ := by
  have hmc : Continuous m := continuous_iff_continuousAt.2 fun y ↦ (hm y).continuousAt
  have hd : ∀ x ∈ tsupport ψ, HasFDerivAt (fun x ↦ m (τ x)) ((m' (τ x)).comp (fderiv ℝ τ x)) x := fun x hx ↦ (hm (τ x)).comp x (h.hasFDerivAt (hψ.subset hx))
  have hτ : ContinuousOn τ (tsupport ψ) := τ.continuousOn.mono hψ.subset
  have i1 : IntegrableOn (fun x ↦ m (τ x)) (tsupport ψ) μ₁ := (hmc.comp_continuousOn hτ).integrableOn_compact hψ.compact
  have i2 : IntegrableOn (fun x ↦ m' (τ x)) (tsupport ψ) μ₁ := (hm'.comp_continuousOn hτ).integrableOn_compact hψ.compact
  have h0 : ∀ x ∉ tsupport ψ, ψ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have e1 : ∀ x, fderiv ℝ (fun x ↦ m (τ x)) x v * ψ x = ψ x * m' (τ x) (fderiv ℝ τ x v) := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · rw [(hd x hx).fderiv]; exact mul_comm _ _
    · rw [h0 x hx, mul_zero, zero_mul]
  have j1 : Integrable (fun x ↦ ψ x * m' (τ x) (fderiv ℝ τ x v)) μ₁ :=
    (integrable_apply (V := fun x ↦ ψ x • fderiv ℝ τ x v) hψ.compact i2 (hψ.contDiff.continuous.continuousOn.smul ((h.continuousOn_fderiv.mono hψ.subset).clm_apply continuousOn_const))
      fun x hx ↦ by rw [h0 x hx, zero_smul]).congr (Eventually.of_forall fun x ↦ by simp)
  have j2 : Integrable (fun x ↦ m (τ x) * fderiv ℝ ψ x v) μ₁ :=
    (integrable_smul (F := fun x ↦ m (τ x)) (χ := fun x ↦ fderiv ℝ ψ x v) hψ.compact i1 ((hψ.continuous_fderiv le_rfl).clm_apply continuous_const).continuousOn
      fun x hx ↦ by rw [fderiv_eq_zero_of_notMem_tsupport hx]; rfl).congr (Eventually.of_forall fun x ↦ by simp [mul_comm])
  have j3 : Integrable (fun x ↦ m (τ x) * ψ x) μ₁ :=
    (integrable_smul (F := fun x ↦ m (τ x)) (χ := ψ) hψ.compact i1 hψ.contDiff.continuous.continuousOn h0).congr (Eventually.of_forall fun x ↦ by simp [mul_comm])
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ₁) (f := fun x ↦ m (τ x)) (g := ψ) (v := v) (j1.congr (Eventually.of_forall fun x ↦ (e1 x).symm)) j2 j3
    (fun x hx ↦ (hd x hx).differentiableAt) fun x _ ↦ (hψ.hasFDerivAt le_rfl x).differentiableAt
  simp only [e1] at h1
  rw [h1, neg_neg]

/-- **A function of `H¹` in other coordinates of class `C¹`.** -/
theorem isH1On {u : E₂ → ℝ} {D : E₂ → E₂ →L[ℝ] ℝ} (hu : IsH1On μ₂ u D W₂) (hW₂ : IsOpen W₂) (hK : IsCompact K) (hKs : K ⊆ τ.source) (hW₁ : IsOpen W₁) (hWK : W₁ ⊆ K)
    (hWW : ∀ x ∈ W₁, τ x ∈ W₂) : IsH1On μ₁ (fun x ↦ u (τ x)) (fun x ↦ D (τ x) ∘L fderiv ℝ τ x) W₁ := by
  refine ⟨h.memLp_comp hu.memLp hW₂.measurableSet hK hKs hWK hW₁.measurableSet hWW, ?_, fun ψ hψ v ↦ ?_⟩
  · have h1 := h.memLp_comp hu.memLp_deriv hW₂.measurableSet hK hKs hWK hW₁.measurableSet hWW
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h.continuousOn_fderiv.mono hKs)
    refine MemLp.of_le_mul (c := C) h1 ?_ ((ae_restrict_iff' hW₁.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_))
    · exact isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
        (h1.aestronglyMeasurable.prodMk ((h.continuousOn_fderiv.mono (hWK.trans hKs)).aestronglyMeasurable hW₁.measurableSet))
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x (hWK hx)) (norm_nonneg _)
  · have hψs : IsTest 1 ψ τ.source := (hψ.mono (hWK.trans hKs)).of_le (by norm_cast)
    have h11 : (1 : ℕ∞ω) ≤ ∞ := by norm_cast
    set K₀ := tsupport ψ with hK₀
    have hKc : IsCompact K₀ := hψ.compact
    obtain ⟨χ, hχ, hχ1⟩ := exists_cutoff (hKc.image_of_continuousOn (τ.continuousOn.mono hψs.subset)) hW₂ (by rintro _ ⟨x, hx, rfl⟩; exact hWW x (hψ.subset hx))
    have hv := hu.mul hW₂.measurableSet hχ
    set w : E₂ → ℝ := fun x ↦ χ x * u x with hw
    set D' : E₂ → E₂ →L[ℝ] ℝ := fun x ↦ χ x • D x + u x • fderiv ℝ χ x with hD'
    have hw2 : MemLp w 2 μ₂ := by have := hv.memLp; rwa [Measure.restrict_univ] at this
    have hD2 : MemLp D' 2 μ₂ := by have := hv.memLp_deriv; rwa [Measure.restrict_univ] at this
    have hloc : ∀ x ∈ K₀, u (τ x) = w (τ x) ∧ D (τ x) = D' (τ x) := fun x hx ↦ by
      have h1 := Filter.Eventually.filter_mono (nhds_le_nhdsSet (mem_image_of_mem τ hx)) hχ1
      have h2 : fderiv ℝ χ (τ x) = 0 := by
        have h3 : χ =ᶠ[𝓝 (τ x)] fun _ ↦ 1 := h1
        rw [h3.fderiv_eq, fderiv_fun_const]; rfl
      simp only [hw, hD', h1.self_of_nhds, h2, one_mul, one_smul, smul_zero, add_zero, and_self]
    have e1 : ∫ x, ψ x * (D (τ x) ∘L fderiv ℝ τ x) v ∂μ₁ = ∫ x, ψ x * D' (τ x) (fderiv ℝ τ x v) ∂μ₁ := integral_congr_ae (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ K₀
      · simp only [(hloc x hx).2]; rfl
      · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul])
    have e2 : ∫ x, u (τ x) * fderiv ℝ ψ x v ∂μ₁ = ∫ x, w (τ x) * fderiv ℝ ψ x v ∂μ₁ := integral_congr_ae (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ K₀
      · simp only [(hloc x hx).1]
      · simp only [fderiv_eq_zero_of_notMem_tsupport hx, zero_apply, mul_zero])
    rw [e1, e2, ← sub_eq_zero, sub_neg_eq_add]
    -- the bounds
    have hVc : ContinuousOn (fun x ↦ ψ x • fderiv ℝ τ x v) K₀ := hψ.contDiff.continuous.continuousOn.smul ((h.continuousOn_fderiv.mono hψs.subset).clm_apply continuousOn_const)
    have hV0 : ∀ x ∉ K₀, ψ x • fderiv ℝ τ x v = 0 := fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    have hdc : ContinuousOn (fun x ↦ fderiv ℝ ψ x v) K₀ := ((hψ.continuous_fderiv h11).clm_apply continuous_const).continuousOn
    have hd0 : ∀ x ∉ K₀, fderiv ℝ ψ x v = 0 := fun x hx ↦ by rw [fderiv_eq_zero_of_notMem_tsupport hx]; rfl
    obtain ⟨M₁, hM₁⟩ := hKc.exists_bound_of_continuousOn hVc
    obtain ⟨M₂, hM₂⟩ := hKc.exists_bound_of_continuousOn hdc
    obtain ⟨C₁, hC₁, hb₁⟩ := h.exists_integral_comp_le hKc hψs.subset
    obtain ⟨C₂, hC₂, hb₂⟩ := h.exists_integral_comp_le hKc hψs.subset
    have iD : ∀ {G : E₂ → E₂ →L[ℝ] ℝ}, MemLp G 2 μ₂ → Integrable (fun x ↦ G (τ x) (ψ x • fderiv ℝ τ x v)) μ₁ := fun {G} hG ↦ integrable_apply hKc (h.integrableOn_comp hG hKc hψs.subset) hVc hV0
    have iw : ∀ {G : E₂ → ℝ}, MemLp G 2 μ₂ → Integrable (fun x ↦ G (τ x) * fderiv ℝ ψ x v) μ₁ := fun {G} hG ↦
      (integrable_smul (F := fun x ↦ G (τ x)) (χ := fun x ↦ fderiv ℝ ψ x v) hKc (h.integrableOn_comp hG hKc hψs.subset) hdc hd0).congr (Eventually.of_forall fun x ↦ by simp [mul_comm])
    refine eq_zero_of_forall_le (C := |M₁| * C₁ + |M₂| * C₂) (by positivity) fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hm1⟩ := exists_eLpNorm_moll_sub_le hw2 hε
    obtain ⟨δ₂, hδ₂, hm2⟩ := exists_eLpNorm_moll_sub_le hD2 hε
    obtain ⟨ρ, hρ⟩ := exists_isKernel μ₂ (lt_min hδ₁ hδ₂)
    have n1 := hm1 _ (min_le_left _ _) ρ hρ
    have n2 := hm2 _ (min_le_right _ _) ρ hρ
    have hmd := hρ.hasFDerivAt_moll hv
    have hmc : Continuous (moll μ₂ ρ D') := by
      have := hρ.compact.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ.contDiff.continuous (hD2.locallyIntegrable (by norm_num))
      refine this.congr fun x ↦ ?_
      rw [convolution_eq_swap]; rfl
    have hwc : Continuous (moll μ₂ ρ w) := continuous_iff_continuousAt.2 fun y ↦ (hmd y).continuousAt
    have g1 : MemLp (fun y ↦ moll μ₂ ρ w y - w y) 2 μ₂ := ⟨hwc.aestronglyMeasurable.sub hw2.1, n1.trans_lt ENNReal.ofReal_lt_top⟩
    have g2 : MemLp (fun y ↦ moll μ₂ ρ D' y - D' y) 2 μ₂ := ⟨hmc.aestronglyMeasurable.sub hD2.1, n2.trans_lt ENNReal.ofReal_lt_top⟩
    have hibp := h.integral_eq_neg hmd hmc hψs v
    have s1 : ∫ x, ψ x * D' (τ x) (fderiv ℝ τ x v) ∂μ₁ = ∫ x, ψ x * moll μ₂ ρ D' (τ x) (fderiv ℝ τ x v) ∂μ₁ - ∫ x, (moll μ₂ ρ D' (τ x) - D' (τ x)) (ψ x • fderiv ℝ τ x v) ∂μ₁ := by
      have a1 := iD hD2
      have a2 := iD g2
      have a3 : ∫ x, ψ x * moll μ₂ ρ D' (τ x) (fderiv ℝ τ x v) ∂μ₁ = ∫ x, (D' (τ x) (ψ x • fderiv ℝ τ x v) + (moll μ₂ ρ D' (τ x) - D' (τ x)) (ψ x • fderiv ℝ τ x v)) ∂μ₁ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by simp; ring)
      rw [a3, integral_add a1 a2, add_sub_cancel_right]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
    have s2 : ∫ x, w (τ x) * fderiv ℝ ψ x v ∂μ₁ = ∫ x, moll μ₂ ρ w (τ x) * fderiv ℝ ψ x v ∂μ₁ - ∫ x, (moll μ₂ ρ w (τ x) - w (τ x)) * fderiv ℝ ψ x v ∂μ₁ := by
      have a1 := iw hw2
      have a2 := iw g1
      have a3 : ∫ x, moll μ₂ ρ w (τ x) * fderiv ℝ ψ x v ∂μ₁ = ∫ x, (w (τ x) * fderiv ℝ ψ x v + (moll μ₂ ρ w (τ x) - w (τ x)) * fderiv ℝ ψ x v) ∂μ₁ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      rw [a3, integral_add a1 a2, add_sub_cancel_right]
    have b1 := abs_integral_apply_le (D := fun x ↦ moll μ₂ ρ D' (τ x) - D' (τ x)) hKc (h.integrableOn_comp g2 hKc hψs.subset) hV0 (ε := |M₁|) fun x hx ↦ (hM₁ x hx).trans (le_abs_self _)
    have b2 := abs_integral_mul_le (F := fun x ↦ moll μ₂ ρ w (τ x) - w (τ x)) hKc (h.integrableOn_comp g1 hKc hψs.subset) hd0 (ε := |M₂|) fun x hx ↦ (hM₂ x hx).trans (le_abs_self _)
    have b3 := hb₁ (fun y ↦ moll μ₂ ρ D' y - D' y) ε hε.le g2.1 n2
    have b4 := hb₂ (fun y ↦ moll μ₂ ρ w y - w y) ε hε.le g1.1 n1
    have b5 := mul_le_mul_of_nonneg_left b3 (abs_nonneg M₁)
    have b6 := mul_le_mul_of_nonneg_left b4 (abs_nonneg M₂)
    rw [s1, s2, hibp]
    have e3 : ∀ a b c : ℝ, -a - b + (a - c) = -b - c := fun a b c ↦ by ring
    rw [e3]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith

/-- **The weak equation in other coordinates of class `C¹`.** -/
theorem isWeakOn {u : E₂ → ℝ} {D : E₂ → E₂ →L[ℝ] ℝ} {A : E₂ → (E₂ →L[ℝ] ℝ) →L[ℝ] E₂} {A₁ : E₁ → (E₁ →L[ℝ] ℝ) →L[ℝ] E₁} (hu : IsWeakOn μ₂ A u D W₂) (hW₂ : IsOpen W₂) (hA : ContinuousOn A W₂)
    (hK : IsCompact K) (hKs : K ⊆ τ.source) (hW₁ : IsOpen W₁) (hWK : W₁ ⊆ K) (hWW : ∀ x ∈ W₁, τ x ∈ W₂) {k : ℝ}
    (hA₁ : ∀ x ∈ W₁, ∀ α β : E₂ →L[ℝ] ℝ, (α ∘L fderiv ℝ τ x) (A₁ x (β ∘L fderiv ℝ τ x)) = k * (J x * α (A (τ x) β))) :
    IsWeakOn μ₁ A₁ (fun x ↦ u (τ x)) (fun x ↦ D (τ x) ∘L fderiv ℝ τ x) W₁ := by
  refine ⟨h.isH1On hu.toIsH1On hW₂ hK hKs hW₁ hWK hWW, fun ψ hψ ↦ ?_⟩
  have hψs : IsTest 1 ψ τ.source := (hψ.mono (hWK.trans hKs)).of_le (by norm_cast)
  have hψ1 : IsTest 1 ψ W₁ := hψ.of_le (by norm_cast)
  set K₀ := tsupport ψ with hK₀
  have hK₂ : IsCompact (τ '' K₀) := hψ.compact.image_of_continuousOn (τ.continuousOn.mono hψs.subset)
  have hK₂t : τ '' K₀ ⊆ τ.target := by rintro _ ⟨x, hx, rfl⟩; exact τ.map_source (hψs.subset hx)
  -- the test function in the other coordinates
  set ψ₂ : E₂ → ℝ := τ.target.indicator fun y ↦ ψ (τ.symm y) with hψ₂
  have h0 : ∀ y ∉ τ '' K₀, ψ₂ y = 0 := fun y hy ↦ by
    by_cases hyt : y ∈ τ.target
    · rw [hψ₂, indicator_of_mem hyt]
      exact image_eq_zero_of_notMem_tsupport fun hc ↦ hy ⟨_, hc, τ.right_inv hyt⟩
    · exact indicator_of_notMem hyt _
  have hcomp : ∀ x ∈ τ.source, ψ₂ (τ x) = ψ x := fun x hx ↦ by
    rw [hψ₂, indicator_of_mem (τ.map_source hx), τ.left_inv hx]
  have hψ₂C : ContDiff ℝ 1 ψ₂ := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hyt : y ∈ τ.target
    · have h1 : ContDiffAt ℝ 1 (fun y ↦ ψ (τ.symm y)) y := hψ1.contDiff.contDiffAt.comp y (h.contDiffOn_symm.contDiffAt (τ.open_target.mem_nhds hyt))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [τ.open_target.mem_nhds hyt] with z hz using indicator_of_mem hz _
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hK₂.isClosed.isOpen_compl.mem_nhds fun hc ↦ hyt (hK₂t hc)] with z hz using h0 z hz
  have hsupp : tsupport ψ₂ ⊆ τ '' K₀ := closure_minimal (fun y hy ↦ by by_contra hc; exact hy (h0 y hc)) hK₂.isClosed
  have hψ₂t : IsTest 1 ψ₂ W₂ := ⟨hψ₂C, hK₂.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans (by rintro _ ⟨x, hx, rfl⟩; exact hWW x (hψ.subset hx))⟩
  have h1 := hu.integral_eq_C1 hW₂ hA hψ₂t
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := τ.target) (fun y hy ↦ by
    rw [fderiv_eq_zero_of_notMem_tsupport fun hc ↦ hy (hK₂t (hsupp hc)), map_zero, map_zero]), h.integral_eq] at h1
  have h2 : ∫ x, (D (τ x) ∘L fderiv ℝ τ x) (A₁ x (fderiv ℝ ψ x)) ∂μ₁ = ∫ x in τ.source, k * (J x * D (τ x) (A (τ x) (fderiv ℝ ψ₂ (τ x)))) ∂μ₁ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := τ.source) fun x hx ↦ by rw [fderiv_eq_zero_of_notMem_tsupport fun hc ↦ hx (hψs.subset hc), map_zero, map_zero]]
    refine setIntegral_congr_fun τ.open_source.measurableSet fun x hx ↦ ?_
    have h3 : fderiv ℝ ψ x = fderiv ℝ ψ₂ (τ x) ∘L fderiv ℝ τ x := by
      have h4 := ((hψ₂C.differentiable one_ne_zero (τ x)).hasFDerivAt).comp x (h.hasFDerivAt hx)
      refine (hψ1.hasFDerivAt le_rfl x).unique (h4.congr_of_eventuallyEq ?_)
      filter_upwards [τ.open_source.mem_nhds hx] with z hz using (hcomp z hz).symm
    by_cases hxW : x ∈ W₁
    · rw [h3, hA₁ x hxW]
    · have h5 : fderiv ℝ ψ₂ (τ x) = 0 := fderiv_eq_zero_of_notMem_tsupport fun hc ↦ by
        obtain ⟨z, hz, hzx⟩ := hsupp hc
        exact hxW (τ.injOn (hψs.subset hz) hx hzx ▸ hψ.subset hz)
      simp only [hψ.fderiv_eq_zero hxW, h5, map_zero, mul_zero]
  rw [h2, integral_const_mul, h1, mul_zero]

end Comp

end IsChange

end Lorentz.OsgoodWavesN
