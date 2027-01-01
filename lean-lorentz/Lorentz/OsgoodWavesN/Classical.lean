import Lorentz.OsgoodWavesN.Equation
import Mathlib.LinearAlgebra.Trace

/-!
# For a metric of class `C¹` and a function of class `C²` the weak equation is the equation

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`). **No label is marked.** A check of the definition of `WaveNear`; nothing else uses it.

* `waveDiv G u x = div (√|det G| G⁻¹ du)(x)`: the trace of the differential of the vector field `√|g| g^{ij} ∂_j u`.
* **`waveNear_iff_waveDiv`**: if `G` is of class `C¹` and `u` of class `C²` near `p`, `WaveNear G u p` iff `waveDiv G u = 0` near `p`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory Module
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodWavesN

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **`div (√|det G| G⁻¹ du)`**: in coordinates, `∂_i (√|g| g^{ij} ∂_j u)`. -/
def waveDiv (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : E → ℝ) (x : E) : ℝ := LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ fluxOp (G y) (fderiv ℝ u y)) x : E →ₗ[ℝ] E)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The product of a function which is continuous on `W` by a continuous function with support in a compact subset of `W`. -/
theorem integrable_mul_test {W K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) {f χ : E → ℝ} (hf : ContinuousOn f W) (hχ : ContinuousOn χ W) (h0 : ∀ x ∉ K, χ x = 0) : Integrable (fun x ↦ f x * χ x) μ :=
  (integrable_smul (F := f) hK ((hf.mono hKW).integrableOn_compact hK) (hχ.mono hKW) h0).congr (Eventually.of_forall fun x ↦ by simp [mul_comm])

/-- **The formula of the divergence**, against a test function. -/
theorem integral_div {W : Set E} (hW : IsOpen W) {V : E → E} (hV : ContDiffOn ℝ 1 V W) {ψ : E → ℝ} (hψ : IsTest 1 ψ W) : ∫ x, fderiv ℝ ψ x (V x) ∂μ = -∫ x, ψ x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂μ := by
  set b := finBasis ℝ E with hb
  let c : ∀ i, E →L[ℝ] ℝ := fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
  have hVd : ∀ x ∈ W, HasFDerivAt V (fderiv ℝ V x) x := fun x hx ↦ ((hV.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hVc : ContinuousOn (fderiv ℝ V) W := hV.continuousOn_fderiv_of_isOpen hW le_rfl
  have h1 : ∀ x, fderiv ℝ ψ x (V x) = ∑ i, c i (V x) * fderiv ℝ ψ x (b i) := fun x ↦ by
    conv_lhs => rw [← b.sum_repr (V x), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; rfl
  have h2 : ∀ x, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) = ∑ i, c i (fderiv ℝ V x (b i)) := fun x ↦ by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diag_apply, LinearMap.toMatrix_apply]; rfl
  have h0 : ∀ x ∉ tsupport ψ, ψ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hcd : ∀ i, ∀ x ∈ W, HasFDerivAt (fun x ↦ c i (V x)) (c i ∘L fderiv ℝ V x) x := fun i x hx ↦ (c i).hasFDerivAt.comp x (hVd x hx)
  have i1 : ∀ i, Integrable (fun x ↦ c i (V x) * fderiv ℝ ψ x (b i)) μ := fun i ↦ integrable_mul_test hψ.compact hψ.subset ((c i).continuous.comp_continuousOn hV.continuousOn)
    ((hψ.continuous_fderiv le_rfl).clm_apply continuous_const).continuousOn fun x hx ↦ by rw [fderiv_eq_zero_of_notMem_tsupport hx]; rfl
  have i2 : ∀ i, Integrable (fun x ↦ c i (fderiv ℝ V x (b i)) * ψ x) μ := fun i ↦ integrable_mul_test hψ.compact hψ.subset ((c i).continuous.comp_continuousOn (hVc.clm_apply continuousOn_const))
    hψ.contDiff.continuous.continuousOn h0
  have i3 : ∀ i, Integrable (fun x ↦ c i (V x) * ψ x) μ := fun i ↦ integrable_mul_test hψ.compact hψ.subset ((c i).continuous.comp_continuousOn hV.continuousOn) hψ.contDiff.continuous.continuousOn h0
  have h3 : ∀ i, ∫ x, c i (V x) * fderiv ℝ ψ x (b i) ∂μ = -∫ x, c i (fderiv ℝ V x (b i)) * ψ x ∂μ := fun i ↦ by
    have e1 : ∀ x, fderiv ℝ (fun x ↦ c i (V x)) x (b i) * ψ x = c i (fderiv ℝ V x (b i)) * ψ x := fun x ↦ by
      by_cases hx : x ∈ tsupport ψ
      · rw [(hcd i x (hψ.subset hx)).fderiv]; rfl
      · rw [h0 x hx, mul_zero, mul_zero]
    have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := fun x ↦ c i (V x)) (g := ψ) (v := b i) ((i2 i).congr (Eventually.of_forall fun x ↦ (e1 x).symm)) (i1 i) (i3 i)
      (fun x hx ↦ (hcd i x (hψ.subset hx)).differentiableAt) fun x _ ↦ (hψ.hasFDerivAt le_rfl x).differentiableAt
    simpa only [e1] using h4
  simp only [h1, h2, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ i1 i, integral_finsetSum _ fun i _ ↦ (i2 i).congr (Eventually.of_forall fun x ↦ mul_comm _ _), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h3]; simp only [mul_comm]

/-- A function of class `C¹` is in `H¹` of the small balls, with its differential. -/
theorem isH1On_of_contDiffOn {W : Set E} (hW : IsOpen W) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u W) {p : E} {r : ℝ} (hr : Metric.closedBall p r ⊆ W) : IsH1On μ u (fderiv ℝ u) (Metric.ball p r) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : IsFiniteMeasure (μ.restrict (Metric.ball p r)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hbW : Metric.ball p r ⊆ W := Metric.ball_subset_closedBall.trans hr
  have hd : ContinuousOn (fderiv ℝ u) W := hu.continuousOn_fderiv_of_isOpen hW le_rfl
  have key : ∀ {Y : Type _} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SecondCountableTopologyEither E Y] {f : E → Y}, ContinuousOn f W → MemLp f 2 (μ.restrict (Metric.ball p r)) := fun {Y} _ _ _ {f} hf ↦ by
    obtain ⟨C, hC⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn (hf.mono hr)
    exact MemLp.of_bound ((hf.mono hbW).aestronglyMeasurable measurableSet_ball) C ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx ↦ hC x (Metric.ball_subset_closedBall hx)))
  refine ⟨?_, key hd, fun ψ hψ v ↦ ?_⟩
  · obtain ⟨C, hC⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn (hu.continuousOn.mono hr)
    exact MemLp.of_bound ((hu.continuousOn.mono hbW).aestronglyMeasurable measurableSet_ball) C ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx ↦ hC x (Metric.ball_subset_closedBall hx)))
  · have h1 : IsTest 1 ψ W := (hψ.mono hbW).of_le (by norm_cast)
    have h0 : ∀ x ∉ tsupport ψ, ψ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have i1 : Integrable (fun x ↦ u x * fderiv ℝ ψ x v) μ := integrable_mul_test h1.compact h1.subset hu.continuousOn ((h1.continuous_fderiv le_rfl).clm_apply continuous_const).continuousOn
      fun x hx ↦ by rw [fderiv_eq_zero_of_notMem_tsupport hx]; rfl
    have i2 : Integrable (fun x ↦ fderiv ℝ u x v * ψ x) μ := integrable_mul_test h1.compact h1.subset (hd.clm_apply continuousOn_const) h1.contDiff.continuous.continuousOn h0
    have i3 : Integrable (fun x ↦ u x * ψ x) μ := integrable_mul_test h1.compact h1.subset hu.continuousOn h1.contDiff.continuous.continuousOn h0
    have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := u) (g := ψ) (v := v) i2 i1 i3 (fun x hx ↦ (hu.contDiffAt (hW.mem_nhds (h1.subset hx))).differentiableAt one_ne_zero)
      fun x _ ↦ (h1.hasFDerivAt le_rfl x).differentiableAt
    rw [h2, neg_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_trace : Continuous fun L : E →L[ℝ] E ↦ LinearMap.trace ℝ E (L : E →ₗ[ℝ] E) :=
  LinearMap.continuous_of_finiteDimensional ((LinearMap.trace ℝ E) ∘ₗ (ContinuousLinearMap.coeLM ℝ : (E →L[ℝ] E) →ₗ[ℝ] E →ₗ[ℝ] E))

section Regular

variable {G : E → E →L[ℝ] E →L[ℝ] ℝ} {u : E → ℝ} {W : Set E} (hW : IsOpen W) (hG : ∀ x ∈ W, ContDiffAt ℝ 1 G x) (hL : ∀ x ∈ W, IsLorentzForm (G x)) (hu : ∀ x ∈ W, ContDiffAt ℝ 2 u x)
include hW hG hL hu

omit [MeasurableSpace E] [BorelSpace E] hW in
theorem contDiffOn_gradField : ContDiffOn ℝ 1 (fun y ↦ fluxOp (G y) (fderiv ℝ u y)) W := fun x hx ↦ by
  have h1 : ContDiffAt ℝ 1 (fun y ↦ fluxOp (G y)) x := (contDiffAt_fluxOp (hL x hx)).comp x (hG x hx)
  exact (h1.clm_apply ((hu x hx).fderiv_right (by norm_num))).contDiffWithinAt

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuousOn_waveDiv : ContinuousOn (waveDiv G u) W := continuous_trace.comp_continuousOn ((contDiffOn_gradField hG hL hu).continuousOn_fderiv_of_isOpen hW le_rfl)

theorem integral_waveDiv {ψ : E → ℝ} (hψ : IsTest 1 ψ W) : ∫ x, fderiv ℝ u x (fluxOp (G x) (fderiv ℝ ψ x)) ∂μ = -∫ x, ψ x * waveDiv G u x ∂μ := by
  have h1 := integral_div (μ := μ) hW (contDiffOn_gradField hG hL hu) hψ
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)) h1
  by_cases hx : x ∈ W
  · exact fluxOp_symm (hL x hx) _ _
  · simp only [hψ.fderiv_eq_zero hx, map_zero, zero_apply]

end Regular

/-- The equation, almost everywhere. -/
theorem ae_waveDiv_eq_zero {G : E → E →L[ℝ] E →L[ℝ] ℝ} {u : E → ℝ} {D : E → E →L[ℝ] ℝ} {B : Set E} (hB : IsOpen B) (hdc : ContinuousOn (waveDiv G u) B) (h1 : IsH1On μ u (fderiv ℝ u) B)
    (hw : IsWeakOn μ (fun x ↦ fluxOp (G x)) u D B) (hflux : ∀ ψ, IsTest ∞ ψ B → ∫ x, fderiv ℝ u x (fluxOp (G x) (fderiv ℝ ψ x)) ∂μ = -∫ x, ψ x * waveDiv G u x ∂μ) : ∀ᵐ x ∂μ, x ∈ B → waveDiv G u x = 0 := by
  have h2 : IsH1On μ (fun x ↦ u x - u x) (fun x ↦ D x - fderiv ℝ u x) B :=
    (IsWeakOn.sub (A := fun _ ↦ 0) continuousOn_const ⟨hw.toIsH1On, fun _ _ ↦ by simp⟩ ⟨h1, fun _ _ ↦ by simp⟩).toIsH1On
  have h3 := h2.ae_eq_zero hB Subset.rfl (Eventually.of_forall fun x _ ↦ sub_self _)
  refine hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hdc.locallyIntegrableOn hB.measurableSet) fun ψ hψ hψc hψb ↦ ?_
  have hψt : IsTest ∞ ψ B := ⟨hψ, hψc, hψb⟩
  have h7 : ∫ x, D x (fluxOp (G x) (fderiv ℝ ψ x)) ∂μ = ∫ x, fderiv ℝ u x (fluxOp (G x) (fderiv ℝ ψ x)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h3] with x hx
    by_cases hxb : x ∈ B
    · rw [sub_eq_zero.1 (hx hxb)]
    · rw [hψt.fderiv_eq_zero hxb, map_zero, map_zero, map_zero]
  have h6 := hw.eq_zero ψ hψt
  rw [h7, hflux ψ hψt, neg_eq_zero] at h6
  exact h6

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A continuous function on an open set which is `0` almost everywhere is `0`. -/
theorem eq_zero_of_ae {B : Set E} (hB : IsOpen B) {f : E → ℝ} (hf : ContinuousOn f B) (h : ∀ᵐ x ∂μ, x ∈ B → f x = 0) {x : E} (hx : x ∈ B) : f x = 0 := by
  by_contra hne
  have h1 : IsOpen (B ∩ f ⁻¹' {0}ᶜ) := hf.isOpen_inter_preimage hB isOpen_compl_singleton
  exact (h1.measure_pos μ ⟨x, hx, hne⟩).ne' (measure_mono_null (fun z hz ↦ by
    intro hc
    exact hz.2 (hc hz.1)) (ae_iff.1 h))

/-- **The weak equation is the equation**, for a metric of class `C¹` and a function of class `C²`. -/
theorem waveNear_iff_waveDiv {G : E → E →L[ℝ] E →L[ℝ] ℝ} {u : E → ℝ} {p : E} (hG : ContDiffAt ℝ 1 G p) (hL : ∀ᶠ x in 𝓝 p, IsLorentzForm (G x)) (hu : ContDiffAt ℝ 2 u p) : WaveNear G u p ↔ ∀ᶠ x in 𝓝 p, waveDiv G u x = 0 := by
  -- an open set on which all is regular
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.1 ((hG.eventually (by simp)).and (hL.and (hu.eventually (by simp))))
  have hG' : ∀ x ∈ W, ContDiffAt ℝ 1 G x := fun x hx ↦ (hW hx).1
  have hL' : ∀ x ∈ W, IsLorentzForm (G x) := fun x hx ↦ (hW hx).2.1
  have hu' : ∀ x ∈ W, ContDiffAt ℝ 2 u x := fun x hx ↦ (hW hx).2.2
  have hu1 : ContDiffOn ℝ 1 u W := fun x hx ↦ ((hu' x hx).of_le (by norm_num)).contDiffWithinAt
  have hdc := continuousOn_waveDiv hWo hG' hL' hu'
  have hflux : ∀ ψ, IsTest 1 ψ W → ∫ x, fderiv ℝ u x (fluxOp (G x) (fderiv ℝ ψ x)) ∂(Measure.addHaar : Measure E) = -∫ x, ψ x * waveDiv G u x ∂Measure.addHaar := fun ψ hψ ↦ integral_waveDiv hWo hG' hL' hu' hψ
  constructor
  · rintro ⟨W', D, hW', hpW', hw⟩
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hWo.inter hW').mem_nhds ⟨hpW, hpW'⟩)
    have hbW : Metric.ball p r ⊆ W := fun x hx ↦ (hball (Metric.ball_subset_closedBall hx)).1
    have hbW' : Metric.ball p r ⊆ W' := fun x hx ↦ (hball (Metric.ball_subset_closedBall hx)).2
    have hcW : Metric.closedBall p r ⊆ W := fun x hx ↦ (hball hx).1
    have h1 : IsH1On Measure.addHaar u (fderiv ℝ u) (Metric.ball p r) := isH1On_of_contDiffOn hWo hu1 hcW
    have h2 : IsWeakOn Measure.addHaar (fun x ↦ fluxOp (G x)) u D (Metric.ball p r) := hw.mono hbW'
    have h3 : ∀ ψ, IsTest ∞ ψ (Metric.ball p r) → ∫ x, fderiv ℝ u x (fluxOp (G x) (fderiv ℝ ψ x)) ∂(Measure.addHaar : Measure E) = -∫ x, ψ x * waveDiv G u x ∂Measure.addHaar := fun ψ hψ ↦ by
      have h5 : IsTest 1 ψ W := (hψ.mono hbW).of_le (by norm_cast)
      exact hflux ψ h5
    have h4 := ae_waveDiv_eq_zero Metric.isOpen_ball (hdc.mono hbW) h1 h2 h3
    -- by continuity
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with x hx
    exact eq_zero_of_ae Metric.isOpen_ball (hdc.mono hbW) h4 hx
  · intro h
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (hWo.mem_nhds hpW) h)
    have hbW : Metric.ball p r ⊆ W := fun x hx ↦ (hball (Metric.ball_subset_closedBall hx)).1
    have hcW : Metric.closedBall p r ⊆ W := fun x hx ↦ (hball hx).1
    have h1 : IsH1On Measure.addHaar u (fderiv ℝ u) (Metric.ball p r) := isH1On_of_contDiffOn hWo hu1 hcW
    refine ⟨Metric.ball p r, fderiv ℝ u, Metric.isOpen_ball, Metric.mem_ball_self hr, h1, fun ψ hψ ↦ ?_⟩
    have h5 : IsTest 1 ψ W := (hψ.mono hbW).of_le (by norm_cast)
    rw [hflux ψ h5, neg_eq_zero, ← integral_zero E ℝ (μ := Measure.addHaar)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball p r
    · have h8 : waveDiv G u x = 0 := (hball (Metric.ball_subset_closedBall hx)).2
      simp only [h8, mul_zero]
    · simp only [hψ.eq_zero hx, zero_mul]

end Lorentz.OsgoodWavesN
