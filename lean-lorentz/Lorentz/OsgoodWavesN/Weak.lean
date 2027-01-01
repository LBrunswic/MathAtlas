import Lorentz.OpenFields
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Functions of `H¹` on an open set of a vector space, and equations in divergence form

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`). **No label is marked.** `E` is a real vector space of finite dimension, `μ` a Haar measure.

* `IsTest n ψ W`: `ψ` is of class `C^n`, with compact support in `W`. The equations are asked for `C^∞`.
* **`IsH1On μ u D W`**: `u` and `D` are in `L²(W)`, and `D` is the weak derivative of `u`: `∫ ψ D(v) = -∫ u dψ(v)` for each test function. `u` is **not** asked to be continuous: it is a function modulo null sets.
* **`IsWeakOn μ A u D W`**: moreover `∫ D(A dψ) = 0` for each test function, for a field `A` of linear maps from the covectors to the vectors: `∂_i (A^{ij} ∂_j u) = 0`, `A` symmetric.
* `IsH1On.integral_eq_C1`, `IsWeakOn.integral_eq_C1`: the two identities hold for the test functions of class `C¹`, `A` being continuous.
* `IsH1On.mul`: the product by a test function. `IsH1On.ae_eq_zero`: `D = 0` a.e. on an open set where `u = 0` a.e.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped ContDiff NNReal Convolution

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodWavesN

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A test function of class `C^n` on `W`, with compact support in `W`. -/
structure IsTest (n : ℕ∞ω) (ψ : E → ℝ) (W : Set E) : Prop where
  contDiff : ContDiff ℝ n ψ
  compact : HasCompactSupport ψ
  subset : tsupport ψ ⊆ W

variable [MeasurableSpace E]

/-- **`u` is in `H¹(W)` with the weak derivative `D`**: both are in `L²(W)`, and `∫ ψ D(v) = - ∫ u dψ(v)` for each vector `v` and each test function `ψ` of class `C^∞` with compact support in `W`. -/
structure IsH1On (μ : Measure E) (u : E → ℝ) (D : E → E →L[ℝ] ℝ) (W : Set E) : Prop where
  memLp : MemLp u 2 (μ.restrict W)
  memLp_deriv : MemLp D 2 (μ.restrict W)
  integral_eq : ∀ ψ, IsTest ∞ ψ W → ∀ v : E, ∫ x, ψ x * D x v ∂μ = -∫ x, u x * fderiv ℝ ψ x v ∂μ

/-- **The equation `∂_i (A^{ij} ∂_j u) = 0` on `W` in the weak sense**, for a function `u` in `H¹(W)` with the weak derivative `D`. -/
structure IsWeakOn (μ : Measure E) (A : E → (E →L[ℝ] ℝ) →L[ℝ] E) (u : E → ℝ) (D : E → E →L[ℝ] ℝ) (W : Set E) : Prop extends IsH1On μ u D W where
  eq_zero : ∀ ψ, IsTest ∞ ψ W → ∫ x, D x (A x (fderiv ℝ ψ x)) ∂μ = 0

/-! ### Test functions -/

section Test

omit [MeasurableSpace E]

variable {n : ℕ∞ω} {ψ χ : E → ℝ} {W W' : Set E}

theorem IsTest.mono (h : IsTest n ψ W') (hW : W' ⊆ W) : IsTest n ψ W := ⟨h.1, h.2, h.3.trans hW⟩

theorem IsTest.of_le {m : ℕ∞ω} (h : IsTest n ψ W) (hm : m ≤ n) : IsTest m ψ W := ⟨h.1.of_le hm, h.2, h.3⟩

theorem fderiv_eq_zero_of_notMem_tsupport {x : E} (hx : x ∉ tsupport ψ) : fderiv ℝ ψ x = 0 := by
  by_contra hc; exact hx (support_fderiv_subset ℝ hc)

theorem IsTest.eq_zero (h : IsTest n ψ W) {x : E} (hx : x ∉ W) : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hc ↦ hx (h.subset hc)

theorem IsTest.fderiv_eq_zero (h : IsTest n ψ W) {x : E} (hx : x ∉ W) : fderiv ℝ ψ x = 0 :=
  fderiv_eq_zero_of_notMem_tsupport fun hc ↦ hx (h.subset hc)

theorem IsTest.continuous_fderiv (h : IsTest n ψ W) (hn : 1 ≤ n) : Continuous (fderiv ℝ ψ) := (h.contDiff.of_le hn).continuous_fderiv one_ne_zero

theorem IsTest.hasFDerivAt (h : IsTest n ψ W) (hn : 1 ≤ n) (x : E) : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
  ((h.contDiff.of_le hn).differentiable one_ne_zero x).hasFDerivAt

theorem IsTest.mul (h : IsTest n ψ W) (hχ : ContDiff ℝ n χ) : IsTest n (fun x ↦ χ x * ψ x) W :=
  ⟨hχ.mul h.contDiff, h.compact.mul_left, (closure_mono fun x hx ↦ by
    have hx : χ x * ψ x ≠ 0 := hx
    exact right_ne_zero_of_mul hx).trans h.subset⟩

end Test

/-! ### Integrability -/

section Integrable

variable [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W K : Set E}

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ Y] in
theorem integrableOn_of_memLp {F : E → Y} (hF : MemLp F 2 (μ.restrict W)) (hK : IsCompact K) (hKW : K ⊆ W) : IntegrableOn F K μ := by
  haveI : IsFiniteMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (hF.mono_measure (Measure.restrict_mono hKW le_rfl)).integrable (by norm_num)

omit [μ.IsAddHaarMeasure] in
/-- A form which is integrable on a compact set, applied to a continuous vector field which is zero off this set. -/
theorem integrable_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : E → X →L[ℝ] ℝ} {V : E → X} (hK : IsCompact K) (hD : IntegrableOn D K μ) (hV : ContinuousOn V K) (h0 : ∀ x ∉ K, V x = 0) : Integrable (fun x ↦ D x (V x)) μ := by
  refine (integrableOn_iff_integrable_of_support_subset (s := K) fun x hx ↦ ?_).1 ?_
  · by_contra hc; exact hx (by simp only [h0 x hc, map_zero])
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hV
    refine Integrable.mono' (g := fun x ↦ ‖D x‖ * C) (hD.norm.mul_const C) ?_ ?_
    · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hD.aestronglyMeasurable.prodMk (hV.aestronglyMeasurable hK.measurableSet))
    · exact (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx ↦ ((D x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem abs_integral_apply_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : E → X →L[ℝ] ℝ} {V : E → X} (hK : IsCompact K) (hD : IntegrableOn D K μ) (h0 : ∀ x ∉ K, V x = 0) {ε : ℝ} (hε : ∀ x ∈ K, ‖V x‖ ≤ ε) :
    |∫ x, D x (V x) ∂μ| ≤ ε * ∫ x in K, ‖D x‖ ∂μ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx ↦ by rw [h0 x hx, map_zero]), ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hD.norm.const_mul ε) ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_))
  refine ((D x).le_opNorm _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hε x hx) (norm_nonneg _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A function which is integrable on a compact set, multiplied by a continuous function which is zero off this set. -/
theorem integrable_smul {F : E → Y} {χ : E → ℝ} (hK : IsCompact K) (hF : IntegrableOn F K μ) (hχ : ContinuousOn χ K) (h0 : ∀ x ∉ K, χ x = 0) : Integrable (fun x ↦ χ x • F x) μ := by
  refine (integrableOn_iff_integrable_of_support_subset (s := K) fun x hx ↦ ?_).1 (hF.continuousOn_smul hχ hK)
  by_contra hc; exact hx (by simp only [h0 x hc, zero_smul])

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem abs_integral_mul_le {F χ : E → ℝ} (hK : IsCompact K) (hF : IntegrableOn F K μ) (h0 : ∀ x ∉ K, χ x = 0) {ε : ℝ} (hε : ∀ x ∈ K, |χ x| ≤ ε) :
    |∫ x, F x * χ x ∂μ| ≤ ε * ∫ x in K, ‖F x‖ ∂μ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx ↦ by rw [h0 x hx, mul_zero]), ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hF.norm.const_mul ε) ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_))
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hε x hx) (norm_nonneg _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [NormedSpace ℝ Y] in
theorem memLp_univ {F : E → Y} (hW : MeasurableSet W) (h0 : ∀ x ∉ W, F x = 0) (hF : MemLp F 2 (μ.restrict W)) : MemLp F 2 (μ.restrict univ) := by
  rw [Measure.restrict_univ]
  have : W.indicator F = F := indicator_eq_self.2 fun x hx ↦ by by_contra hc; exact hx (h0 x hc)
  rw [← this]
  exact (memLp_indicator_iff_restrict hW).2 hF

end Integrable

/-! ### Elementary operations -/

section Basic

variable {μ : Measure E} {u v : E → ℝ} {D D' : E → E →L[ℝ] ℝ} {A A' : E → (E →L[ℝ] ℝ) →L[ℝ] E} {W W' : Set E}

theorem IsH1On.mono (h : IsH1On μ u D W) (hW : W' ⊆ W) : IsH1On μ u D W' :=
  ⟨h.1.mono_measure (Measure.restrict_mono hW le_rfl), h.2.mono_measure (Measure.restrict_mono hW le_rfl), fun ψ hψ v ↦ h.3 ψ (hψ.mono hW) v⟩

theorem IsWeakOn.mono (h : IsWeakOn μ A u D W) (hW : W' ⊆ W) : IsWeakOn μ A u D W' := ⟨h.1.mono hW, fun ψ hψ ↦ h.2 ψ (hψ.mono hW)⟩

theorem IsH1On.congr_ae (h : IsH1On μ u D W) (hu : ∀ᵐ x ∂μ, x ∈ W → u x = v x) (hD : ∀ᵐ x ∂μ, x ∈ W → D x = D' x) (hW : MeasurableSet W) : IsH1On μ v D' W := by
  refine ⟨h.1.ae_eq ((ae_restrict_iff' hW).2 hu), h.2.ae_eq ((ae_restrict_iff' hW).2 hD), fun ψ hψ w ↦ ?_⟩
  have h1 : ∫ x, ψ x * D' x w ∂μ = ∫ x, ψ x * D x w ∂μ := integral_congr_ae (hD.mono fun x hx ↦ by
    by_cases hxW : x ∈ W
    · simp only [hx hxW]
    · simp only [hψ.eq_zero hxW, zero_mul])
  have h2 : ∫ x, v x * fderiv ℝ ψ x w ∂μ = ∫ x, u x * fderiv ℝ ψ x w ∂μ := integral_congr_ae (hu.mono fun x hx ↦ by
    by_cases hxW : x ∈ W
    · simp only [hx hxW]
    · simp only [hψ.fderiv_eq_zero hxW, zero_apply, mul_zero])
  rw [h1, h2, h.3 ψ hψ w]

theorem IsWeakOn.congr_ae (h : IsWeakOn μ A u D W) (hA : ∀ x ∈ W, A x = A' x) (hu : ∀ᵐ x ∂μ, x ∈ W → u x = v x) (hD : ∀ᵐ x ∂μ, x ∈ W → D x = D' x) (hW : MeasurableSet W) :
    IsWeakOn μ A' v D' W := by
  refine ⟨h.1.congr_ae hu hD hW, fun ψ hψ ↦ Eq.trans (integral_congr_ae (hD.mono fun x hx ↦ ?_)) (h.2 ψ hψ)⟩
  by_cases hxW : x ∈ W
  · simp only [hx hxW, hA x hxW]
  · simp only [hψ.fderiv_eq_zero hxW, map_zero]

variable [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

theorem IsH1On.integrable_mul (h : IsH1On μ u D W) {n : ℕ∞ω} {ψ : E → ℝ} (hψ : IsTest n ψ W) (w : E) : Integrable (fun x ↦ ψ x * D x w) μ := by
  refine (integrable_apply (V := fun x ↦ ψ x • w) hψ.compact (integrableOn_of_memLp h.2 hψ.compact hψ.subset) (hψ.contDiff.continuous.smul continuous_const).continuousOn
    fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]).congr (Eventually.of_forall fun x ↦ by simp)

omit [FiniteDimensional ℝ E] in
theorem IsH1On.integrable_mul_fderiv (h : IsH1On μ u D W) {n : ℕ∞ω} (hn : 1 ≤ n) {ψ : E → ℝ} (hψ : IsTest n ψ W) (w : E) : Integrable (fun x ↦ u x * fderiv ℝ ψ x w) μ := by
  refine (integrable_smul (F := u) (χ := fun x ↦ fderiv ℝ ψ x w) hψ.compact (integrableOn_of_memLp h.1 hψ.compact hψ.subset) ((hψ.continuous_fderiv hn).clm_apply continuous_const).continuousOn
    fun x hx ↦ by rw [fderiv_eq_zero_of_notMem_tsupport hx]; rfl).congr (Eventually.of_forall fun x ↦ by simp [mul_comm])

theorem IsH1On.integrable_flux (h : IsH1On μ u D W) (hA : ContinuousOn A W) {n : ℕ∞ω} (hn : 1 ≤ n) {ψ : E → ℝ} (hψ : IsTest n ψ W) :
    Integrable (fun x ↦ D x (A x (fderiv ℝ ψ x))) μ :=
  integrable_apply hψ.compact (integrableOn_of_memLp h.2 hψ.compact hψ.subset) ((hA.mono hψ.subset).clm_apply (hψ.continuous_fderiv hn).continuousOn)
    fun x hx ↦ by rw [fderiv_eq_zero_of_notMem_tsupport hx, map_zero]

/-- **The difference of two weak solutions is a weak solution.** -/
theorem IsWeakOn.sub (hA : ContinuousOn A W) (hu : IsWeakOn μ A u D W) (hv : IsWeakOn μ A v D' W) : IsWeakOn μ A (fun x ↦ u x - v x) (fun x ↦ D x - D' x) W := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by norm_cast
  refine ⟨⟨hu.memLp.sub hv.memLp, hu.memLp_deriv.sub hv.memLp_deriv, fun ψ hψ z ↦ ?_⟩, fun ψ hψ ↦ ?_⟩
  · simp only [sub_apply, mul_sub, sub_mul]
    rw [integral_sub (hu.toIsH1On.integrable_mul hψ z) (hv.toIsH1On.integrable_mul hψ z), integral_sub (hu.toIsH1On.integrable_mul_fderiv h1 hψ z) (hv.toIsH1On.integrable_mul_fderiv h1 hψ z),
      hu.integral_eq ψ hψ z, hv.integral_eq ψ hψ z]
    ring
  · simp only [sub_apply]
    rw [integral_sub (hu.toIsH1On.integrable_flux hA h1 hψ) (hv.toIsH1On.integrable_flux hA h1 hψ), hu.2 ψ hψ, hv.2 ψ hψ, sub_zero]

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem isWeakOn_zero : IsWeakOn μ A (fun _ ↦ 0) (fun _ ↦ 0) W :=
  ⟨⟨MemLp.zero, MemLp.zero, fun ψ _ v ↦ by simp⟩, fun ψ _ ↦ by simp⟩

/-- **`D = 0` almost everywhere on an open set on which `u = 0` almost everywhere.** -/
theorem IsH1On.ae_eq_zero (h : IsH1On μ u D W) {O : Set E} (hO : IsOpen O) (hOW : O ⊆ W) (h0 : ∀ᵐ x ∂μ, x ∈ O → u x = 0) : ∀ᵐ x ∂μ, x ∈ O → D x = 0 := by
  have key : ∀ v : E, ∀ᵐ x ∂μ, x ∈ O → D x v = 0 := fun v ↦ by
    have h2 : LocallyIntegrableOn (fun x ↦ D x v) O μ := by
      have h3 : MemLp (fun x ↦ D x v) 2 (μ.restrict O) :=
        ((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' (h.2.mono_measure (Measure.restrict_mono hOW le_rfl)))
      refine (locallyIntegrableOn_iff hO.isLocallyClosed).2 fun k hk hkc ↦ ?_
      exact integrableOn_of_memLp h3 hkc hk
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero h2 fun g hg hgc hgO ↦ ?_
    have h4 := h.3 g ⟨hg, hgc, hgO.trans hOW⟩ v
    have h5 : ∫ x, u x * fderiv ℝ g x v ∂μ = 0 := by
      rw [← integral_zero E ℝ (μ := μ)]
      refine integral_congr_ae (h0.mono fun x hx ↦ ?_)
      by_cases hxO : x ∈ O
      · simp only [hx hxO, zero_mul]
      · simp only [fderiv_eq_zero_of_notMem_tsupport fun hc ↦ hxO (hgO hc), zero_apply, mul_zero]
    rw [h5, neg_zero] at h4
    exact h4
  have h6 : ∀ᵐ x ∂μ, ∀ i, x ∈ O → D x (Module.finBasis ℝ E i) = 0 := ae_all_iff.2 fun i ↦ key _
  filter_upwards [h6] with x hx hxO
  refine ContinuousLinearMap.coe_injective ((Module.finBasis ℝ E).ext fun i ↦ ?_)
  simpa using hx i hxO

/-- **The product of a function of `H¹(W)` by a smooth function with compact support in `W`**, extended by `0`, is in `H¹` of the whole space. -/
theorem IsH1On.mul (h : IsH1On μ u D W) (hW : MeasurableSet W) {χ : E → ℝ} (hχ : IsTest ∞ χ W) : IsH1On μ (fun x ↦ χ x * u x) (fun x ↦ χ x • D x + u x • fderiv ℝ χ x) univ := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by norm_cast
  obtain ⟨C, hC⟩ := hχ.contDiff.continuous.bounded_above_of_compact_support hχ.compact
  obtain ⟨C', hC'⟩ := (hχ.continuous_fderiv h1).bounded_above_of_compact_support (hχ.compact.fderiv ℝ)
  refine ⟨memLp_univ hW (fun x hx ↦ by rw [hχ.eq_zero hx, zero_mul]) ?_, memLp_univ hW (fun x hx ↦ by rw [hχ.eq_zero hx, hχ.fderiv_eq_zero hx, zero_smul, smul_zero, add_zero]) ?_, fun ψ hψ v ↦ ?_⟩
  · exact MemLp.of_le_mul (c := C) h.1 (hχ.contDiff.continuous.aestronglyMeasurable.mul h.1.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  · refine MemLp.add (MemLp.of_le_mul (c := C) h.2 (hχ.contDiff.continuous.aestronglyMeasurable.smul h.2.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))) ?_
    exact MemLp.of_le_mul (c := C') h.1 (h.1.aestronglyMeasurable.smul (hχ.continuous_fderiv h1).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC' x) (norm_nonneg _))
  · have hp : IsTest ∞ (fun x ↦ ψ x * χ x) W := hχ.mul hψ.contDiff
    have h2 := h.3 _ hp v
    have hd : ∀ x, fderiv ℝ (fun x ↦ ψ x * χ x) x v = ψ x * fderiv ℝ χ x v + χ x * fderiv ℝ ψ x v := fun x ↦ by
      have h3 : fderiv ℝ (fun x ↦ ψ x * χ x) x = _ := ((hψ.hasFDerivAt h1 x).mul (hχ.hasFDerivAt h1 x)).fderiv
      rw [h3]; simp
    have hi1 : Integrable (fun x ↦ ψ x * χ x * D x v) μ := h.integrable_mul hp v
    have hi2 : Integrable (fun x ↦ u x * (ψ x * fderiv ℝ χ x v)) μ := by
      refine (integrable_smul (F := u) (χ := fun x ↦ ψ x * fderiv ℝ χ x v) hχ.compact (integrableOn_of_memLp h.1 hχ.compact hχ.subset)
        (hψ.contDiff.continuous.mul ((hχ.continuous_fderiv h1).clm_apply continuous_const)).continuousOn
        fun x hx ↦ by rw [fderiv_eq_zero_of_notMem_tsupport hx]; simp).congr (Eventually.of_forall fun x ↦ by simp [mul_comm])
    have hi3 : Integrable (fun x ↦ u x * (χ x * fderiv ℝ ψ x v)) μ := by
      refine (integrable_smul (F := u) (χ := fun x ↦ χ x * fderiv ℝ ψ x v) hχ.compact (integrableOn_of_memLp h.1 hχ.compact hχ.subset)
        (hχ.contDiff.continuous.mul ((hψ.continuous_fderiv h1).clm_apply continuous_const)).continuousOn
        fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx]; simp).congr (Eventually.of_forall fun x ↦ by simp [mul_comm])
    simp only [hd, mul_add] at h2
    rw [integral_add hi2 hi3] at h2
    have h3 : ∀ x, ψ x * (χ x • D x + u x • fderiv ℝ χ x) v = ψ x * χ x * D x v + u x * (ψ x * fderiv ℝ χ x v) := fun x ↦ by simp; ring
    simp only [h3]
    rw [integral_add hi1 hi2, h2, neg_add, add_right_comm, neg_add_cancel, zero_add]
    exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ by ring))

/-! ### Test functions of class `C¹` -/

/-- **A test function of class `C¹` is a limit of test functions of class `C^∞`**, uniformly, with its differential; the supports are in one compact set. -/
theorem IsTest.exists_smooth {ψ : E → ℝ} (hψ : IsTest 1 ψ W) (hW : IsOpen W) : ∃ K, IsCompact K ∧ K ⊆ W ∧ tsupport ψ ⊆ K ∧ ∀ ε > 0, ∃ ψ', IsTest ∞ ψ' W ∧ tsupport ψ' ⊆ K ∧
    (∀ x, |ψ' x - ψ x| ≤ ε) ∧ ∀ x, ‖fderiv ℝ ψ' x - fderiv ℝ ψ x‖ ≤ ε := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  set μ : Measure E := Measure.addHaar with hμ
  obtain ⟨r, hr, hrW⟩ := hψ.compact.exists_cthickening_subset_open hW hψ.subset
  refine ⟨_, hψ.compact.cthickening (r := r), hrW, Metric.self_subset_cthickening _, fun ε hε ↦ ?_⟩
  have hc1 : UniformContinuous ψ := hψ.contDiff.continuous.uniformContinuous_of_tendsto_cocompact (hψ.compact.is_zero_at_infty)
  have hc2 : UniformContinuous (fderiv ℝ ψ) := (hψ.continuous_fderiv le_rfl).uniformContinuous_of_tendsto_cocompact ((hψ.compact.fderiv ℝ).is_zero_at_infty)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuous_iff.1 hc1 ε hε
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuous_iff.1 hc2 ε hε
  set δ := min r (min δ₁ δ₂) with hδ
  have hδ0 : 0 < δ := lt_min hr (lt_min hδ₁ hδ₂)
  let ρ : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ0, half_lt_self hδ0⟩
  have hi : LocallyIntegrable ψ μ := hψ.contDiff.continuous.locallyIntegrable
  have hi' : LocallyIntegrable (fderiv ℝ ψ) μ := (hψ.continuous_fderiv le_rfl).locallyIntegrable
  set ψ' := (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ : E → ℝ) with hψ'
  have hd : ∀ x, HasFDerivAt ψ' ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ ψ) x) x := fun x ↦ by
    have := hψ.compact.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.integrable_normed (μ := μ)).locallyIntegrable hψ.contDiff x
    exact this
  have hsupp : tsupport ψ' ⊆ Metric.cthickening r (tsupport ψ) := by
    refine closure_minimal ((support_convolution_subset _).trans ?_) Metric.isClosed_cthickening
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [ρ.support_normed_eq] at ha
    have ha : ‖a‖ < δ := mem_ball_zero_iff.1 ha
    refine Metric.mem_cthickening_of_dist_le _ b _ _ (subset_tsupport _ hb) ?_
    simp only [dist_eq_norm, add_sub_cancel_right]
    exact ha.le.trans (min_le_left _ _)
  refine ⟨ψ', ⟨ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed hi, hψ.compact.cthickening.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hrW⟩, hsupp, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← Real.dist_eq]
    exact ρ.dist_normed_convolution_le hi.aestronglyMeasurable fun y hy ↦ (h1 ((Metric.mem_ball.1 hy).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
  · rw [(hd x).fderiv, ← dist_eq_norm]
    exact ρ.dist_normed_convolution_le hi'.aestronglyMeasurable fun y hy ↦ (h2 ((Metric.mem_ball.1 hy).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le

/-- A real number which is at most `ε C` for each `ε > 0`. -/
theorem eq_zero_of_forall_le {a C : ℝ} (hC : 0 ≤ C) (h : ∀ ε > 0, |a| ≤ ε * C) : a = 0 := by
  by_contra ha
  have h1 := h (|a| / (2 * (C + 1))) (by positivity)
  have h2 := abs_pos.2 ha
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  nlinarith

/-- The weak derivative against the test functions of class `C¹`. -/
theorem IsH1On.integral_eq_C1 (h : IsH1On μ u D W) (hW : IsOpen W) {ψ : E → ℝ} (hψ : IsTest 1 ψ W) (v : E) : ∫ x, ψ x * D x v ∂μ = -∫ x, u x * fderiv ℝ ψ x v ∂μ := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by norm_cast
  obtain ⟨K, hK, hKW, hψK, happ⟩ := hψ.exists_smooth hW
  have hDK := integrableOn_of_memLp h.2 hK hKW
  have huK := integrableOn_of_memLp h.1 hK hKW
  rw [← sub_eq_zero, sub_neg_eq_add]
  refine eq_zero_of_forall_le (C := ‖v‖ * ∫ x in K, ‖D x‖ ∂μ + ‖v‖ * ∫ x in K, ‖u x‖ ∂μ) (by positivity) fun ε hε ↦ ?_
  obtain ⟨ψ', hψ', hψ'K, ha, hb⟩ := happ ε hε
  have e1 : ∫ x, ψ x * D x v ∂μ = ∫ x, ψ' x * D x v ∂μ - ∫ x, D x ((ψ' x - ψ x) • v) ∂μ := by
    rw [← integral_sub (h.integrable_mul hψ' v), ]
    · exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp; ring)
    · exact ((h.integrable_mul hψ' v).sub (h.integrable_mul hψ v)).congr (Eventually.of_forall fun x ↦ by simp; ring)
  have e2 : ∫ x, u x * fderiv ℝ ψ x v ∂μ = ∫ x, u x * fderiv ℝ ψ' x v ∂μ - ∫ x, u x * (fderiv ℝ ψ' x - fderiv ℝ ψ x) v ∂μ := by
    rw [← integral_sub (h.integrable_mul_fderiv h1 hψ' v)]
    · exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp; ring)
    · exact ((h.integrable_mul_fderiv h1 hψ' v).sub (h.integrable_mul_fderiv le_rfl hψ v)).congr (Eventually.of_forall fun x ↦ by simp; ring)
  have b1 := abs_integral_apply_le (μ := μ) (V := fun x ↦ (ψ' x - ψ x) • v) hK hDK (ε := ε * ‖v‖)
    (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hx (hψ'K hc), image_eq_zero_of_notMem_tsupport fun hc ↦ hx (hψK hc), sub_self, zero_smul])
    fun x _ ↦ by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)
  have b2 := abs_integral_mul_le (μ := μ) (χ := fun x ↦ (fderiv ℝ ψ' x - fderiv ℝ ψ x) v) hK huK (ε := ε * ‖v‖)
    (fun x hx ↦ by rw [fderiv_eq_zero_of_notMem_tsupport fun hc ↦ hx (hψ'K hc), fderiv_eq_zero_of_notMem_tsupport fun hc ↦ hx (hψK hc), sub_self]; rfl)
    fun x _ ↦ ((fderiv ℝ ψ' x - fderiv ℝ ψ x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
  rw [e1, e2, h.3 ψ' hψ' v]
  have e3 : ∀ a b c : ℝ, -a - b + (a - c) = -b - c := fun a b c ↦ by ring
  rw [e3]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith

/-- **The weak equation against the test functions of class `C¹`.** -/
theorem IsWeakOn.integral_eq_C1 (h : IsWeakOn μ A u D W) (hW : IsOpen W) (hA : ContinuousOn A W) {ψ : E → ℝ} (hψ : IsTest 1 ψ W) : ∫ x, D x (A x (fderiv ℝ ψ x)) ∂μ = 0 := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by norm_cast
  obtain ⟨K, hK, hKW, hψK, happ⟩ := hψ.exists_smooth hW
  have hDK := integrableOn_of_memLp h.memLp_deriv hK hKW
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hA.mono hKW)
  refine eq_zero_of_forall_le (C := |C| * ∫ x in K, ‖D x‖ ∂μ) (by positivity) fun ε hε ↦ ?_
  obtain ⟨ψ', hψ', hψ'K, -, hb⟩ := happ ε hε
  have e1 : ∫ x, D x (A x (fderiv ℝ ψ x)) ∂μ = ∫ x, D x (A x (fderiv ℝ ψ' x)) ∂μ - ∫ x, D x (A x (fderiv ℝ ψ' x - fderiv ℝ ψ x)) ∂μ := by
    rw [← integral_sub (h.toIsH1On.integrable_flux hA h1 hψ')]
    · exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
    · exact ((h.toIsH1On.integrable_flux hA h1 hψ').sub (h.toIsH1On.integrable_flux hA le_rfl hψ)).congr (Eventually.of_forall fun x ↦ by simp)
  have b1 := abs_integral_apply_le (μ := μ) (V := fun x ↦ A x (fderiv ℝ ψ' x - fderiv ℝ ψ x)) hK hDK (ε := ε * |C|)
    (fun x hx ↦ by rw [fderiv_eq_zero_of_notMem_tsupport fun hc ↦ hx (hψ'K hc), fderiv_eq_zero_of_notMem_tsupport fun hc ↦ hx (hψK hc), sub_self, map_zero])
    fun x hx ↦ ((A x).le_opNorm _).trans (by
      rw [mul_comm]; exact mul_le_mul (hb x) ((hC x hx).trans (le_abs_self C)) (norm_nonneg _) hε.le)
  rw [e1, h.2 ψ' hψ', zero_sub, abs_neg]
  linarith

end Basic

end Lorentz.OsgoodWavesN
