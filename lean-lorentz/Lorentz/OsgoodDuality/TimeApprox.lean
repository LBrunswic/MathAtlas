import Lorentz.OsgoodDuality.Statement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Approximation of a bounded, strongly measurable curve of operators by continuous curves

Programme target `T-lor-osgood-duality`, the term of order zero. `C : ℝ → L(H)` is bounded by `γ` and `t ↦ C t x` is measurable for each `x`; `w` is in
`L²(0, T; H)`. The means `x ↦ η⁻¹ ∫_t^{t+η} C s x ds` are continuous in `t` for the norm of the operators, bounded by `γ`, and
converge to `C t (w t)` for almost every `t`, by the theorem of Lebesgue on a countable dense part of the values of `w`.

* `exists_timeApprox`: for each `ε > 0` a continuous `C₁`, bounded by `γ`, with `∫_0^T ‖C t (w t) - C₁ t (w t)‖² ≤ ε`.
* `memLp_timeApprox`: `t ↦ C t (w t)` is in `L²(0, T; H)`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory

noncomputable section

namespace Lorentz.OsgoodDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ω : ℝ → ℝ} {T γ : ℝ} {B C : ℝ → H →L[ℝ] H} {w : ℝ → H}

/-- **The theorem of Lebesgue** for the means on the right, with values in a Banach space. -/
theorem ae_tendsto_rightMean {f : ℝ → H} (hf : LocallyIntegrable f volume) :
    ∀ᵐ t, Tendsto (fun η ↦ η⁻¹ • ∫ s in t..(t + η), f s) (𝓝[>] 0) (𝓝 (f t)) := by
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily volume 1).ae_tendsto_average hf] with t ht
  have h1 : Tendsto (fun η : ℝ ↦ t + η) (𝓝[>] 0) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun η : ℝ ↦ t + η) (𝓝 0) (𝓝 (t + 0)) := (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      simpa using hη
  refine (ht.comp ((Real.tendsto_Icc_vitaliFamily_right t).comp h1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη : 0 < η := hη
  simp only [Function.comp_apply]
  rw [setAverage_eq, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  simp [hη.le]

section Mean

variable {K : ℝ → H →L[ℝ] H} (hK : ∀ t, ‖K t‖ ≤ γ) (hm : ∀ x, AEStronglyMeasurable (fun t ↦ K t x) volume)
include hK hm

omit [CompleteSpace H] in
theorem locallyIntegrable_apply (x : H) : LocallyIntegrable (fun t ↦ K t x) volume := by
  refine (locallyIntegrable_const (γ * ‖x‖)).mono (hm x) (Eventually.of_forall fun t ↦ ?_)
  exact ((K t).le_of_opNorm_le (hK t) x).trans (le_abs_self _)

omit [CompleteSpace H] in
theorem intervalIntegrable_apply (x : H) (a b : ℝ) : IntervalIntegrable (fun t ↦ K t x) volume a b :=
  intervalIntegrable_iff.2 (((locallyIntegrable_apply hK hm x).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

omit [CompleteSpace H] hm in
theorem norm_integral_apply_le (x : H) (a b : ℝ) : ‖∫ s in a..b, K s x‖ ≤ γ * ‖x‖ * |b - a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ (K s).le_of_opNorm_le (hK s) x

omit [CompleteSpace H] in
/-- The means of a curve of operators, in the strong sense. They are continuous for the norm of the operators. -/
theorem exists_operatorMean (hγ : 0 ≤ γ) {η : ℝ} (hη : 0 < η) :
    ∃ K₁ : ℝ → H →L[ℝ] H, Continuous K₁ ∧ (∀ t, ‖K₁ t‖ ≤ γ) ∧ ∀ t x, K₁ t x = η⁻¹ • ∫ s in t..(t + η), K s x := by
  let K₁ : ℝ → H →L[ℝ] H := fun t ↦ LinearMap.mkContinuous
    { toFun := fun x ↦ η⁻¹ • ∫ s in t..(t + η), K s x
      map_add' := fun x y ↦ by
        simp only [map_add]
        rw [intervalIntegral.integral_add (intervalIntegrable_apply hK hm x _ _) (intervalIntegrable_apply hK hm y _ _), smul_add]
      map_smul' := fun a x ↦ by
        simp only [map_smul, RingHom.id_apply]
        rw [intervalIntegral.integral_smul, smul_comm] } γ fun x ↦ by
      have h1 := norm_integral_apply_le hK x t (t + η)
      rw [add_sub_cancel_left, abs_of_pos hη] at h1
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hη.le, inv_mul_le_iff₀ hη]
      linarith
  have happ : ∀ t x, K₁ t x = η⁻¹ • ∫ s in t..(t + η), K s x := fun t x ↦ rfl
  refine ⟨K₁, ?_, fun t ↦ LinearMap.mkContinuous_norm_le _ hγ _, happ⟩
  have hlip : ∀ s t, ‖K₁ t - K₁ s‖ ≤ 2 * γ / η * |t - s| := by
    intro s t
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [sub_apply, happ, happ, ← smul_sub, intervalIntegral.integral_interval_sub_interval_comm (intervalIntegrable_apply hK hm x _ _)
      (intervalIntegrable_apply hK hm x _ _) (intervalIntegrable_apply hK hm x _ _), norm_smul, norm_inv, Real.norm_of_nonneg hη.le,
      inv_mul_le_iff₀ hη]
    have h1 := norm_integral_apply_le hK x t s
    have h2 := norm_integral_apply_le hK x (t + η) (s + η)
    rw [add_sub_add_right_eq_sub] at h2
    rw [abs_sub_comm] at h1 h2
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    field_simp; ring
  refine continuous_iff_continuousAt.2 fun s ↦ tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ hlip s t) ?_)
  have : Continuous fun t ↦ 2 * γ / η * |t - s| := by fun_prop
  simpa using this.tendsto s

end Mean

/-- The approximation, with the convergence almost everywhere. -/
private theorem exists_seq (hγ : 0 ≤ γ) (hL : LowerOrder ω T γ B C) (hw : AEStronglyMeasurable w (volume.restrict (Ioc 0 T))) :
    ∃ K₁ : ℕ → ℝ → H →L[ℝ] H, (∀ n, Continuous (K₁ n)) ∧ (∀ n t, ‖K₁ n t‖ ≤ γ) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), Tendsto (fun n ↦ K₁ n t (w t)) atTop (𝓝 (C t (w t))) := by
  classical
  let K : ℝ → H →L[ℝ] H := indicator (Ioc 0 T) C
  have hK : ∀ t, ‖K t‖ ≤ γ := fun t ↦ by
    by_cases ht : t ∈ Ioc 0 T
    · simpa [K, indicator_of_mem ht] using hL.bound t ht
    · simpa [K, indicator_of_notMem ht] using hγ
  have hm : ∀ x, AEStronglyMeasurable (fun t ↦ K t x) volume := fun x ↦ by
    have h1 := (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2 (hL.measurable x)
    refine h1.congr (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioc 0 T
    · simp [K, indicator_of_mem ht]
    · simp [K, indicator_of_notMem ht]
  choose K₁ hc hb ha using fun n : ℕ ↦ exists_operatorMean hK hm hγ (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  refine ⟨K₁, hc, hb, ?_⟩
  obtain ⟨S, ⟨d, hd, hSd⟩, hS⟩ := hw.isSeparable_ae_range
  have h1 : ∀ᵐ t, ∀ x ∈ d, Tendsto (fun n ↦ K₁ n t x) atTop (𝓝 (K t x)) := by
    refine (ae_ball_iff hd).2 fun x _ ↦ ?_
    filter_upwards [ae_tendsto_rightMean (locallyIntegrable_apply hK hm x)] with t ht
    have h2 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n ↦ by
        simp only [mem_Ioi]; positivity⟩
    refine (ht.comp h2).congr fun n ↦ ?_
    rw [ha]; rfl
  filter_upwards [ae_restrict_of_ae h1, hS, ae_restrict_mem measurableSet_Ioc] with t ht hwt htT
  have hKt : K t = C t := indicator_of_mem htT C
  rw [← hKt]
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨x, hx, hxw⟩ := Metric.mem_closure_iff.1 (hSd hwt) (ε / (4 * (γ + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (ht x hx) (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h3 := hN n hn
  rw [dist_eq_norm] at h3 hxw ⊢
  have e : K₁ n t (w t) - K t (w t) = K₁ n t (w t - x) + (K₁ n t x - K t x) - K t (w t - x) := by simp only [map_sub]; abel
  have h4 := (K₁ n t).le_of_opNorm_le (hb n t) (w t - x)
  have h5 := (K t).le_of_opNorm_le (hK t) (w t - x)
  have h6 : γ * ‖w t - x‖ ≤ ε / 4 := by
    calc _ ≤ (γ + 1) * (ε / (4 * (γ + 1))) := by gcongr; linarith
      _ = ε / 4 := by field_simp
  rw [e]
  have h7 := norm_sub_le (K₁ n t (w t - x) + (K₁ n t x - K t x)) (K t (w t - x))
  have h8 := norm_add_le (K₁ n t (w t - x)) (K₁ n t x - K t x)
  linarith

omit [CompleteSpace H] in
private theorem measurable_clm_apply {K : ℝ → H →L[ℝ] H} (hK : Continuous K) {μ : Measure ℝ} (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun t ↦ K t (w t)) μ :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := H) (F := H)).continuous.comp_aestronglyMeasurable (hK.aestronglyMeasurable.prodMk hw)

/-- The image of a square integrable curve is square integrable. -/
theorem memLp_timeApprox (hγ : 0 ≤ γ) (hL : LowerOrder ω T γ B C) (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) :
    MemLp (fun t ↦ C t (w t)) 2 (volume.restrict (Ioc 0 T)) := by
  obtain ⟨K₁, hc, -, ht⟩ := exists_seq hγ hL hw.1
  refine hw.of_le_mul (c := γ) (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ measurable_clm_apply (hc n) hw.1) ht) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (C t).le_of_opNorm_le (hL.bound t ht) _

/-- **The approximation by a continuous curve of operators**, along a given square integrable curve. -/
theorem exists_timeApprox (hγ : 0 ≤ γ) (hL : LowerOrder ω T γ B C) (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ : ℝ → H →L[ℝ] H, Continuous C₁ ∧ (∀ t, ‖C₁ t‖ ≤ γ) ∧ ∫ t in Ioc 0 T, ‖C t (w t) - C₁ t (w t)‖ ^ 2 ≤ ε := by
  obtain ⟨K₁, hc, hb, ht⟩ := exists_seq hγ hL hw.1
  have hCw := (memLp_timeApprox hγ hL hw).1
  have h1 : Tendsto (fun n ↦ ∫ t in Ioc 0 T, ‖C t (w t) - K₁ n t (w t)‖ ^ 2) atTop (𝓝 (∫ _ in Ioc 0 T, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ (2 * γ) ^ 2 * ‖w t‖ ^ 2)
      (fun n ↦ ((hCw.sub (measurable_clm_apply (hc n) hw.1)).norm.pow 2)) (hw.norm.integrable_sq.const_mul _) (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
      have h2 := (C t).le_of_opNorm_le (hL.bound t ht) (w t)
      have h3 := (K₁ n t).le_of_opNorm_le (hb n t) (w t)
      have h4 := norm_sub_le (C t (w t)) (K₁ n t (w t))
      gcongr
      linarith
    · filter_upwards [ht] with t ht
      have h2 : Tendsto (fun n ↦ C t (w t) - K₁ n t (w t)) atTop (𝓝 0) := by simpa using ht.const_sub (C t (w t))
      simpa using h2.norm.pow 2
  rw [integral_zero] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  exact ⟨K₁ n, hc n, hb n, hn.le⟩

end Lorentz.OsgoodDuality
