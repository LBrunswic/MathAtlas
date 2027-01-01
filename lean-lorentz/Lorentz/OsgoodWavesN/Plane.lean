import Lorentz.OsgoodWavesN.Corollaries
import Lorentz.RoughWaves.BelowOsgood
import Lorentz.RoughWaves.Mollify

/-!
# In dimension `1 + 1`: the equation is that of `Lorentz.RoughWaves`, and the contrast below Osgood's condition

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`). **No label is marked.**

* `exists_formDet_eq`, `exists_fluxForm_eq`: the density of `Flux` is that of `RoughWaves`, up to a constant which does not depend on the metric.
* **`waveEquationC_sol_eq`**: on a surface, the continuous solutions in `H¹_loc` are those of `RoughWaves.weakWaveEquation g (.sobolev 2)`.
* **`exists_wave_not_dominatedAE`**: for a concave `ω` with `∫₀ ds/ω² < ∞`, there are a metric of modulus `C ω` on `ℝ²` and a continuous solution in `H¹_loc`, `0` for `t ≤ 0`, which is not `0` almost everywhere near `0`; the closed light
  cones do not dominate the equation in `H¹_loc`, modulo null sets.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory Module
open scoped Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace OsgoodWavesN

local notation "ℝ²" => ℝ × ℝ

open Causal.PdeNegative (eventually_nhds_inf_ae_iff)

/-! ### The density -/

/-- The two determinants are equal up to a positive constant. -/
theorem exists_formDet_eq : ∃ d : ℝ, d ≠ 0 ∧ ∀ B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ, RoughWaves.formDet B = d ^ 2 * formDet B := by
  have hn : finrank ℝ ℝ² = 2 := by simp
  let σ : Fin (finrank ℝ ℝ²) ≃ Fin 2 := finCongr hn
  let S : ℝ² ≃L[ℝ] ℝ² := ((finBasis ℝ ℝ²).equiv (Basis.finTwoProd ℝ) σ).toContinuousLinearEquiv
  have hS : ∀ i, S (finBasis ℝ ℝ² i) = Basis.finTwoProd ℝ (σ i) := fun i ↦ Basis.equiv_apply _ _ _ _
  refine ⟨(S : ℝ² →L[ℝ] ℝ²).det, (S.toLinearEquiv.isUnit_det').ne_zero, fun B ↦ ?_⟩
  rw [← formDet_comp, formDet]
  have h1 : (Matrix.of fun i j ↦ (B.bilinearComp (S : ℝ² →L[ℝ] ℝ²) (S : ℝ² →L[ℝ] ℝ²)) (finBasis ℝ ℝ² i) (finBasis ℝ ℝ² j)) =
      (Matrix.of fun i j : Fin 2 ↦ B (Basis.finTwoProd ℝ i) (Basis.finTwoProd ℝ j)).submatrix σ σ := by
    ext i j
    change B (S _) (S _) = B _ _
    rw [hS, hS]
  rw [h1, Matrix.det_submatrix_equiv_self, Matrix.det_fin_two]
  simp [RoughWaves.formDet]

theorem exists_fluxForm_eq : ∃ d : ℝ, 0 < d ∧ ∀ (B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (α β : ℝ² →L[ℝ] ℝ), RoughWaves.fluxForm B α β = d * α (fluxOp B β) := by
  obtain ⟨d, hd, h⟩ := exists_formDet_eq
  refine ⟨|d|, abs_pos.2 hd, fun B α β ↦ ?_⟩
  rw [RoughWaves.fluxForm, h, abs_mul, abs_of_nonneg (sq_nonneg d), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, fluxOp, smul_apply, map_smul, smul_eq_mul, mul_assoc]

/-! ### The equation near a point -/

/-- The measure plays no role. -/
theorem IsWeakOn.of_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ ν : Measure E} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {A : E → (E →L[ℝ] ℝ) →L[ℝ] E} {u : E → ℝ} {D : E → E →L[ℝ] ℝ} {W : Set E} (h : IsWeakOn μ A u D W) : IsWeakOn ν A u D W := by
  have h1 := Measure.isAddLeftInvariant_eq_smul ν μ
  set c := ν.addHaarScalarFactor μ with hc
  have h2 : ν = (c : ENNReal) • μ := h1
  have h3 : ν.restrict W = (c : ENNReal) • μ.restrict W := by rw [h2, Measure.restrict_smul]
  refine ⟨⟨h3 ▸ h.memLp.smul_measure ENNReal.coe_ne_top, h3 ▸ h.memLp_deriv.smul_measure ENNReal.coe_ne_top, fun ψ hψ v ↦ ?_⟩, fun ψ hψ ↦ ?_⟩
  · rw [h2, integral_smul_measure, integral_smul_measure, h.integral_eq ψ hψ v, smul_neg]
  · rw [h2, integral_smul_measure, h.eq_zero ψ hψ, smul_zero]

variable {G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} {u : ℝ² → ℝ} {p : ℝ²}

theorem waveNear_of_weakWaveAt (h : RoughWaves.WeakWaveAt G (.sobolev 2) u p) : WaveNear G u p := by
  obtain ⟨⟨W₁, D₁, hW₁, hp₁, h1, h2⟩, W, D, hW, hpW, hw⟩ := h
  obtain ⟨d, hd, hflux⟩ := exists_fluxForm_eq
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hW.inter hW₁).mem_nhds ⟨hpW, hp₁⟩)
  have hb : Metric.ball p r ⊆ W ∩ W₁ := Metric.ball_subset_closedBall.trans hball
  have hae := (hw.weakDeriv.mono inter_subset_left).ae_eq (h1.mono inter_subset_right) (hW.inter hW₁)
  haveI : IsFiniteMeasure ((volume : Measure ℝ²).restrict (Metric.ball p r)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h3 : IsWeakOn volume (fun x ↦ fluxOp (G x)) u D (Metric.ball p r) := by
    refine ⟨⟨?_, ?_, fun ψ hψ v ↦ hw.weakDeriv.integral_eq ψ ⟨hψ.contDiff, hψ.compact, hψ.subset.trans (hb.trans inter_subset_left)⟩ v⟩, fun ψ hψ ↦ ?_⟩
    · obtain ⟨C, hC⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn (hw.continuousOn.mono (hball.trans inter_subset_left))
      exact MemLp.of_bound ((hw.continuousOn.mono (hb.trans inter_subset_left)).aestronglyMeasurable measurableSet_ball) C
        ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx ↦ hC x (Metric.ball_subset_closedBall hx)))
    · refine (h2.mono_measure (Measure.restrict_mono (hb.trans inter_subset_right) le_rfl)).ae_eq ((ae_restrict_iff' measurableSet_ball).2 (hae.mono fun x hx hxb ↦ (hx (hb hxb)).symm))
    · have h4 := hw.integral_eq ψ ⟨hψ.contDiff, hψ.compact, hψ.subset.trans (hb.trans inter_subset_left)⟩
      simp only [hflux] at h4
      rw [integral_const_mul] at h4
      exact (mul_eq_zero.1 h4).resolve_left hd.ne'
  exact ⟨_, D, Metric.isOpen_ball, Metric.mem_ball_self hr, h3.of_haar⟩

theorem weakWaveAt_of_waveNear (hc : ∀ᶠ q in 𝓝 p, ContinuousAt u q) (h : WaveNear G u p) : RoughWaves.WeakWaveAt G (.sobolev 2) u p := by
  obtain ⟨W, D, hW, hpW, hw⟩ := h
  have hw : IsWeakOn volume (fun x ↦ fluxOp (G x)) u D W := hw.of_haar
  obtain ⟨d, hd, hflux⟩ := exists_fluxForm_eq
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 (inter_mem (hW.mem_nhds hpW) hc)
  have hbW : Metric.ball p r ⊆ W := fun x hx ↦ (hball hx).1
  haveI : IsFiniteMeasure ((volume : Measure ℝ²).restrict (Metric.ball p r)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h2 : MemLp D 2 (volume.restrict (Metric.ball p r)) := hw.memLp_deriv.mono_measure (Measure.restrict_mono hbW le_rfl)
  have h1 : RoughWaves.IsWeakDeriv u D (Metric.ball p r) := ⟨h2.integrable (by norm_num), fun ψ hψ v ↦ hw.integral_eq ψ ⟨hψ.contDiff, hψ.compact, hψ.subset.trans hbW⟩ v⟩
  refine ⟨⟨_, D, Metric.isOpen_ball, Metric.mem_ball_self hr, h1, h2⟩, _, D, Metric.isOpen_ball, Metric.mem_ball_self hr, fun x hx ↦ ContinuousAt.continuousWithinAt (hball hx).2, h1, fun ψ hψ ↦ ?_⟩
  simp only [hflux]
  rw [integral_const_mul, hw.eq_zero ψ ⟨hψ.contDiff, hψ.compact, hψ.subset.trans hbW⟩, mul_zero]

/-- **On a surface, the continuous solutions in `H¹_loc` are those of `RoughWaves`.** -/
theorem waveEquationC_sol_eq {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ² M] [IsManifold 𝓘(ℝ, ℝ²) 1 M] (g : Metric ℝ² M) (U : Opens M) :
    (waveEquationC g).Sol U = (RoughWaves.weakWaveEquation g (.sobolev 2)).Sol U := by
  ext v
  refine forall₂_congr fun p hp ↦ ⟨fun h e he hpe ↦ ?_, fun h ↦ ⟨?_, fun e he hpe ↦ waveNear_of_weakWaveAt (h e he hpe)⟩⟩
  · refine weakWaveAt_of_waveNear ?_ (h.2 e he hpe)
    have h1 := (e.continuousAt_symm (e.map_source hpe)).eventually (by rw [e.left_inv hpe]; exact h.1)
    filter_upwards [h1, e.open_target.mem_nhds (e.map_source hpe)] with y hy hyt using hy.comp (e.continuousAt_symm hyt)
  · set c := chartAt ℝ² p with hc
    obtain ⟨-, W, D, hW, hpW, hw⟩ := h c (chart_mem_atlas ℝ² p) (mem_chart_source ℝ² p)
    filter_upwards [c.open_source.mem_nhds (mem_chart_source ℝ² p), (c.continuousAt (mem_chart_source ℝ² p)).preimage_mem_nhds (hW.mem_nhds hpW)] with q hq hqW
    have h2 : ContinuousAt (fun z ↦ (Causal.zeroExt U v ∘ c.symm) (c z)) q := ContinuousAt.comp (g := Causal.zeroExt U v ∘ c.symm) (hw.continuousOn.continuousAt (hW.mem_nhds hqW)) (c.continuousAt hq)
    refine h2.congr ?_
    filter_upwards [c.open_source.mem_nhds hq] with z hz
    simp only [Function.comp_apply, c.left_inv hz]

/-! ### The contrast -/

/-- **Below Osgood's condition the closed light cones do not dominate in `H¹`.** For a concave `ω` with `∫₀ ds/ω² < ∞`, there are on `ℝ²` a metric of modulus `C ω`, with a time orientation, and a continuous function `u` in `H¹_loc` which
satisfies the weak equation, is `0` for `t ≤ 0`, and is not `0` almost everywhere near `0`. So the solution `0` is not determined by the past modulo null sets for the closed light cones, nor for any causality along which `t` increases. -/
theorem exists_wave_not_dominatedAE {ω : ℝ → ℝ} (h : IsConcaveModulus ω) (h2 : IntegrableOn (fun s ↦ (ω s ^ 2)⁻¹) (Ioc 0 1)) :
    ∃ (g : Metric ℝ² ℝ²) (τ : TimeOrientation g) (u : ℝ² → ℝ), g.HasGlobalModulus ω ∧ Continuous u ∧ (waveEquation g).IsSolution u ∧ (∀ p : ℝ², p.1 ≤ 0 → u p = 0) ∧
      (¬ ∀ᶠ p in 𝓝 (0 : ℝ²) ⊓ ae volume, u p = 0) ∧ (¬ Causal.PdeNegative.DeterminedByPastAE τ.coneCausality (waveEquation g) volume fun _ ↦ 0) ∧
      ¬ DominatesEquationAE τ.coneCausality (waveEquation g) volume := by
  have hm := h.isModulus
  have hO := RoughWaves.not_osgood_of_sq hm h2
  have hs := RoughWaves.lateWave_isSolution_sobolev hm h2
  have huc := RoughWaves.continuous_lateWave hm hO
  have hs' : (waveEquation (RoughWaves.tiltMetric hm)).IsSolution (RoughWaves.lateWave ω) := waveEquationC_sol_subset _ (by
    have := hs
    rw [Causal.Equation.IsSolution, ← waveEquationC_sol_eq] at this
    exact this)
  have hne : ¬ ∀ᶠ p in 𝓝 (0 : ℝ²) ⊓ ae volume, RoughWaves.lateWave ω p = 0 := fun hc ↦ RoughWaves.lateWave_not_eventually_zero
    ((isLebesgueClass_self (volume : Measure ℝ²)).eventuallyEq (Eventually.of_forall fun q ↦ huc.continuousAt) (Eventually.of_forall fun _ ↦ continuousAt_const) hc)
  have hnot : ¬ Causal.PdeNegative.DeterminedByPastAE (RoughWaves.tiltTime hm).coneCausality (waveEquation (RoughWaves.tiltMetric hm)) volume fun _ ↦ 0 :=
    Causal.PdeNegative.not_determinedByPastAE_of_nhds hs' ⊤ trivial (fun y hy hy0 ↦ mem_inf_of_left (RoughWaves.lateWave_eventually_eq_zero hm hO (RoughWaves.fst_lt_of_le hm hy hy0).le hy0)) hne
  have h0 : (waveEquation (RoughWaves.tiltMetric hm)).IsSolution fun _ ↦ 0 := waveEquation_isSolution_iff.2 fun p e _ _ ↦ ⟨univ, _, isOpen_univ, trivial, isWeakOn_zero⟩
  exact ⟨RoughWaves.tiltMetric hm, RoughWaves.tiltTime hm, RoughWaves.lateWave ω, RoughWaves.tiltMetric_hasGlobalModulus h, huc, hs', fun p ↦ RoughWaves.lateWave_eq_zero hm hO, hne, hnot, fun hc ↦ hnot (hc _ h0).1⟩

/-- **The contrast, for a concave modulus.** If `∫₀ ds/ω = ∞`, the closed light cones of every metric of modulus `C ω` on `ℝ²` dominate the equation in `H¹_loc`. If `∫₀ ds/ω² < ∞`, those of some metric of modulus `C ω` do not. Between the two
conditions nothing is said. -/
theorem osgood_contrast {ω : ℝ → ℝ} (h : IsConcaveModulus ω) :
    (Osgood ω → ∀ (g : Metric ℝ² ℝ²) (τ : TimeOrientation g), g.HasGlobalModulus ω → DominatesEquationAE τ.coneCausality (waveEquation g) volume) ∧
      (IntegrableOn (fun s ↦ (ω s ^ 2)⁻¹) (Ioc 0 1) → ∃ (g : Metric ℝ² ℝ²) (τ : TimeOrientation g), g.HasGlobalModulus ω ∧ ¬ DominatesEquationAE τ.coneCausality (waveEquation g) volume) :=
  ⟨fun hO _ τ hg ↦ coneCausality_dominatesAE_of_hasLocalModulus τ (isLebesgueClass_self volume) h.isModulus hO hg.hasLocalModulus, fun h2 ↦
    let ⟨g, τ, _, hg, _, _, _, _, _, hn⟩ := exists_wave_not_dominatedAE h h2
    ⟨g, τ, hg, hn⟩⟩

/-! ### An instance which is not Lipschitz -/

/-- **`-(1 + √|x|) dt² + dx²`**: it does not depend on `t`, and it is not locally Lipschitz. Its closed light cones have push-up and dominate the equation in `H¹_loc`. -/
theorem rootTime_dominatesAE : ¬ rootMetric.IsLocallyLipschitz ∧ rootTime.coneCausality.PushUp ∧ DominatesEquationAE rootTime.coneCausality (waveEquation rootMetric) volume :=
  ⟨rootMetric_not_isLocallyLipschitz.1, rootTime_causallyPlain.2.1,
    coneCausality_dominatesAE_of_osgood rootTime (isLebesgueClass_self volume) fun x ↦ ⟨_, isConcaveModulus_id.isModulus, osgood_id, rootMetric_hasTimeModulusAt _ x⟩⟩

end OsgoodWavesN

end Lorentz
