import Lorentz.OsgoodWavesN.Theorems
import Lorentz.Osgood.Equivalence
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Osgood's condition along one time-like direction: the measure, the continuous solutions, the cases

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`). **No label is marked.**

* `exists_isLebesgueClass`: a second countable manifold has a measure of the class of Lebesgue.
* `waveEquationC g`: the solutions which are continuous. **`coneCausality_dominates_of_osgood`**: the closed light cones dominate it in the sense of `Causal.Causality.DominatesEquation`, with no null set.
* **`osgood_pushUp_and_dominates`**: one hypothesis for the curves and for the waves: push-up, no causal bubble, domination.
* `coneCausality_dominatesAE_of_hasLocalModulus`, `_of_isLocallyLipschitz`: a modulus in all directions.
* `hasTimeModulusAt_of_lipschitz`, `hasTimeModulusAt_of_invariant`: on a vector space, metrics which are Lipschitz along `T` only, and metrics which do not depend on the time; **`coneCausality_dominatesAE_of_invariant`**.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace OsgoodWavesN

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

open Causal (Equation UniqueAcross localEquation mem_localEquation_iff localEquation_isSolution_iff zeroExt zeroExt_of_mem)
open Causal.PdeNegative (eventually_nhds_inf_ae_iff)

/-! ### A measure of the class of Lebesgue -/

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- Null sets in two charts. -/
theorem addHaar_image_chart {e c : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {S : Set M} (hSe : S ⊆ e.source) (hSc : S ⊆ c.source)
    (h : (Measure.addHaar : Measure E) (c '' S) = 0) : (Measure.addHaar : Measure E) (e '' S) = 0 := by
  have h1 : e '' S = (c.symm.trans e) '' (c '' S) := by
    rw [← image_comp]
    refine image_congr fun z hz ↦ ?_
    change e z = e (c.symm (c z))
    rw [c.left_inv (hSc hz)]
  rw [h1]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_ h
  refine ((contDiffOn_change hc he).differentiableOn one_ne_zero).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨c.map_source (hSc hz), by rw [mem_preimage, c.left_inv (hSc hz)]; exact hSe hz⟩

/-- **A second countable manifold of class `C¹` has a measure of the class of Lebesgue.** -/
theorem exists_isLebesgueClass [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] : ∃ μ : Measure M, IsLebesgueClass (E := E) μ := by
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.countable_cover_nhds fun p : M ↦ (chartAt E p).open_source.mem_nhds (mem_chart_source E p)
  haveI : Countable t := htc.to_subtype
  let ν : t → Measure M := fun p ↦ ((Measure.addHaar : Measure E).restrict (chartAt E p.1).target).map (chartAt E p.1).symm
  have hae : ∀ p : t, AEMeasurable (chartAt E p.1).symm ((Measure.addHaar : Measure E).restrict (chartAt E p.1).target) := fun p ↦
    (chartAt E p.1).continuousOn_symm.aemeasurable (chartAt E p.1).open_target.measurableSet
  have hνapp : ∀ (p : t) {S : Set M}, MeasurableSet S → ν p S = (Measure.addHaar : Measure E) (chartAt E p.1 '' (S ∩ (chartAt E p.1).source)) := fun p S hS ↦ by
    change ((Measure.addHaar : Measure E).restrict (chartAt E p.1).target).map (chartAt E p.1).symm S = _
    rw [Measure.map_apply_of_aemeasurable (hae p) hS, Measure.restrict_apply' (chartAt E p.1).open_target.measurableSet, inter_comm S, (chartAt E p.1).image_source_inter_eq', inter_comm]
  refine ⟨Measure.sum ν, fun e he S hS ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.subset_maximalAtlas he
    have h0 : Measure.sum ν (toMeasurable (Measure.sum ν) S) = 0 := by rw [measure_toMeasurable]; exact h
    have h1 := (Measure.sum_apply_eq_zero).1 h0
    have h2 : S ⊆ ⋃ p : t, S ∩ (chartAt E p.1).source := fun z hz ↦ by
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (ht ▸ mem_univ z)
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hz, hzp⟩
    refine measure_mono_null (image_mono h2) ?_
    rw [image_iUnion]
    refine measure_iUnion_null fun p ↦ addHaar_image_chart hem (IsManifold.chart_mem_maximalAtlas p.1) (inter_subset_left.trans hS) inter_subset_right ?_
    have h3 := h1 p
    rw [hνapp p (measurableSet_toMeasurable _ _)] at h3
    exact measure_mono_null (image_mono (inter_subset_inter_left _ (subset_toMeasurable _ _))) h3
  · have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.subset_maximalAtlas he
    set N := toMeasurable (Measure.addHaar : Measure E) (e '' S) with hN
    have hN0 : (Measure.addHaar : Measure E) N = 0 := by rw [hN, measure_toMeasurable]; exact h
    have hSm : MeasurableSet (e.source ∩ e ⁻¹' N) := by
      have h1 : MeasurableSet ((e.source.restrict e) ⁻¹' N) := (continuousOn_iff_continuous_restrict.1 e.continuousOn).measurable (measurableSet_toMeasurable _ _)
      have h2 := (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).measurableSet_image' h1
      convert! h2 using 1
      ext z
      simp [and_comm]
    refine measure_mono_null (t := e.source ∩ e ⁻¹' N) (fun z hz ↦ ⟨hS hz, subset_toMeasurable _ _ ⟨z, hz, rfl⟩⟩) ?_
    rw [Measure.sum_apply_eq_zero]
    intro p
    rw [hνapp p hSm]
    refine addHaar_image_chart (IsManifold.chart_mem_maximalAtlas p.1) hem inter_subset_right (inter_subset_left.trans inter_subset_left) (measure_mono_null ?_ hN0)
    rintro _ ⟨z, hz, rfl⟩
    exact hz.1.2

/-! ### The continuous solutions -/

/-- **The continuous solutions of `waveEquation g`**: continuous functions of `H¹_loc` which satisfy the weak equation. -/
def waveEquationC (g : Metric E M) : Equation M ℝ :=
  localEquation (fun u p ↦ (∀ᶠ q in 𝓝 p, ContinuousAt u q) ∧ ∀ e ∈ atlas E M, p ∈ e.source → WaveNear (g.coordIn e) (u ∘ e.symm) (e p))
    fun _ _ _ h hf ↦ ⟨by filter_upwards [hf.1, h.eventually_nhds] with q h1 h2 using h1.congr h2, fun e he hp ↦ (hf.2 e he hp).congr .rfl (eventuallyEq_comp_symm e hp h)⟩

theorem waveEquationC_isSolution_iff {g : Metric E M} {u : M → ℝ} : (waveEquationC g).IsSolution u ↔ Continuous u ∧ (waveEquation g).IsSolution u := by
  rw [waveEquationC, localEquation_isSolution_iff, waveEquation_isSolution_iff]
  exact ⟨fun h ↦ ⟨continuous_iff_continuousAt.2 fun p ↦ (h p).1.self_of_nhds, fun p ↦ (h p).2⟩, fun h p ↦ ⟨Eventually.of_forall fun q ↦ h.1.continuousAt, h.2 p⟩⟩

theorem waveEquationC_sol_subset {g : Metric E M} (U : Opens M) : (waveEquationC g).Sol U ⊆ (waveEquation g).Sol U := fun _ h p hp ↦ (h p hp).2

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- Two functions which are continuous near `p`, and equal almost everywhere near `p`, are equal near `p`. -/
theorem IsLebesgueClass.eventuallyEq [MeasurableSpace M] {μ : Measure M} (hμ : IsLebesgueClass (E := E) μ) {f h : M → ℝ} {p : M} (hf : ∀ᶠ q in 𝓝 p, ContinuousAt f q) (hh : ∀ᶠ q in 𝓝 p, ContinuousAt h q)
    (hfh : ∀ᶠ z in 𝓝 p ⊓ ae μ, f z = h z) : ∀ᶠ z in 𝓝 p, f z = h z := by
  obtain ⟨N, hN, hae⟩ := eventually_nhds_inf_ae_iff.1 hfh
  set c := chartAt E p with hc
  filter_upwards [hf, hh, eventually_mem_nhds_iff.2 hN, c.open_source.mem_nhds (mem_chart_source E p)] with q h1 h2 h3 h4
  by_contra hne
  obtain ⟨O, hO, hOo, hqO⟩ := mem_nhds_iff.1 (inter_mem (inter_mem ((h1.sub h2).eventually_ne (sub_ne_zero.2 hne)) h3) (c.open_source.mem_nhds h4))
  have h5 : μ O = 0 := measure_mono_null (fun z hz ↦ by
    have := hO hz
    exact fun hc ↦ this.1.1 (sub_eq_zero.2 (hc this.1.2))) hae
  have h6 := (hμ c (chart_mem_atlas E p) O fun z hz ↦ (hO hz).2).1 h5
  have h7 : IsOpen (c '' O) := c.isOpen_image_of_subset_source hOo fun z hz ↦ (hO hz).2
  exact (h7.measure_pos _ ⟨c q, q, hqO, rfl⟩).ne' h6

section Dominates

variable [IsManifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M] {g : Metric E M}

/-- **Among the continuous functions of `H¹_loc` the closed light cones dominate the equation**, in the sense of `Causal.Causality.DominatesEquation`, if near each point the metric has, along one time-like direction, a modulus of continuity
which satisfies Osgood's condition. -/
theorem coneCausality_dominates_of_osgood (τ : TimeOrientation g) (hg : ∀ x : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x) : τ.coneCausality.DominatesEquation (waveEquationC g) := by
  intro u hu
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  borelize M
  obtain ⟨μ, hμ⟩ := exists_isLebesgueClass (E := E) (M := M)
  obtain ⟨huc, hu'⟩ := waveEquationC_isSolution_iff.1 hu
  have key : ∀ {V : Opens M} {v : V → ℝ}, v ∈ (waveEquationC g).Sol V → ∀ {p : M}, p ∈ V → (∀ᶠ z in 𝓝 p ⊓ ae μ, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z) → ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z := by
    intro V v hv p hp h
    have h1 := hμ.eventuallyEq (hv p hp).1 (Eventually.of_forall fun q ↦ huc.continuousAt) (f := zeroExt V v) (by
      filter_upwards [h, mem_inf_of_left (V.isOpen.mem_nhds hp)] with z hz hzV
      rw [zeroExt_of_mem hzV, hz hzV])
    filter_upwards [h1] with z hz hzV
    rwa [zeroExt_of_mem hzV] at hz
  have hU := waveEquation_uniqueAcrossAE τ hμ hg hu'
  refine UniqueAcross.dominates τ.conePair_isRegularCone ⟨fun V p hp v hv φ hφ hinc hvu ↦ ?_, fun V p hp v hv φ hφ hinc hvu ↦ ?_⟩
  · exact key hv hp (hU.1 V p hp v (waveEquationC_sol_subset V hv) φ hφ hinc (Eventually.of_forall fun z hz h ↦ hvu ⟨z, hz⟩ h))
  · exact key hv hp (hU.2 V p hp v (waveEquationC_sol_subset V hv) φ hφ hinc (Eventually.of_forall fun z hz h ↦ hvu ⟨z, hz⟩ h))

variable [MeasurableSpace M] {μ : Measure M}

/-- **One hypothesis for the curves and for the waves.** If near each point the continuous metric has, along one time-like direction, a modulus of continuity which satisfies Osgood's condition, then the closed light cones have push-up, they
are causally plain, and they dominate the wave equation among the functions of `H¹_loc`. -/
theorem osgood_pushUp_and_dominates (τ : TimeOrientation g) (hμ : IsLebesgueClass (E := E) μ) (hg : ∀ x : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x) :
    τ.coneCausality.PushUp ∧ τ.coneCausality.CausallyPlain ∧ DominatesEquationAE τ.coneCausality (waveEquation g) μ ∧ τ.coneCausality.DominatesEquation (waveEquationC g) :=
  ⟨τ.coneCausality_pushUp_of_osgood hg, τ.coneCausality_causallyPlain_of_osgood hg, coneCausality_dominatesAE_of_osgood τ hμ hg, coneCausality_dominates_of_osgood τ hg⟩

/-- A modulus in all directions. -/
theorem coneCausality_dominatesAE_of_hasLocalModulus (τ : TimeOrientation g) (hμ : IsLebesgueClass (E := E) μ) {ω : ℝ → ℝ} (hω : IsModulus ω) (hO : Osgood ω) (hg : g.HasLocalModulus ω) :
    DominatesEquationAE τ.coneCausality (waveEquation g) μ :=
  coneCausality_dominatesAE_of_osgood τ hμ fun x ↦ ⟨ω, hω, hO, hg.hasTimeModulusAt x⟩

/-- **For a locally Lipschitz metric the closed light cones dominate** among the functions of `H¹_loc`, in every dimension. -/
theorem coneCausality_dominatesAE_of_isLocallyLipschitz [IsManifold 𝓘(ℝ, E) 2 M] (τ : TimeOrientation g) (hμ : IsLebesgueClass (E := E) μ) (hg : g.IsLocallyLipschitz) :
    DominatesEquationAE τ.coneCausality (waveEquation g) μ :=
  coneCausality_dominatesAE_of_hasLocalModulus τ hμ isConcaveModulus_id.isModulus osgood_id (g.isLocallyLipschitz_iff_hasLocalModulus.1 hg)

end Dominates

/-! ### On a vector space: a metric which is Lipschitz in the time only, or which does not depend on it -/

section Space

variable {g : Metric E E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem coordIn_chartAt_self (x y : E) : g.coordIn (chartAt E x) y = g.form y := by
  rw [g.coordIn_chartAt x (by simp), g.coord_model]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- **Near `x`, Lipschitz along the time-like vector `T`**, and nothing more than continuous across `T`: the modulus `ω(s) = s`. -/
theorem hasTimeModulusAt_of_lipschitz {T x : E} (hT : g.form x T T < 0) {K : ℝ} {s : Set E} (hs : s ∈ 𝓝 x) (h : ∀ y ∈ s, ∀ r : ℝ, y + r • T ∈ s → ∀ v w : E, |g.form (y + r • T) v w - g.form y v w| ≤ K * |r| * ‖v‖ * ‖w‖) :
    g.HasTimeModulusAt (fun s ↦ s) x := by
  refine ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x, T, by rw [coordIn_chartAt_self]; simpa using hT, K, s, by simpa using hs, fun y hy r hr v w ↦ ?_⟩
  rw [coordIn_chartAt_self, coordIn_chartAt_self]
  exact h y hy r hr v w

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- **A metric which does not depend on the time**: `g_{y + r T} = g_y`. -/
theorem hasTimeModulusAt_of_invariant {T x : E} (hT : g.form x T T < 0) (h : ∀ y, ∀ r : ℝ, g.form (y + r • T) = g.form y) : g.HasTimeModulusAt (fun s ↦ s) x :=
  hasTimeModulusAt_of_lipschitz hT (K := 0) univ_mem fun y _ r _ v w ↦ by rw [h]; simp

/-- **For a continuous metric on `E` which does not depend on the time, the closed light cones dominate the wave equation** in `H¹_loc`, and they have push-up. No modulus is asked in the other directions. -/
theorem coneCausality_dominatesAE_of_invariant (τ : TimeOrientation g) (μ : Measure E) [μ.IsAddHaarMeasure] {T : E} (hT : ∀ x, g.form x T T < 0) (h : ∀ y, ∀ r : ℝ, g.form (y + r • T) = g.form y) :
    τ.coneCausality.PushUp ∧ DominatesEquationAE τ.coneCausality (waveEquation g) μ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  have h1 : ∀ x : E, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x := fun x ↦ ⟨_, isConcaveModulus_id.isModulus, osgood_id, hasTimeModulusAt_of_invariant (hT x) h⟩
  exact ⟨τ.coneCausality_pushUp_of_osgood h1, coneCausality_dominatesAE_of_osgood τ (isLebesgueClass_self μ) h1⟩

/-- **For a continuous metric on `E` which is Lipschitz in the time only**, near each point, the same. -/
theorem coneCausality_dominatesAE_of_lipschitz_time (τ : TimeOrientation g) (μ : Measure E) [μ.IsAddHaarMeasure] {T : E} (hT : ∀ x, g.form x T T < 0)
    (h : ∀ x : E, ∃ K : ℝ, ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ r : ℝ, y + r • T ∈ s → ∀ v w : E, |g.form (y + r • T) v w - g.form y v w| ≤ K * |r| * ‖v‖ * ‖w‖) :
    τ.coneCausality.PushUp ∧ DominatesEquationAE τ.coneCausality (waveEquation g) μ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  have h1 : ∀ x : E, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x := fun x ↦
    let ⟨_, _, hs, hK⟩ := h x
    ⟨_, isConcaveModulus_id.isModulus, osgood_id, hasTimeModulusAt_of_lipschitz (hT x) hs hK⟩
  exact ⟨τ.coneCausality_pushUp_of_osgood h1, coneCausality_dominatesAE_of_osgood τ (isLebesgueClass_self μ) h1⟩

end Space

end OsgoodWavesN

end Lorentz
