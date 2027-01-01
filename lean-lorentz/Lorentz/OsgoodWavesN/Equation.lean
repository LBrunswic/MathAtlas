import Lorentz.OsgoodWavesN.Change
import Lorentz.OsgoodWavesN.Flux
import Lorentz.OsgoodWavesN.Bridge
import Lorentz.Osgood.PushUp
import Lorentz.Geodesic.Spray
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# The equation `∂_i (√|g| g^{ij} ∂_j u) = 0` for the functions of `H¹_loc`, on a manifold of any dimension

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`). **No label is marked**: there is no paper and no ledger.

* `WaveNear G u p`: on an open set which contains `p`, `u` is in `H¹`, and it satisfies the weak equation for the metric of coefficients `G` (`IsWeakOn` with `fluxOp (G x) = √|det G| G⁻¹`).
* **`waveEquation g : Causal.Equation M ℝ`**: near each point, in each chart of the atlas of `M`. A solution is a function, not asked to be continuous; what it is on a null set does not count (`WaveNear.congr_ae`).
* **`waveNear_of_maximalAtlas`**: the equation then holds in each chart of the maximal atlas of class `C¹`; so it does not depend on the atlas. The metric is only continuous.
* `IsLebesgueClass μ`: the null sets of the measure `μ` on `M` are those of Lebesgue, in the charts of the atlas. `isLebesgueClass_self`: on `E`, a Haar measure.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodWavesN

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-! ### Near a point of a vector space -/

/-- **The weak equation near `p`, in `H¹`**, for the metric of coefficients `G`: `u` is in `H¹` of an open set which contains `p`, and `∫ √|det G| G⁻¹(du, dψ) = 0` for the test functions `ψ` on this set. The Haar measure plays no role. -/
def WaveNear (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : E → ℝ) (p : E) : Prop := ∃ W D, IsOpen W ∧ p ∈ W ∧ IsWeakOn Measure.addHaar (fun x ↦ fluxOp (G x)) u D W

/-- **The equation does not see the null sets.** -/
theorem WaveNear.congr_ae {G G' : E → E →L[ℝ] E →L[ℝ] ℝ} {u v : E → ℝ} {p : E} (h : WaveNear G u p) (hG : G =ᶠ[𝓝 p] G') (huv : ∀ᶠ x in 𝓝 p ⊓ ae Measure.addHaar, u x = v x) : WaveNear G' v p := by
  obtain ⟨W, D, hW, hp, h⟩ := h
  obtain ⟨N, hN, hNae⟩ := Causal.PdeNegative.eventually_nhds_inf_ae_iff.1 huv
  obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 (inter_mem hG hN)
  refine ⟨W ∩ O, D, hW.inter hOo, ⟨hp, hpO⟩, (h.mono inter_subset_left).congr_ae (fun x hx ↦ ?_) (hNae.mono fun x hx hxW ↦ hx (hO hxW.2).2) (Eventually.of_forall fun _ _ ↦ rfl) (hW.inter hOo).measurableSet⟩
  have h1 : G x = G' x := (hO hx.2).1
  simp only [h1]

theorem WaveNear.congr {G G' : E → E →L[ℝ] E →L[ℝ] ℝ} {u v : E → ℝ} {p : E} (h : WaveNear G u p) (hG : G =ᶠ[𝓝 p] G') (huv : u =ᶠ[𝓝 p] v) : WaveNear G' v p :=
  h.congr_ae hG (mem_inf_of_left huv)

omit [MeasurableSpace E] [BorelSpace E] in
theorem isInvertible_of_det_ne_zero {S : E →L[ℝ] E} (h : S.det ≠ 0) : S.IsInvertible :=
  ⟨(LinearMap.equivOfDetNeZero (S : E →ₗ[ℝ] E) h).toContinuousLinearEquiv, by ext v; rfl⟩

/-- **The equation in other coordinates of class `C¹`.** -/
theorem WaveNear.comp {τ : OpenPartialHomeomorph E E} (h : ContDiffOn ℝ 1 τ τ.source) (h' : ContDiffOn ℝ 1 τ.symm τ.target) {G : E → E →L[ℝ] E →L[ℝ] ℝ} {u : E → ℝ} {p : E} (hp : p ∈ τ.source) {O : Set E}
    (hO : O ∈ 𝓝 (τ p)) (hG : ContinuousOn G O) (hL : ∀ y ∈ O, IsLorentzForm (G y)) (hu : WaveNear G u (τ p)) :
    WaveNear (fun x ↦ (G (τ x)).bilinearComp (fderiv ℝ τ x) (fderiv ℝ τ x)) (fun x ↦ u (τ x)) p := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨W, D, hW, hpW, hw⟩ := hu
  have hch := isChange_of_det (μ₁ := (Measure.addHaar : Measure E)) h h'
  have hW₂o : IsOpen (W ∩ interior O) := hW.inter isOpen_interior
  have hsub : W ∩ interior O ⊆ O := fun x hx ↦ interior_subset hx.2
  have hpW₂ : τ p ∈ W ∩ interior O := ⟨hpW, mem_interior_iff_mem_nhds.2 hO⟩
  have hev : ∀ᶠ x in 𝓝 p, x ∈ τ.source ∧ τ x ∈ W ∩ interior O := (show ∀ᶠ x in 𝓝 p, x ∈ τ.source from τ.open_source.mem_nhds hp).and ((τ.continuousAt hp).eventually (hW₂o.mem_nhds hpW₂))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  refine ⟨Metric.ball p r, _, Metric.isOpen_ball, Metric.mem_ball_self hr, hch.isWeakOn (k := 1) (hw.mono inter_subset_left) hW₂o ((continuousOn_fluxOp hG hL).mono hsub) (isCompact_closedBall p r)
    (fun x hx ↦ (hball hx).1) Metric.isOpen_ball Metric.ball_subset_closedBall (fun x hx ↦ (hball (Metric.ball_subset_closedBall hx)).2) fun x hx α β ↦ ?_⟩
  have hx' := hball (Metric.ball_subset_closedBall hx)
  rw [one_mul]
  exact fluxOp_comp (hL _ (hsub hx'.2)) (isInvertible_of_det_ne_zero (abs_pos.1 (hch.pos x hx'.1))) α β

/-! ### On a manifold -/

section Manifold

variable {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

open Causal (Equation localEquation mem_localEquation_iff localEquation_isSolution_iff zeroExt zeroExt_of_mem)
open Causal.PdeNegative (eventually_nhds_inf_ae_iff)

omit [IsManifold 𝓘(ℝ, E) 1 M] [ChartedSpace E M] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem eventuallyEq_comp_symm (e : OpenPartialHomeomorph M E) {f g : M → ℝ} {p : M} (hp : p ∈ e.source) (h : f =ᶠ[𝓝 p] g) : f ∘ e.symm =ᶠ[𝓝 (e p)] g ∘ e.symm := by
  have h1 : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    have := e.continuousAt_symm (e.map_source hp)
    rwa [ContinuousAt, e.left_inv hp] at this
  exact h1.eventually h

/-- **The equation `∂_i (√|g| g^{ij} ∂_j u) = 0` in the weak sense for the functions of `H¹_loc`**, for a continuous Lorentzian metric `g` on a manifold `M` of any dimension: near each point, in each chart of the atlas of `M`. -/
def waveEquation (g : Metric E M) : Equation M ℝ :=
  localEquation (fun u p ↦ ∀ e ∈ atlas E M, p ∈ e.source → WaveNear (g.coordIn e) (u ∘ e.symm) (e p))
    fun _ _ _ h hf e he hp ↦ (hf e he hp).congr .rfl (eventuallyEq_comp_symm e hp h)

theorem waveEquation_isSolution_iff {g : Metric E M} {u : M → ℝ} : (waveEquation g).IsSolution u ↔ ∀ p, ∀ e ∈ atlas E M, p ∈ e.source → WaveNear (g.coordIn e) (u ∘ e.symm) (e p) := localEquation_isSolution_iff

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The change of two charts of the maximal atlas. -/
theorem contDiffOn_change {e c : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) :
    ContDiffOn ℝ 1 (e.symm.trans c) (e.symm.trans c).source := fun y hy ↦ by
  rw [OpenPartialHomeomorph.trans_source] at hy
  exact (Metric.contDiffAt_change he hc hy.1 hy.2).contDiffWithinAt

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] in
theorem change_symm {e c : OpenPartialHomeomorph M E} : (e.symm.trans c).symm = c.symm.trans e := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 1 M] in
theorem contDiffOn_change_symm {e c : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) :
    ContDiffOn ℝ 1 (e.symm.trans c).symm (e.symm.trans c).target := by
  have h := contDiffOn_change hc he
  rwa [← change_symm (e := e) (c := c)] at h

/-- **The equation does not depend on the chart**, in the maximal atlas of class `C¹`. -/
theorem waveNear_change {g : Metric E M} {u : M → ℝ} {p : M} {e c : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hpe : p ∈ e.source) (hpc : p ∈ c.source) (h : WaveNear (g.coordIn c) (u ∘ c.symm) (c p)) : WaveNear (g.coordIn e) (u ∘ e.symm) (e p) := by
  set τ := e.symm.trans c with hτ
  have hps : e p ∈ τ.source := by
    rw [hτ, OpenPartialHomeomorph.trans_source]
    exact ⟨e.map_source hpe, by rw [mem_preimage, e.left_inv hpe]; exact hpc⟩
  have hτp : τ (e p) = c p := by
    change c (e.symm (e p)) = c p
    rw [e.left_inv hpe]
  have h1 : WaveNear (fun x ↦ (g.coordIn c (τ x)).bilinearComp (fderiv ℝ τ x) (fderiv ℝ τ x)) (fun x ↦ (u ∘ c.symm) (τ x)) (e p) :=
    WaveNear.comp (contDiffOn_change he hc) (contDiffOn_change_symm he hc) hps (O := c.target) (by rw [hτp]; exact c.open_target.mem_nhds (c.map_source hpc)) (g.continuousOn_coordIn hc)
      (fun y hy ↦ g.isLorentzForm_coordIn hc hy) (by rw [hτp]; exact h)
  refine h1.congr ?_ ?_
  · filter_upwards [τ.open_source.mem_nhds hps] with y hy
    rw [hτ, OpenPartialHomeomorph.trans_source] at hy
    exact (g.coordIn_eq_pullback he hc hy.1 hy.2).symm
  · filter_upwards [τ.open_source.mem_nhds hps] with y hy
    rw [hτ, OpenPartialHomeomorph.trans_source] at hy
    exact congrArg u (c.left_inv hy.2)

/-- **In each chart of the maximal atlas of class `C¹`.** -/
theorem waveNear_of_maximalAtlas {g : Metric E M} {u : M → ℝ} {p : M} (hu : ∀ e ∈ atlas E M, p ∈ e.source → WaveNear (g.coordIn e) (u ∘ e.symm) (e p)) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hpe : p ∈ e.source) : WaveNear (g.coordIn e) (u ∘ e.symm) (e p) :=
  waveNear_change he (IsManifold.chart_mem_maximalAtlas p) hpe (mem_chart_source E p) (hu _ (chart_mem_atlas E p) (mem_chart_source E p))

/-! ### The null sets of a manifold -/

/-- **A measure of the class of Lebesgue**: its null sets are, in the charts of the atlas, those of a Haar measure of the model space. -/
def IsLebesgueClass [MeasurableSpace M] (μ : Measure M) : Prop := ∀ e ∈ atlas E M, ∀ S ⊆ e.source, μ S = 0 ↔ (Measure.addHaar : Measure E) (e '' S) = 0

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- « Almost everywhere near `p` », in a chart of the atlas. -/
theorem IsLebesgueClass.eventually_iff_chart [MeasurableSpace M] {μ : Measure M} (hμ : IsLebesgueClass (E := E) μ) {c : OpenPartialHomeomorph M E} (hc : c ∈ atlas E M) {p : M} (hp : p ∈ c.source) {P : M → Prop} :
    (∀ᶠ z in 𝓝 p ⊓ ae μ, P z) ↔ ∀ᶠ y in 𝓝 (c p) ⊓ ae (Measure.addHaar : Measure E), P (c.symm y) := by
  rw [eventually_nhds_inf_ae_iff, eventually_nhds_inf_ae_iff]
  constructor
  · rintro ⟨N, hN, h⟩
    have h1 : μ {z | z ∈ c.source ∧ z ∈ N ∧ ¬ P z} = 0 := measure_mono_null (fun z hz ↦ by simpa using ⟨hz.2.1, hz.2.2⟩) (ae_iff.1 h)
    have h2 := (hμ c hc _ fun z hz ↦ hz.1).1 h1
    refine ⟨c.target ∩ c.symm ⁻¹' N, inter_mem (c.open_target.mem_nhds (c.map_source hp)) ((c.continuousAt_symm (c.map_source hp)).preimage_mem_nhds (by rwa [c.left_inv hp])), ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with y hy hyN
    by_contra hc'
    exact hy ⟨c.symm y, ⟨c.map_target hyN.1, hyN.2, hc'⟩, c.right_inv hyN.1⟩
  · rintro ⟨N, hN, h⟩
    have h1 : (Measure.addHaar : Measure E) (c '' {z | z ∈ c.source ∧ c z ∈ N ∧ ¬ P z}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 h)
      rintro _ ⟨z, ⟨hz, hzN, hzP⟩, rfl⟩
      simpa [c.left_inv hz] using ⟨hzN, hzP⟩
    have h2 := (hμ c hc _ fun z hz ↦ hz.1).2 h1
    refine ⟨c.source ∩ c ⁻¹' N, inter_mem (c.open_source.mem_nhds hp) ((c.continuousAt hp).preimage_mem_nhds hN), ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with z hz hzN
    by_contra hc'
    exact hz ⟨hzN.1, hzN.2, hc'⟩

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem eventually_change {e c : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {p : M} (hpe : p ∈ e.source) (hpc : p ∈ c.source) {P : M → Prop}
    (h : ∀ᶠ y in 𝓝 (c p) ⊓ ae (Measure.addHaar : Measure E), P (c.symm y)) : ∀ᶠ y in 𝓝 (e p) ⊓ ae (Measure.addHaar : Measure E), P (e.symm y) := by
  obtain ⟨N, hN, hae⟩ := eventually_nhds_inf_ae_iff.1 h
  set τ := e.symm.trans c with hτ
  have hps : e p ∈ τ.source := by
    rw [hτ, OpenPartialHomeomorph.trans_source]
    exact ⟨e.map_source hpe, by rw [mem_preimage, e.left_inv hpe]; exact hpc⟩
  have hτp : τ (e p) = c p := by
    change c (e.symm (e p)) = c p
    rw [e.left_inv hpe]
  have h1 := (isChange_of_det (μ₁ := (Measure.addHaar : Measure E)) (contDiffOn_change he hc) (contDiffOn_change_symm he hc)).ae_comp (P := fun y ↦ y ∈ N → P (c.symm y)) (hae.mono fun y hy _ ↦ hy)
  refine eventually_nhds_inf_ae_iff.2 ⟨τ.source ∩ τ ⁻¹' N, inter_mem (τ.open_source.mem_nhds hps) ((τ.continuousAt hps).preimage_mem_nhds (by rwa [hτp])), ?_⟩
  filter_upwards [h1] with y hy hyN
  have h2 := hy hyN.1 hyN.2
  have h3 := hyN.1
  rw [hτ, OpenPartialHomeomorph.trans_source] at h3
  have h4 : c.symm (τ y) = e.symm y := c.left_inv h3.2
  rwa [h4] at h2

/-- **« Almost everywhere near `p` », in a chart of the maximal atlas of class `C¹`.** -/
theorem IsLebesgueClass.eventually_iff [MeasurableSpace M] {μ : Measure M} (hμ : IsLebesgueClass (E := E) μ) {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {p : M} (hp : p ∈ e.source) {P : M → Prop} :
    (∀ᶠ z in 𝓝 p ⊓ ae μ, P z) ↔ ∀ᶠ y in 𝓝 (e p) ⊓ ae (Measure.addHaar : Measure E), P (e.symm y) :=
  (hμ.eventually_iff_chart (chart_mem_atlas E p) (mem_chart_source E p)).trans
    ⟨eventually_change he (IsManifold.chart_mem_maximalAtlas p) hp (mem_chart_source E p), eventually_change (IsManifold.chart_mem_maximalAtlas p) he (mem_chart_source E p) hp⟩

end Manifold

/-- On `E`, a Haar measure is of the class of Lebesgue. -/
theorem isLebesgueClass_self (μ : Measure E) [μ.IsAddHaarMeasure] : IsLebesgueClass (E := E) μ := fun e he S _ ↦ by
  rw [chartedSpaceSelf_atlas] at he
  subst he
  have h1 : (OpenPartialHomeomorph.refl E : E → E) '' S = S := image_id S
  rw [h1]
  constructor
  · intro h
    rw [Measure.isAddLeftInvariant_eq_smul (Measure.addHaar : Measure E) μ, Measure.smul_apply, h, smul_zero]
  · intro h
    rw [Measure.isAddLeftInvariant_eq_smul μ (Measure.addHaar : Measure E), Measure.smul_apply, h, smul_zero]

end Lorentz.OsgoodWavesN
