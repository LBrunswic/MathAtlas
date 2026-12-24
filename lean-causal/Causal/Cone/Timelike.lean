import Causal.Cone.Local
import Causal.CausallyPlainLocZ
import Causal.Properties

/-!
# A cone pair with a timelike vector at every point is tarentin

Target `T-cone-local-closedness`. No label of ETT is certified; cited: `def:tarentin_spacetime` — `ETT.tex:677`, and `theo:geroch` —
`ETT.tex:1256`, whose hypotheses « tarentin » and « `J^±(p) ≠ {p}` » are read here on the cones.

* `ConePair.exists_isTimeArc`: through a point `x` whose open cone is not empty passes a timelike arc of every
  neighbourhood of `x`, `x` in its interior.
* `ConePair.locZplus`, `ConePair.locZminus`: if the open cone is nowhere empty, every point is a limit of its chronological
  future, and of its past, in every open set.
* **`ConePair.tarentin`**: if the open cone is nowhere empty, the causality is tarentin. Singular points are allowed.
* `ConePair.Jminus_ne_singleton`, `Jplus_ne_singleton`: `J^±(x) ≠ {x}` at a point with a timelike vector which is not singular.

So for a cone pair with nowhere empty open cones and without singular point, in finite dimension, the hypotheses of
`theo:geroch` « tarentin », « causally arc-connected », « `J^±(p) ≠ {p}` » and the local causal closedness of DEC-148
(`ConePair.localLimits_le`) all hold. The rest stays to assume:

| `theo:geroch`, with DEC-148 | for such a cone pair |
|---|---|
| metrizable, second countable (`ETT.tex:255`) | to assume; locally compact is automatic |
| tarentin | automatic: `ConePair.tarentin` |
| causally arc-connected | automatic: `ConePair.causality_causallyArcConnected`, for every pair |
| `J^±(p) ≠ {p}` | automatic: `Jminus_ne_singleton`, `Jplus_ne_singleton` |
| local causal closedness (DEC-148) | automatic: `ConePair.localLimits_le` |
| locally causally convex | not automatic; « causal », in (iii) only, is enough (`CausalScaffold.CauchyClosedOrder`, which awaits OQ-202) |
| the pair of admissible measures | to assume |

## SCOPE (disclosed)

* Local closedness uses none of this.
* The library's « tarentin » reads `≤` only (`def:tarentin_spacetime`), so it can hold with empty open cones; the
  converse of `ConePair.tarentin` is not claimed.
* `theo:geroch` is neither proved nor marked here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {P : ConePair E M}

/-- Every tangent vector at `x` is read in the chart at `x`. -/
theorem exists_chartVec_eq (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ∃ w : E, chartVec x (chartAt E x x, w) = (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) := by
  set e := chartAt E x with he
  have hx : x ∈ e.source := mem_chart_source E x
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e x := (contMDiffAt_chart hx).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) :=
    (contMDiffAt_chart_symm (M := M) (e.map_source hx)).mdifferentiableAt one_ne_zero
  have h3 := mfderiv_comp x h2 h1
  have h4 : e.symm ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz using e.left_inv hz
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  refine ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v, TotalSpace.ext (e.left_inv hx) (heq_of_eq ?_)⟩
  exact (congrArg (fun L : E →L[ℝ] E ↦ L v) h3).symm

namespace ConePair

/-- **A timelike arc through a point with a timelike vector**, inside any neighbourhood. -/
theorem exists_isTimeArc {x : M} (h : (coneAt P.timelike.carrier x).Nonempty) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ (γ : ℝ → M) (ε : ℝ), 0 < ε ∧ IsTimeArc P.timelike.carrier N γ (-ε) ε ∧ γ 0 = x := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw⟩ := exists_chartVec_eq x v
  set e := chartAt E x with he
  have hx : x ∈ e.source := mem_chart_source E x
  have hq : e x ∈ e.target := e.map_source hx
  have hv' : chartVec x (e x, w) ∈ P.timelike.carrier := hw ▸ hv
  have hc : Continuous fun t : ℝ ↦ (e x + t • w, w) := by fun_prop
  have h1 : ∀ᶠ z in 𝓝 (e x, w), z.1 ∈ e.target ∧ chartVec x z ∈ P.timelike.carrier ∧ e.symm z.1 ∈ N := by
    have ht : e.target ×ˢ (univ : Set E) ∈ 𝓝 (e x, w) := (e.open_target.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩
    have k1 : ∀ᶠ z : E × E in 𝓝 (e x, w), z.1 ∈ e.target :=
      (continuous_fst.tendsto (e x, w)).eventually (e.open_target.mem_nhds hq)
    have k2 : ∀ᶠ z : E × E in 𝓝 (e x, w), chartVec x z ∈ P.timelike.carrier :=
      ((continuousOn_chartVec x).continuousAt ht).eventually (P.timelike.isOpen.mem_nhds hv')
    have k3 : ∀ᶠ z : E × E in 𝓝 (e x, w), e.symm z.1 ∈ N :=
      (continuous_fst.tendsto (e x, w)).eventually ((e.continuousAt_symm hq).eventually (by
        rw [e.left_inv hx]; exact hN))
    exact k1.and (k2.and k3)
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, e x + t • w ∈ e.target ∧ chartVec x (e x + t • w, w) ∈ P.timelike.carrier ∧
      e.symm (e x + t • w) ∈ N := by
    have h3 := hc.tendsto 0
    rw [zero_smul, add_zero] at h3
    exact h3.eventually h1
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h2
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hball
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ e x + t • w) w t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const w).const_add (e x)
  refine ⟨fun t ↦ e.symm (e x + t • w), ε, hε, ⟨by linarith, fun t ht ↦ (hball ht).2.2, fun t ht ↦ ?_, fun t ht ↦ ?_⟩,
    by simp [e.left_inv hx]⟩
  · exact (contMDiffAt_chart_symm (hball ht).1).comp t (contMDiffAt_iff_contDiffAt.2 (by fun_prop) :
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ ↦ e x + t • w) t)
  · rw [vel_chart_symm (hder t) (hball ht).1]
    exact (hball ht).2.1

/-- A point with a timelike vector has points of `N` before and after it, chronologically in `U`. -/
theorem exists_lt_lt {x : M} (h : (coneAt P.timelike.carrier x).Nonempty) {U : Opens M} (hx : x ∈ U) {N : Set M}
    (hN : N ∈ 𝓝 x) : ∃ a ∈ N, ∃ b ∈ N, P.causality.lt U a x ∧ P.causality.lt U x b := by
  obtain ⟨γ, ε, hε, hγ, rfl⟩ := exists_isTimeArc h (inter_mem hN (U.isOpen.mem_nhds hx))
  have h1 : IsTimeArc P.timelike.carrier (U : Set M) γ (-ε) ε := hγ.mono Subset.rfl inter_subset_right
  refine ⟨γ (-ε), (hγ.mem _ ⟨le_rfl, by linarith⟩).1, γ ε, (hγ.mem _ ⟨by linarith, le_rfl⟩).1, ?_, ?_⟩
  · exact .single ⟨γ, -ε, 0, h1.subarc le_rfl (by linarith) hε.le fun t ht ↦
      h1.mem t ⟨ht.1, ht.2.trans hε.le⟩, rfl, rfl⟩
  · exact .single ⟨γ, 0, ε, h1.subarc (by linarith) hε le_rfl fun t ht ↦
      h1.mem t ⟨by linarith [ht.1], ht.2⟩, rfl, rfl⟩

theorem locZplus (h : ∀ x, (coneAt P.timelike.carrier x).Nonempty) : E0LM.LocZplus P.causality := by
  intro W y hy N hN
  obtain ⟨-, -, b, hb, -, h2⟩ := exists_lt_lt (h y) hy hN
  exact ⟨b, hb, h2⟩

theorem locZminus (h : ∀ x, (coneAt P.timelike.carrier x).Nonempty) : E0LM.LocZminus P.causality ∅ := by
  intro W y hy _ N hN
  obtain ⟨a, ha, -, -, h1, -⟩ := exists_lt_lt (h y) hy hN
  exact ⟨a, ha, h1⟩

/-- **A cone pair with a timelike vector at every point is tarentin.** -/
theorem tarentin (h : ∀ x, (coneAt P.timelike.carrier x).Nonempty) : P.causality.Tarentin := by
  intro x U hU
  obtain ⟨a, ha, b, hb, h1, h2⟩ := exists_lt_lt (h x) (U := ⊤) trivial hU
  refine ⟨a, ha, b, hb, mem_interior.2 ⟨{y | P.causality.lt ⊤ a y} ∩ {y | P.causality.lt ⊤ y b}, ?_,
    (P.causality.isOpen_lt_right ⊤ a).inter (P.causality.isOpen_lt_left ⊤ b), h1, h2⟩⟩
  exact fun y hy ↦ ⟨Precausality.mem_Jminus_singleton.2 (P.causality.le_of_lt hy.2),
    Precausality.mem_Jplus_singleton.2 (P.causality.le_of_lt hy.1)⟩

/-- The ends of a small timelike arc through a regular point are not that point. -/
theorem exists_ne_ne [FiniteDimensional ℝ E] {x : M} (h : (coneAt P.timelike.carrier x).Nonempty)
    (hreg : IsRegularCone (coneAt P.causal.carrier x)) :
    (∃ a, P.causality.le ⊤ a x ∧ a ≠ x) ∧ ∃ b, P.causality.le ⊤ x b ∧ b ≠ x := by
  obtain ⟨v, hv⟩ := h
  haveI : Nontrivial E := ⟨⟨(v : E), 0, fun h0 ↦ hreg.zero_notMem ((show v = 0 from h0) ▸ P.subset hv)⟩⟩
  have hiso : ¬ IsOpen ({x} : Set M) := fun ho ↦ by
    have h1 := (chartAt E x).isOpen_image_of_subset_source ho (singleton_subset_iff.2 (mem_chart_source E x))
    rw [image_singleton] at h1
    haveI := Module.punctured_nhds_neBot ℝ E (chartAt E x x)
    exact not_isOpen_singleton _ h1
  obtain ⟨a, -, b, -, h1, h2⟩ := exists_lt_lt ⟨v, hv⟩ (U := ⊤) trivial univ_mem
  constructor
  · by_contra hcon
    push Not at hcon
    refine hiso ?_
    rw [show ({x} : Set M) = {y | P.causality.lt ⊤ y x} from Subset.antisymm
      (singleton_subset_iff.2 (show P.causality.lt ⊤ x x by rwa [hcon a (P.causality.le_of_lt h1)] at h1))
      fun y hy ↦ hcon y (P.causality.le_of_lt hy)]
    exact P.causality.isOpen_lt_left ⊤ x
  · by_contra hcon
    push Not at hcon
    refine hiso ?_
    rw [show ({x} : Set M) = {y | P.causality.lt ⊤ x y} from Subset.antisymm
      (singleton_subset_iff.2 (show P.causality.lt ⊤ x x by rwa [hcon b (P.causality.le_of_lt h2)] at h2))
      fun y hy ↦ hcon y (P.causality.le_of_lt hy)]
    exact P.causality.isOpen_lt_right ⊤ x

/-- **`J⁻(x) ≠ {x}`** at a point with a timelike vector which is not singular. -/
theorem Jminus_ne_singleton [FiniteDimensional ℝ E] {x : M} (h : (coneAt P.timelike.carrier x).Nonempty)
    (hreg : IsRegularCone (coneAt P.causal.carrier x)) : P.causality.Jminus ⊤ {x} ≠ {x} := fun he ↦ by
  obtain ⟨⟨a, h1, h2⟩, -⟩ := exists_ne_ne h hreg
  exact h2 (he.subset (Precausality.mem_Jminus_singleton.2 h1))

/-- **`J⁺(x) ≠ {x}`** at a point with a timelike vector which is not singular. -/
theorem Jplus_ne_singleton [FiniteDimensional ℝ E] {x : M} (h : (coneAt P.timelike.carrier x).Nonempty)
    (hreg : IsRegularCone (coneAt P.causal.carrier x)) : P.causality.Jplus ⊤ {x} ≠ {x} := fun he ↦ by
  obtain ⟨-, b, h1, h2⟩ := exists_ne_ne h hreg
  exact h2 (he.subset (Precausality.mem_Jplus_singleton.2 h1))

end ConePair

end Causal
