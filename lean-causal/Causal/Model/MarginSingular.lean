import Causal.Model.EAlphaCauchy
import Causal.Model.MarginTools
import Causal.Remarks.SingularGeneral
import Causal.Remarks.SingularRowsDiamondPast

/-!
# Flat spacetimes with particles: always tarentin and causally open; classical off the BTZ lines

Examples of `lectures/ett`, chapters 11 and 12, for the theory with one relation (`Causal.Margin`). No paper label is certified.

`M` is an `E_{≥0}`-manifold: each point has an isomorphic chart in Minkowski space or in one of the models `E_α`, `α ≥ 0`
(`IsoChartsCoverDEC25 … massAModelCausality`). `sing M 0` is the union of its BTZ lines.

## What is proved

* **`MarginSingular.causallyOpen`**: `M` is causally open, in every open set, in the future and in the past, BTZ points included.
  `MarginSingular.tarentin`: it is tarentin.
* `interior_Jminus_eq_empty`: if `p` is on a BTZ line, the past of `p` has an empty interior, in every open set.
* **`interiorNeighboursAt_iff`**: the classical condition holds at `p` if and only if `p` is not on a BTZ line.
  `interiorNeighbours_iff`: `M` is in the classical case if and only if it has no BTZ line.
* **`lt_iff_margin_and_notMem`**: on every open set, `x ≪ y` if and only if `x ≺ y` and `y` is not on a BTZ line. So `≪ = ≺` if there is no BTZ line.
* `isMassSpacetime_margin_facts`, `isMassSpacetime_classical`: the same for the `E_A`-spacetimes (`def:singular`), and the classical case if
  all the angles are positive. `massive_classical`: the model `E_α`, `α > 0`.
* **The model `E₀`**, for `p` on the line: `E0.interior_Jminus_axis`, `Int J⁻(p) = ∅`; `Int J⁺(p) = {τ - r/2 > τ(p)}` (`E0.interior_Jplus_axis`,
  already in `Causal.Port.E0Axioms`);
  `E0.margin_axis_iff`: for two points of the line, `p ≺ q` if and only if `τ(p) < τ(q)`. So `≺` is not `≪`
  (`E0.not_lt_iff_margin`), and it is not symmetric under time reversal (`E0.margin_not_dual`). `E0.margin_facts` has all of it.

## Hypothesis checklist

| the notes | here |
|---|---|
| a flat spacetime with particles (`def:singular`) | `E_{≥0}`-manifold, through its isomorphic charts |
| connected, Hausdorff, with a countable basis | ⚠ weakened: not used (but in `isMassSpacetime_*`, where it is in the definition) |
| dimension 2 + 1 | ✓ |

## SCOPE (disclosed)

* `E₀` and the charts are those of `Causal.Port` (the readings of `Causal.Remarks.SingularGeneral`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter SFALocal MassAModelsInstance SingularGeneral

universe u

namespace MarginSingular

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} {U : Opens M} {p x y : M}

/-- An open set of an `E_{≥0}`-manifold is one. -/
theorem isoChartsCover_onOpen (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (U : Opens M) :
    IsoChartsCoverDEC25 (Flat.isom 2) (GluedCausality.onOpen C U) (minkowski 2) massAModelCausality := by
  intro x
  rcases hC x with ⟨e, he, hxe, hiso⟩ | ⟨o, e, he, hxe, hiso⟩
  · refine Or.inl ⟨_, (CupCapBTZCounterexample.isAEChart_subtypeCoe U ⟨x⟩).trans_chart_mem_aeAtlas he, ?_, chartIso_onOpen hiso U ⟨x⟩⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, hxe⟩
  · refine Or.inr ⟨o, _, (CupCapBTZCounterexample.isAEChart_subtypeCoe U ⟨x⟩).trans he, ?_, chartIso_onOpen hiso U ⟨x⟩⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, hxe⟩

/-- **An `E_{≥0}`-manifold is causally open**, BTZ points included. -/
theorem causallyOpen (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) : C.CausallyOpen :=
  Causality.causallyOpen_of_onOpen fun U _ hV =>
    ⟨SingularRowsDiamondPast.isOpen_Jplus (Causality.absolutelyMinimal _) (isoChartsCover_onOpen hC U) hV,
      SingularRowsDiamondPast.isOpen_Jminus (Causality.absolutelyMinimal _) (isoChartsCover_onOpen hC U) hV⟩

/-- **An `E_{≥0}`-manifold is tarentin.** -/
theorem tarentin (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) : C.Tarentin := SFALocal.tarentin hC

/-- **The past of a point of a BTZ line has an empty interior**, in every open set. -/
theorem interior_Jminus_eq_empty (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hp : p ∈ sing M 0)
    (U : Opens M) : interior (C.Jminus U {p}) = ∅ := by
  refine eq_empty_of_subset_empty ((interior_mono fun q hq => ?_).trans (interior_sing 0 le_rfl).subset)
  exact SFABTZ.mem_sing_zero_of_le C.absolutelyMinimal hC hp (C.le_mono le_top (by simpa using hq))

/-- **The classical condition holds at `p` if and only if `p` is not on a BTZ line.** -/
theorem interiorNeighboursAt_iff (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    C.InteriorNeighboursAt p ↔ p ∉ sing M 0 := by
  refine ⟨fun h hp => ?_, fun hp => Causality.interiorNeighboursAt_of_lt fun U hU => ?_⟩
  · have := (h ⊤ trivial).1
    rw [interior_Jminus_eq_empty hC hp] at this
    exact not_nonempty_empty this
  · obtain ⟨a, -, ha⟩ := SFALocal.locZminus hC U p hU hp univ univ_mem
    obtain ⟨b, -, hb⟩ := SFALocal.locZplus hC U p hU univ univ_mem
    exact ⟨⟨a, ha⟩, b, hb⟩

/-- The future of each point has an interior, in every open set, BTZ points included. -/
theorem interior_Jplus_nonempty (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hp : p ∈ U) :
    (interior (C.Jplus U {p})).Nonempty := by
  obtain ⟨b, -, hb⟩ := SFALocal.locZplus hC U p hp univ univ_mem
  exact ⟨b, Causality.Iplus_subset_interior_Jplus (Precausality.mem_Iplus_singleton.2 hb)⟩

/-- **The classical case is « no BTZ line ».** -/
theorem interiorNeighbours_iff (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    C.InteriorNeighbours ↔ sing M 0 = ∅ := by
  rw [Causality.interiorNeighbours_iff, eq_empty_iff_forall_notMem]
  exact forall_congr' fun p => interiorNeighboursAt_iff hC

/-- **`x ≪ y` is « `x ≺ y`, and `y` is not on a BTZ line »**, on every open set. -/
theorem lt_iff_margin_and_notMem (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    C.lt U x y ↔ C.Margin U x y ∧ y ∉ sing M 0 := by
  have hP := SFALocal.pushUp C.absolutelyMinimal hC
  constructor
  · intro h
    refine ⟨Causality.Iplus_subset_interior_Jplus (Precausality.mem_Iplus_singleton.2 h), fun hy => ?_⟩
    have := SFALocal.Iminus_eq_empty C.absolutelyMinimal hC y hy
    exact notMem_empty x (this ▸ Precausality.mem_Iminus_singleton.2 (C.lt_mono le_top h))
  · rintro ⟨h, hy⟩
    obtain ⟨a, ha, hay⟩ := SFALocal.locZminus hC U y (C.le_mem_right h.le) hy _ (isOpen_interior.mem_nhds h)
    exact ((Causality.pushUp_iff.1 hP) U).2 (Causality.Margin.le ha) hay

/-- **The `E_A`-spacetimes**: tarentin, causally open; the classical condition holds exactly off the BTZ lines. -/
theorem isMassSpacetime_margin_facts {A : Set ℝ} (h : IsMassSpacetime A C) : C.Tarentin ∧ C.CausallyOpen ∧
    (∀ p, C.InteriorNeighboursAt p ↔ p ∉ sing M 0) ∧ ∀ U x y, C.lt U x y ↔ C.Margin U x y ∧ y ∉ sing M 0 :=
  have hC := h.isoChartsCover
  ⟨tarentin hC, causallyOpen hC, fun _ => interiorNeighboursAt_iff hC, fun _ _ _ => lt_iff_margin_and_notMem hC⟩

/-- **If no angle is `0`**: the classical case, and `≪ = ≺`. -/
theorem isMassSpacetime_classical {A : Set ℝ} (h : IsMassSpacetime A C) (hA : (0 : ℝ) ∉ A) : C.Tarentin ∧ C.CausallyOpen ∧
    C.InteriorNeighbours ∧ ∀ U x y, C.lt U x y ↔ C.Margin U x y := by
  have hC := h.isoChartsCover
  have h0 : sing M 0 = ∅ := by
    by_contra hne
    exact hA ((isMassSpacetime_iff_sing.1 h).2 0 (nonempty_iff_ne_empty.2 hne))
  exact ⟨tarentin hC, causallyOpen hC, (interiorNeighbours_iff hC).2 h0, fun U x y => by
    rw [lt_iff_margin_and_notMem hC, h0]; simp⟩

end MarginSingular

/-- **The model `E_α`, `α > 0`**: tarentin, causally open, classical case, `≪ = ≺`. -/
theorem massive_classical {α : ℝ} [Fact (0 < α)] : (massive α).Tarentin ∧ (massive α).CausallyOpen ∧ (massive α).InteriorNeighbours ∧
    ∀ U x y, (massive α).lt U x y ↔ (massive α).Margin U x y := massive_pushUp.classical massive_chronalNeighbours

/-! ## The model with a BTZ line -/

namespace E0

section Model

attribute [local instance] E0GX.singularGX

theorem isoChartsCover : IsoChartsCoverDEC25 (Flat.isom 2) E0.causality (minkowski 2) massAModelCausality :=
  isMassSpacetime_e0.1.isoChartsCover

theorem sing_zero_eq_axis : sing E0 0 = axis := by rw [sing_e0, singE0_zero]

/-- `E₀` is causally open, in every open set. -/
theorem causallyOpen : causality.CausallyOpen := MarginSingular.causallyOpen isoChartsCover

/-- **The classical condition holds exactly off the BTZ line.** -/
theorem interiorNeighboursAt_iff {p : E0} : causality.InteriorNeighboursAt p ↔ p ∉ axis := by
  rw [MarginSingular.interiorNeighboursAt_iff isoChartsCover, sing_zero_eq_axis]

theorem lt_iff_margin_and_notMem {U : Opens E0} {x y : E0} : causality.lt U x y ↔ causality.Margin U x y ∧ y ∉ axis := by
  rw [MarginSingular.lt_iff_margin_and_notMem isoChartsCover, sing_zero_eq_axis]

end Model

variable {p q : E0}

/-- **The past of a point of the line has an empty interior.** -/
theorem interior_Jminus_axis (hp : p ∈ axis) (U : Opens E0) : interior (causality.Jminus U {p}) = ∅ :=
  eq_empty_of_subset_empty ((interior_mono (Jminus_axis_subset hp U)).trans interior_axis.subset)

/-- **Two points of the line**: `p ≺ q` if and only if `p` is before `q` and `p ≠ q`. -/
theorem margin_axis_iff (hp : p ∈ axis) (hq : q ∈ axis) : causality.Margin ⊤ p q ↔ p.1 < q.1 := by
  rw [Causality.Margin, interior_Jplus_axis hp, mem_setOf_eq, fcoord_of_axis hq]

/-- No point is before `q` with a margin for the opposite causality, if `q` is on the line. -/
theorem not_dual_margin (hq : q ∈ axis) (U : Opens E0) (x : E0) : ¬ causality.dual.Margin U q x := fun h => by
  have h : x ∈ interior (causality.Jminus U {q}) := h
  rw [interior_Jminus_axis hq] at h
  exact h

/-- **`≺` is not symmetric under time reversal on `E₀`**: two points of the line with `p ≺ q`, and not `q ≺ p` for the opposite
causality. -/
theorem margin_not_dual : ∃ p q : E0, causality.Margin ⊤ p q ∧ ¬ causality.dual.Margin ⊤ q p :=
  ⟨(0, 0), (1, 0), (margin_axis_iff rfl rfl).2 one_pos, not_dual_margin rfl ⊤ _⟩

/-- **`≺` is not `≪` on `E₀`**: it relates two points of the line. -/
theorem not_lt_iff_margin : ¬ ∀ x y, causality.lt ⊤ x y ↔ causality.Margin ⊤ x y := fun h => by
  have h1 : causality.lt ⊤ ((0, 0) : E0) (1, 0) := (h _ _).2 ((margin_axis_iff rfl rfl).2 one_pos)
  exact not_lt_of_mem_axis (show ((1, 0) : E0) ∈ axis from rfl) ⊤ _ h1

/-- **The model `E₀`.** Tarentin; causally open; the classical condition exactly off the line; `≪` is `≺` off the line, and only there. -/
theorem margin_facts : causality.Tarentin ∧ causality.CausallyOpen ∧ (∀ p, causality.InteriorNeighboursAt p ↔ p ∉ axis) ∧
    ¬ causality.InteriorNeighbours ∧ ∀ U x y, causality.lt U x y ↔ causality.Margin U x y ∧ y ∉ axis :=
  ⟨tarentin, causallyOpen, fun _ => interiorNeighboursAt_iff,
    fun h => interiorNeighboursAt_iff.1 (Causality.interiorNeighbours_iff.1 h (0, 0)) rfl, fun _ _ _ => lt_iff_margin_and_notMem⟩

end E0

end Causal
