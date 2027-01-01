import Causal.Model.CollapseBubble
import Causal.Model.CollapseOrdered
import Causal.Model.CollapseTwoColour
import Causal.Model.CollapseUpper
import Causal.Model.MarginLines
import Causal.Model.MarginOneSided
import Causal.Port.E0ModelRows

/-!
# The counter-examples, as failures of one collapse

Examples, with the definitions of `Causal.Model.CollapseTools`. No paper label is certified.

| example | (A) `≤` is its core | (B) two sides | (C) `≪` | (D) `K^±` | theorem |
|---|---|---|---|---|---|
| `bubblePair` | **no** | yes | yes | yes | `Collapse.bubblePair_collapses` |
| `risePair`; `upPair f`, `f` with a zero | yes | yes | **no** | yes | `Collapse.risePair_collapses`, `Collapse.exists_upPair` |
| light-like line, half a chronology, a missing chronology | yes | yes | **no** | yes | `lines_collapses`, `collapses_of_timelikeLine_le` |
| wide cone | yes | yes | **no** | yes | `wideMinkowski_collapses` |
| `E₀` | yes | **no** | **no** | yes, on `⊤` | `E0.collapses`, `E0.reachCollapse` |
| `E₀`, opposite time | yes | **no** | yes | yes, on `⊤` | `E0.dual_collapses` |
| `𝔼_{≥0}`-manifold with a BTZ line | yes | **no** | **no** | | `MarginSingular.collapses` |
| the same, opposite time | yes | **no** | yes | | `MarginSingular.dual_collapses` |
| half-plane with an edge | yes | **no** | **no** | | `edgePlane_collapses` |
| `twoColourLine` | yes | **no** | **no** | **no** | `twoColourLine_collapses` |
| `twoColourSpace`, positive functions | yes | | | **no** | `twoColourSpace_collapses`, `PositiveCone.collapses` |

(C) is not symmetric: it says that `≪` is the opening to the *future*. On an `𝔼_{≥0}`-manifold `≪` is the opening to the *past*, so (C) holds for the opposite
time.

## What is proved

* `edgePlane_edge_openings`, `E0.axis_openings`, `MarginSingular.btz_openings`: for two points of the line which nothing reaches, `p` before `q`: `p` opens on `q`
  to the future, `q` does not open on `p` to the past; so `p` is before `q` on one side, `Strict p q`, and not on both sides at once, `¬ Inner p q`.
  `MarginSingular.exists_margin_btz`: near each BTZ point there is one which opens on it.
* **`MarginSingular.collapses`**: for an `𝔼_{≥0}`-manifold, (A) holds, `≪` is the opening to the past, and (B), and (C), are each equivalent to « no BTZ line ».
* `edgePlane_Kminus_edge`, `E0.reachCollapse`: on the line, `K⁻` is the opening to the future, and not the opening to the past, which is empty there.
* **`only_A_fails`, `only_B_fails`, `only_C_fails`**: none of (A), (B), (C) follows from the two other ones and (D) on the whole space.

## Hypothesis checklist

| the notes | here |
|---|---|
| a flat spacetime with particles | `𝔼_{≥0}`-manifold, through its isomorphic charts, as in `Causal.Model.MarginSingular` |
| two points of a BTZ line, `p` before `q` | on a manifold `Margin U p q` is asked; on `E₀` and on the edge it is `τ(p) < τ(q)` |

## SCOPE (disclosed)

* If (B) fails, `≪` has an empty past or an empty future at some point (`Causality.sidesCollapse_of_chronalNeighbours`). So `only_B_fails` needs such a point.
* (D) on `E₀` is proved on the whole space only.
* That (D) does not follow from (A), (B), (C) is not known here: in `twoColourLine`, (B) fails too.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace
open scoped NNReal

universe u

/-! ## 1. A line which nothing reaches from the outside: (B) fails -/

/-- On a causally open spacetime, `p` opens on `q` to the future and `q` does not open on `p` to the past: then (B) fails, one is before the other on one
side, and not on both sides at once. -/
theorem Causality.oneSided {M : Type u} [TopologicalSpace M] {C : Causality M} {U : Opens M} {p q : M} (h : C.Margin U p q)
    (h' : ¬ C.dual.Margin U q p) : C.Strict U p q ∧ ¬ C.Inner U p q := ⟨Or.inl h, fun hi => h' (Causality.inner_dual.2 hi).margin⟩

theorem Causality.not_sidesCollapse {M : Type u} [TopologicalSpace M] {C : Causality M} {U : Opens M} {p q : M} (hA : C.CoreCollapse)
    (h : C.Margin U p q) (h' : ¬ C.dual.Margin U q p) : ¬ C.SidesCollapse := fun hB =>
  h' ((Causality.margin_core_iff hA).2.1 ((hB U p q).1 ((Causality.margin_core_iff hA).1.2 h)))

/-! ### The half-plane -/

/-- **Two points of the edge of the half-plane**, the first one before the other: an opening to the future, no opening to the past. -/
theorem edgePlane_edge_openings {s t : ℝ} (hst : s < t) : edgePlane.Margin ⊤ (s, 0) (t, 0) ∧ ¬ edgePlane.dual.Margin ⊤ (t, 0) (s, 0) ∧
    edgePlane.Strict ⊤ (s, 0) (t, 0) ∧ ¬ edgePlane.Inner ⊤ (s, 0) (t, 0) := by
  have h1 := edgePlane_margin_of_edge.2 hst
  have h2 : ¬ edgePlane.dual.Margin ⊤ (t, 0) (s, 0) := fun h => by
    have h : ((s : ℝ), (0 : ℝ≥0)) ∈ interior (edgePlane.Jminus ⊤ {((t : ℝ), (0 : ℝ≥0))}) := h
    rw [edgePlane_interior_Jminus_edge] at h
    exact h
  exact ⟨h1, h2, Causality.oneSided h1 h2⟩

/-- On the edge, `K⁻` is the opening to the future: the earlier points of the edge. -/
theorem edgePlane_Kminus_edge (t : ℝ) : edgePlane.Kminus ⊤ {(t, 0)} = {z | z.1 < t ∧ z.2 = 0} := by
  ext z
  constructor
  · intro hz
    have h1 := Causality.Kminus_subset_Jminus hz
    rw [edgePlane_Jminus_edge] at h1
    have h2 := Causality.margin_of_mem_Kminus hz
    rw [show z = (z.1, 0) from Prod.ext rfl h1.2] at h2
    exact ⟨edgePlane_margin_of_edge.1 h2, h1.2⟩
  · rintro ⟨h1, h2⟩
    have hz : z = (z.1, 0) := Prod.ext rfl h2
    refine Causality.mem_Kminus_of_within (w := ((z.1 + t) / 2, 0)) ?_ ?_ (edgePlane_margin_of_edge.2 (by linarith))
    · have hc : ∀ᶠ v : ℝ × ℝ≥0 in 𝓝 z, v.1 < (z.1 + t) / 2 := continuous_fst.continuousAt.eventually (gt_mem_nhds (by linarith))
      filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with v hv hvJ
      rw [edgePlane_Jminus_edge] at hvJ
      have : v ∈ edgePlane.Jminus ⊤ {((z.1 + t) / 2, 0)} := by rw [edgePlane_Jminus_edge]; exact ⟨le_of_lt hv, hvJ.2⟩
      simpa using this
    · have : z ∈ edgePlane.Jminus ⊤ {(t, 0)} := by rw [edgePlane_Jminus_edge]; exact ⟨h1.le, h2⟩
      simpa using this

/-- **The half-plane**: (A) holds, (B) fails. Its `≪` is empty, so (C) fails for a trivial reason. -/
theorem edgePlane_collapses : edgePlane.CoreCollapse ∧ ¬ edgePlane.SidesCollapse ∧ ¬ edgePlane.ChronologyCollapse := by
  have hA := Causality.coreCollapse_iff.2 edgePlane_causallyOpen
  obtain ⟨h1, h2, -⟩ := edgePlane_edge_openings zero_lt_one
  exact ⟨hA, Causality.not_sidesCollapse hA h1 h2, Causality.not_chronologyCollapse h1 hA fun h => h⟩

/-! ### The manifolds with BTZ lines -/

namespace MarginSingular

open MassAModelsInstance SFALocal

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} {U : Opens M} {p q : M}

/-- **Two points of a BTZ line**, if the first one opens on the other: no opening to the past. -/
theorem btz_openings (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hq : q ∈ sing M 0)
    (h : C.Margin U p q) : p ∈ sing M 0 ∧ ¬ C.dual.Margin U q p ∧ C.Strict U p q ∧ ¬ C.Inner U p q := by
  have h2 : ¬ C.dual.Margin U q p := fun h => by
    have h : p ∈ interior (C.Jminus U {q}) := h
    rw [interior_Jminus_eq_empty hC hq] at h
    exact h
  exact ⟨SFABTZ.mem_sing_zero_of_le C.absolutelyMinimal hC hq (C.le_mono le_top h.le), h2, Causality.oneSided h h2⟩

/-- Near each BTZ point there is a BTZ point which opens on it. -/
theorem exists_margin_btz (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hq : q ∈ sing M 0) {N : Set M}
    (hN : N ∈ 𝓝 q) : ∃ p ∈ N, p ∈ sing M 0 ∧ C.Margin ⊤ p q := by
  obtain ⟨p, hp, r, -, h⟩ := tarentin hC q N hN
  have hm : C.Margin ⊤ p q := interior_mono (fun w hw => hw.2) h
  exact ⟨p, hp, (btz_openings hC hq hm).1, hm⟩

/-- **The `𝔼_{≥0}`-manifolds**: (A) holds; `≪` is the opening to the past of the core. (B), and (C), hold if and only if there is no BTZ line. -/
theorem collapses (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) : C.CoreCollapse ∧
    (∀ U x y, C.lt U x y ↔ C.core.dual.Margin U y x) ∧ (C.SidesCollapse ↔ sing M 0 = ∅) ∧ (C.ChronologyCollapse ↔ sing M 0 = ∅) := by
  have hA := Causality.coreCollapse_iff.2 (causallyOpen hC)
  have hlt : ∀ U x y, C.lt U x y ↔ C.core.dual.Margin U y x := fun U x y =>
    (lt_iff_dual_margin hC).trans (Causality.margin_core_iff hA).2.symm
  have hB : C.SidesCollapse ↔ sing M 0 = ∅ := by
    refine ⟨fun hB => ?_, fun h0 => (Causality.collapses_of_classical' (causallyOpen hC) ((interiorNeighbours_iff hC).2 h0)).2⟩
    by_contra hne
    obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨p, -, -, h⟩ := exists_margin_btz hC hq univ_mem
    exact Causality.not_sidesCollapse hA h (btz_openings hC hq h).2.1 hB
  refine ⟨hA, hlt, hB, ?_⟩
  rw [← hB]
  exact forall_congr' fun U => forall_congr' fun x => forall_congr' fun y => by rw [hlt]; exact Iff.comm

/-- **The opposite causality of an `𝔼_{≥0}`-manifold with a BTZ line**: (A) and (C) hold, and (B) fails. -/
theorem dual_collapses (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (h : (sing M 0).Nonempty) :
    C.dual.CoreCollapse ∧ ¬ C.dual.SidesCollapse ∧ C.dual.ChronologyCollapse := by
  obtain ⟨hA, hlt, hB, -⟩ := collapses hC
  exact ⟨Causality.coreCollapse_dual.2 hA, fun h' => h.ne_empty (hB.1 (Causality.sidesCollapse_dual.1 h')), Causality.chronologyCollapse_dual.2 hlt⟩

end MarginSingular

/-! ### The model `E₀` -/

namespace E0

section Model

attribute [local instance] E0GX.singularGX

theorem lt_iff_dual_margin {U : Opens E0} {x y : E0} : causality.lt U x y ↔ causality.dual.Margin U y x :=
  MarginSingular.lt_iff_dual_margin isoChartsCover

/-- **`E₀`**: (A) holds, `≪` is the opening to the past, and (B) and (C) fail. -/
theorem collapses : causality.CoreCollapse ∧ (∀ U x y, causality.lt U x y ↔ causality.core.dual.Margin U y x) ∧ ¬ causality.SidesCollapse ∧
    ¬ causality.ChronologyCollapse := by
  obtain ⟨h1, h2, h3, h4⟩ := MarginSingular.collapses isoChartsCover
  have hne : SFALocal.sing E0 0 ≠ ∅ := by rw [sing_zero_eq_axis]; exact axis_nonempty.ne_empty
  exact ⟨h1, h2, fun h => hne (h3.1 h), fun h => hne (h4.1 h)⟩

end Model

variable {p q : E0}

/-- **Two points of the line of `E₀`**, the first one before the other. -/
theorem axis_openings (hp : p ∈ axis) (hq : q ∈ axis) (h : p.1 < q.1) : causality.Margin ⊤ p q ∧ ¬ causality.dual.Margin ⊤ q p ∧
    causality.Strict ⊤ p q ∧ ¬ causality.Inner ⊤ p q :=
  have h1 := (margin_axis_iff hp hq).2 h
  have h2 := not_dual_margin hq ⊤ p
  ⟨h1, h2, Causality.oneSided h1 h2⟩

/-- **(D) holds on `E₀`**, on the whole space: `K⁻` is the opening to the future, also on the line, where it is not `≪`; and `K⁺` is the opening to the past. -/
theorem reachCollapse : causality.ReachCollapse ⊤ := by
  intro x y
  have hA := collapses.1
  rw [(Causality.K_core_iff hA).1, (Causality.K_core_iff hA).2, (Causality.margin_core_iff hA).1, (Causality.margin_core_iff hA).2]
  refine ⟨?_, by rw [Kplus_eq_Iplus, Precausality.mem_Iplus_singleton, lt_iff_dual_margin]⟩
  by_cases hy : y ∈ axis
  · rw [Kminus_axis_eq hy]
    constructor
    · rintro ⟨hx, h⟩
      exact (margin_axis_iff hx hy).2 h
    · intro h
      have hx : x ∈ causality.Jminus ⊤ {y} := by simpa using h.le
      rw [Jminus_axis hy] at hx
      exact ⟨hx.1, (margin_axis_iff hx.1 hy).1 h⟩
  · rw [Kminus_eq_Iminus_of_not_mem_axis hy, Precausality.mem_Iminus_singleton, lt_iff_margin_and_notMem]
    exact and_iff_left hy

/-- **`E₀` with the opposite time: only (B) fails.** -/
theorem dual_collapses : causality.dual.CoreCollapse ∧ ¬ causality.dual.SidesCollapse ∧ causality.dual.ChronologyCollapse ∧
    causality.dual.ReachCollapse ⊤ := by
  obtain ⟨hA, hlt, hB, -⟩ := collapses
  exact ⟨Causality.coreCollapse_dual.2 hA, fun h => hB (Causality.sidesCollapse_dual.1 h), Causality.chronologyCollapse_dual.2 hlt,
    Causality.reachCollapse_dual.2 reachCollapse⟩

end E0

/-! ## 2. A `≪` chosen too small: (C) fails -/

/-- A causality of the line with the relations `≤_U` of the time-like line: (A), (B) and (D) hold, and (C) is « `≪` is that of the time-like line ». -/
theorem collapses_of_timelikeLine_le {C : Causality ℝ} (h : timelikeLine.le = C.le) : C.CoreCollapse ∧ C.SidesCollapse ∧ (∀ U, C.ReachCollapse U) ∧
    (C.ChronologyCollapse ↔ ∀ U x y, C.lt U x y ↔ x < y ∧ Icc x y ⊆ (U : Set ℝ)) := by
  obtain ⟨-, hO, hI, hm⟩ := classical_of_timelikeLine_le h
  obtain ⟨hA, hB, hD⟩ := Causality.collapses_of_classical hO hI
  refine ⟨hA, hB, hD, forall_congr' fun U => forall_congr' fun x => forall_congr' fun y => ?_⟩
  rw [(Causality.margin_core_iff hA).1, hm]

/-- **The light-like line, the line with half a chronology, the line with a missing chronology**: only (C) fails. -/
theorem lines_collapses : (lightlikeLine.CoreCollapse ∧ lightlikeLine.SidesCollapse ∧ ¬ lightlikeLine.ChronologyCollapse) ∧
    (halfChronoLine.CoreCollapse ∧ halfChronoLine.SidesCollapse ∧ ¬ halfChronoLine.ChronologyCollapse) ∧
    (puncturedChronology.CoreCollapse ∧ puncturedChronology.SidesCollapse ∧ ¬ puncturedChronology.ChronologyCollapse) := by
  obtain ⟨a1, a2, -, a4⟩ := collapses_of_timelikeLine_le (C := lightlikeLine) rfl
  obtain ⟨b1, b2, -, b4⟩ := collapses_of_timelikeLine_le (C := halfChronoLine) rfl
  obtain ⟨c1, c2, -, c4⟩ := collapses_of_timelikeLine_le (C := puncturedChronology) rfl
  refine ⟨⟨a1, a2, fun h => ?_⟩, ⟨b1, b2, fun h => ?_⟩, ⟨c1, c2, fun h => ?_⟩⟩
  · exact (a4.1 h ⊤ 0 1).2 ⟨one_pos, fun _ _ => trivial⟩
  · have h1 := (b4.1 h ⊤ (-3) (-2)).2 ⟨by norm_num, fun _ _ => trivial⟩
    rw [halfChronoLine_lt] at h1
    linarith [h1.1]
  · exact puncturedChronology_not_lt_zero.2 ((c4.1 h ⊤ 0 1).2 ⟨one_pos, fun _ _ => trivial⟩)

/-- **The wide cone**, `‖dx‖ ≤ 2 dt` for `≤` and `‖dx‖ < dt` for `≪`, in dimension at least `1 + 1`: only (C) fails. -/
theorem wideMinkowski_collapses {n : ℕ} (hn : 0 < n) : (wideMinkowski n).CoreCollapse ∧ (wideMinkowski n).SidesCollapse ∧
    ¬ (wideMinkowski n).ChronologyCollapse ∧ ∀ U, (wideMinkowski n).ReachCollapse U := by
  obtain ⟨-, hO, hI⟩ := wideMinkowski_classical n
  obtain ⟨hA, hB, hD⟩ := Causality.collapses_of_classical hO hI
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hN, -, -, hP, -⟩ := wideMinkowski_separates_noNullCut hn
  exact ⟨hA, hB, fun hC => hP ((Causality.pushUp_iff_collapses hN).2 ⟨hA, hC⟩), hD⟩

/-! ## 3. None follows from the other ones -/

/-- **(A) alone may fail.** -/
theorem only_A_fails : ∃ (M : Type) (_ : TopologicalSpace M) (C : Causality M), ¬ C.CoreCollapse ∧ C.SidesCollapse ∧ C.ChronologyCollapse ∧
    C.ReachCollapse ⊤ := by
  obtain ⟨h1, h2, h3, h4⟩ := Collapse.bubblePair_collapses
  exact ⟨_, _, bubblePair.causality, h1, h2, h3, h4 ⊤⟩

/-- **(B) alone may fail.** -/
theorem only_B_fails : ∃ (M : Type) (_ : TopologicalSpace M) (C : Causality M), C.CoreCollapse ∧ ¬ C.SidesCollapse ∧ C.ChronologyCollapse ∧
    C.ReachCollapse ⊤ := ⟨_, _, _, E0.dual_collapses⟩

/-- **(C) alone may fail.** -/
theorem only_C_fails : ∃ (M : Type) (_ : TopologicalSpace M) (C : Causality M), C.CoreCollapse ∧ C.SidesCollapse ∧ ¬ C.ChronologyCollapse ∧
    C.ReachCollapse ⊤ := by
  obtain ⟨h1, h2, h3, h4⟩ := Collapse.risePair_collapses
  exact ⟨_, _, MarginBubble.risePair.causality, h1, h2, h3, h4 ⊤⟩

end Causal
