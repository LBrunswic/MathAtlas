import GX.BBS.GerochRegular
import GX.BBS.RegConnected

/-!
# Geroch's theorem for singular structures, the step with no line: a connected space whose singular points are singular-line points has a connected regular part and a singular set with empty interior; every point has a second countable open neighbourhood; at κ = −1, if `M` is also Hausdorff, `M` is second countable iff its singular set is Lindelöf

Target `T-bbs-s6-geroch-sing` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N31 § 2). Background of `colI_v1.tex` l.2672–2674 (the inverse limit of
a chain of extensions, whose second countability `CountableCofinality` amounts to). No ledger
label, so no label is marked. **0 `sorry`**, standard axioms only. Imports the strict
`GX.BBS.GerochRegular` (the regular part) and `GX.BBS.RegConnected` (the connectedness lemma at
singular-line points); lean-causal only through them (DEC-33).

> *The regular part is connected.* Let `M` be connected and let the regular part split into
> disjoint non-empty opens `U` and `V`. Send a singular point to `U` if it has a neighbourhood
> whose regular part lies in `U`, and to `V` likewise. By the basis above every singular point goes
> to one side. It cannot go to both: two such neighbourhoods contain a third whose regular part is
> connected and non-empty, and that part would meet both `U` and `V`. Both enlarged sets are open,
> so `M` would be disconnected. So `secondCountableTopology_regOpens_of_isConnected` applies with
> no count of regular components. (`NOTES-3+1.md` N31 § 2, a **[r]** claim, proved here)

> *Lindelöf.* Every point has a second countable open neighbourhood: a chart source at a regular
> point, and at a singular point the source of a vertex reading into `Susp (BiSusp L)`. That space
> is second countable because `BiSusp L ≃ₜ HS 2` (`GammaLinkCircle.suspHomeomorph`). So if
> `A.sing` is Lindelöf, `M = Reg ∪ Sing` is Lindelöf and second countable. (`NOTES-3+1.md` N31
> § 2, a **[r]** claim, proved here)

## Main declarations

* **General topology** (§ 1). `GX.isConnected_compl_of_forall_nhds_isConnected_diff`: in a
  connected space, a set `S` each of whose points has arbitrarily small open neighbourhoods `V`
  with `V \ S` connected (non-empty) has a connected complement
  (`…isPreconnected_compl_…` for a preconnected space), and empty interior
  (`GX.interior_eq_empty_of_forall_nhds_isConnected_diff`). `S` need not be closed.
  `GX.secondCountableTopology_of_isLindelof_of_forall_nhds`: a Lindelöf `K` whose points have
  second countable open neighbourhoods, and a second countable open `U ⊇ Kᶜ`, make the space
  second countable; `GX.secondCountableTopology_of_lindelofSpace_of_forall_nhds`, the generic
  lemma « Lindelöf and locally second countable ⇒ second countable » (not in mathlib at this pin;
  mathlib has the countable-cover form `secondCountableTopology_of_countable_cover`, used here).
* **Every κ** (§ 2), for `A : SingularKStructure κ M` whose singular points are singular-line
  points (`IsSingLinePoint`, every link type): `…isConnected_compl_sing_of_forall_isSingLinePoint`
  (`M` connected), `…interior_sing_eq_empty_of_forall_isSingLinePoint`,
  `…exists_secondCountable_nhds_of_forall_isSingLinePoint`; the regular case
  `…exists_secondCountable_nhds_of_notMem_sing` (a chart source), the singular case
  `…IsSingLinePointVia.exists_secondCountable_nhds` (the source of the vertex reading). Particle
  forms: **`GX.SingularChartStructure.IsParticleStructure.isConnected_compl_sing`**,
  `…IsParticleStructure.interior_sing_eq_empty`, `…IsParticleStructure.exists_secondCountable_nhds`.
* **κ = −1** (§ 3), `M` connected Hausdorff:
  `…secondCountableTopology_regOpens_of_forall_isSingLinePoint` and
  **`GX.SingularChartStructure.secondCountableTopology_iff_isLindelof_sing_of_forall_isSingLinePoint`**
  (`SecondCountableTopology M ↔ IsLindelof A.sing`); particle forms
  **`…IsParticleStructure.secondCountableTopology_regOpens`**,
  **`…IsParticleStructure.secondCountableTopology_of_isLindelof_sing`**,
  **`…IsParticleStructure.secondCountableTopology_iff_isLindelof_sing`**.
* **Instances** (§ 4). `GX.GammaLinkCircle.DevData.secondCountableTopology_geroch_sing`: `e(𝔢(L))`
  of a time-like line at κ = −1 (a space already known second countable, through
  `Susp.instSecondCountableTopology`; the instance checks the hypotheses: `t2Space_suspSusp`,
  `connectedSpace_suspSusp`, `isLindelof_kSuspStructure_sing`). `GX.exists_isParticleStructure_geroch_sing`:
  on `GX.exists_isMassiveParticleStructure`, every κ, a non-empty singular set with empty
  interior and connected complement; at κ = −1 the regular part and the space second countable.

## Hypothesis checklist

| target (N31 § 2) | here |
|---|---|
| `A : SingularKStructure (−1) M` | ✓ carried in § 3; ⚠ weakened in § 2: every κ |
| `A.IsParticleStructure` | ⚠ weakened: every singular point a singular-line point (`IsSingLinePoint`, any link type, the time-like condition unused); the particle forms are corollaries |
| `[T2Space M]` | ✓ carried in § 3 (through `GerochRegular`); ⚠ weakened in § 2: not used |
| `[ConnectedSpace M]` | ✓ carried for the connectedness of the regular part and in § 3; ⚠ weakened: not used for the local second countability |
| `A.sing` Lindelöf ⇒ `M` second countable | ✓ and the converse (second countable ⇒ hereditarily Lindelöf): an iff |
| « (Lindelöf and locally second countable implies second countable) stated on its own if mathlib lacks it » | ✓ `secondCountableTopology_of_lindelofSpace_of_forall_nhds`, and the relative form |
| second countability of `M` | — not a hypothesis but the conclusion (DEC-49's precedent for the flat case) |

## SCOPE (disclosed)

* **(a) The Lindelöf property of `A.sing`** is the one hypothesis of § 3 and is not proved here: it
  is T-bbs-s6-geroch-lines (countably many lines through a second countable Cauchy surface). By
  the iff of § 3 it is also necessary.
* **(b) Not here**: `CountableCofinality`, the components of a chain union (N31 § 2 « The chain
  union »), T-bbs-s6-countable-cofinality.
* **(c) The instance at κ = −1** is a space already known to be second countable
  (`Susp.instSecondCountableTopology`); it witnesses the hypotheses (connected, Hausdorff,
  particle structure, non-empty Lindelöf singular set), not a new conclusion.
* **(d)** The neighbourhood form used is `IsSingLinePoint.exists_isConnected_reg_subset`
  (RegConnected § 4), the same content as `IsSingLinePointVia.hasBasis_isConnected_reg`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

/-! ## 1. General topology -/

section Topology

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- **The complement of a « locally separating nowhere » set is preconnected**: in a preconnected
space, if every point of `S` has arbitrarily small open neighbourhoods `V` with `V \ S` connected,
then `Sᶜ` is preconnected. A point of `S` goes to the side containing the regular part of its small
neighbourhoods; two such neighbourhoods contain a third, whose regular part is non-empty. -/
theorem isPreconnected_compl_of_forall_nhds_isConnected_diff [PreconnectedSpace X]
    (hS : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ S)) :
    IsPreconnected Sᶜ := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsuv hdisj
  have ho : ∀ t : Set X, IsOpen {x | ∃ W, IsOpen W ∧ x ∈ W ∧ W \ S ⊆ t} := by
    intro t
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨W, hW, hxW, hWt⟩
    exact ⟨W, fun y hy => ⟨W, hW, hy, hWt⟩, hW, hxW⟩
  have hnot : ∀ y, y ∉ S → y ∈ u → y ∈ v → False := fun y hyS hyu hyv => by
    have : y ∈ Sᶜ ∩ (u ∩ v) := ⟨hyS, hyu, hyv⟩
    rw [hdisj] at this
    exact this
  have hcov : univ ⊆ {x | ∃ W, IsOpen W ∧ x ∈ W ∧ W \ S ⊆ u} ∪
      {x | ∃ W, IsOpen W ∧ x ∈ W ∧ W \ S ⊆ v} := by
    intro x _
    by_cases hx : x ∈ S
    · obtain ⟨V, -, hVo, hxV, hVc⟩ := hS x hx univ univ_mem
      have hsub : V \ S ⊆ u ∪ v := fun y hy => hsuv hy.2
      have hdis : (V \ S) ∩ (u ∩ v) = ∅ :=
        eq_empty_iff_forall_notMem.2 fun y ⟨hy, hyu, hyv⟩ => hnot y hy.2 hyu hyv
      rcases isPreconnected_iff_subset_of_disjoint.1 hVc.isPreconnected u v hu hv hsub hdis with
        h | h
      · exact Or.inl ⟨V, hVo, hxV, h⟩
      · exact Or.inr ⟨V, hVo, hxV, h⟩
    · rcases hsuv hx with h | h
      · exact Or.inl ⟨u, hu, h, sdiff_subset⟩
      · exact Or.inr ⟨v, hv, h, sdiff_subset⟩
  have hdisj' : univ ∩ ({x | ∃ W, IsOpen W ∧ x ∈ W ∧ W \ S ⊆ u} ∩
      {x | ∃ W, IsOpen W ∧ x ∈ W ∧ W \ S ⊆ v}) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨-, ⟨W₁, hW₁, hx₁, h₁⟩, ⟨W₂, hW₂, hx₂, h₂⟩⟩
    by_cases hx : x ∈ S
    · obtain ⟨V, hVW, -, -, hVc⟩ := hS x hx _ (inter_mem (hW₁.mem_nhds hx₁) (hW₂.mem_nhds hx₂))
      obtain ⟨y, hyV, hyS⟩ := hVc.nonempty
      exact hnot y hyS (h₁ ⟨(hVW hyV).1, hyS⟩) (h₂ ⟨(hVW hyV).2, hyS⟩)
    · exact hnot x hx (h₁ ⟨hx₁, hx⟩) (h₂ ⟨hx₂, hx⟩)
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ _ _ (ho u) (ho v) hcov
    hdisj' with h | h
  · left
    intro x hx
    obtain ⟨W, -, hxW, hWu⟩ := h (mem_univ x)
    exact hWu ⟨hxW, hx⟩
  · right
    intro x hx
    obtain ⟨W, -, hxW, hWv⟩ := h (mem_univ x)
    exact hWv ⟨hxW, hx⟩

/-- Under the same hypothesis `S` has empty interior. -/
theorem interior_eq_empty_of_forall_nhds_isConnected_diff
    (hS : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ S)) :
    interior S = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨V, hVU, -, -, hVc⟩ := hS x (interior_subset hx) _ (isOpen_interior.mem_nhds hx)
  obtain ⟨y, hyV, hyS⟩ := hVc.nonempty
  exact hyS (interior_subset (hVU hyV))

/-- **…and connected** in a connected space. -/
theorem isConnected_compl_of_forall_nhds_isConnected_diff [ConnectedSpace X]
    (hS : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ S)) :
    IsConnected Sᶜ := by
  refine ⟨?_, isPreconnected_compl_of_forall_nhds_isConnected_diff hS⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  by_cases hx : x ∈ S
  · obtain ⟨V, -, -, -, hVc⟩ := hS x hx univ univ_mem
    obtain ⟨y, -, hyS⟩ := hVc.nonempty
    exact ⟨y, hyS⟩
  · exact ⟨x, hx⟩

/-- **Lindelöf plus local second countability, relative form**: a Lindelöf set `K` whose points
have second countable open neighbourhoods, and a second countable open set `U ⊇ Kᶜ`, make the
space second countable (a countable cover by second countable opens). -/
theorem secondCountableTopology_of_isLindelof_of_forall_nhds {K U : Set X} (hK : IsLindelof K)
    (hU : IsOpen U) [SecondCountableTopology U] (hKU : Kᶜ ⊆ U)
    (h : ∀ x ∈ K, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ SecondCountableTopology W) :
    SecondCountableTopology X := by
  choose! W hWo hxW hWsc using h
  obtain ⟨t, htc, htK, hKt⟩ :=
    hK.elim_nhds_subcover W fun x hx => (hWo x hx).mem_nhds (hxW x hx)
  haveI : Countable t := htc.to_subtype
  let V : Option t → Set X := fun o => o.elim U fun y => W y
  haveI : ∀ o, SecondCountableTopology (V o) := by
    rintro (_ | ⟨y, hy⟩)
    · exact ‹SecondCountableTopology U›
    · exact hWsc y (htK y hy)
  refine secondCountableTopology_of_countable_cover (U := V) ?_ ?_
  · rintro (_ | ⟨y, hy⟩)
    · exact hU
    · exact hWo y (htK y hy)
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKt hx)
      exact mem_iUnion.2 ⟨some ⟨y, hy⟩, hxy⟩
    · exact mem_iUnion.2 ⟨none, hKU hx⟩

/-- **A Lindelöf, locally second countable space is second countable.** -/
theorem secondCountableTopology_of_lindelofSpace_of_forall_nhds [LindelofSpace X]
    (h : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ SecondCountableTopology W) :
    SecondCountableTopology X := by
  haveI : SecondCountableTopology (∅ : Set X) := inferInstance
  exact secondCountableTopology_of_isLindelof_of_forall_nhds isLindelof_univ isOpen_empty
    (by rw [compl_univ]) fun x _ => h x

end Topology

/-! ## 2. Singular structures, every κ -/

namespace SingularChartStructure

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {x : M}

/-- **The regular part is connected** when `M` is and every singular point is a singular-line
point (every κ, every link type). -/
theorem isConnected_compl_sing_of_forall_isSingLinePoint [ConnectedSpace M]
    (hA : ∀ x ∈ A.sing, A.IsSingLinePoint x) : IsConnected A.singᶜ := by
  exact isConnected_compl_of_forall_nhds_isConnected_diff fun x hx _ hU =>
    (hA x hx).exists_isConnected_reg_subset hU

/-- **The singular set has empty interior** when every singular point is a singular-line point. -/
theorem interior_sing_eq_empty_of_forall_isSingLinePoint
    (hA : ∀ x ∈ A.sing, A.IsSingLinePoint x) : interior A.sing = ∅ := by
  exact interior_eq_empty_of_forall_nhds_isConnected_diff fun x hx _ hU =>
    (hA x hx).exists_isConnected_reg_subset hU

/-- **A connected particle structure has a connected, non-empty regular part** (N31 § 2). -/
theorem IsParticleStructure.isConnected_compl_sing [ConnectedSpace M]
    (hA : A.IsParticleStructure) : IsConnected A.singᶜ := by
  exact isConnected_compl_sing_of_forall_isSingLinePoint fun _ hx => hA.isSingLinePoint hx

/-- The singular set of a particle structure has empty interior. -/
theorem IsParticleStructure.interior_sing_eq_empty (hA : A.IsParticleStructure) :
    interior A.sing = ∅ := by
  exact interior_sing_eq_empty_of_forall_isSingLinePoint fun _ hx => hA.isSingLinePoint hx

/-- A regular point has a second countable open neighbourhood: a chart source (`X_κ` is a
subspace of `ℝ × ℝ^{1,2}`). -/
theorem exists_secondCountable_nhds_of_notMem_sing (hx : x ∉ A.sing) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ SecondCountableTopology W := by
  obtain ⟨e, -, hxe⟩ := A.exists_chart hx
  exact ⟨e.source, e.open_source, hxe, e.secondCountableTopology_source⟩

/-- A point read at the vertex of `e(𝔢(L))` has a second countable open neighbourhood: the
source of the reading, `Susp (BiSusp L)` being second countable through `BiSusp L ≃ₜ HS²`. -/
theorem IsSingLinePointVia.exists_secondCountable_nhds {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ SecondCountableTopology W := by
  obtain ⟨φ, hx, -, -⟩ := h
  haveI : SecondCountableTopology (BiSusp L) := C.suspHomeomorph.secondCountableTopology
  exact ⟨φ.source, φ.open_source, hx, φ.secondCountableTopology_source⟩

/-- **Every point has a second countable open neighbourhood** when every singular point is a
singular-line point. -/
theorem exists_secondCountable_nhds_of_forall_isSingLinePoint
    (hA : ∀ x ∈ A.sing, A.IsSingLinePoint x) (x : M) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ SecondCountableTopology W := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨-, L, _, C, Δ, h⟩ := hA x hx
    exact h.exists_secondCountable_nhds
  · exact exists_secondCountable_nhds_of_notMem_sing hx

/-- **A particle structure is locally second countable.** -/
theorem IsParticleStructure.exists_secondCountable_nhds (hA : A.IsParticleStructure) (x : M) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ SecondCountableTopology W := by
  exact exists_secondCountable_nhds_of_forall_isSingLinePoint (fun _ hx => hA.isSingLinePoint hx) x

end SingularChartStructure

/-! ## 3. κ = −1 -/

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- At κ = −1, `M` connected Hausdorff, every singular point a singular-line point: **the regular
part is second countable** (`secondCountableTopology_regOpens_of_isConnected`). -/
theorem secondCountableTopology_regOpens_of_forall_isSingLinePoint [T2Space M]
    [ConnectedSpace M] (hA : ∀ x ∈ A.sing, A.IsSingLinePoint x) :
    SecondCountableTopology A.regOpens := by
  exact A.secondCountableTopology_regOpens_of_isConnected
    (isConnected_compl_sing_of_forall_isSingLinePoint hA)

/-- **Geroch at κ = −1 without the lines**: `M` connected Hausdorff, every singular point a
singular-line point; then `M` is second countable iff `A.sing` is Lindelöf. -/
theorem secondCountableTopology_iff_isLindelof_sing_of_forall_isSingLinePoint [T2Space M]
    [ConnectedSpace M] (hA : ∀ x ∈ A.sing, A.IsSingLinePoint x) :
    SecondCountableTopology M ↔ IsLindelof A.sing := by
  refine ⟨fun _ => HereditarilyLindelofSpace.isLindelof _, fun hL => ?_⟩
  haveI := secondCountableTopology_regOpens_of_forall_isSingLinePoint hA
  exact secondCountableTopology_of_isLindelof_of_forall_nhds (U := (A.regOpens : Set M)) hL
    A.regOpens.isOpen (fun _ h => h) fun x _ =>
      exists_secondCountable_nhds_of_forall_isSingLinePoint hA x

/-- **The regular part of a connected Hausdorff particle structure at κ = −1 is second
countable.** -/
theorem IsParticleStructure.secondCountableTopology_regOpens [T2Space M] [ConnectedSpace M]
    (hA : A.IsParticleStructure) : SecondCountableTopology A.regOpens := by
  exact secondCountableTopology_regOpens_of_forall_isSingLinePoint fun _ hx => hA.isSingLinePoint hx

/-- **A connected Hausdorff particle structure at κ = −1 with Lindelöf singular set is second
countable** (N31 § 2). -/
theorem IsParticleStructure.secondCountableTopology_of_isLindelof_sing [T2Space M]
    [ConnectedSpace M] (hA : A.IsParticleStructure) (hL : IsLindelof A.sing) :
    SecondCountableTopology M := by
  exact (secondCountableTopology_iff_isLindelof_sing_of_forall_isSingLinePoint
    fun _ hx => hA.isSingLinePoint hx).2 hL

/-- **…and conversely**: second countable iff the singular set is Lindelöf. -/
theorem IsParticleStructure.secondCountableTopology_iff_isLindelof_sing [T2Space M]
    [ConnectedSpace M] (hA : A.IsParticleStructure) :
    SecondCountableTopology M ↔ IsLindelof A.sing := by
  exact secondCountableTopology_iff_isLindelof_sing_of_forall_isSingLinePoint
    fun _ hx => hA.isSingLinePoint hx

end SingularChartStructure

/-! ## 4. Instances -/

section Instances

variable {L : Type} [TopologicalSpace L]

/-- `e(𝔢(L)) = Susp (BiSusp L)` is Hausdorff (`BiSusp L ≃ₜ HS²`, `Susp.instT2Space`). -/
theorem GammaLinkCircle.t2Space_suspSusp (C : GammaLinkCircle L) : T2Space (Susp (BiSusp L)) := by
  haveI := C.t2Space_susp
  infer_instance

/-- `e(𝔢(L)) = Susp (BiSusp L)` is connected: the image of `BiSusp L × ℝ≥0`, `BiSusp L ≃ₜ HS²`. -/
theorem GammaLinkCircle.connectedSpace_suspSusp (C : GammaLinkCircle L) :
    ConnectedSpace (Susp (BiSusp L)) := by
  haveI : ConnectedSpace (HS 2) := connectedSpace_hs (by norm_num)
  haveI : ConnectedSpace (BiSusp L) :=
    C.suspHomeomorph.symm.surjective.connectedSpace C.suspHomeomorph.symm.continuous
  haveI : ConnectedSpace NNReal := Subtype.connectedSpace (isConnected_Ici (a := (0 : ℝ)))
  exact Susp.mk_surjective.connectedSpace Susp.continuous_mk

/-- The singular set `range (singLine L)` of `e(𝔢(L))` is Lindelöf, every κ. -/
theorem GammaLinkCircle.DevData.isLindelof_kSuspStructure_sing {C : GammaLinkCircle L}
    (Δ : C.DevData) (κ : ℝ) : IsLindelof (Δ.liftedSusp.kSuspStructure κ).sing := by
  haveI : Nonempty L := C.nonempty
  rw [Δ.kSuspStructure_sing_eq κ]
  exact isLindelof_range (continuous_singLine L)

/-- **Instance of § 3** (κ = −1): the local model `e(𝔢(L))` of a time-like line is a connected
Hausdorff particle structure with Lindelöf singular set, so it is second countable through
`IsParticleStructure.secondCountableTopology_of_isLindelof_sing` (a space already known to be
second countable by `Susp.instSecondCountableTopology`; the instance checks the hypotheses). -/
theorem GammaLinkCircle.DevData.secondCountableTopology_geroch_sing {C : GammaLinkCircle L}
    (Δ : C.DevData) (hp : Causal.Flat.minkQ ((C.pt : HS 2) : Causal.Minkowski 2) < 0) :
    SecondCountableTopology (Susp (BiSusp L)) := by
  haveI := C.t2Space_suspSusp
  haveI := C.connectedSpace_suspSusp
  exact (Δ.isParticleStructure (-1) hp).secondCountableTopology_of_isLindelof_sing
    (Δ.isLindelof_kSuspStructure_sing (-1))

/-- **Instance of §§ 2–3 with a non-empty singular set** (`GX.exists_isMassiveParticleStructure`,
the elliptic circle of cone angle `π`): for every κ the structure is a particle structure on a
connected Hausdorff space whose singular set is non-empty, Lindelöf and has empty interior, and
whose regular part is connected; at κ = −1 the regular part and the whole space are second
countable by the theorems of § 3. -/
theorem exists_isParticleStructure_geroch_sing :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      T2Space (Susp (BiSusp L)) ∧ ConnectedSpace (Susp (BiSusp L)) ∧
      (∀ κ : ℝ, (Δ.liftedSusp.kSuspStructure κ).IsParticleStructure ∧
        (Δ.liftedSusp.kSuspStructure κ).sing.Nonempty ∧
        IsLindelof (Δ.liftedSusp.kSuspStructure κ).sing ∧
        interior (Δ.liftedSusp.kSuspStructure κ).sing = ∅ ∧
        IsConnected (Δ.liftedSusp.kSuspStructure κ).singᶜ) ∧
      SecondCountableTopology (Δ.liftedSusp.kSuspStructure (-1)).regOpens ∧
      SecondCountableTopology (Susp (BiSusp L)) := by
  obtain ⟨L, _, C, Δ, -, h⟩ := exists_isMassiveParticleStructure
  haveI := C.t2Space_suspSusp
  haveI := C.connectedSpace_suspSusp
  have hP : ∀ κ : ℝ, (Δ.liftedSusp.kSuspStructure κ).IsParticleStructure :=
    fun κ => (h κ).1.isParticleStructure
  refine ⟨L, inferInstance, C, Δ, inferInstance, inferInstance, fun κ => ⟨hP κ, (h κ).2,
    Δ.isLindelof_kSuspStructure_sing κ, (hP κ).interior_sing_eq_empty,
    (hP κ).isConnected_compl_sing⟩, (hP (-1)).secondCountableTopology_regOpens,
    (hP (-1)).secondCountableTopology_of_isLindelof_sing (Δ.isLindelof_kSuspStructure_sing (-1))⟩

end Instances

end GX
