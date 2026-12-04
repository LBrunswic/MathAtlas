import GX.BBS.ExtensionChain
import GX.BBS.ParticleComponents
import GX.Topology.ComponentCount
import Causal.CauchySeparation
import Causal.Geroch

/-!
# BBS § 6.5, research: every component meets a Cauchy surface, so a space with a second countable Cauchy surface and second countable components is second countable; for the chains of Cauchy extensions, `CountableCofinality` is the second countability of the components of their unions

Target `T-bbs-s6-chain-components` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N34 § 2; DEC-213, DEC-214, DEC-279). No ledger label of its own, so
no label is marked: `bbsprop:extension1` (`colI_v1.tex` l.2654–2657) stays partial, reduced here
to « every component of every chain union is second countable ».

> Take any Causality `C` of a Hausdorff, locally connected `M`, with a Cauchy surface `Σ` that is
> second countable as a subspace, and suppose every component is second countable. A component
> `K` is clopen. [...] `K` is T1, second countable and non-empty, so l.93 puts a point of `K` in
> `J⁺ ∪ J⁻` of that surface. [...] The components, indexed by `ConnectedComponents M`, are
> pairwise disjoint, and their traces are open in `Σ`. So l.170 makes them countably many, and
> mathlib's `secondCountableTopology_of_countable_cover` concludes. (N34 § 2, a **[r]** claim,
> proved here)

## Main declarations

* § 1 model-free, every Causality `C`:
  `GX.inter_nonempty_of_isCauchySurface_of_isClosed` (a non-empty, second countable, clopen `K`
  of a T1 space meets every Cauchy surface),
  **`GX.secondCountableTopology_of_components_of_isCauchySurface`** (N34 § 2 (i)) and its
  iff form `GX.secondCountableTopology_iff_components_of_isCauchySurface`.
* § 2 κ = −1: **`GX.SingularChartStructure.IsParticleStructure.`
  `secondCountableTopology_of_components_of_isCauchySurface`** (N34 § 2 (ii)); the name avoids
  `IsParticleStructure.secondCountableTopology_of_isCauchySurface` of `GerochLines.lean`.
* § 3 chains, any class `P ⊆ extensionTargets`:
  **`…ExtensionFor.secondCountableTopology_chainSurface`**
  (the Cauchy surface `ι α₀ ∘ α₀.i '' S` of the union is second countable, (iii)),
  `…ExtensionFor.isEmpty_chainUnion` (the union of the empty chain is empty),
  **`…ExtensionFor.chainUnion_secondCountable_iff_components`**,
  **`…ExtensionFor.countableCofinality_iff_components`** (any `P ⊆ extensionTargets` whose
  members are causal), and
  **`GX.SingularChartStructure.exists_maximal_cauchyEmbedding_causal_of_components`**
  (`bbsprop:extension1` for DEC-279's class, under « every component of every chain union is
  second countable », (iv)).
* § 4 instances: `GX.timelikeLine_secondCountable_of_components` (lean-causal's `timelikeLine`,
  `Σ = {0}`), `GX.diagCausality_bool_secondCountable_of_components` (`GX.diagCausality` on
  `Bool`, `Σ = univ`, two components), `GX.adsStepChain_components` (the hypotheses of § 3 on
  `adsStepChain`, and the conclusion re-derived).

## Hypothesis checklist

| N34 § 2 / the target | here |
|---|---|
| `C` a Causality of `M` | ✓ carried; no κ-structure in § 1 |
| `[T2Space M]` | ⚠ weakened: `[T1Space M]` (`cover_of_t1_secondCountable`, on a component) |
| `[LocallyConnectedSpace M]` | ✓ carried in § 1; derived at κ = −1 (`ParticleComponents`) |
| `C.IsCauchySurface Σ`, `Σ` second countable | ✓ carried |
| every component second countable | ✓ carried; necessary as well (the iff forms) |
| (iii) `ι α₀ ∘ α₀.i '' S` second countable | ✓ for every `P ⊆ extensionTargets`, no causality |
| (iv) DEC-279's class `causalExtensionTargets` | ⚠ weakened: any causal `P ⊆ extensionTargets` |

## SCOPE (disclosed)

* **Not proved here: that the components of a chain union are second countable.** That is the
  Geroch step (T-bbs-s6-countable-cofinality, through `GX/Lorentz/GerochLines.lean`).
  `bbsprop:extension1` therefore stays partial and unmarked.
* The instance chain `adsStepChain` has a second countable union already (it is eventually
  constant); a chain whose union is not known to be second countable is not exhibited. The
  hypothesis of (iv) quantifies over every chain for a fixed `(A, C, S)` and is equivalent to
  `CountableCofinality` (`countableCofinality_iff_components`); `adsStepChain_components`
  instantiates it chain by chain only, and no `(A, C, S)` satisfying it is exhibited.
* The Cauchy surface is lean-causal's `IsCauchySurface` (every inextensible causal curve meets
  it once); the record notion `IsCauchySurfaceFor` enters only through
  `chainCausality_isCauchySurface`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's `Causal` pin, imported directly (`Causal.CauchySeparation`, `Causal.Geroch`; DEC-33,
`GX/Lorentz/`).
-/

open Set Topology

universe u

namespace GX

/-! ## 1. Model-free: components meet a Cauchy surface, and are countably many -/

section ModelFree

variable {M : Type*} [TopologicalSpace M]

/-- **A non-empty, second countable, clopen `K` of a T1 space meets every Cauchy surface**, for
every Causality: the restricted Causality of `K` has the Cauchy surface `Subtype.val ⁻¹' S`, and
`cover_of_t1_secondCountable` puts a point of `K` in its `J⁺ ∪ J⁻`, which is empty for an empty
surface. -/
theorem inter_nonempty_of_isCauchySurface_of_isClosed [T1Space M] {C : Causal.Causality M}
    {S : Set M} (hS : C.IsCauchySurface S) {K : TopologicalSpace.Opens M}
    (hK : IsClosed (K : Set M)) [SecondCountableTopology K] (hne : (K : Set M).Nonempty) :
    ((K : Set M) ∩ S).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  rcases (isCauchySurface_restrict_toSubtype_of_isClosed hK hS).cover_of_t1_secondCountable
      (⟨x, hx⟩ : K) with ⟨y, hy, -⟩ | ⟨y, hy, -⟩
  · exact ⟨y, y.2, hy⟩
  · exact ⟨y, y.2, hy⟩

/-- **(i) N34 § 2, model-free**: for any Causality of a T1, locally connected space with a
second countable Cauchy surface, if every component is second countable then so is the space. -/
theorem secondCountableTopology_of_components_of_isCauchySurface [T1Space M]
    [LocallyConnectedSpace M]
    {C : Causal.Causality M} {S : Set M} (hS : C.IsCauchySurface S) [SecondCountableTopology S]
    (hK : ∀ x : M, SecondCountableTopology (connectedComponent x)) :
    SecondCountableTopology M := by
  have hmeet : ∀ x : M, (connectedComponent x ∩ S).Nonempty := fun x => by
    haveI := hK x
    exact inter_nonempty_of_isCauchySurface_of_isClosed hS
      (K := ⟨connectedComponent x, isOpen_connectedComponent⟩) isClosed_connectedComponent
      ⟨x, mem_connectedComponent⟩
  have hpre : ∀ q : ConnectedComponents M,
      ∃ x, ((↑) : M → ConnectedComponents M) ⁻¹' {q} = connectedComponent x := fun q => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    exact ⟨x, connectedComponents_preimage_singleton⟩
  haveI : Countable (ConnectedComponents M) := by
    refine ComponentCount.countable_of_pairwise_disjoint (S := S)
      (K := fun q => ((↑) : M → ConnectedComponents M) ⁻¹' {q}) ?_ ?_ ?_
    · intro p q hpq
      exact (disjoint_singleton.2 hpq).preimage _
    · intro q
      obtain ⟨x, hx⟩ := hpre q
      simp only [hx]
      exact isOpen_connectedComponent.preimage continuous_subtype_val
    · intro q
      obtain ⟨x, hx⟩ := hpre q
      simp only [hx]
      exact hmeet x
  haveI : ∀ q : ConnectedComponents M,
      SecondCountableTopology (((↑) : M → ConnectedComponents M) ⁻¹' {q}) := fun q => by
    obtain ⟨x, hx⟩ := hpre q
    rw [hx]
    exact hK x
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun q : ConnectedComponents M => ((↑) : M → ConnectedComponents M) ⁻¹' {q})
    (fun q => ?_) ?_
  · obtain ⟨x, hx⟩ := hpre q
    simp only [hx]
    exact isOpen_connectedComponent
  · ext x
    simp

/-- **(i), the iff form**: the converse is free (a subspace of a second countable space). -/
theorem secondCountableTopology_iff_components_of_isCauchySurface [T1Space M]
    [LocallyConnectedSpace M]
    {C : Causal.Causality M} {S : Set M} (hS : C.IsCauchySurface S) [SecondCountableTopology S] :
    SecondCountableTopology M ↔ ∀ x : M, SecondCountableTopology (connectedComponent x) := by
  exact ⟨fun _ _ => inferInstance,
    fun h => secondCountableTopology_of_components_of_isCauchySurface hS h⟩

end ModelFree

/-! ## 2. κ = −1: a particle structure -/

namespace SingularChartStructure

/-- **(ii) N34 § 2 at κ = −1**: a T1 particle structure whose Causality of record has a second
countable Cauchy surface, and whose components are second countable, is second countable
(`IsParticleStructure.locallyConnectedSpace`). -/
theorem IsParticleStructure.secondCountableTopology_of_components_of_isCauchySurface {M : Type*}
    [TopologicalSpace M] [T1Space M] {A : SingularKStructure (-1) M} (hA : A.IsParticleStructure)
    {S : Set M} (hS : (A.adsParticleCausality hA).IsCauchySurface S) [SecondCountableTopology S]
    (hK : ∀ x : M, SecondCountableTopology (connectedComponent x)) :
    SecondCountableTopology M := by
  haveI := hA.locallyConnectedSpace
  exact GX.secondCountableTopology_of_components_of_isCauchySurface hS hK

/-! ## 3. Chains of Cauchy extensions -/

namespace ExtensionFor

section Chain

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
  (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
    (D : Causal.Causality N), P N B D → extensionTargets N B D)
  {c : Set (ExtensionFor P A C S)} (hc : IsChain (· ≤ ·) c)

/-- **(iii) The Cauchy surface `ι α₀ ∘ α₀.i '' S` of the union is second countable** as a
subspace: it lies in the range of the open embedding `ι α₀`, which is homeomorphic to the second
countable `α₀.N`. No causality is used. -/
theorem secondCountableTopology_chainSurface (α₀ : c) :
    SecondCountableTopology (((chainData hP hc).ι α₀ ∘ α₀.1.i '' S : Set _)) := by
  haveI : SecondCountableTopology α₀.1.N := (hP _ _ _ α₀.1.mem).2.1
  have he := ((chainData hP hc).isOpenEmbedding_ι α₀).isEmbedding
  haveI : SecondCountableTopology (range ((chainData hP hc).ι α₀)) :=
    he.toHomeomorph.symm.secondCountableTopology
  have hsub : ((chainData hP hc).ι α₀ ∘ α₀.1.i '' S) ⊆ range ((chainData hP hc).ι α₀) := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨_, rfl⟩
  exact (IsEmbedding.inclusion hsub).isInducing.secondCountableTopology

/-- **The union of the empty chain is empty**: every point of the union is `ι α x`. -/
theorem isEmpty_chainUnion (h : c = ∅) : IsEmpty (chainData hP hc).Glued := by
  refine ⟨fun z => ?_⟩
  obtain ⟨α, -, -⟩ := (chainData hP hc).exists_ι z
  exact (h ▸ α.2 : α.1 ∈ (∅ : Set (ExtensionFor P A C S)))

/-- **(iv) The union of a chain of causal members is second countable iff its components
are**: for a non-empty union, (i) at the Cauchy surface `ι α₀ ∘ α₀.i '' S` (second countable by
(iii)); the empty union is second countable. -/
theorem chainUnion_secondCountable_iff_components (hcaus : ∀ α ∈ c, α.D.IsCausal) :
    SecondCountableTopology (chainData hP hc).Glued ↔
      ∀ z : (chainData hP hc).Glued, SecondCountableTopology (connectedComponent z) := by
  refine ⟨fun _ _ => inferInstance, fun hK => ?_⟩
  rcases isEmpty_or_nonempty (chainData hP hc).Glued with hE | ⟨⟨z⟩⟩
  · exact (TopologicalSpace.isTopologicalBasis_empty.2 hE).secondCountableTopology countable_empty
  · obtain ⟨α₀, -, -⟩ := (chainData hP hc).exists_ι z
    haveI := chainUnion_t2Space hP hc
    haveI := (chainStructure_isParticleStructure hP hc).locallyConnectedSpace
    haveI := secondCountableTopology_chainSurface hP hc (S := S) α₀
    exact GX.secondCountableTopology_of_components_of_isCauchySurface
      (chainCausality_isCauchySurface hP hc hcaus α₀) hK

end Chain

section Cofinality

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
  (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
    (D : Causal.Causality N), P N B D → extensionTargets N B D)

/-- **(iv) `CountableCofinality` is the second countability of the components of every chain
union**, for every class `P ⊆ extensionTargets` whose members are causal
(`countableCofinality_iff_secondCountable`). -/
theorem countableCofinality_iff_components
    (hPc : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → D.IsCausal) :
    CountableCofinality P A C S ↔ ∀ (c : Set (ExtensionFor P A C S)) (hc : IsChain (· ≤ ·) c)
      (z : (chainData hP hc).Glued), SecondCountableTopology (connectedComponent z) := by
  rw [countableCofinality_iff_secondCountable hP]
  exact forall₂_congr fun c hc =>
    chainUnion_secondCountable_iff_components hP hc fun α _ => hPc _ _ _ α.mem

end Cofinality

end ExtensionFor

/-- **(iv) `bbsprop:extension1`, the printed conclusion, for DEC-279's class, under the one
hypothesis that every component of every chain union is second countable.** -/
theorem exists_maximal_cauchyEmbedding_causal_of_components {M : Type u} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
    (hM : causalExtensionTargets M A C) (hS : A.IsCauchySurfaceFor C S)
    (h : ∀ (c : Set (ExtensionFor causalExtensionTargets A C S)) (hc : IsChain (· ≤ ·) c)
      (z : (ExtensionFor.chainData causalExtensionTargets_sub hc).Glued),
      SecondCountableTopology (connectedComponent z)) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (B : SingularKStructure (-1) N)
      (D : Causal.Causality N) (i : M → N),
      causalExtensionTargets N B D ∧ A.IsCauchyEmbeddingFor B C D i S ∧
        IsMaximalFor causalExtensionTargets B D (i '' S) := by
  exact exists_maximal_cauchyEmbedding_causal_of_secondCountable hM hS fun c hc =>
    (ExtensionFor.chainUnion_secondCountable_iff_components causalExtensionTargets_sub hc
      fun α _ => α.mem.2).2 (h c hc)

end SingularChartStructure

/-! ## 4. Instances -/

section Instances

/-- **Instance of (i)**: lean-causal's `timelikeLine` on `ℝ`, with the Cauchy surface `{0}`; its
hypotheses hold and it concludes. -/
theorem timelikeLine_secondCountable_of_components :
    Causal.timelikeLine.IsCauchySurface ({0} : Set ℝ) ∧
      SecondCountableTopology ({0} : Set ℝ) ∧
      (∀ x : ℝ, SecondCountableTopology (connectedComponent x)) ∧ SecondCountableTopology ℝ := by
  exact ⟨Causal.timelikeLine_isCauchySurface_zero, inferInstance, fun _ => inferInstance,
    secondCountableTopology_of_components_of_isCauchySurface
      Causal.timelikeLine_isCauchySurface_zero fun _ => inferInstance⟩

/-- **Instance of (i) with two components**: `GX.diagCausality` on `Bool`, with the Cauchy
surface `univ`; the components are `{true}` and `{false}`. -/
theorem diagCausality_bool_secondCountable_of_components :
    (diagCausality Bool).IsCauchySurface univ ∧ connectedComponent true = {true} ∧
      connectedComponent false = {false} ∧
      (∀ x : Bool, SecondCountableTopology (connectedComponent x)) ∧
      SecondCountableTopology Bool := by
  exact ⟨diagCausality_isCauchySurface_univ Bool, connectedComponent_eq_singleton true,
    connectedComponent_eq_singleton false, fun _ => inferInstance,
    secondCountableTopology_of_components_of_isCauchySurface
      (diagCausality_isCauchySurface_univ Bool) fun _ => inferInstance⟩

open SingularChartStructure ExtensionFor in
/-- **Instance of (ii)–(iv)**: on `adsStepChain`, the Cauchy surface of the union is second
countable, every component of the union is second countable, and the union's second
countability is re-derived through `chainUnion_secondCountable_iff_components`. -/
theorem adsStepChain_components :
    SecondCountableTopology (((chainData causalExtensionTargets_sub adsStepChain_isChain).ι
        adsStepChain₀ ∘ adsStepChain₀.1.i '' adsStaticBaseSlice : Set _)) ∧
      (∀ z : (chainData causalExtensionTargets_sub adsStepChain_isChain).Glued,
        SecondCountableTopology (connectedComponent z)) ∧
      SecondCountableTopology
        (chainData causalExtensionTargets_sub adsStepChain_isChain).Glued := by
  haveI := adsStepChain_secondCountable
  exact ⟨secondCountableTopology_chainSurface _ _ _, fun _ => inferInstance,
    (chainUnion_secondCountable_iff_components _ _ fun x _ => x.mem.2).2 fun _ => inferInstance⟩

end Instances

end GX
