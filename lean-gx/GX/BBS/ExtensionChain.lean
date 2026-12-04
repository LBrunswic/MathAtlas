import GX.BBS.ExtensionSeq

/-!
# BBS § 6.5, the « inverse limit » of an arbitrary chain of Cauchy extensions (κ = −1): the union of a chain as a family gluing, its forced causal Causality and Cauchy surface, and `CountableCofinality` as the second countability of these unions

Target `T-bbs-s6-extension-chain` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N30 § 1 (i); DEC-213, DEC-214, DEC-279). No ledger label of its own.
`bbsprop:extension1` (`colI_v1.tex` l.2654–2657, proof l.2660–2676) is proved here for DEC-279's
class **modulo the second countability of the union of every chain**: it is **not marked**.
Imports the strict `GX.BBS.ExtensionSeq` only (`ExtensionSeqUnion`, `ExtensionZorn`,
`KStructureFamilyGlue` and lean-causal through it, DEC-33). 0 `sorry`, standard axioms only.

> Now, any totally ordered subset $A$ of $\overline{\mathcal M}$ admits an upper bound in $A$:
> the inverse limit of (representants of) the elements of $A$. By Zorn Lemma, we obtain that
> $\overline{M}$ contains a maximal element. (`colI_v1.tex` l.2672–2675)

## Main declarations

* § 1 (every index preorder) **directed systems of open embeddings** `GX.DirGlue.System` and
  their union `GX.DirGlue.System.glueData`, a lean-causal `FamilyGlueData` (`ofSeq` with `ℕ`
  replaced by any directed preorder): `glueData_U_of_le` (`U i j = ⊤` for `i ≤ j`),
  `glueData_φ_of_le` (`φ i j = map`), `glueData_U_of_ge` (the range of `map` for `j ≤ i`),
  `map_glueData_φ_of_ge` (its inverse), `glueData_ι_comp_map` (`ι j ∘ map = ι i`), the directed
  cover `glueData_O_mono`, `directedOn_range_glueData_O`, `sSup_range_glueData_O`;
  `t2Space_glueData` (Hausdorff pieces, Hausdorff union: each transition graph an equaliser at a
  common upper level); `isFamilyIso_glueData` (embeddings of structures glue).
* § 2 (i)–(ii), κ = −1, any class `P ⊆ extensionTargets`, any chain `c`:
  `GX.SingularChartStructure.ExtensionFor.chainMor` (`j_αβ`), **`…chainMor_eq`** (unique,
  `mor_unique`), `…chainMor_self`, **`…chainMor_trans`** (the cocycle condition),
  `…chainSystem`, `…chainData`, the glued structure `…chainStructure`, `…chainι_comp_mor`
  (`ι β ∘ j_αβ = ι α`), `…chainι_comp_i` (`ι α ∘ α.i` independent of `α`), **`…chainUnion_t2Space`**,
  **`…chainStructure_isParticleStructure`**, **`…isIsometricEmbedding_chainι`**, the forced
  Causality `…chainCausality` (`adsParticleCausality`, N28 § 1), `…isEMorphism_chainι`.
* § 3 (iii) the union's relations are the directed union of the members' (`…chainStructure_le_top_iff`,
  `…chainStructure_lt_top_iff`); **`…chainCausality_isCausal`** (members causal);
  **`…chainStructure_isCauchySurfaceFor`** (`ι α ∘ α.i(S)` a Cauchy surface, every clause),
  **`…isCauchyEmbeddingFor_chainι`**, **`…isCauchyEmbeddingFor_chainι_comp_i`**.
* § 4 (iv) **`…exists_countable_cofinal_of_secondCountable`** (the Lindelöf argument for any second
  countable space receiving the chain by injective maps with open ranges compatible with the
  morphisms; no class hypothesis), `…exists_countable_cofinal_of_bounded_of_secondCountable`
  (ExtensionZorn's bounded case re-derived), `…exists_countable_cofinal_of_chainUnion`,
  `…chainUnion_secondCountable_of_cofinal`, **`…countableCofinality_iff_secondCountable`**,
  `…secondCountable_of_chains_bounded`.
* § 5 (v) **`…exists_le_maximal_causal_of_secondCountable`**,
  **`GX.SingularChartStructure.exists_maximal_cauchyEmbedding_causal_of_secondCountable`**.
* § 6 instances: `GX.adsStepChain` (the range of `adsStaticCausalStepSeq`), `GX.adsStepChainSystem`,
  `GX.adsStepChain_secondCountable`, `GX.adsStepChain_union` (Hausdorff, particle, causal, Cauchy
  surface), `GX.adsStepChain_exists_countable_cofinal`,
  `GX.adsStepChain_exists_countable_cofinal_of_bounded`; an infinite `DirGlue.System`,
  `GX.intervalDirSystem` (the intervals `(-(n+1), n+1) ⊆ ℝ`), Hausdorff union
  `GX.intervalDirSystem_t2Space`.

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| « any totally ordered subset » (l.2672) | ✓ any `c` with `IsChain (· ≤ ·) c`, empty included |
| « the inverse limit of (representants of) the elements » (l.2673) | ✓ `chainData`, the union along the unique morphisms; it lives in `Type (u + 1)` (the index is a set of extensions), so it is not an element of `ExtensionFor`, and (iv) does not ask it |
| the class « globally hyperbolic singular AdS without interaction » | ⚠ reading (DEC-279): `P ⊆ extensionTargets` for (i), (ii), (iv); members causal for the Causality clauses of (iii); `causalExtensionTargets` for (v) |
| an upper bound in the class | ⚠ **strengthened**: the union is Hausdorff, a particle structure, causal, with `i(S)` Cauchy; its second countability is equivalent to `CountableCofinality` and is carried in (v) |

## SCOPE (disclosed)

* **Not proved: the second countability of chain unions** (equivalently `CountableCofinality`).
  N30 § 1 (ii)–(iii) (the Geroch route: the regular part through the developing map, the singular
  lines through the Cauchy surface) are other targets. `bbsprop:extension1` stays partial.
* The Hausdorff property is proved through closed transition graphs at a common upper level
  (lean-causal's `t2Space_iff_isClosed_graph`), not through `familyGlue_t2Space_iff`; the two are
  equivalent criteria.
* **The instance chain has two elements** (`adsStaticCausalStepSeq` is eventually constant), so its
  union is isomorphic to its last member; a chain of uncountable cofinality is not exhibited.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through the
strict `GX` modules imported.
-/

noncomputable section

open Set Function Topology Relation

universe u v

namespace GX

/-! ## 1. Directed systems of open embeddings and their unions -/

namespace DirGlue

/-- **A directed system of open embeddings**: an index preorder, directed, with open embeddings
`map h : N i → N j` for `i ≤ j`, the identity on the diagonal and compatible with composition. -/
structure System (I : Type v) [Preorder I] (N : I → Type u) [∀ i, TopologicalSpace (N i)] where
  /-- The transition maps. -/
  map : ∀ {i j : I}, i ≤ j → N i → N j
  isOpenEmbedding_map : ∀ {i j : I} (h : i ≤ j), IsOpenEmbedding (map h)
  map_self : ∀ {i : I} (h : i ≤ i) (x : N i), map h x = x
  map_trans : ∀ {i j k : I} (h₁ : i ≤ j) (h₂ : j ≤ k) (h : i ≤ k) (x : N i),
    map h x = map h₂ (map h₁ x)
  directed : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k

namespace System

variable {I : Type v} [Preorder I] {N : I → Type u} [∀ i, TopologicalSpace (N i)]
  (F : System I N)

/-- Two points are identified when their images agree at a common upper level. -/
def Rel {i j : I} (x : N i) (y : N j) : Prop :=
  ∃ L, ∃ (h₁ : i ≤ L) (h₂ : j ≤ L), F.map h₁ x = F.map h₂ y

theorem injective_map {i j : I} (h : i ≤ j) : Injective (F.map h) :=
  (F.isOpenEmbedding_map h).injective

/-- The identification does not depend on the level. -/
theorem rel_iff {i j L : I} (h₁ : i ≤ L) (h₂ : j ≤ L) (x : N i) (y : N j) :
    F.Rel x y ↔ F.map h₁ x = F.map h₂ y := by
  refine ⟨fun ⟨K, k₁, k₂, hK⟩ => ?_, fun h => ⟨L, h₁, h₂, h⟩⟩
  obtain ⟨T, hLT, hKT⟩ := F.directed L K
  apply F.injective_map hLT
  rw [← F.map_trans h₁ hLT (h₁.trans hLT), ← F.map_trans h₂ hLT (h₂.trans hLT),
    F.map_trans k₁ hKT (h₁.trans hLT), F.map_trans k₂ hKT (h₂.trans hLT), hK]

theorem rel_refl {i : I} (x : N i) : F.Rel x x := ⟨i, le_rfl, le_rfl, rfl⟩

theorem rel_trans {i j k : I} {x : N i} {y : N j} {z : N k} (hxy : F.Rel x y)
    (hyz : F.Rel y z) : F.Rel x z := by
  obtain ⟨L, hiL, hjL⟩ := F.directed i j
  obtain ⟨L', hLL', hkL'⟩ := F.directed L k
  have hi := hiL.trans hLL'
  have hj := hjL.trans hLL'
  exact ⟨L', hi, hkL', ((F.rel_iff hi hj x y).1 hxy).trans ((F.rel_iff hj hkL' y z).1 hyz)⟩

theorem rel_symm {i j : I} {x : N i} {y : N j} (h : F.Rel x y) : F.Rel y x := by
  obtain ⟨L, h₁, h₂, e⟩ := h
  exact ⟨L, h₂, h₁, e.symm⟩

theorem rel_eq {i j : I} {x : N i} {y y' : N j} (h : F.Rel x y) (h' : F.Rel x y') : y = y' := by
  obtain ⟨L, hi, hj⟩ := F.directed i j
  exact F.injective_map hj (((F.rel_iff hi hj x y).1 h).symm.trans ((F.rel_iff hi hj x y').1 h'))

/-- The part of `N i` glued to `N j`. -/
def U (i j : I) : TopologicalSpace.Opens (N i) :=
  ⟨{x | ∃ y : N j, F.Rel x y}, by
    obtain ⟨L, hi, hj⟩ := F.directed i j
    have : {x : N i | ∃ y : N j, F.Rel x y} = F.map hi ⁻¹' range (F.map hj) := by
      ext x
      simp only [mem_setOf_eq, mem_preimage, mem_range, F.rel_iff hi hj, eq_comm]
    rw [this]
    exact (F.isOpenEmbedding_map hi).continuous.isOpen_preimage _
      (F.isOpenEmbedding_map hj).isOpen_range⟩

/-- The transition: the partner in `N j`. -/
def φ (i j : I) (x : F.U i j) : N j :=
  Classical.choose x.2

theorem rel_φ {i j : I} (x : F.U i j) : F.Rel (x : N i) (F.φ i j x) :=
  Classical.choose_spec x.2

theorem φ_eq_of_rel {i j : I} (x : F.U i j) {y : N j} (h : F.Rel (x : N i) y) : F.φ i j x = y :=
  F.rel_eq (F.rel_φ x) h

/-- **The union of a directed system** as lean-causal's `FamilyGlueData`: `x ∈ N i` and
`y ∈ N j` are identified when their images agree at a common upper level. -/
def glueData : Causal.CBG.FamilyGlueData I N where
  U := F.U
  φ := F.φ
  continuous_φ i j := by
    obtain ⟨L, hi, hj⟩ := F.directed i j
    rw [(F.isOpenEmbedding_map hj).isInducing.continuous_iff]
    have : F.map hj ∘ F.φ i j = F.map hi ∘ Subtype.val :=
      funext fun x => ((F.rel_iff hi hj _ _).1 (F.rel_φ x)).symm
    rw [this]
    exact (F.isOpenEmbedding_map hi).continuous.comp continuous_subtype_val
  φ_mem i j x := ⟨x, F.rel_symm (F.rel_φ x)⟩
  U_self i := by
    ext x
    simp only [TopologicalSpace.Opens.coe_top, mem_univ, iff_true]
    exact (show ∃ y : N i, F.Rel x y from ⟨x, F.rel_refl x⟩)
  φ_self i x := F.φ_eq_of_rel x (F.rel_refl _)
  cocycle i j k x h :=
    have hxz : F.Rel (x : N i) (F.φ j k ⟨F.φ i j x, h⟩) :=
      F.rel_trans (F.rel_φ x) (F.rel_φ ⟨F.φ i j x, h⟩)
    ⟨⟨_, hxz⟩, (F.φ_eq_of_rel (⟨x, ⟨_, hxz⟩⟩ : F.U i k) hxz).symm⟩

/-- For `i ≤ j`, the whole of `N i` is glued to `N j`. -/
theorem glueData_U_of_le {i j : I} (h : i ≤ j) : F.glueData.U i j = ⊤ := by
  ext x
  simp only [TopologicalSpace.Opens.coe_top, mem_univ, iff_true]
  exact (show ∃ y : N j, F.Rel x y from ⟨F.map h x, j, h, le_rfl, (F.map_self _ _).symm⟩)

/-- For `i ≤ j`, the transition is the transition map of the system. -/
theorem glueData_φ_of_le {i j : I} (h : i ≤ j) (x : F.glueData.U i j) :
    F.glueData.φ i j x = F.map h x :=
  F.φ_eq_of_rel x ⟨j, h, le_rfl, (F.map_self _ _).symm⟩

/-- For `j ≤ i`, the part of `N i` glued to `N j` is the range of `map`. -/
theorem glueData_U_of_ge {i j : I} (h : j ≤ i) :
    (F.glueData.U i j : Set (N i)) = range (F.map h) := by
  ext x
  change (∃ y : N j, F.Rel x y) ↔ _
  simp only [F.rel_iff le_rfl h, F.map_self, mem_range, eq_comm]

/-- For `j ≤ i`, the transition is the inverse of `map`. -/
theorem map_glueData_φ_of_ge {i j : I} (h : j ≤ i) (x : F.glueData.U i j) :
    F.map h (F.glueData.φ i j x) = x := by
  have := (F.rel_iff le_rfl h _ _).1 (F.rel_φ x)
  rw [F.map_self] at this
  exact this.symm

/-- **The squares commute**: `ι j ∘ map h = ι i`. -/
theorem glueData_ι_comp_map {i j : I} (h : i ≤ j) : F.glueData.ι j ∘ F.map h = F.glueData.ι i := by
  funext x
  refine (F.glueData.ι_eq_ι_iff.2 ⟨by rw [F.glueData_U_of_le h]; trivial, ?_⟩).symm
  rw [F.glueData_φ_of_le h]

/-- The images `ι i (N i)` increase. -/
theorem glueData_O_mono : Monotone F.glueData.O := by
  intro i j h
  rintro _ ⟨x, rfl⟩
  exact ⟨F.map h x, congrFun (F.glueData_ι_comp_map h) x⟩

/-- The images `ι i (N i)` form a directed family. -/
theorem directedOn_range_glueData_O : DirectedOn (· ≤ ·) (range F.glueData.O) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  obtain ⟨k, hi, hj⟩ := F.directed i j
  exact ⟨_, ⟨k, rfl⟩, F.glueData_O_mono hi, F.glueData_O_mono hj⟩

/-- The images `ι i (N i)` cover the union. -/
theorem sSup_range_glueData_O : sSup (range F.glueData.O) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨n, hn⟩ := F.glueData.mem_O z
  exact TopologicalSpace.Opens.mem_sSup.2 ⟨_, ⟨n, rfl⟩, hn⟩

/-- The graph of a transition is the set of pairs identified at any common level. -/
theorem glueData_graph {i j L : I} (h₁ : i ≤ L) (h₂ : j ≤ L) :
    Causal.Gluing.graph (Subtype.val : F.glueData.U i j → N i) (F.glueData.φ i j) =
      {p : N i × N j | F.map h₁ p.1 = F.map h₂ p.2} := by
  ext ⟨x, y⟩
  simp only [Causal.Gluing.graph, mem_range, mem_setOf_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨w, rfl, rfl⟩
    exact (F.rel_iff h₁ h₂ _ _).1 (F.rel_φ w)
  · intro hxy
    have hr : F.Rel x y := (F.rel_iff h₁ h₂ x y).2 hxy
    exact ⟨⟨x, y, hr⟩, rfl, F.φ_eq_of_rel ⟨x, y, hr⟩ hr⟩

/-- **The union of a directed system of Hausdorff spaces is Hausdorff**: every transition graph
is an equaliser into a Hausdorff common upper level (lean-causal's
`t2Space_iff_isClosed_graph`). -/
theorem t2Space_glueData [∀ i, T2Space (N i)] : T2Space F.glueData.Glued := by
  rw [F.glueData.t2Space_iff_isClosed_graph]
  intro i j
  obtain ⟨L, h₁, h₂⟩ := F.directed i j
  rw [F.glueData_graph h₁ h₂]
  exact isClosed_eq ((F.isOpenEmbedding_map _).continuous.comp continuous_fst)
    ((F.isOpenEmbedding_map _).continuous.comp continuous_snd)

section Structure

open SingularChartStructure

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {A : ∀ i, SingularChartStructure G X (N i)}

/-- **The compatibility hypothesis of the family gluing holds for a directed system of embeddings
of structures.** -/
theorem isFamilyIso_glueData (hA : ∀ {i j : I} (h : i ≤ j), (A i).IsIsoEmbedding (A j) (F.map h)) :
    IsFamilyIso F.glueData A := by
  intro i j hne
  obtain ⟨L, hi, hj⟩ := F.directed i j
  have hcomm : F.map hj ∘ F.glueData.φ i j = F.map hi ∘ Subtype.val :=
    funext fun x => ((F.rel_iff hi hj _ _).1 (F.rel_φ x)).symm
  have hbφ : ((A i).restrictOpens (F.glueData.U i j)).IsIsoEmbedding (A L)
      (F.map hj ∘ F.glueData.φ i j) := by
    rw [hcomm]
    exact ((A i).isIsoEmbedding_restrictOpens_val _).comp (hA hi)
  exact (hA hj).of_comp hbφ (F.glueData.isOpenEmbedding_φ i j)

end Structure

end System

end DirGlue


/-! ## 2. (i)–(ii) The union of a chain of extensions -/

namespace SingularChartStructure

namespace ExtensionFor

section Chain

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
  (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
    (D : Causal.Causality N), P N B D → extensionTargets N B D)
  {c : Set (ExtensionFor P A C S)} (hc : IsChain (· ≤ ·) c)

/-- **The morphism `j_αβ`** of a chain, for `α ≤ β` (unique, `chainMor_eq`). -/
def chainMor {α β : c} (h : α ≤ β) : α.1.N → β.1.N :=
  Classical.choose h

theorem chainMor_spec {α β : c} (h : α ≤ β) : Mor α.1 β.1 (chainMor h) :=
  Classical.choose_spec h

include hP in
/-- **`j_αβ` is the only morphism `α → β`** (`mor_unique`). -/
theorem chainMor_eq {α β : c} (h : α ≤ β) {j : α.1.N → β.1.N} (hj : Mor α.1 β.1 j) :
    chainMor h = j :=
  mor_unique hP (chainMor_spec h) hj

include hP in
theorem chainMor_self {α : c} (h : α ≤ α) (x : α.1.N) : chainMor h x = x :=
  congrFun (chainMor_eq hP h (morphismsCompose.isMor_id α.1)) x

include hP in
/-- **The cocycle condition** `j_αγ = j_βγ ∘ j_αβ`. -/
theorem chainMor_trans {α β γ : c} (h₁ : α ≤ β) (h₂ : β ≤ γ) (h : α ≤ γ) (x : α.1.N) :
    chainMor h x = chainMor h₂ (chainMor h₁ x) :=
  congrFun (chainMor_eq hP h
    (morphismsCompose.isMor_comp (chainMor_spec h₁) (chainMor_spec h₂))) x

include hc in
theorem chain_directed (α β : c) : ∃ γ : c, α ≤ γ ∧ β ≤ γ := by
  rcases hc.total α.2 β.2 with h | h
  · exact ⟨β, h, le_rfl⟩
  · exact ⟨α, le_rfl, h⟩

/-- **The directed system of a chain**: the morphisms `j_αβ`, unique, hence coherent. -/
def chainSystem : DirGlue.System c fun α => α.1.N where
  map h := chainMor h
  isOpenEmbedding_map h := (chainMor_spec h).1.1.isOpenEmbedding
  map_self h x := chainMor_self hP h x
  map_trans h₁ h₂ h x := chainMor_trans hP h₁ h₂ h x
  directed := chain_directed hc

/-- **The gluing data of the union of the chain** (`ofSeq` with `ℕ` replaced by the chain). -/
abbrev chainData : Causal.CBG.FamilyGlueData c fun α => α.1.N :=
  (chainSystem hP hc).glueData

/-- **The singular AdS structure of the union of the chain.** -/
def chainStructure : SingularKStructure (-1) (chainData hP hc).Glued :=
  familyGlue (fun α : c => α.1.B)
    ((chainSystem hP hc).isFamilyIso_glueData fun h => (chainMor_spec h).1.1)

/-- `ι β ∘ j_αβ = ι α`. -/
theorem chainι_comp_mor {α β : c} (h : α ≤ β) :
    (chainData hP hc).ι β ∘ chainMor h = (chainData hP hc).ι α :=
  (chainSystem hP hc).glueData_ι_comp_map h

/-- `ι β ∘ j = ι α` for every morphism `j : α → β`. -/
theorem chainι_comp_of_mor {α β : c} {j : α.1.N → β.1.N} (hj : Mor α.1 β.1 j) :
    (chainData hP hc).ι β ∘ j = (chainData hP hc).ι α := by
  rw [← chainMor_eq hP ⟨j, hj⟩ hj]
  exact chainι_comp_mor hP hc _

/-- **The embedding of `M` in the union**: `ι α ∘ α.i`, the same for every member. -/
theorem chainι_comp_i (α β : c) :
    (chainData hP hc).ι α ∘ α.1.i = (chainData hP hc).ι β ∘ β.1.i := by
  rcases hc.total α.2 β.2 with h | h
  · rw [← chainι_comp_mor hP hc (α := α) (β := β) h, Function.comp_assoc, (chainMor_spec h).2]
  · rw [← chainι_comp_mor hP hc (α := β) (β := α) h, Function.comp_assoc, (chainMor_spec h).2]

include hP in
/-- **The union of the chain is Hausdorff.** -/
theorem chainUnion_t2Space : T2Space (chainData hP hc).Glued := by
  haveI : ∀ α : c, T2Space α.1.N := fun α => (hP _ _ _ α.1.mem).1
  exact (chainSystem hP hc).t2Space_glueData

include hP in
/-- **The union of the chain is a particle structure.** -/
theorem chainStructure_isParticleStructure : (chainStructure hP hc).IsParticleStructure :=
  IsParticleStructure.familyGlue _ fun α => (hP _ _ _ α.1.mem).2.2

/-- **The Causality of the union** (forced, N28 § 1): the § 6 Causality of the glued structure. -/
def chainCausality : Causal.Causality (chainData hP hc).Glued :=
  (chainStructure hP hc).adsParticleCausality (chainStructure_isParticleStructure hP hc)

/-- **Each `ι α` is an isometric embedding** (no non-emptiness hypothesis). -/
theorem isIsometricEmbedding_chainι (α : c) :
    α.1.B.IsIsometricEmbedding (chainStructure hP hc) ((chainData hP hc).ι α) := by
  by_cases hM : Nonempty M
  · haveI : Nonempty α.1.N := ⟨α.1.i hM.some⟩
    exact isIsometricEmbedding_familyGlue_ι (A := fun α : c => α.1.B) _ α
  · haveI : IsEmpty M := not_nonempty_iff.1 hM
    have hE : ∀ β : c, IsEmpty β.1.N := fun β => by
      obtain ⟨ψ, -, -, -⟩ := β.1.isCauchy.1
      exact ⟨fun y => isEmptyElim (ψ.symm y)⟩
    haveI := hE α
    haveI : IsEmpty (chainData hP hc).Glued := ⟨fun z => by
      obtain ⟨k, x, -⟩ := (chainData hP hc).exists_ι z
      exact (hE k).elim x⟩
    refine ⟨(Homeomorph.empty : α.1.N ≃ₜ (chainData hP hc).Glued).toOpenPartialHomeomorph,
      by simp, funext fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- **`ι α ∘ α.i` is an isometric embedding** of `M` into the union. -/
theorem isIsometricEmbedding_chainι_comp_i (α : c) :
    A.IsIsometricEmbedding (chainStructure hP hc) ((chainData hP hc).ι α ∘ α.1.i) :=
  (isIsometricEmbedding_chainι hP hc α).comp α.1.isCauchy.1

/-- **The `ι α` carry the members' Causalities** (lean-causal's `IsEMorphism`). -/
theorem isEMorphism_chainι (α : c) :
    Causal.IsEMorphism α.1.D (chainCausality hP hc) ((chainData hP hc).ι α) :=
  (isIsometricEmbedding_chainι hP hc α).isEMorphism α.1.isCauchy.2.2.1 rfl

/-- **`ι β⁻¹(ι α (α.i(S))) = β.i(S)`.** -/
theorem preimage_chainι_image (α β : c) :
    (chainData hP hc).ι β ⁻¹' ((chainData hP hc).ι α ∘ α.1.i '' S) = β.1.i '' S := by
  rw [chainι_comp_i hP hc α β, image_comp,
    preimage_image_eq _ ((chainData hP hc).injective_ι β)]

/-! ## 3. (iii) The relations of the union, its Causality, and the Cauchy surface -/

/-- The chains of the union inside `ι α (N α)` are those of `α`. -/
theorem chainStructure_range_iff {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant (-1) R) (α : c)
    (x y : α.1.N) :
    TransGen (CurveJoin ((chainStructure hP hc).IsCurve R) (range ((chainData hP hc).ι α)))
        ((chainData hP hc).ι α x) ((chainData hP hc).ι α y) ↔
      TransGen (CurveJoin (α.1.B.IsCurve R) univ) x y :=
  transGen_curveJoin_range_ι_iff (A := fun α : c => α.1.B) _ hR α x y

/-- A chain of curves of the union lies inside one `ι α (N α)`. -/
theorem chainStructure_exists_range {R : KAmb 2 → KAmb 2 → Prop} {z w : (chainData hP hc).Glued}
    (h : TransGen (CurveJoin ((chainStructure hP hc).IsCurve R) univ) z w) :
    ∃ α : c, TransGen (CurveJoin ((chainStructure hP hc).IsCurve R)
      (range ((chainData hP hc).ι α))) z w := by
  obtain ⟨U, ⟨α, rfl⟩, hU⟩ := transGen_curveJoin_exists_of_directedOn (fun γ hγ => hγ.1)
    (chainSystem hP hc).directedOn_range_glueData_O (chainSystem hP hc).sSup_range_glueData_O h
  exact ⟨α, hU⟩

/-- The relations of the union, as chains of curves. -/
theorem chainStructure_top_iff {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant (-1) R)
    {z w : (chainData hP hc).Glued} :
    TransGen (CurveJoin ((chainStructure hP hc).IsCurve R) univ) z w ↔ ∃ α : c, ∃ x y : α.1.N,
      (chainData hP hc).ι α x = z ∧ (chainData hP hc).ι α y = w ∧
        TransGen (CurveJoin (α.1.B.IsCurve R) univ) x y := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := chainStructure_exists_range hP hc h
    obtain ⟨x, rfl⟩ := transGen_curveJoin_mem_left hα
    obtain ⟨y, rfl⟩ := transGen_curveJoin_mem_right hα
    exact ⟨α, x, y, rfl, rfl, (chainStructure_range_iff hP hc hR α x y).1 hα⟩
  · rintro ⟨α, x, y, rfl, rfl, h⟩
    exact ((chainStructure_range_iff hP hc hR α x y).2 h).mono fun _ _ h' =>
      h'.mono_set (subset_univ _)

/-- Two chains of curves of the union, one each way, lie in one member. -/
theorem chainStructure_top_iff₂ {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant (-1) R)
    {z w : (chainData hP hc).Glued}
    (h₁ : TransGen (CurveJoin ((chainStructure hP hc).IsCurve R) univ) z w)
    (h₂ : TransGen (CurveJoin ((chainStructure hP hc).IsCurve R) univ) w z) :
    ∃ α : c, ∃ x y : α.1.N, (chainData hP hc).ι α x = z ∧ (chainData hP hc).ι α y = w ∧
      TransGen (CurveJoin (α.1.B.IsCurve R) univ) x y ∧
        TransGen (CurveJoin (α.1.B.IsCurve R) univ) y x := by
  obtain ⟨α, hα⟩ := chainStructure_exists_range hP hc h₁
  obtain ⟨β, hβ⟩ := chainStructure_exists_range hP hc h₂
  obtain ⟨γ, hαγ, hβγ⟩ := chain_directed hc α β
  have hmono := (chainSystem hP hc).glueData_O_mono
  have hα' := hα.mono fun _ _ h' => h'.mono_set (hmono hαγ)
  have hβ' := hβ.mono fun _ _ h' => h'.mono_set (hmono hβγ)
  obtain ⟨x, rfl⟩ := transGen_curveJoin_mem_left hα'
  obtain ⟨y, rfl⟩ := transGen_curveJoin_mem_right hα'
  exact ⟨γ, x, y, rfl, rfl, (chainStructure_range_iff hP hc hR _ x y).1 hα',
    (chainStructure_range_iff hP hc hR _ y x).1 hβ'⟩

/-- **The union's `≤_⊤` is the directed union of the members' `≤_⊤`** carried by `ι α`. -/
theorem chainStructure_le_top_iff {z w : (chainData hP hc).Glued} :
    (chainStructure hP hc).precausality.le ⊤ z w ↔ ∃ α : c, ∃ x y : α.1.N,
      (chainData hP hc).ι α x = z ∧ (chainData hP hc).ι α y = w ∧
        α.1.B.precausality.le ⊤ x y := by
  rw [precausality_le_iff, TopologicalSpace.Opens.coe_top]
  simp only [precausality_le_iff, TopologicalSpace.Opens.coe_top]
  exact chainStructure_top_iff hP hc (isKInvariant_kle (-1))

/-- **The union's `≪_⊤` is the directed union of the members' `≪_⊤`.** -/
theorem chainStructure_lt_top_iff {z w : (chainData hP hc).Glued} :
    (chainStructure hP hc).precausality.lt ⊤ z w ↔ ∃ α : c, ∃ x y : α.1.N,
      (chainData hP hc).ι α x = z ∧ (chainData hP hc).ι α y = w ∧
        α.1.B.precausality.lt ⊤ x y := by
  rw [precausality_lt_iff, TopologicalSpace.Opens.coe_top]
  simp only [precausality_lt_iff, TopologicalSpace.Opens.coe_top]
  exact chainStructure_top_iff hP hc (isKInvariant_klt (-1))

/-- **The union is causal if every member is.** -/
theorem chainCausality_isCausal (hcaus : ∀ α ∈ c, α.D.IsCausal) :
    (chainCausality hP hc).IsCausal := by
  intro z w h₁ h₂
  obtain ⟨α, x, y, rfl, rfl, hxy, hyx⟩ := chainStructure_top_iff₂ hP hc (isKInvariant_kle (-1))
    (le_iff_of_toPrecausality (C := chainCausality hP hc) rfl ⊤ z w |>.1 h₁)
    (le_iff_of_toPrecausality (C := chainCausality hP hc) rfl ⊤ w z |>.1 h₂)
  have hC := α.1.isCauchy.2.2.1
  rw [hcaus α.1 α.2 ((le_iff_of_toPrecausality hC ⊤ x y).2 hxy)
    ((le_iff_of_toPrecausality hC ⊤ y x).2 hyx)]

/-- **`i(S)` is acausal for the union's Causality.** -/
theorem chainCausality_isAcausal_image (α₀ : c) :
    (chainCausality hP hc).IsAcausal ((chainData hP hc).ι α₀ ∘ α₀.1.i '' S) := by
  intro a ha b hb hab
  obtain ⟨α, x, y, rfl, rfl, hxy⟩ := (chainStructure_le_top_iff hP hc).1 hab
  have hx : x ∈ α.1.i '' S := by rw [← preimage_chainι_image hP hc α₀ α]; exact ha
  have hy : y ∈ α.1.i '' S := by rw [← preimage_chainι_image hP hc α₀ α]; exact hb
  have hC := α.1.isCauchy.2.2.1
  rw [α.1.isCauchy.2.2.2.2.2.1 x hx y hy (by rw [hC]; exact hxy)]

/-- **`i(S)` is achronal for the union's Causality.** -/
theorem chainCausality_isAchronal_image (α₀ : c) :
    (chainCausality hP hc).IsAchronal ((chainData hP hc).ι α₀ ∘ α₀.1.i '' S) := by
  intro a ha b hb hab
  obtain ⟨α, x, y, rfl, rfl, hxy⟩ := (chainStructure_lt_top_iff hP hc).1 hab
  have hx : x ∈ α.1.i '' S := by rw [← preimage_chainι_image hP hc α₀ α]; exact ha
  have hy : y ∈ α.1.i '' S := by rw [← preimage_chainι_image hP hc α₀ α]; exact hb
  have hC := α.1.isCauchy.2.2.1
  exact α.1.isCauchy.2.2.2.2.2.2.1 x hx y hy (by rw [hC]; exact hxy)

/-- **`i(S)` is acausal for FutPast's causal curves of the union.** -/
theorem chainStructure_isAcausal_image (α₀ : c) :
    (chainStructure hP hc).IsAcausal ((chainData hP hc).ι α₀ ∘ α₀.1.i '' S) := by
  intro γ hγ _ h0 h1 hnt
  obtain ⟨U, ⟨α, rfl⟩, hγU⟩ := exists_mem_forall_of_directedOn hγ.1
    (chainSystem hP hc).directedOn_range_glueData_O (chainSystem hP hc).sSup_range_glueData_O
  obtain ⟨δ, hδ, hδγ⟩ := isCurve_familyGlue_pullback (A := fun α : c => α.1.B) _
    (isKInvariant_kle (-1)) α hγ hγU
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd0 : δ 0 ∈ α.1.i '' S := by
    rw [← preimage_chainι_image hP hc α₀ α, mem_preimage]
    show (chainData hP hc).ι α (δ 0) ∈ _
    rw [hδγ 0 i0]; exact h0
  have hd1 : δ 1 ∈ α.1.i '' S := by
    rw [← preimage_chainι_image hP hc α₀ α, mem_preimage]
    show (chainData hP hc).ι α (δ 1) ∈ _
    rw [hδγ 1 i1]; exact h1
  refine α.1.isCauchy.2.2.2.2.1 δ hδ (fun _ _ => trivial) hd0 hd1 ?_
  obtain ⟨s, hs, hne⟩ := hnt
  exact ⟨s, hs, fun h => hne (by rw [← hδγ s hs, ← hδγ 0 i0, h])⟩

/-- **`i(S)` is a space-like surface of the union** (through `ι α₀`; closed because every
`ι α⁻¹(i(S)) = α.i(S)` is). -/
theorem chainStructure_isSpacelikeSurface_image (α₀ : c) :
    (chainStructure hP hc).IsSpacelikeSurface ((chainData hP hc).ι α₀ ∘ α₀.1.i '' S) := by
  have hcl : IsClosed ((chainData hP hc).ι α₀ ∘ α₀.1.i '' S) := by
    rw [← isOpen_compl_iff, (chainData hP hc).isOpen_iff]
    intro α
    rw [preimage_compl, preimage_chainι_image hP hc α₀ α, isOpen_compl_iff]
    exact α.1.isCauchy.2.2.2.1.1
  obtain ⟨ψ, hs, hcoe, hI⟩ := isIsometricEmbedding_chainι hP hc α₀
  have himg : ψ '' (α₀.1.i '' S) = (chainData hP hc).ι α₀ ∘ α₀.1.i '' S := by
    rw [hcoe, ← image_comp]
  have := hI.isSpacelikeSurface_image (T := α₀.1.i '' S) (by rw [hs]; exact subset_univ _)
    α₀.1.isCauchy.2.2.2.1 (by rw [himg]; exact hcl)
  rwa [himg] at this

/-- **The member's Cauchy surface, carried through `ι α`**: `i(S)` is a Cauchy surface of the
open `range ι α` of the union. -/
theorem chainCausality_isCauchySurfaceOn_O (α₀ α : c) :
    (chainCausality hP hc).IsCauchySurfaceOn ((chainData hP hc).O α)
      ((chainData hP hc).ι α₀ ∘ α₀.1.i '' S) := by
  have h := Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff (isEMorphism_chainι hP hc α)
    ((chainData hP hc).injective_ι α).injOn le_rfl (U := (chainData hP hc).O α)
    (by show range _ = _ '' univ; rw [image_univ]) (S := α.1.i '' S) (subset_univ _)
  rw [← image_comp, chainι_comp_i hP hc α α₀] at h
  exact h.1 α.1.isCauchy.2.2.2.2.2.2.2

/-- **The union's Cauchy clause**: `i(S)` meets every inextensible causal curve of the union
exactly once, when every member is causal (`causality_isCauchySurfaceOn_sSup_of_directedOn` on the
directed opens `range ι α`, whose supremum is `⊤`). -/
theorem chainCausality_isCauchySurface (hcaus : ∀ α ∈ c, α.D.IsCausal) (α₀ : c) :
    (chainCausality hP hc).IsCauchySurface ((chainData hP hc).ι α₀ ∘ α₀.1.i '' S) := by
  haveI := chainUnion_t2Space hP hc
  have hsup := (chainSystem hP hc).sSup_range_glueData_O
  have h := causality_isCauchySurfaceOn_sSup_of_directedOn (C := chainCausality hP hc)
    (S := (chainData hP hc).ι α₀ ∘ α₀.1.i '' S) (chainSystem hP hc).directedOn_range_glueData_O
    (fun x y h₁ h₂ => by
      rw [hsup] at h₁ h₂
      exact chainCausality_isCausal hP hc hcaus h₁ h₂)
    (by rintro _ ⟨α, rfl⟩; exact chainCausality_isCauchySurfaceOn_O hP hc α₀ α)
  rw [hsup] at h
  exact h

/-- **(iii) `i(S)` is a Cauchy surface of the union**, every clause of `IsCauchySurfaceFor`. -/
theorem chainStructure_isCauchySurfaceFor (hcaus : ∀ α ∈ c, α.D.IsCausal) (α₀ : c) :
    (chainStructure hP hc).IsCauchySurfaceFor (chainCausality hP hc)
      ((chainData hP hc).ι α₀ ∘ α₀.1.i '' S) :=
  ⟨rfl, chainStructure_isSpacelikeSurface_image hP hc α₀,
    chainStructure_isAcausal_image hP hc α₀, chainCausality_isAcausal_image hP hc α₀,
    chainCausality_isAchronal_image hP hc α₀, chainCausality_isCauchySurface hP hc hcaus α₀⟩

/-- **Every `ι α` is a Cauchy embedding** of the marked member `(α, α.i(S))` into the union, and
`ι β ∘ j_αβ = ι α`. -/
theorem isCauchyEmbeddingFor_chainι (hcaus : ∀ α ∈ c, α.D.IsCausal) (α : c) :
    α.1.B.IsCauchyEmbeddingFor (chainStructure hP hc) α.1.D (chainCausality hP hc)
      ((chainData hP hc).ι α) (α.1.i '' S) := by
  refine ⟨isIsometricEmbedding_chainι hP hc α, α.1.isCauchy.2.2, ?_⟩
  rw [← image_comp]
  exact chainStructure_isCauchySurfaceFor hP hc hcaus α

/-- **`ι α ∘ α.i` is a Cauchy embedding** of `(M, S)` into the union. -/
theorem isCauchyEmbeddingFor_chainι_comp_i (hcaus : ∀ α ∈ c, α.D.IsCausal) (α : c) :
    A.IsCauchyEmbeddingFor (chainStructure hP hc) C (chainCausality hP hc)
      ((chainData hP hc).ι α ∘ α.1.i) S :=
  ⟨isIsometricEmbedding_chainι_comp_i hP hc α, α.1.isCauchy.2.1,
    chainStructure_isCauchySurfaceFor hP hc hcaus α⟩

/-! ## 4. (iv) Countable cofinality and the second countability of the union -/

include hc in
/-- **The Lindelöf argument, for any second countable space receiving the chain** by injective
maps with open ranges, compatible with the morphisms of the chain: the chain has a countable
cofinal subset. Either the countably many members picked by a countable basis are cofinal, or a
member `y` above none of them is a maximum: every `β ≥ y` has its range covered by basic opens,
each inside the range of a member `≤ y`, so the morphism `y → β` is onto, an isomorphism. -/
theorem exists_countable_cofinal_of_secondCountable {Z : Type*} [TopologicalSpace Z]
    [SecondCountableTopology Z] (g : ∀ x ∈ c, x.N → Z) (hinj : ∀ x (hx : x ∈ c), Injective (g x hx))
    (hopen : ∀ x (hx : x ∈ c), IsOpen (range (g x hx)))
    (hfac : ∀ ⦃x y⦄ (hx : x ∈ c) (hy : y ∈ c) {j : x.N → y.N}, Mor x y j → g x hx = g y hy ∘ j) :
    ∃ t ⊆ c, t.Countable ∧ ∀ x ∈ c, ∃ y ∈ t, x ≤ y := by
  classical
  have hmono : ∀ ⦃x y⦄ (hx : x ∈ c) (hy : y ∈ c), x ≤ y → range (g x hx) ⊆ range (g y hy) := by
    rintro x y hx hy ⟨j, hj⟩ _ ⟨w, rfl⟩
    exact ⟨j w, by rw [hfac hx hy hj]; rfl⟩
  set ℬ := TopologicalSpace.countableBasis Z
  have hℬ := TopologicalSpace.isBasis_countableBasis Z
  let T : Set (Set Z) := {B ∈ ℬ | ∃ x, ∃ hx : x ∈ c, B ⊆ range (g x hx)}
  have hT : ∀ B : T, ∃ x, ∃ hx : x ∈ c, (B : Set Z) ⊆ range (g x hx) := fun B => B.2.2
  choose α hα hαB using hT
  haveI : Countable T :=
    ((TopologicalSpace.countable_countableBasis Z).mono fun _ hB => hB.1).to_subtype
  by_cases hcof : ∀ x ∈ c, ∃ y ∈ range α, x ≤ y
  · refine ⟨range α, ?_, countable_range α, hcof⟩
    rintro _ ⟨B, rfl⟩
    exact hα B
  push Not at hcof
  obtain ⟨y, hy, hny⟩ := hcof
  have hmax : ∀ β ∈ c, β ≤ y := by
    intro β hβ
    rcases hc.total hβ hy with h | h
    · exact h
    obtain ⟨j, hj⟩ := h
    have hsurj : Surjective j := by
      intro w
      obtain ⟨B, hBℬ, hwB, hBsub⟩ :=
        hℬ.exists_subset_of_mem_open (mem_range_self (f := g β hβ) w) (hopen β hβ)
      let B' : T := ⟨B, hBℬ, β, hβ, hBsub⟩
      have hαy : α B' ≤ y := by
        rcases hc.total (hα B') hy with h' | h'
        · exact h'
        · exact absurd h' (hny _ ⟨B', rfl⟩)
      obtain ⟨v, hv⟩ := hmono (hα B') hy hαy (hαB B' hwB)
      refine ⟨v, hinj β hβ ?_⟩
      rw [← hv, hfac hy hβ hj]
      rfl
    obtain ⟨φ, hφ, hφI⟩ := hj.1.1.surjective_iff.1 hsurj
    exact (le_of_isIso φ hφI (by rw [hφ]; exact hj.2)).2
  exact ⟨{y}, singleton_subset_iff.2 hy, countable_singleton y,
    fun β hβ => ⟨y, mem_singleton y, hmax β hβ⟩⟩

include hP hc in
/-- **The bounded case of `ExtensionZorn`, re-derived** from the general Lindelöf argument, with
the bound's target as the second countable space. -/
theorem exists_countable_cofinal_of_bounded_of_secondCountable {Z : ExtensionFor P A C S}
    (hZ : ∀ x ∈ c, x ≤ Z) : ∃ t ⊆ c, t.Countable ∧ ∀ x ∈ c, ∃ y ∈ t, x ≤ y := by
  haveI := (hP Z.N Z.B Z.D Z.mem).2.1
  have hZ' : ∀ x ∈ c, ∃ g : x.N → Z.N, Mor x Z g := hZ
  choose g hg using hZ'
  exact exists_countable_cofinal_of_secondCountable hc g
    (fun x hx => (hg x hx).1.1.injective)
    (fun x hx => (hg x hx).1.1.isOpenEmbedding.isOpen_range)
    (fun x y hx hy j hj => mor_unique hP (hg x hx) (morphismsCompose.isMor_comp hj (hg y hy)))

/-- **(iv), « if », per chain**: a chain whose union is second countable has a countable cofinal
subset. -/
theorem exists_countable_cofinal_of_chainUnion [SecondCountableTopology (chainData hP hc).Glued] :
    ∃ t ⊆ c, t.Countable ∧ ∀ x ∈ c, ∃ y ∈ t, x ≤ y :=
  exists_countable_cofinal_of_secondCountable hc (fun x hx => (chainData hP hc).ι ⟨x, hx⟩)
    (fun _ _ => (chainData hP hc).injective_ι _)
    (fun _ _ => (chainData hP hc).isOpenEmbedding_ι _ |>.isOpen_range)
    (fun x y hx hy _ hj => (chainι_comp_of_mor hP hc (α := ⟨x, hx⟩) (β := ⟨y, hy⟩) hj).symm)

/-- **(iv), « only if », per chain**: a chain with a countable cofinal subset has a second
countable union, a countable union of the open second countable ranges `ι α (N α)`. -/
theorem chainUnion_secondCountable_of_cofinal {t : Set (ExtensionFor P A C S)} (htc : t ⊆ c)
    (ht : t.Countable) (hcof : ∀ x ∈ c, ∃ y ∈ t, x ≤ y) :
    SecondCountableTopology (chainData hP hc).Glued := by
  haveI : Countable t := ht.to_subtype
  let V : t → Set (chainData hP hc).Glued := fun a => range ((chainData hP hc).ι ⟨a.1, htc a.2⟩)
  haveI : ∀ a : t, SecondCountableTopology (V a) := fun a => by
    haveI := (hP _ _ _ a.1.mem).2.1
    exact (((chainData hP hc).isOpenEmbedding_ι ⟨a.1, htc a.2⟩).isEmbedding.toHomeomorph).symm
      |>.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := V)
    (fun a => ((chainData hP hc).isOpenEmbedding_ι _).isOpen_range) ?_
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨β, x, rfl⟩ := (chainData hP hc).exists_ι z
  obtain ⟨y, hy, hβy⟩ := hcof β.1 β.2
  exact mem_iUnion.2 ⟨⟨y, hy⟩, chainMor (α := β) (β := ⟨y, htc hy⟩) hβy x,
    congrFun (chainι_comp_mor hP hc (α := β) (β := ⟨y, htc hy⟩) hβy) x⟩

end Chain

section Cofinality

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
  (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
    (D : Causal.Causality N), P N B D → extensionTargets N B D)

/-- **(iv) `CountableCofinality` is the second countability of the union of every chain**
(κ = −1, `P ⊆ extensionTargets`). -/
theorem countableCofinality_iff_secondCountable :
    CountableCofinality P A C S ↔ ∀ (c : Set (ExtensionFor P A C S)) (hc : IsChain (· ≤ ·) c),
      SecondCountableTopology (chainData hP hc).Glued := by
  refine ⟨fun h c hc => ?_, fun h c hc => ?_⟩
  · obtain ⟨t, htc, ht, hcof⟩ := h c hc
    exact chainUnion_secondCountable_of_cofinal hP hc htc ht hcof
  · haveI := h c hc
    exact exists_countable_cofinal_of_chainUnion hP hc

/-- **The second countability of chain unions is necessary for every chain to be bounded.** -/
theorem secondCountable_of_chains_bounded
    (h : ∀ c : Set (ExtensionFor P A C S), IsChain (· ≤ ·) c → ∃ Z, ∀ x ∈ c, x ≤ Z)
    (c : Set (ExtensionFor P A C S)) (hc : IsChain (· ≤ ·) c) :
    SecondCountableTopology (chainData hP hc).Glued :=
  (countableCofinality_iff_secondCountable hP).1 (countableCofinality_of_chains_bounded hP h) c hc

end Cofinality

/-! ## 5. (v) `bbsprop:extension1` for DEC-279's class modulo the second countability of chain
unions -/

section Maximal

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {C : Causal.Causality M} {S : Set M}

/-- **`bbsprop:extension1`'s proof for DEC-279's class, modulo the second countability of the
union of every chain**: every extension `e` lies below an `e'` which is a maximal element, maximal
for the class, and inextensible. -/
theorem exists_le_maximal_causal_of_secondCountable
    (h : ∀ (c : Set (ExtensionFor causalExtensionTargets A C S)) (hc : IsChain (· ≤ ·) c),
      SecondCountableTopology (chainData causalExtensionTargets_sub hc).Glued)
    (e : ExtensionFor causalExtensionTargets A C S) :
    ∃ e', e ≤ e' ∧ IsMax e' ∧ IsMaximalFor causalExtensionTargets e'.B e'.D (e'.i '' S) ∧
      ∀ (e'' : ExtensionFor causalExtensionTargets A C S) (j : e'.N → e''.N), Mor e' e'' j →
        ∃ φ : e'.N ≃ₜ e''.N, (φ : e'.N → e''.N) = j ∧
          e'.B.IsIso e''.B φ.toOpenPartialHomeomorph :=
  exists_le_maximal_causal ((countableCofinality_iff_secondCountable causalExtensionTargets_sub).2 h) e

end Maximal

end ExtensionFor

/-- **`bbsprop:extension1`, the printed conclusion, for DEC-279's class modulo the second
countability of the union of every chain of extensions.** -/
theorem exists_maximal_cauchyEmbedding_causal_of_secondCountable {M : Type u} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
    (hM : causalExtensionTargets M A C) (hS : A.IsCauchySurfaceFor C S)
    (h : ∀ (c : Set (ExtensionFor causalExtensionTargets A C S)) (hc : IsChain (· ≤ ·) c),
      SecondCountableTopology (ExtensionFor.chainData causalExtensionTargets_sub hc).Glued) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (B : SingularKStructure (-1) N)
      (D : Causal.Causality N) (i : M → N),
      causalExtensionTargets N B D ∧ A.IsCauchyEmbeddingFor B C D i S ∧
        IsMaximalFor causalExtensionTargets B D (i '' S) :=
  exists_maximal_cauchyEmbedding_causal hM hS
    ((ExtensionFor.countableCofinality_iff_secondCountable causalExtensionTargets_sub).2 h)

end SingularChartStructure

/-! ## 6. Instances: the range of `adsStaticCausalStepSeq` -/

section Instance

open SingularChartStructure ExtensionFor

/-- **The instance chain**: the range of `adsStaticCausalStepSeq` (DEC-279's class). -/
abbrev adsStepChain : Set (ExtensionFor causalExtensionTargets adsStaticBaseStructure
    adsStaticBaseCausality adsStaticBaseSlice) :=
  range adsStaticCausalStepSeq

theorem adsStepChain_isChain : IsChain (· ≤ ·) adsStepChain :=
  adsStaticCausalStepSeq_monotone.isChain_range

/-- **Instance of `DirGlue.System`**: the directed system of the instance chain. -/
def adsStepChainSystem : DirGlue.System adsStepChain fun α => α.1.N :=
  chainSystem causalExtensionTargets_sub adsStepChain_isChain

/-- Its first member. -/
def adsStepChain₀ : adsStepChain := ⟨adsStaticCausalStepSeq 0, mem_range_self 0⟩

/-- **Its union is second countable** (the range itself is a countable cofinal subset). -/
theorem adsStepChain_secondCountable :
    SecondCountableTopology (chainData causalExtensionTargets_sub adsStepChain_isChain).Glued :=
  chainUnion_secondCountable_of_cofinal _ _ subset_rfl (countable_range _)
    fun x hx => ⟨x, hx, le_rfl⟩

/-- **Its union is Hausdorff, a particle structure and causal**, and `ι α₀ ∘ i(S)` is a Cauchy
surface of it, every clause. -/
theorem adsStepChain_union :
    T2Space (chainData causalExtensionTargets_sub adsStepChain_isChain).Glued ∧
      (chainStructure causalExtensionTargets_sub adsStepChain_isChain).IsParticleStructure ∧
      (chainCausality causalExtensionTargets_sub adsStepChain_isChain).IsCausal ∧
      (chainStructure causalExtensionTargets_sub adsStepChain_isChain).IsCauchySurfaceFor
        (chainCausality causalExtensionTargets_sub adsStepChain_isChain)
        ((chainData causalExtensionTargets_sub adsStepChain_isChain).ι adsStepChain₀ ∘
          adsStepChain₀.1.i '' adsStaticBaseSlice) :=
  ⟨chainUnion_t2Space _ _, chainStructure_isParticleStructure _ _,
    chainCausality_isCausal _ _ fun x _ => x.mem.2,
    chainStructure_isCauchySurfaceFor _ _ (fun x _ => x.mem.2) _⟩

/-- **(iv) « if » on the instance**: its countable cofinal subset, recovered from the second
countability of its union. -/
theorem adsStepChain_exists_countable_cofinal :
    ∃ t ⊆ adsStepChain, t.Countable ∧ ∀ x ∈ adsStepChain, ∃ y ∈ t, x ≤ y := by
  haveI := adsStepChain_secondCountable
  exact exists_countable_cofinal_of_chainUnion causalExtensionTargets_sub adsStepChain_isChain

/-- **The bounded case re-derived, on the instance**: `adsStaticCausalStepUnion` bounds the chain. -/
theorem adsStepChain_exists_countable_cofinal_of_bounded :
    ∃ t ⊆ adsStepChain, t.Countable ∧ ∀ x ∈ adsStepChain, ∃ y ∈ t, x ≤ y :=
  exists_countable_cofinal_of_bounded_of_secondCountable causalExtensionTargets_sub
    adsStepChain_isChain (Z := adsStaticCausalStepUnion) (by
      rintro _ ⟨n, rfl⟩
      exact adsStaticCausalStepSeq_le_union n)

/-- **An infinite instance of `DirGlue.System`**: the intervals `(-(n+1), n+1) ⊆ ℝ`, indexed by
`ℕ`, with their inclusions. -/
def intervalDirSystem : DirGlue.System ℕ fun n : ℕ => Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) where
  map h := inclusion (Ioo_subset_Ioo (neg_le_neg (by exact_mod_cast Nat.add_le_add_right h 1))
    (by exact_mod_cast Nat.add_le_add_right h 1))
  isOpenEmbedding_map _ := .inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  map_self _ _ := rfl
  map_trans _ _ _ _ := rfl
  directed m n := ⟨max m n, le_max_left m n, le_max_right m n⟩

/-- **`t2Space_glueData` on it**: the union of the intervals is Hausdorff. -/
theorem intervalDirSystem_t2Space : T2Space intervalDirSystem.glueData.Glued :=
  intervalDirSystem.t2Space_glueData

end Instance

end GX
