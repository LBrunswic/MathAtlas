import GX.BBS.SheetType
import GX.Singular.Compare

/-!
# Sectors: a closed set of a model whose faces are glued, and the particles along its edges

Target `T-gx-sector-gluing` (`roadmap/roadmap.toml`; research target, kind `research`, no ledger label), Theorem B of Chapter 5 of `lectures/particles`
(« Sectors »). 0 `sorry`, standard axioms only. No row of a paper is claimed. The examples, one wedge and two particles, are in
`GX.BBS.SectorWedges`.

`F` is a closed set of `X`, `Λ ⊆ F` closed (the edges), and the faces `P a ⊆ F` are glued to `σ a • P a ⊆ F`, `σ a ∈ G`. The glued space is the quotient of
`F` by `x ∼ σ a • x`, `x ∈ P a`.

## Main declarations

* `GX.SectorData F Λ P σ`, the conditions on the faces, for any group `G` acting on any space `X`; `GX.SectorQuot`, the glued space, and
  `GX.sectorCls`, the class map. `GX.SectorData.cls_eq_iff`: a class has one or two elements.
* **`GX.SectorData.t2Space`**: the glued space is Hausdorff and locally compact, the class map is proper, and there is a countable basis if `X` has one.
* `GX.IsSectorStr S`: the structure `S` on the glued space reads `F`: as it is at the interior points, and as `F` and `(σ a)⁻¹ F` on the two sides of `P a`.
  **`GX.SectorData.existsUnique_str`**: for a rigid `(G, X)` and if the edges are skeletal in the glued space, there is one and only one.
* `GX.Leaf.IsConeAt F Λ P σ x Δ`: near the edge point `x`, `F` is the sector of the pages `[0, 1]` of a circle `L` around a subspace `P₀`, each of them once,
  glued by the holonomy of `L`. `GX.Leaf.IsConeAlong`: this at each edge point. `GX.Leaf.exists_edge_chart`: then a neighbourhood of `[x]` is
  isomorphic to one of `(0, 0)` in the model along `P₀` over `L`. `GX.Leaf.isSkeletal_edges`: the edges are skeletal.
* **`GX.Leaf.sector_gluing`**, in `ℝ^{1,n}`, `n = 2 + m`: one and only one structure of singular flat manifold reads `F`; its singular points are exactly the
  edges; and at an edge point where `F` is a sector of `L`, the point is on a sheet of the type of `L`, and a neighbourhood is isomorphic to an open set of the
  model over `L`, so the whole link is kept. `GX.Leaf.sector_gluing_of_cone`: the first two, in every dimension and for subspaces of any dimension.
* `GX.Leaf.HasSheetType.of_isIsoEmbedding`: an open part keeps the types of its sheets, for the sheets adjoined by `GX.Adjoin.existsUnique_gx`.

## Hypothesis checklist

| target | here |
|---|---|
| finitely many faces | ⚠ weakened: a locally finite family of faces, with locally finite images (`locallyFinite`, `locallyFinite_image`) |
| `Λ`, the `P a` and the `σ a P a` two by two disjoint; the ends of a face are in `Λ` and fixed by `σ a` | ✓ `disj`, `disj_face`, `disj_edge`, `closure`, `fix` |
| at a face, `F` on one side and `(σ a)⁻¹ F` on the other one; interior elsewhere | ✓ `face`, `inner` |
| at each edge point, a sector of less than one turn, glued by the holonomy | ✓ `IsConeAt`; « less than one turn » is: `δ` injective on `[0, 1]` |
| the subspace of an edge is of codimension 2, its circle is compact with charts of the fixer | ⚠ not asked for existence, uniqueness and the singular set; asked only to speak of the type |
| « the charts of `F` » | ✓ `IsSectorStr`, which determines the structure |
| Hausdorff | ✓ proved, at the edges also; only `closure` and `fix` are used there |
| « on a sheet of link `L` » | ✓ type of `L` and isomorphism of a neighbourhood with an open set of the model over `L` |

## SCOPE (disclosed)

* **(a)** At each edge point there is one face and its image, and no other face near it. Several sectors around one edge are not treated.
* **(b)** A sector of one turn or more is not a part of `ℝ^{1,n}`, so it is not a set `F`. The models with such circles exist (`GX.Leaf.SheetDev.model`) and are
  adjoined with `GX.Adjoin.existsUnique_gx`.
* **(c)** `F` is not assumed connected, and its complement is not assumed to be a union of wedges.
* **(d)** A face is not glued to itself: `P a` and `σ a • P a` are disjoint. For an angle `π` in `ℝ^{1,n}` the two halves of the boundary hyperplane are two faces.
* **(e)** For one face and a homeomorphism in place of a group, the topology (`t2Space`) is already in `GX.BBS.AdSPhotonSpace`: `GX.AdSPhotonSpace.IsLeafGlue`,
  `GX.AdSPhotonSpace.LeafQuot`, for the spaces of bbs, § 3.7.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Pointwise

namespace GX

/-! ## 1. The quotient of a closed set by the gluing of its faces -/

/-- The image of a space with a countable basis by a proper surjective map has a countable basis. -/
theorem secondCountableTopology_of_isProperMap {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [SecondCountableTopology Y]
    {f : Y → Z} (hf : IsProperMap f) (hs : Function.Surjective f) : SecondCountableTopology Z := by
  let ℬ : Set (Set Y) := countableBasis Y
  let 𝒰 : Set (Set Z) := (fun 𝒮 : Set (Set Y) => (f '' (⋃₀ 𝒮)ᶜ)ᶜ) '' {𝒮 | 𝒮 ⊆ ℬ ∧ 𝒮.Finite}
  have hc : 𝒰.Countable := by
    refine Countable.image ?_ _
    exact (Set.countable_setOf_finite_subset (countable_countableBasis Y)).mono
      fun 𝒮 (h : 𝒮 ⊆ ℬ ∧ 𝒮.Finite) => (⟨h.2, h.1⟩ : 𝒮.Finite ∧ 𝒮 ⊆ ℬ)
  have hb : IsTopologicalBasis 𝒰 := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun z U hz hU => ?_
    · rintro _ ⟨𝒮, ⟨hS, -⟩, rfl⟩
      exact (hf.isClosedMap _ (isOpen_sUnion fun s hs => isOpen_of_mem_countableBasis (hS hs)).isClosed_compl).isOpen_compl
    · have hK : IsCompact (f ⁻¹' {z}) := (isProperMap_iff_isClosedMap_and_compact_fibers.1 hf).2.2 z
      have hcov : f ⁻¹' {z} ⊆ ⋃₀ {s ∈ ℬ | s ⊆ f ⁻¹' U} := fun y hy => by
        obtain ⟨s, hs, hys, hsU⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
          (show y ∈ f ⁻¹' U by rw [mem_preimage, show f y = z from hy]; exact hz) (hU.preimage hf.continuous)
        exact ⟨s, ⟨hs, hsU⟩, hys⟩
      obtain ⟨𝒮, hS, hSf, hKS⟩ := hK.elim_finite_subcover_image (b := {s ∈ ℬ | s ⊆ f ⁻¹' U}) (c := id)
        (fun s hs => isOpen_of_mem_countableBasis hs.1) (by rwa [sUnion_eq_biUnion] at hcov)
      refine ⟨_, ⟨𝒮, ⟨fun s hs => (hS hs).1, hSf⟩, rfl⟩, ?_, ?_⟩
      · rintro ⟨y, hy, hyz⟩; exact hy (by rw [sUnion_eq_biUnion]; exact hKS hyz)
      · intro z' hz'
        obtain ⟨y, rfl⟩ := hs z'
        by_contra hcon
        refine hz' ⟨y, ?_, rfl⟩
        rintro ⟨s, hs, hys⟩
        exact hcon ((hS hs).2 hys)
  exact hb.secondCountableTopology hc

section Sector

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {A : Type*}

/-- **The data of a gluing of faces.** `F` is a closed set of `X`, `Λ` a closed part of it, *the edges*; the *faces* `P a` and their images
`σ a • P a`, `σ a ∈ G`, are parts of `F`, all disjoint and disjoint from `Λ`; both families are locally finite. The ends of a face
are edges, and `σ a` fixes them. Near a point of `P a`, `F` is on one side and `(σ a)⁻¹ F` on the other one; off the faces and the
edges, the points of `F` are interior. -/
structure SectorData (F Λ : Set X) (P : A → Set X) (σ : A → G) : Prop where
  isClosed : IsClosed F
  isClosed_edge : IsClosed Λ
  edge_subset : Λ ⊆ F
  subset : ∀ a, P a ⊆ F
  image : ∀ a, σ a • P a ⊆ F
  disj : ∀ a b, Disjoint (P a) (σ b • P b)
  disj_face : ∀ a b, a ≠ b → Disjoint (P a) (P b) ∧ Disjoint (σ a • P a) (σ b • P b)
  disj_edge : ∀ a, Disjoint (P a) Λ ∧ Disjoint (σ a • P a) Λ
  locallyFinite : LocallyFinite P
  locallyFinite_image : LocallyFinite fun a => σ a • P a
  closure : ∀ a, _root_.closure (P a) ⊆ P a ∪ Λ
  fix : ∀ a, ∀ x ∈ _root_.closure (P a), x ∉ P a → σ a • x = x
  /-- near a point of a face, `F` is on one side and `(σ a)⁻¹ F` is on the other one -/
  face : ∀ a, ∀ x ∈ P a, ∀ᶠ y in 𝓝 x, (y ∈ F ∨ σ a • y ∈ F) ∧ (y ∈ F → σ a • y ∈ F → y ∈ P a)
  inner : ∀ x ∈ F, x ∉ Λ → (∀ a, x ∉ P a ∧ x ∉ σ a • P a) → F ∈ 𝓝 x

/-- The gluing relation on `F`: `x ∈ P a` and `y = σ a • x`. -/
def sectorRel (F : Set X) (P : A → Set X) (σ : A → G) (x y : F) : Prop := ∃ a, (x : X) ∈ P a ∧ (y : X) = σ a • (x : X)

/-- **The glued space**: the quotient of `F` by `x ∼ σ a • x`, `x ∈ P a`. -/
def SectorQuot (F : Set X) (P : A → Set X) (σ : A → G) : Type _ := Quot (sectorRel F P σ)

instance (F : Set X) (P : A → Set X) (σ : A → G) : TopologicalSpace (SectorQuot F P σ) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The class map. -/
def sectorCls (F : Set X) (P : A → Set X) (σ : A → G) (x : F) : SectorQuot F P σ := Quot.mk _ x

theorem isQuotientMap_sectorCls {F : Set X} {P : A → Set X} {σ : A → G} : IsQuotientMap (sectorCls F P σ) :=
  isQuotientMap_quot_mk

namespace SectorData

variable {F Λ : Set X} {P : A → Set X} {σ : A → G} (h : SectorData F Λ P σ)
include h

theorem image_mem {a : A} {x : X} (hx : x ∈ P a) : σ a • x ∈ F := h.image a (smul_mem_smul_set hx)

/-- **The identifications are exactly `x ∼ σ a • x`, `x ∈ P a`.** -/
theorem cls_eq_iff (x y : F) : sectorCls F P σ x = sectorCls F P σ y ↔
    x = y ∨ (∃ a, (x : X) ∈ P a ∧ (y : X) = σ a • (x : X)) ∨ ∃ a, (y : X) ∈ P a ∧ (x : X) = σ a • (y : X) := by
  have hP : ∀ x y z : F, sectorRel F P σ x y → ¬ sectorRel F P σ y z := by
    rintro x y z ⟨a, hx, hy⟩ ⟨b, hy', -⟩
    exact disjoint_left.1 (h.disj b a) hy' (hy ▸ smul_mem_smul_set hx)
  constructor
  · intro h'
    have h'' := Quot.eqvGen_exact h'
    clear h'
    induction h'' with
    | rel x y h => exact Or.inr (Or.inl h)
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    | trans x y z _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | h₁ | h₁
      · exact ih₂
      · rcases ih₂ with rfl | h₂ | h₂
        · exact Or.inr (Or.inl h₁)
        · exact absurd h₂ (hP _ _ _ h₁)
        · obtain ⟨a, ha, e⟩ := h₁
          obtain ⟨b, hb, e'⟩ := h₂
          have hab : a = b := by
            by_contra hne
            exact disjoint_left.1 (h.disj_face a b hne).2 (smul_mem_smul_set ha) (e ▸ e' ▸ smul_mem_smul_set hb)
          subst hab
          exact Or.inl (Subtype.ext (smul_left_cancel (σ a) (e.symm.trans e')))
      · rcases ih₂ with rfl | h₂ | h₂
        · exact Or.inr (Or.inr h₁)
        · obtain ⟨a, ha, e⟩ := h₁
          obtain ⟨b, hb, e'⟩ := h₂
          have hab : a = b := by
            by_contra hne
            exact disjoint_left.1 (h.disj_face a b hne).1 ha hb
          subst hab
          exact Or.inl (Subtype.ext (e.trans e'.symm))
        · exact absurd h₁ (hP _ _ _ h₂)
  · rintro (rfl | h | h)
    · rfl
    · exact Quot.sound (r := sectorRel F P σ) h
    · exact (Quot.sound (r := sectorRel F P σ) h).symm

/-- An edge point is alone in its class. -/
theorem cls_eq_iff_of_edge {x : F} (hx : (x : X) ∈ Λ) (y : F) : sectorCls F P σ x = sectorCls F P σ y ↔ x = y := by
  rw [h.cls_eq_iff]
  refine ⟨?_, Or.inl⟩
  rintro (e | ⟨a, ha, -⟩ | ⟨a, ha, e⟩)
  · exact e
  · exact absurd hx (disjoint_left.1 (h.disj_edge a).1 ha)
  · exact absurd hx (disjoint_left.1 (h.disj_edge a).2 (e ▸ smul_mem_smul_set ha))

/-- **The class map is closed**: the saturation of a closed `C` is `C ∪ ⋃ σ a (C ∩ closure (P a)) ∪ ⋃ (σ a)⁻¹ C ∩ closure (P a)`. -/
theorem isClosedMap_cls [ContinuousConstSMul G X] : IsClosedMap (sectorCls F P σ) := by
  intro C hC
  rw [← isQuotientMap_sectorCls.isClosed_preimage]
  have hC' : IsClosed ((↑) '' C : Set X) := h.isClosed.isClosedEmbedding_subtypeVal.isClosedMap C hC
  have h1 : IsClosed (⋃ a, σ a • ((↑) '' C ∩ _root_.closure (P a) : Set X)) := by
    refine LocallyFinite.isClosed_iUnion ?_ fun a => (hC'.inter isClosed_closure).smul (σ a)
    refine h.locallyFinite_image.closure.subset fun a => ?_
    show _ ⊆ _root_.closure (σ a • P a)
    rw [_root_.closure_smul]
    exact smul_set_mono inter_subset_right
  have h2 : IsClosed (⋃ a, ((σ a • ·) ⁻¹' ((↑) '' C) ∩ _root_.closure (P a) : Set X)) :=
    (h.locallyFinite.closure.subset fun a => inter_subset_right).isClosed_iUnion fun a =>
      (hC'.preimage (continuous_const_smul (σ a))).inter isClosed_closure
  convert (hC'.union (h1.union h2)).preimage (continuous_subtype_val (p := (· ∈ F))) using 1
  ext p
  constructor
  · rintro ⟨q, hq, e⟩
    rcases (h.cls_eq_iff q p).1 e with rfl | ⟨a, ha, e⟩ | ⟨a, ha, e⟩
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨a, q, ⟨⟨q, hq, rfl⟩, subset_closure ha⟩, e.symm⟩))
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨a, ⟨q, hq, e⟩, subset_closure ha⟩))
  · rintro (⟨q, hq, e⟩ | hp | hp)
    · exact ⟨q, hq, congrArg _ (Subtype.ext e)⟩
    · obtain ⟨a, _, ⟨⟨q, hq, rfl⟩, hP⟩, e⟩ := mem_iUnion.1 hp
      refine ⟨q, hq, ?_⟩
      by_cases hqP : (q : X) ∈ P a
      · exact (h.cls_eq_iff _ _).2 (Or.inr (Or.inl ⟨a, hqP, e.symm⟩))
      · exact congrArg _ (Subtype.ext ((h.fix a _ hP hqP).symm.trans e))
    · obtain ⟨a, ⟨q, hq, e⟩, hP⟩ := mem_iUnion.1 hp
      refine ⟨q, hq, ?_⟩
      by_cases hpP : (p : X) ∈ P a
      · exact (h.cls_eq_iff _ _).2 (Or.inr (Or.inr ⟨a, hpP, e⟩))
      · exact congrArg _ (Subtype.ext (e.trans (h.fix a _ hP hpP)))

/-- **The class map is proper**: it is closed and its fibres have at most two points. -/
theorem isProperMap_cls [ContinuousConstSMul G X] : IsProperMap (sectorCls F P σ) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨isQuotientMap_sectorCls.continuous, h.isClosedMap_cls, fun y => ?_⟩
  obtain ⟨p, rfl⟩ := isQuotientMap_sectorCls.surjective y
  have h1 : {q : F | ∃ a, (p : X) ∈ P a ∧ (q : X) = σ a • (p : X)}.Subsingleton := by
    rintro q ⟨a, ha, e⟩ q' ⟨b, hb, e'⟩
    have hab : a = b := by
      by_contra hne
      exact disjoint_left.1 (h.disj_face a b hne).1 ha hb
    subst hab
    exact Subtype.ext (e.trans e'.symm)
  have h2 : {q : F | ∃ a, (q : X) ∈ P a ∧ (p : X) = σ a • (q : X)}.Subsingleton := by
    rintro q ⟨a, ha, e⟩ q' ⟨b, hb, e'⟩
    have hab : a = b := by
      by_contra hne
      exact disjoint_left.1 (h.disj_face a b hne).2 (smul_mem_smul_set ha) (e ▸ e' ▸ smul_mem_smul_set hb)
    subst hab
    exact Subtype.ext (smul_left_cancel (σ a) (e.symm.trans e'))
  refine (((finite_singleton p).union (h1.finite.union h2.finite)).subset fun q hq => ?_).isCompact
  rcases (h.cls_eq_iff p q).1 (Eq.symm hq) with e | e | e
  · exact Or.inl e.symm
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)

/-- **The glued space is Hausdorff and locally compact, with a countable basis if `X` has one, and the class map is proper**, for any
group and any model: at the edges only « the ends of a face are edges, which the gluing map fixes » is used. -/
theorem t2Space [ContinuousConstSMul G X] [T2Space X] [LocallyCompactSpace X] : T2Space (SectorQuot F P σ) ∧
    LocallyCompactSpace (SectorQuot F P σ) ∧ IsProperMap (sectorCls F P σ) ∧
      (SecondCountableTopology X → SecondCountableTopology (SectorQuot F P σ)) := by
  haveI : T2Space (SectorQuot F P σ) :=
    t2Space_of_isProperMap_surjective h.isProperMap_cls isQuotientMap_sectorCls.surjective
  haveI : LocallyCompactSpace F := h.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI := weaklyLocallyCompactSpace_of_isProperMap_surjective h.isProperMap_cls
    isQuotientMap_sectorCls.surjective
  exact ⟨inferInstance, inferInstance, h.isProperMap_cls, fun _ =>
    secondCountableTopology_of_isProperMap h.isProperMap_cls isQuotientMap_sectorCls.surjective⟩

/-! ### The charts off the edges -/

end SectorData

/-- The face `P a`, or for `none` the points of `F` which are neither on an edge nor on a face. -/
def sectorPiece (F Λ : Set X) (P : A → Set X) (σ : A → G) : Option A → Set X
  | none => {x | x ∈ F ∧ x ∉ Λ ∧ ∀ a, x ∉ P a ∧ x ∉ σ a • P a}
  | some a => P a

/-- The gluing element of a piece. -/
def sectorElt (σ : A → G) : Option A → G
  | none => 1
  | some a => σ a

/-- **A parametrisation of the glued space near a point of the piece `k`**: on its domain, in `X`, the point `w` goes to the class of `w` if `w ∈ F`,
and to the class of `σ w` if `σ w ∈ F`, `σ` the gluing element; its domain meets no other piece than `k` and the interior. -/
structure IsSectorParam (F Λ : Set X) (P : A → Set X) (σ : A → G) (k : Option A) (τ : OpenPartialHomeomorph X (SectorQuot F P σ)) :
    Prop where
  cover : ∀ w ∈ τ.source, w ∈ F ∨ sectorElt σ k • w ∈ F
  both : ∀ w ∈ τ.source, w ∈ F → sectorElt σ k • w ∈ F → w ∈ sectorPiece F Λ P σ k
  mem₁ : ∀ w ∈ τ.source, w ∈ F → w ∈ sectorPiece F Λ P σ k ∨ w ∈ sectorPiece F Λ P σ none
  mem₂ : ∀ w ∈ τ.source, sectorElt σ k • w ∈ F → w ∈ sectorPiece F Λ P σ k ∨ sectorElt σ k • w ∈ sectorPiece F Λ P σ none
  eq₁ : ∀ w ∈ τ.source, ∀ hw : w ∈ F, τ w = sectorCls F P σ ⟨w, hw⟩
  eq₂ : ∀ w ∈ τ.source, ∀ hw : sectorElt σ k • w ∈ F, τ w = sectorCls F P σ ⟨sectorElt σ k • w, hw⟩

namespace SectorData

variable {F Λ : Set X} {P : A → Set X} {σ : A → G} (h : SectorData F Λ P σ)
include h

theorem piece_subset (k : Option A) : sectorPiece F Λ P σ k ⊆ F := by
  rcases k with _ | a
  · exact fun x hx => hx.1
  · exact h.subset a

theorem piece_notMem_edge {k : Option A} {x : X} (hx : x ∈ sectorPiece F Λ P σ k) : x ∉ Λ := by
  rcases k with _ | a
  · exact hx.2.1
  · exact disjoint_left.1 (h.disj_edge a).1 hx

theorem piece_image {k : Option A} {x : X} (hx : x ∈ sectorPiece F Λ P σ k) : sectorElt σ k • x ∈ F := by
  rcases k with _ | a
  · show (1 : G) • x ∈ F
    rw [one_smul]; exact hx.1
  · exact h.image_mem hx

/-- Every point of `F` off the edges is in the class of a point of a piece. -/
theorem exists_piece {x : F} (hx : (x : X) ∉ Λ) :
    ∃ k, ∃ y : F, (y : X) ∈ sectorPiece F Λ P σ k ∧ ((x : X) = y ∨ (x : X) = sectorElt σ k • (y : X)) ∧
      sectorCls F P σ y = sectorCls F P σ x := by
  by_cases h1 : ∃ a, (x : X) ∈ σ a • P a
  · obtain ⟨a, y, hy, hyx⟩ := h1
    exact ⟨some a, ⟨y, h.subset a hy⟩, hy, Or.inr hyx.symm, (h.cls_eq_iff _ _).2 (Or.inr (Or.inl ⟨a, hy, hyx.symm⟩))⟩
  · by_cases h2 : ∃ a, (x : X) ∈ P a
    · obtain ⟨a, ha⟩ := h2
      exact ⟨some a, x, ha, Or.inl rfl, rfl⟩
    · exact ⟨none, x, ⟨x.2, hx, fun a => ⟨fun h' => h2 ⟨a, h'⟩, fun h' => h1 ⟨a, h'⟩⟩⟩, Or.inl rfl, rfl⟩

/-- A point of a piece is not on the image of a face. -/
theorem piece_notMem_image {k : Option A} {x : X} (hx : x ∈ sectorPiece F Λ P σ k) (b : A) : x ∉ σ b • P b := by
  rcases k with _ | a
  · exact (hx.2.2 b).2
  · exact disjoint_left.1 (h.disj a b) hx

/-- The gluing element of a piece identifies its points. -/
theorem cls_piece {k : Option A} {x : X} (hx : x ∈ sectorPiece F Λ P σ k) (h₁ : x ∈ F) (h₂ : sectorElt σ k • x ∈ F) :
    sectorCls F P σ ⟨x, h₁⟩ = sectorCls F P σ ⟨sectorElt σ k • x, h₂⟩ := by
  rcases k with _ | a
  · exact congrArg _ (Subtype.ext (one_smul G x).symm)
  · exact (h.cls_eq_iff _ _).2 (Or.inr (Or.inl ⟨a, hx, rfl⟩))

/-- A point which is neither on a face nor on an edge is alone in its class. -/
theorem eq_of_cls_none {x y : F} (hx : (x : X) ∈ sectorPiece F Λ P σ none) (e : sectorCls F P σ x = sectorCls F P σ y) :
    x = y := by
  rcases (h.cls_eq_iff x y).1 e with e | ⟨a, ha, -⟩ | ⟨a, ha, e⟩
  · exact e
  · exact absurd ha (hx.2.2 a).1
  · exact absurd (e ▸ smul_mem_smul_set ha) (hx.2.2 a).2

/-- The class of a point of a piece. -/
theorem eq_or_of_cls_piece {k : Option A} {x y : F} (hx : (x : X) ∈ sectorPiece F Λ P σ k)
    (e : sectorCls F P σ x = sectorCls F P σ y) : (y : X) = x ∨ (y : X) = sectorElt σ k • (x : X) := by
  rcases k with _ | a
  · exact Or.inl (congrArg _ (h.eq_of_cls_none hx e).symm)
  · rcases (h.cls_eq_iff x y).1 e with e | ⟨b, hb, e⟩ | ⟨b, hb, e⟩
    · exact Or.inl (congrArg _ e.symm)
    · have hab : a = b := by
        by_contra hne
        exact disjoint_left.1 (h.disj_face a b hne).1 hx hb
      subst hab
      exact Or.inr e
    · exact absurd (e ▸ smul_mem_smul_set hb) (h.piece_notMem_image (k := some a) hx b)

theorem closure_image [ContinuousConstSMul G X] (a : A) : _root_.closure (σ a • P a) ⊆ σ a • P a ∪ Λ := by
  rw [_root_.closure_smul]
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxP : x ∈ P a
  · exact Or.inl (smul_mem_smul_set hxP)
  · refine Or.inr ?_
    show σ a • x ∈ Λ
    rw [h.fix a x hx hxP]
    exact (h.closure a hx).resolve_left hxP

/-- **Near each point of a piece the glued space is parametrised by an open set of `X`.** -/
theorem exists_param [ContinuousConstSMul G X] [T2Space X] {k : Option A} {y : X} (hy : y ∈ sectorPiece F Λ P σ k) :
    ∃ τ : OpenPartialHomeomorph X (SectorQuot F P σ), y ∈ τ.source ∧ IsSectorParam F Λ P σ k τ := by
  classical
  have hyF := h.piece_subset k hy
  have hyΛ := h.piece_notMem_edge hy
  -- the domain
  obtain ⟨O, hOo, hyO, c1, c2, c3, c4, c5⟩ : ∃ O : Set X, IsOpen O ∧ y ∈ O ∧ (∀ w ∈ O, w ∈ F ∨ sectorElt σ k • w ∈ F) ∧
      (∀ w ∈ O, w ∈ F → sectorElt σ k • w ∈ F → w ∈ sectorPiece F Λ P σ k) ∧
      (∀ w ∈ O, w ∈ F → w ∈ sectorPiece F Λ P σ k ∨ w ∈ sectorPiece F Λ P σ none) ∧
      (∀ w ∈ O, sectorElt σ k • w ∈ F → w ∈ sectorPiece F Λ P σ k ∨ sectorElt σ k • w ∈ sectorPiece F Λ P σ none) ∧
      (∀ w ∈ O, ∀ w' ∈ O, w ∈ F → w' ∉ F → w ≠ sectorElt σ k • w') := by
    have hcl : ∀ (S : Set A) (z : X), z ∉ Λ → (∀ b ∈ S, z ∉ P b) → (⋃ b : S, _root_.closure (P b))ᶜ ∈ 𝓝 z := fun S z hz hS => by
      refine ((h.locallyFinite.closure.comp_injective Subtype.val_injective).isClosed_iUnion
        fun b => isClosed_closure).isOpen_compl.mem_nhds fun hz' => ?_
      obtain ⟨b, hb⟩ := mem_iUnion.1 hz'
      exact (h.closure b hb).elim (hS b b.2) hz
    have hcl' : ∀ (S : Set A) (z : X), z ∉ Λ → (∀ b ∈ S, z ∉ σ b • P b) → (⋃ b : S, _root_.closure (σ b • P b))ᶜ ∈ 𝓝 z :=
      fun S z hz hS => by
      refine ((h.locallyFinite_image.closure.comp_injective Subtype.val_injective).isClosed_iUnion
        fun b => isClosed_closure).isOpen_compl.mem_nhds fun hz' => ?_
      obtain ⟨b, hb⟩ := mem_iUnion.1 hz'
      exact (h.closure_image b hb).elim (hS b b.2) hz
    have hn : ∀ {S : Set A} {w : X} {b : A}, w ∈ (⋃ b : S, _root_.closure (P b))ᶜ → b ∈ S → w ∉ P b := fun hw hb hwb =>
      hw (mem_iUnion.2 ⟨⟨_, hb⟩, subset_closure hwb⟩)
    have hn' : ∀ {S : Set A} {w : X} {b : A}, w ∈ (⋃ b : S, _root_.closure (σ b • P b))ᶜ → b ∈ S → w ∉ σ b • P b :=
      fun hw hb hwb => hw (mem_iUnion.2 ⟨⟨_, hb⟩, subset_closure hwb⟩)
    rcases k with _ | a
    · have hev : ∀ᶠ w in 𝓝 y, w ∈ sectorPiece F Λ P σ none := by
        filter_upwards [h.inner y hy.1 hy.2.1 hy.2.2, h.isClosed_edge.isOpen_compl.mem_nhds hyΛ,
          hcl univ y hyΛ fun b _ => (hy.2.2 b).1, hcl' univ y hyΛ fun b _ => (hy.2.2 b).2] with w h1 h2 h3 h4
        exact ⟨h1, h2, fun b => ⟨hn h3 trivial, hn' h4 trivial⟩⟩
      obtain ⟨O, hO, hOo, hyO⟩ := mem_nhds_iff.1 hev
      exact ⟨O, hOo, hyO, fun w hw => Or.inl (hO hw).1, fun w hw _ _ => hO hw, fun w hw _ => Or.inl (hO hw),
        fun w hw _ => Or.inl (hO hw), fun w _ w' hw' _ h' => absurd (hO hw').1 h'⟩
    · have hya : y ∈ P a := hy
      have hsy : σ a • y ∈ σ a • P a := smul_mem_smul_set hya
      have hsΛ : σ a • y ∉ Λ := disjoint_left.1 (h.disj_edge a).2 hsy
      have hne : y ≠ σ a • y := fun e => disjoint_left.1 (h.disj a a) hya (e ▸ hsy)
      obtain ⟨U, V, hU, hV, hyU, hyV, hUV⟩ := t2_separation hne
      have hσ : ContinuousAt (σ a • · : X → X) y := (continuous_const_smul (σ a)).continuousAt
      have hev : ∀ᶠ w in 𝓝 y, (w ∈ F ∨ σ a • w ∈ F) ∧ (w ∈ F → σ a • w ∈ F → w ∈ P a) ∧
          (w ∈ F → w ∈ P a ∨ w ∈ sectorPiece F Λ P σ none) ∧
          (σ a • w ∈ F → w ∈ P a ∨ σ a • w ∈ sectorPiece F Λ P σ none) ∧ w ∈ U ∧ σ a • w ∈ V := by
        filter_upwards [h.face a y hya, h.isClosed_edge.isOpen_compl.mem_nhds hyΛ,
          hcl {b | b ≠ a} y hyΛ fun b hb => disjoint_right.1 (h.disj_face b a hb).1 hya,
          hcl' univ y hyΛ fun b _ => disjoint_left.1 (h.disj a b) hya,
          hσ.eventually (h.isClosed_edge.isOpen_compl.mem_nhds hsΛ),
          hσ.eventually (hcl univ _ hsΛ fun b _ => disjoint_right.1 (h.disj b a) hsy),
          hσ.eventually (hcl' {b | b ≠ a} _ hsΛ fun b hb => disjoint_right.1 (h.disj_face b a hb).2 hsy),
          hU.mem_nhds hyU, hσ.eventually (hV.mem_nhds hyV)] with w h1 h2 h3 h4 h5 h6 h7 h8 h9
        refine ⟨h1.1, h1.2, fun hw => ?_, fun hw => ?_, h8, h9⟩
        · by_cases hwa : w ∈ P a
          · exact Or.inl hwa
          · refine Or.inr ⟨hw, h2, fun b => ⟨?_, hn' h4 trivial⟩⟩
            by_cases hb : b = a
            · rw [hb]; exact hwa
            · exact hn h3 hb
        · by_cases hwa : w ∈ P a
          · exact Or.inl hwa
          · refine Or.inr ⟨hw, h5, fun b => ⟨hn h6 trivial, ?_⟩⟩
            by_cases hb : b = a
            · rw [hb, smul_mem_smul_set_iff]; exact hwa
            · exact hn' h7 hb
      obtain ⟨O, hO, hOo, hyO⟩ := mem_nhds_iff.1 hev
      exact ⟨O, hOo, hyO, fun w hw => (hO hw).1, fun w hw => (hO hw).2.1, fun w hw => (hO hw).2.2.1,
        fun w hw => (hO hw).2.2.2.1, fun w hw w' hw' _ _ e =>
          disjoint_left.1 hUV (hO hw).2.2.2.2.1 (e ▸ (hO hw').2.2.2.2.2)⟩
  -- the map
  let f : X → SectorQuot F P σ := fun w => if hw : w ∈ F then sectorCls F P σ ⟨w, hw⟩ else
    if hw : sectorElt σ k • w ∈ F then sectorCls F P σ ⟨_, hw⟩ else sectorCls F P σ ⟨y, hyF⟩
  have f1 : ∀ w (hw : w ∈ F), f w = sectorCls F P σ ⟨w, hw⟩ := fun w hw => dif_pos hw
  have f2 : ∀ w ∈ O, ∀ hw : sectorElt σ k • w ∈ F, f w = sectorCls F P σ ⟨_, hw⟩ := fun w hwO hw => by
    by_cases hw1 : w ∈ F
    · rw [f1 w hw1]; exact h.cls_piece (c2 w hwO hw1 hw) hw1 hw
    · show dite _ _ _ = _
      rw [dif_neg hw1, dif_pos hw]
  -- a point of the second side only
  have hnone : ∀ w ∈ O, w ∉ F → ∃ hw : sectorElt σ k • w ∈ F, sectorElt σ k • w ∈ sectorPiece F Λ P σ none := fun w hwO hw => by
    have h1 := (c1 w hwO).resolve_left hw
    exact ⟨h1, (c4 w hwO h1).resolve_left fun h2 => hw (h.piece_subset k h2)⟩
  have hnim : ∀ w ∈ O, w ∈ F → ∀ b, w ∉ σ b • P b := fun w hwO hw b =>
    (c3 w hwO hw).elim (fun h1 => h.piece_notMem_image h1 b) fun h1 => h.piece_notMem_image h1 b
  have hinj : InjOn f O := by
    have key : ∀ w ∈ O, ∀ w' ∈ O, w ∈ F → f w = f w' → w = w' := by
      intro w hw w' hw' hwF e
      by_cases hwF' : w' ∈ F
      · rw [f1 w hwF, f1 w' hwF'] at e
        rcases (h.cls_eq_iff _ _).1 e with e | ⟨b, hb, e⟩ | ⟨b, hb, e⟩
        · exact congrArg Subtype.val e
        · exact absurd (by rw [show w' = σ b • w from e]; exact smul_mem_smul_set hb) (hnim w' hw' hwF' b)
        · exact absurd (by rw [show w = σ b • w' from e]; exact smul_mem_smul_set hb) (hnim w hw hwF b)
      · obtain ⟨h1, h2⟩ := hnone w' hw' hwF'
        rw [f1 w hwF, f2 w' hw' h1] at e
        exact absurd (congrArg Subtype.val (h.eq_of_cls_none h2 e.symm)).symm (c5 w hw w' hw' hwF hwF')
    intro w hw w' hw' e
    by_cases hwF : w ∈ F
    · exact key w hw w' hw' hwF e
    · by_cases hwF' : w' ∈ F
      · exact (key w' hw' w hw hwF' e.symm).symm
      · obtain ⟨h1, h2⟩ := hnone w hw hwF
        obtain ⟨h1', h2'⟩ := hnone w' hw' hwF'
        rw [f2 w hw h1, f2 w' hw' h1'] at e
        exact smul_left_cancel _ (congrArg Subtype.val (h.eq_of_cls_none h2 e))
  have hcont : ContinuousOn f O := by
    intro w hw
    have hsub : O ⊆ F ∩ O ∪ {w | sectorElt σ k • w ∈ F} ∩ O := fun w hw => (c1 w hw).imp (⟨·, hw⟩) (⟨·, hw⟩)
    refine ContinuousWithinAt.mono (ContinuousWithinAt.union ?_ ?_) hsub
    · by_cases hwF : w ∈ F
      · have h1 : ContinuousOn f F := by
          rw [continuousOn_iff_continuous_restrict]
          refine isQuotientMap_sectorCls.continuous.congr fun x => (f1 x x.2).symm
        exact (h1 w hwF).mono inter_subset_left
      · refine continuousWithinAt_of_notMem_closure fun h' => hwF ?_
        exact h.isClosed.closure_subset_iff.2 inter_subset_left h'
    · by_cases hwF : sectorElt σ k • w ∈ F
      · have h1 : ContinuousOn f ({w | sectorElt σ k • w ∈ F} ∩ O) := by
          rw [continuousOn_iff_continuous_restrict]
          have h2 : Continuous fun x : ({w | sectorElt σ k • w ∈ F} ∩ O : Set X) =>
              sectorCls F P σ ⟨sectorElt σ k • (x : X), x.2.1⟩ :=
            isQuotientMap_sectorCls.continuous.comp
              (((continuous_const_smul (sectorElt σ k)).comp continuous_subtype_val).subtype_mk _)
          exact h2.congr fun x => (f2 x x.2.2 x.2.1).symm
        exact h1 w ⟨hwF, hw⟩
      · refine continuousWithinAt_of_notMem_closure fun h' => hwF ?_
        exact (h.isClosed.preimage (continuous_const_smul (sectorElt σ k))).closure_subset_iff.2 inter_subset_left h'
  have hopen : ∀ O' ⊆ O, IsOpen O' → IsOpen (f '' O') := by
    intro O' hO' hO'o
    rw [← isQuotientMap_sectorCls.isOpen_preimage]
    have he : sectorCls F P σ ⁻¹' (f '' O') = Subtype.val ⁻¹' (O' ∪ {q | (sectorElt σ k)⁻¹ • q ∈ O'}) := by
      ext q
      constructor
      · rintro ⟨w, hw, e⟩
        by_cases hwF : w ∈ F
        · rw [f1 w hwF] at e
          rcases c3 w (hO' hw) hwF with h1 | h1
          · rcases h.eq_or_of_cls_piece (x := ⟨w, hwF⟩) h1 e with h2 | h2
            · exact Or.inl (by rw [h2]; exact hw)
            · exact Or.inr (by show _ • (q : X) ∈ O'; rw [h2, inv_smul_smul]; exact hw)
          · exact Or.inl (by rw [← h.eq_of_cls_none (x := ⟨w, hwF⟩) h1 e]; exact hw)
        · obtain ⟨h1, h2⟩ := hnone w (hO' hw) hwF
          rw [f2 w (hO' hw) h1] at e
          refine Or.inr ?_
          show _ • (q : X) ∈ O'
          rw [← h.eq_of_cls_none (x := ⟨_, h1⟩) h2 e, inv_smul_smul]; exact hw
      · rintro (hq | hq)
        · exact ⟨q, hq, f1 q q.2⟩
        · have h1 : sectorElt σ k • (sectorElt σ k)⁻¹ • (q : X) = q := smul_inv_smul _ _
          refine ⟨_, hq, ?_⟩
          rw [f2 _ (hO' hq) (by rw [h1]; exact q.2)]
          exact congrArg _ (Subtype.ext h1)
    rw [he]
    exact (hO'o.union (hO'o.preimage (continuous_const_smul _))).preimage continuous_subtype_val
  haveI : Nonempty X := ⟨y⟩
  let τ : OpenPartialHomeomorph X (SectorQuot F P σ) := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hinj.toPartialEquiv f O) hcont (by
      intro V hV
      obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
      have : (O.restrict f) '' (Subtype.val ⁻¹' V') = f '' (O ∩ V') := by
        rw [Set.restrict_eq, image_comp, Subtype.image_preimage_coe]
      show IsOpen ((O.restrict f) '' (Subtype.val ⁻¹' V'))
      rw [this]
      exact hopen _ inter_subset_left (hOo.inter hV')) hOo
  exact ⟨τ, hyO, c1, c2, c3, c4, fun w _ hw => f1 w hw, f2⟩

/-- The pieces are disjoint. -/
theorem piece_eq {k k' : Option A} {x : X} (hx : x ∈ sectorPiece F Λ P σ k) (hx' : x ∈ sectorPiece F Λ P σ k') : k = k' := by
  rcases k with _ | a <;> rcases k' with _ | b
  · rfl
  · exact absurd hx' (hx.2.2 b).1
  · exact absurd hx (hx'.2.2 a).1
  · by_contra hne
    exact disjoint_left.1 (h.disj_face a b fun e => hne (congrArg some e)).1 hx hx'

/-- **Two parametrisations differ by one element of `G`**, near each point of a piece. -/
theorem param_compat [ContinuousConstSMul G X] {k k₀ : Option A} {τ τ₀ : OpenPartialHomeomorph X (SectorQuot F P σ)}
    (hτ : IsSectorParam F Λ P σ k τ) (hτ₀ : IsSectorParam F Λ P σ k₀ τ₀) {y : X} (hy : y ∈ sectorPiece F Λ P σ k₀)
    (hy₀ : y ∈ τ₀.source) (hz : τ₀ y ∈ τ.target) : ∃ g : G, ∀ᶠ v in 𝓝 y, g • v ∈ τ.source ∧ τ (g • v) = τ₀ v := by
  have hyF := h.piece_subset k₀ hy
  set w := τ.symm (τ₀ y) with hw
  have hws : w ∈ τ.source := τ.map_target hz
  have hτw : τ w = sectorCls F P σ ⟨y, hyF⟩ := by rw [hw, τ.right_inv hz, hτ₀.eq₁ y hy₀ hyF]
  have hev₀ : ∀ᶠ v in 𝓝 y, v ∈ τ₀.source := τ₀.open_source.mem_nhds hy₀
  by_cases hwF : w ∈ F
  · rw [hτ.eq₁ w hws hwF] at hτw
    have hwy : w = y := by
      rcases h.eq_or_of_cls_piece (x := ⟨y, hyF⟩) hy hτw.symm with e | e
      · exact e
      · rcases k₀ with _ | a
        · exact e.trans (one_smul G y)
        · have h1 : w ∈ σ a • P a := by rw [show w = σ a • y from e]; exact smul_mem_smul_set hy
          exact ((hτ.mem₁ w hws hwF).elim (fun h2 => h.piece_notMem_image h2 a h1)
            fun h2 => h.piece_notMem_image h2 a h1).elim
    rw [hwy] at hws hwF
    refine ⟨1, ?_⟩
    have hevs : ∀ᶠ v in 𝓝 y, v ∈ τ.source := τ.open_source.mem_nhds hws
    filter_upwards [hev₀, hevs] with v h1 h2
    rw [one_smul]
    refine ⟨h2, ?_⟩
    rcases hτ.mem₁ y hws hwF with h3 | h3
    · have hk := h.piece_eq h3 hy
      subst hk
      rcases hτ.cover v h2 with h4 | h4
      · rw [hτ.eq₁ v h2 h4, hτ₀.eq₁ v h1 h4]
      · rw [hτ.eq₂ v h2 h4, hτ₀.eq₂ v h1 h4]
    · have hk := h.piece_eq h3 hy
      subst hk
      have h4 : v ∈ F := (hτ₀.cover v h1).elim id fun h5 => by rwa [show sectorElt σ none • v = v from one_smul G v] at h5
      rw [hτ.eq₁ v h2 h4, hτ₀.eq₁ v h1 h4]
  · have h1 := (hτ.cover w hws).resolve_left hwF
    have h2 := (hτ.mem₂ w hws h1).resolve_left fun h2 => hwF (h.piece_subset k h2)
    rw [hτ.eq₂ w hws h1] at hτw
    have h3 : sectorElt σ k • w = y := congrArg Subtype.val (h.eq_of_cls_none h2 hτw)
    rw [h3] at h2
    have hk := h.piece_eq h2 hy
    subst hk
    have h4 : (sectorElt σ k)⁻¹ • y = w := by rw [← h3, inv_smul_smul]
    refine ⟨(sectorElt σ k)⁻¹, ?_⟩
    have h5 : ∀ᶠ v in 𝓝 y, (sectorElt σ k)⁻¹ • v ∈ τ.source :=
      (continuous_const_smul (sectorElt σ k)⁻¹).continuousAt.eventually
        (τ.open_source.mem_nhds (by show (sectorElt σ k)⁻¹ • y ∈ τ.source; rw [h4]; exact hws))
    filter_upwards [hev₀, h5] with v h6 h7
    refine ⟨h7, ?_⟩
    have h8 : v ∈ F := (hτ₀.cover v h6).elim id fun h5 => by rwa [show sectorElt σ none • v = v from one_smul G v] at h5
    have h9 : sectorElt σ k • (sectorElt σ k)⁻¹ • v = v := smul_inv_smul _ _
    rw [hτ.eq₂ _ h7 (by rw [h9]; exact h8), hτ₀.eq₁ v h6 h8]
    exact congrArg _ (Subtype.ext h9)

/-- The image of a parametrisation contains no edge point. -/
theorem param_notMem {k : Option A} {τ : OpenPartialHomeomorph X (SectorQuot F P σ)} (hτ : IsSectorParam F Λ P σ k τ)
    {x : F} (hx : (x : X) ∈ Λ) : sectorCls F P σ x ∉ τ.target := fun hz => by
  have hws := τ.map_target hz
  have hτw := τ.right_inv hz
  set w := τ.symm (sectorCls F P σ x)
  by_cases hwF : w ∈ F
  · rw [hτ.eq₁ w hws hwF] at hτw
    have h1 := congrArg Subtype.val ((h.cls_eq_iff_of_edge hx _).1 hτw.symm)
    have h2 : w ∈ Λ := by rw [← show (x : X) = w from h1]; exact hx
    exact (hτ.mem₁ w hws hwF).elim (fun h3 => h.piece_notMem_edge h3 h2) fun h3 => h.piece_notMem_edge h3 h2
  · have h1 := (hτ.cover w hws).resolve_left hwF
    have h3 := (hτ.mem₂ w hws h1).resolve_left fun h2 => hwF (h.piece_subset k h2)
    rw [hτ.eq₂ w hws h1] at hτw
    have h4 := congrArg Subtype.val ((h.cls_eq_iff_of_edge hx _).1 hτw.symm)
    exact h.piece_notMem_edge h3 (by rw [← show (x : X) = sectorElt σ k • w from h4]; exact hx)

/-- A point of the glued space off the edges has a parametrisation around a point of a piece. -/
theorem exists_param_at [ContinuousConstSMul G X] [T2Space X] {z : SectorQuot F P σ}
    (hz : z ∉ sectorCls F P σ '' {x : F | (x : X) ∈ Λ}) : ∃ k, ∃ y ∈ sectorPiece F Λ P σ k,
      ∃ τ : OpenPartialHomeomorph X (SectorQuot F P σ), y ∈ τ.source ∧ IsSectorParam F Λ P σ k τ ∧ τ y = z := by
  obtain ⟨x, rfl⟩ := isQuotientMap_sectorCls.surjective z
  obtain ⟨k, y, hy, -, e⟩ := h.exists_piece (x := x) fun hx => hz ⟨x, hx, rfl⟩
  obtain ⟨τ, hyτ, hτ⟩ := h.exists_param hy
  exact ⟨k, y, hy, τ, hyτ, hτ, (hτ.eq₁ _ hyτ y.2).trans e⟩

/-- Two charts given by parametrisations differ by an element of `G`, near each common point. -/
theorem chart_compat [ContinuousConstSMul G X] [T2Space X] {k k' : Option A}
    {τ τ' : OpenPartialHomeomorph X (SectorQuot F P σ)} (hτ : IsSectorParam F Λ P σ k τ) (hτ' : IsSectorParam F Λ P σ k' τ')
    {z : SectorQuot F P σ} (hz : z ∈ τ.target) (hz' : z ∈ τ'.target) :
    ∃ g : G, ∀ᶠ z' in 𝓝 z, τ'.symm z' = g • τ.symm z' := by
  obtain ⟨k₀, y, hy, τ₀, hy₀, hτ₀, rfl⟩ := h.exists_param_at (z := z) (by
    rintro ⟨x, hx, rfl⟩; exact h.param_notMem hτ hx hz)
  obtain ⟨g, hg⟩ := h.param_compat hτ hτ₀ hy hy₀ hz
  obtain ⟨g', hg'⟩ := h.param_compat hτ' hτ₀ hy hy₀ hz'
  refine ⟨g' * g⁻¹, ?_⟩
  rw [← τ₀.map_nhds_eq hy₀, eventually_map]
  filter_upwards [hg, hg'] with v ⟨h1, h2⟩ ⟨h3, h4⟩
  rw [← h2, τ.left_inv h1, mul_smul, inv_smul_smul, h2, ← h4, τ'.left_inv h3]

/-- **The glued space with its edges marked**, the charts off the edges being the inverses of the parametrisations. -/
def presentation [ContinuousConstSMul G X] [T2Space X] : SingularChartStructure G X (SectorQuot F P σ) where
  sing := sectorCls F P σ '' {x : F | (x : X) ∈ Λ}
  atlas := {ψ | ∃ k τ, IsSectorParam F Λ P σ k τ ∧ ψ = τ.symm}
  compatible := by
    rintro _ ⟨k, τ, hτ, rfl⟩ _ ⟨k', τ', hτ', rfl⟩
    exact symm_trans_mem_gxGroupoid fun z hz => h.chart_compat hτ hτ' hz.1 hz.2
  support_eq := by
    ext z
    rw [mem_support]
    constructor
    · rintro ⟨_, ⟨k, τ, hτ, rfl⟩, hz⟩ ⟨x, hx, rfl⟩
      exact h.param_notMem hτ hx hz
    · intro hz
      obtain ⟨k, y, -, τ, hyτ, hτ, rfl⟩ := h.exists_param_at hz
      exact ⟨_, ⟨k, τ, hτ, rfl⟩, τ.map_source hyτ⟩

end SectorData

/-- **The structure on the glued space reads `F`**: at a point of `F` off the edges and interior to `F`, a chart reads the class of `y` as `y`;
at a point of a face `P a`, a chart reads the class of `y` as `y` on one side, and the class of `σ a • y` as `y` on the other one. -/
def IsSectorStr [ContinuousConstSMul G X] {F Λ : Set X} {P : A → Set X} {σ : A → G} (S : SingularGXStructure G X (SectorQuot F P σ)) : Prop :=
  (∀ x : F, (x : X) ∉ Λ → F ∈ 𝓝 (x : X) → ∃ ψ ∈ S.aeAtlas, sectorCls F P σ x ∈ ψ.source ∧
    ∀ᶠ y in 𝓝 x, ψ (sectorCls F P σ y) = (y : X)) ∧
  ∀ a, ∀ x : F, (x : X) ∈ P a → ∃ ψ ∈ S.aeAtlas, sectorCls F P σ x ∈ ψ.source ∧
    ∀ᶠ y in 𝓝 (x : X), (∀ h : y ∈ F, ψ (sectorCls F P σ ⟨y, h⟩) = y) ∧ ∀ h : σ a • y ∈ F, ψ (sectorCls F P σ ⟨σ a • y, h⟩) = y

namespace SectorData

variable {F Λ : Set X} {P : A → Set X} {σ : A → G} (h : SectorData F Λ P σ) [ContinuousConstSMul G X]
  [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X]

omit h [T2Space X] in
/-- A chart of a maximal atlas followed by an element of `G` is a chart. -/
theorem smul_mem_aeAtlas {M : Type*} [TopologicalSpace M] (S : SingularGXStructure G X M) {ψ : OpenPartialHomeomorph M X}
    (hψ : ψ ∈ S.aeAtlas) (g : G) : ψ.transHomeomorph (Homeomorph.smul g) ∈ S.aeAtlas := by
  refine S.isMaximalAEAtlas_aeAtlas.mem_of_compatible fun c hc z hz => ?_
  obtain ⟨a, ha⟩ := S.isMaximalAEAtlas_aeAtlas.1.1.eventually_smul_eq hψ hc hz.1 hz.2
  refine ⟨a * g⁻¹, ha.mono fun z hz => ?_⟩
  show c z = (a * g⁻¹) • g • ψ z
  rw [hz, mul_smul, inv_smul_smul]

include h in
/-- The structure generated by the charts reads `F`. -/
theorem isSectorStr (hΛ : IsSkeletal (sectorCls F P σ '' {x : F | (x : X) ∈ Λ})) :
    IsSectorStr (Λ := Λ) ((h.presentation).toSingularGXStructure hΛ) := by
  set S := (h.presentation).toSingularGXStructure hΛ
  have hsub : ∀ {k τ}, IsSectorParam F Λ P σ k τ → τ.symm ∈ S.aeAtlas := fun {k τ} hτ =>
    (SingularChartStructure.isAEAtlas (A := h.presentation) hΛ).subset_maximalAEAtlas ⟨k, τ, hτ, rfl⟩
  constructor
  · intro x hx hxF
    obtain ⟨k, y, hy, hxy, e⟩ := h.exists_piece hx
    obtain ⟨τ, hyτ, hτ⟩ := h.exists_param hy
    have hz : sectorCls F P σ x ∈ τ.target := by
      rw [← e, ← hτ.eq₁ _ hyτ y.2]; exact τ.map_source hyτ
    rcases hxy with hxy | hxy
    · refine ⟨_, hsub hτ, hz, ?_⟩
      have h1 : ∀ᶠ w : F in 𝓝 x, (w : X) ∈ τ.source :=
        continuous_subtype_val.continuousAt.eventually (τ.open_source.mem_nhds (by rw [hxy]; exact hyτ))
      filter_upwards [h1] with w hw
      rw [← hτ.eq₁ _ hw w.2]; exact τ.left_inv hw
    · refine ⟨_, smul_mem_aeAtlas S (hsub hτ) (sectorElt σ k), hz, ?_⟩
      have h0 : (sectorElt σ k)⁻¹ • (x : X) = y := by rw [hxy, inv_smul_smul]
      have h1 : ∀ᶠ w : F in 𝓝 x, (sectorElt σ k)⁻¹ • (w : X) ∈ τ.source :=
        ((continuous_const_smul (sectorElt σ k)⁻¹).comp continuous_subtype_val).continuousAt.eventually
          (τ.open_source.mem_nhds (by show (sectorElt σ k)⁻¹ • (x : X) ∈ τ.source; rw [h0]; exact hyτ))
      filter_upwards [h1] with w hw
      have h2 : sectorElt σ k • (sectorElt σ k)⁻¹ • (w : X) = w := smul_inv_smul _ _
      have h3 : τ ((sectorElt σ k)⁻¹ • (w : X)) = sectorCls F P σ w := by
        rw [hτ.eq₂ _ hw (by rw [h2]; exact w.2)]; exact congrArg _ (Subtype.ext h2)
      show sectorElt σ k • τ.symm (sectorCls F P σ w) = w
      rw [← h3, τ.left_inv hw, h2]
  · intro a x hx
    obtain ⟨τ, hxτ, hτ⟩ := h.exists_param (k := some a) hx
    refine ⟨_, hsub hτ, by rw [← hτ.eq₁ _ hxτ x.2]; exact τ.map_source hxτ, ?_⟩
    filter_upwards [τ.open_source.mem_nhds hxτ] with w hw
    exact ⟨fun hwF => by rw [← hτ.eq₁ _ hw hwF]; exact τ.left_inv hw,
      fun hwF => (congrArg τ.symm (hτ.eq₂ _ hw hwF)).symm.trans (τ.left_inv hw)⟩

include h in
/-- A structure which reads `F` contains the inverses of the parametrisations. -/
theorem param_mem {S : SingularGXStructure G X (SectorQuot F P σ)} (hS : IsSectorStr (Λ := Λ) S) {k : Option A}
    {τ : OpenPartialHomeomorph X (SectorQuot F P σ)} (hτ : IsSectorParam F Λ P σ k τ) : τ.symm ∈ S.aeAtlas := by
  refine S.isMaximalAEAtlas_aeAtlas.mem_of_compatible fun c hc z hz => ?_
  obtain ⟨k₀, y, hy, τ₀, hy₀, hτ₀, rfl⟩ := h.exists_param_at (z := z) (by
    rintro ⟨x, hx, rfl⟩; exact h.param_notMem hτ hx hz.1)
  have hyF := h.piece_subset k₀ hy
  -- a chart of `S` which reads `τ₀ v` as `v`
  obtain ⟨ψ, hψ, hyψ, hev⟩ : ∃ ψ ∈ S.aeAtlas, τ₀ y ∈ ψ.source ∧ ∀ᶠ v in 𝓝 y, ψ (τ₀ v) = v := by
    rw [hτ₀.eq₁ y hy₀ hyF]
    rcases k₀ with _ | a
    · obtain ⟨ψ, hψ, h1, h2⟩ := hS.1 ⟨y, hyF⟩ hy.2.1 (h.inner y hy.1 hy.2.1 hy.2.2)
      refine ⟨ψ, hψ, h1, ?_⟩
      rw [nhds_subtype_eq_comap, eventually_comap] at h2
      filter_upwards [h2, h.inner y hy.1 hy.2.1 hy.2.2, τ₀.open_source.mem_nhds hy₀] with v h3 h4 h5
      rw [hτ₀.eq₁ v h5 h4]; exact h3 ⟨v, h4⟩ rfl
    · obtain ⟨ψ, hψ, h1, h2⟩ := hS.2 a ⟨y, hyF⟩ hy
      refine ⟨ψ, hψ, h1, ?_⟩
      filter_upwards [h2, τ₀.open_source.mem_nhds hy₀] with v h3 h5
      rcases hτ₀.cover v h5 with h4 | h4
      · rw [hτ₀.eq₁ v h5 h4]; exact h3.1 h4
      · rw [hτ₀.eq₂ v h5 h4]; exact h3.2 h4
  obtain ⟨g, hg⟩ := h.param_compat hτ hτ₀ hy hy₀ hz.1
  obtain ⟨b, hb⟩ := S.isMaximalAEAtlas_aeAtlas.1.1.eventually_smul_eq hψ hc hyψ hz.2
  refine ⟨b * g⁻¹, ?_⟩
  rw [← τ₀.map_nhds_eq hy₀] at hb ⊢
  rw [eventually_map] at hb ⊢
  filter_upwards [hg, hev, hb] with v ⟨h1, h2⟩ h3 h4
  rw [h4, h3, ← h2, τ.left_inv h1, mul_smul, inv_smul_smul]

include h in
/-- **The structure of the glued space, any rigid `(G, X)`**: if the edges are skeletal in the glued space, one and only one structure of singular
`(G, X)`-manifold reads `F`; the points off the edges are regular. -/
theorem existsUnique_str (hΛ : IsSkeletal (sectorCls F P σ '' {x : F | (x : X) ∈ Λ})) :
    (∃! S : SingularGXStructure G X (SectorQuot F P σ), IsSectorStr (Λ := Λ) S) ∧
      ∀ S : SingularGXStructure G X (SectorQuot F P σ), IsSectorStr (Λ := Λ) S →
        S = (h.presentation).toSingularGXStructure hΛ ∧
        S.toChartStructure.sing ⊆ sectorCls F P σ '' {x : F | (x : X) ∈ Λ} := by
  have huniq : ∀ S : SingularGXStructure G X (SectorQuot F P σ), IsSectorStr (Λ := Λ) S →
      S = (h.presentation).toSingularGXStructure hΛ := fun S hS => by
    have hae := SingularChartStructure.isAEAtlas (A := h.presentation) hΛ
    refine SingularGXStructure.ext_aeAtlas ?_
    have hsub : (h.presentation).atlas ⊆ S.aeAtlas := by
      rintro _ ⟨k, τ, hτ, rfl⟩; exact h.param_mem hS hτ
    have hM := S.isMaximalAEAtlas_aeAtlas
    show S.aeAtlas = maximalAEAtlas G (h.presentation).atlas
    rw [maximalAEAtlas_eq_of_aeLe hae hM.1 (hM.1.1.isThinner_completion_of_subset hsub), hM.maximalAEAtlas_eq]
  refine ⟨⟨_, h.isSectorStr hΛ, huniq⟩, fun S hS => ⟨huniq S hS, ?_⟩⟩
  rw [huniq S hS]
  exact SingularChartStructure.sing_toSingularGXStructure_subset (A := h.presentation) hΛ

end SectorData

end Sector

namespace Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `Isom₀(ℝ^{1,d})`. -/
local notation "𝐈" => Causal.Flat.isom

open Module

/-! ## 2. A cone along an edge -/

section Cone

variable {d : ℕ} {A : Type*} {P₀ : Submodule ℝ (𝕄 d)} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P₀) L]

/-- The model along `P₀` over the circle, with its sheet marked. -/
def SheetDev.presentation (Δ : SheetDev P₀ L) : SingularChartStructure (𝐈 d) (𝕄 d) (ℂ × P₀) where
  sing := {x | x.1 = 0}
  atlas := cylCharts (leafDev P₀ Δ.u)
  compatible _ he _ he' := (isGXAtlas_cylCharts (leafDev_add_one Δ.A Δ.add_one)).symm_trans_mem he he'
  support_eq := support_cylCharts Δ.isLocalHomeomorph_leafDev

theorem SheetDev.toSingularGXStructure_presentation (Δ : SheetDev P₀ L) :
    Δ.presentation.toSingularGXStructure isSkeletal_axis = Δ.model := rfl

/-- **Near the edge point `x`, `F` is a sector of the pages of the circle `L`**: in the directions modulo `P₀`, `F` is `[δ(0), δ(1)]`, each of them once;
its first page is the face `P a`, `σ a` is the holonomy of `L`, and no other face comes near. -/
def IsConeAt (F Λ : Set (𝕄 d)) (P : A → Set (𝕄 d)) (σ : A → 𝐈 d) (x : 𝕄 d) (Δ : SheetDev P₀ L) : Prop :=
  InjOn Δ.δ (Icc 0 1) ∧ ∃ a, (∀ v, σ a • (x + v) = x + Δ.A.1.1 v) ∧
    ∀ᶠ y in 𝓝 x, (y ∈ Λ ↔ y - x ∈ P₀) ∧ (y - x ∉ P₀ → (y ∈ F ↔ ∃ θ ∈ Icc (0 : ℝ) 1, Points (Δ.δ θ) (y - x)) ∧
      (y ∈ P a ↔ Points (Δ.δ 0) (y - x))) ∧ ∀ b, b ≠ a → y ∉ P b ∧ y ∉ σ b • P b

/-- The same at every distance less than `R` from `x`, with the second face. -/
structure IsConeOn (F Λ : Set (𝕄 d)) (P : A → Set (𝕄 d)) (σ : A → 𝐈 d) (x : 𝕄 d) (Δ : SheetDev P₀ L) (a : A) (R : ℝ) : Prop where
  injOn : InjOn Δ.δ (Icc 0 1)
  hol : ∀ v, σ a • (x + v) = x + Δ.A.1.1 v
  edge : ∀ y, ‖y - x‖ < R → (y ∈ Λ ↔ y - x ∈ P₀)
  mem : ∀ y, ‖y - x‖ < R → y - x ∉ P₀ → (y ∈ F ↔ ∃ θ ∈ Icc (0 : ℝ) 1, Points (Δ.δ θ) (y - x))
  face : ∀ y, ‖y - x‖ < R → y - x ∉ P₀ → (y ∈ P a ↔ Points (Δ.δ 0) (y - x))
  face' : ∀ y, ‖y - x‖ < R → y ∈ σ a • P a → Points (Δ.δ 1) (y - x)
  other : ∀ y, ‖y - x‖ < R → ∀ b, b ≠ a → y ∉ P b ∧ y ∉ σ b • P b

theorem δ_one (Δ : SheetDev P₀ L) : Δ.δ 1 = Δ.A • Δ.δ 0 := by
  have := Δ.δ_add_one 0; rwa [zero_add] at this

theorem hol_ne_one {Δ : SheetDev P₀ L} (hi : InjOn Δ.δ (Icc 0 1)) : Δ.A ≠ 1 := fun h => by
  have h1 := δ_one Δ
  rw [h, one_smul] at h1
  exact one_ne_zero (hi ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h1)

variable {F Λ : Set (𝕄 d)} {P : A → Set (𝕄 d)} {σ : A → 𝐈 d} {x : 𝕄 d} {Δ : SheetDev P₀ L}

theorem IsConeAt.exists_isConeOn (hd : ∀ a, Disjoint (P a) Λ) (h : IsConeAt F Λ P σ x Δ) : ∃ a R, 0 < R ∧ IsConeOn F Λ P σ x Δ a R := by
  obtain ⟨hi, a, ha, hev⟩ := h
  have hx : σ a • x = x := by have := ha 0; rwa [add_zero, map_zero, add_zero] at this
  have hc : Tendsto (fun y : 𝕄 d => (σ a)⁻¹ • y) (𝓝 x) (𝓝 x) := by
    have h1 := (continuous_const_smul (σ a)⁻¹).tendsto x
    rwa [show (σ a)⁻¹ • x = x from by rw [inv_smul_eq_iff, hx]] at h1
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff.1 (hev.and (hc.eventually hev))
  simp only [dist_eq_norm] at hb
  refine ⟨a, R, hR, hi, ha, fun y hy => (hb hy).1.1, fun y hy h1 => ((hb hy).1.2.1 h1).1, fun y hy h1 => ((hb hy).1.2.1 h1).2,
    fun y hy hyP => ?_, fun y hy => (hb hy).1.2.2⟩
  obtain ⟨w, hw, rfl⟩ := hyP
  have h2 := (hb hy).2
  rw [inv_smul_smul] at h2
  have h3 : w - x ∉ P₀ := fun h' => disjoint_left.1 (hd a) hw (h2.1.2 h')
  have h4 := ((h2.2.1 h3).2.1 hw).smul Δ.A
  have h5 : σ a • w - x = Δ.A.1.1 (w - x) := by
    have := ha (w - x); rw [add_sub_cancel] at this; rw [this, add_sub_cancel_left]
  show Points _ (σ a • w - x)
  rw [h5, δ_one]; exact h4

/-- The point of parameters `(z, v)` in the cone: `x + v + |z| u(θ)`, `θ ∈ [0, 1[` the angle of `z`. -/
def conePt (x : 𝕄 d) (Δ : SheetDev P₀ L) (q : ℂ × P₀) : 𝕄 d :=
  x + ((q.2 : 𝕄 d) + ‖q.1‖ • Δ.u (Int.fract (Complex.arg q.1 / (2 * Real.pi))))

theorem fract_cylProj (y : Ioi (0 : ℝ) × ℝ × P₀) :
    Int.fract (Complex.arg (cylProj P₀ y).1 / (2 * Real.pi)) = Int.fract y.2.1 := by
  have h0 := cylProj_fst_ne_zero y
  let y' : Ioi (0 : ℝ) × ℝ × P₀ :=
    (⟨‖(cylProj P₀ y).1‖, norm_pos_iff.2 h0⟩, Complex.arg (cylProj P₀ y).1 / (2 * Real.pi), y.2.2)
  have h1 : cylProj P₀ y = cylProj P₀ y' := by
    refine Prod.ext ?_ rfl
    show (cylProj P₀ y).1 = ((‖(cylProj P₀ y).1‖ : ℝ) : ℂ) *
      Complex.exp ((2 * Real.pi * (Complex.arg (cylProj P₀ y).1 / (2 * Real.pi)) : ℝ) * Complex.I)
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨n, hn⟩ := cylProj_eq_iff.1 h1
  have h2 : Complex.arg (cylProj P₀ y).1 / (2 * Real.pi) = y.2.1 + n := congrArg (fun v => v.2.1) hn
  rw [h2, Int.fract_add_intCast]

theorem conePt_cylProj (r : Ioi (0 : ℝ)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (v : P₀) :
    conePt x Δ (cylProj P₀ (r, θ, v)) = x + leafDev P₀ Δ.u (r, θ, v) := by
  simp only [conePt, leafDev]
  rw [fract_cylProj, norm_cylProj_fst, Int.fract_eq_self.2 ⟨hθ.1, hθ.2⟩]; rfl

theorem conePt_zero (v : P₀) : conePt x Δ (0, v) = x + v := by simp [conePt]

/-- Polar coordinates with `θ ∈ [0, 1[`. -/
theorem exists_cylProj_Ico {q : ℂ × P₀} (hq : q.1 ≠ 0) :
    ∃ (r : Ioi (0 : ℝ)) (θ : ℝ) (_ : θ ∈ Ico (0 : ℝ) 1) (v : P₀), cylProj P₀ (r, θ, v) = q := by
  obtain ⟨⟨r, θ, v⟩, rfl⟩ := exists_cylProj_eq hq
  refine ⟨r, Int.fract θ, ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩, v, cylProj_eq_iff.2 ⟨⌊θ⌋, ?_⟩⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show θ = Int.fract θ + ⌊θ⌋
  exact (Int.fract_add_floor θ).symm

theorem points_add_smul {r : ℝ} (hr : 0 < r) (θ : ℝ) (v : P₀) : Points (Δ.δ θ) ((v : 𝕄 d) + r • Δ.u θ) :=
  (Δ.points θ).of_eq hr (by
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero P₀).2 v.2, zero_add])

/-- The size of the point of parameters `(r, θ, v)`, `θ ∈ [0, 1]`, is comparable with the one of `(r, v)`. -/
theorem exists_coneBound (Δ : SheetDev P₀ L) : ∃ K : ℝ, 1 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v : P₀,
    ‖(v : 𝕄 d) + r • Δ.u θ‖ ≤ K * max r ‖v‖ ∧ max r ‖v‖ ≤ K * ‖(v : 𝕄 d) + r • Δ.u θ‖ := by
  have hq : Continuous fun θ => ‖(Submodule.Quotient.mk (Δ.u θ) : 𝕄 d ⧸ P₀)‖ :=
    continuous_norm.comp (continuous_quot_mk.comp Δ.continuous_u)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn Δ.continuous_u.continuousOn
  obtain ⟨θ₀, hθ₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hq.continuousOn
  set c := ‖(Submodule.Quotient.mk (Δ.u θ₀) : 𝕄 d ⧸ P₀)‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 fun h => (Δ.points θ₀).notMem ((Submodule.Quotient.mk_eq_zero P₀).1 h)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨1 + C + c⁻¹ + C * c⁻¹, by have := inv_pos.2 hc0; nlinarith [mul_nonneg hC0 this.le], fun r hr θ hθ v => ?_⟩
  have hci := inv_pos.2 hc0
  have hCc := mul_nonneg hC0 hci.le
  have h1 : ‖r • Δ.u θ‖ ≤ C * r := by
    rw [norm_smul, Real.norm_of_nonneg hr, mul_comm]; exact mul_le_mul_of_nonneg_right (hC θ hθ) hr
  set m := max r ‖v‖ with hm
  have hm0 : 0 ≤ m := hr.trans (le_max_left _ _)
  have hrm : r ≤ m := le_max_left _ _
  have hvm : ‖v‖ ≤ m := le_max_right _ _
  set N := ‖(v : 𝕄 d) + r • Δ.u θ‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  constructor
  · have h2 : N ≤ ‖v‖ + C * r := (norm_add_le _ _).trans (add_le_add le_rfl h1)
    have h3 : C * r ≤ C * m := mul_le_mul_of_nonneg_left hrm hC0
    nlinarith [mul_nonneg hci.le hm0, mul_nonneg hCc hm0]
  · have h2 : r * c ≤ N := by
      have h3 : ‖(Submodule.Quotient.mk ((v : 𝕄 d) + r • Δ.u θ) : 𝕄 d ⧸ P₀)‖ ≤ N := Submodule.Quotient.norm_mk_le _ _
      rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero P₀).2 v.2, zero_add,
        norm_smul, Real.norm_of_nonneg hr] at h3
      exact (mul_le_mul_of_nonneg_left (hmin hθ) hr).trans h3
    have h4 : r ≤ c⁻¹ * N := by
      have := mul_le_mul_of_nonneg_left h2 hci.le
      rwa [mul_comm r c, inv_mul_cancel_left₀ hc0.ne'] at this
    have h5 : ‖v‖ ≤ N + C * r := by
      have h6 : (v : 𝕄 d) = ((v : 𝕄 d) + r • Δ.u θ) - r • Δ.u θ := (add_sub_cancel_right _ _).symm
      have h7 : ‖(v : 𝕄 d)‖ ≤ N + ‖r • Δ.u θ‖ := by conv_lhs => rw [h6]
                                                    exact norm_sub_le _ _
      exact h7.trans (add_le_add le_rfl h1)
    have h8 : C * r ≤ C * (c⁻¹ * N) := mul_le_mul_of_nonneg_left h4 hC0
    refine max_le ?_ ?_ <;> nlinarith [mul_nonneg hci.le hN0, mul_nonneg hCc hN0, mul_nonneg hC0 hN0]

/-- The unit complex number of angle `2πθ`. -/
def turn (θ : ℝ) : ℂ := Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)

theorem norm_turn (θ : ℝ) : ‖turn θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_turn : Continuous turn := by unfold turn; fun_prop

theorem cylProj_eq_turn (r : Ioi (0 : ℝ)) (θ : ℝ) (v : P₀) : cylProj P₀ (r, θ, v) = ((r : ℝ) • turn θ, v) := rfl

theorem turn_one : turn 1 = turn 0 := by simp [turn]

open Classical in
/-- **The cone over the circle, in the glued space**: `(z, v) ↦` the class of `x + v + |z| u(θ)`. -/
def coneMap (P : A → Set (𝕄 d)) (σ : A → 𝐈 d) (Δ : SheetDev P₀ L) (x : F) (q : ℂ × P₀) : SectorQuot F P σ :=
  if hq : conePt (x : 𝕄 d) Δ q ∈ F then sectorCls F P σ ⟨_, hq⟩ else sectorCls F P σ x

theorem coneMap_of_eq {x : F} {q : ℂ × P₀} {y : 𝕄 d} (hq : conePt (x : 𝕄 d) Δ q = y) (hy : y ∈ F) :
    coneMap P σ Δ x q = sectorCls F P σ ⟨y, hy⟩ := by
  subst hq; exact dif_pos hy

section On

variable {xF : F} {a : A} {R : ℝ} (h : SectorData F Λ P σ) (H : IsConeOn F Λ P σ (xF : 𝕄 d) Δ a R)
include h H

/-- The points of parameters `(r, θ, v)`, `θ ∈ [0, 1]`, are in `F`, and `coneMap` sends their parameters to their classes. -/
theorem coneMap_pt {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc (0 : ℝ) 1) (v : P₀) (hR : ‖(v : 𝕄 d) + r • Δ.u θ‖ < R)
    (hR₀ : ‖(v : 𝕄 d) + r • Δ.u 0‖ < R) :
    ∃ hm : (xF : 𝕄 d) + ((v : 𝕄 d) + r • Δ.u θ) ∈ F, coneMap P σ Δ xF (r • turn θ, v) = sectorCls F P σ ⟨_, hm⟩ := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [zero_smul, add_zero] at hR ⊢
    have h1 : (xF : 𝕄 d) + v ∈ Λ := (H.edge _ (by rw [add_sub_cancel_left]; exact hR)).2 (by rw [add_sub_cancel_left]; exact v.2)
    exact ⟨h.edge_subset h1, coneMap_of_eq (conePt_zero v) _⟩
  · have hin : ∀ θ ∈ Icc (0 : ℝ) 1, ‖(v : 𝕄 d) + r • Δ.u θ‖ < R → (xF : 𝕄 d) + ((v : 𝕄 d) + r • Δ.u θ) ∈ F := fun θ hθ hR => by
      have h1 := points_add_smul (Δ := Δ) hr θ v
      refine (H.mem _ (by rw [add_sub_cancel_left]; exact hR) (by rw [add_sub_cancel_left]; exact h1.notMem)).2 ⟨θ, hθ, ?_⟩
      rw [add_sub_cancel_left]; exact h1
    refine ⟨hin θ hθ hR, ?_⟩
    rcases hθ.2.eq_or_lt with rfl | hθ1
    · have h1 := points_add_smul (Δ := Δ) hr 0 v
      have h2 : (xF : 𝕄 d) + ((v : 𝕄 d) + r • Δ.u 0) ∈ P a :=
        (H.face _ (by rw [add_sub_cancel_left]; exact hR₀) (by rw [add_sub_cancel_left]; exact h1.notMem)).2
          (by rw [add_sub_cancel_left]; exact h1)
      have h3 : σ a • ((xF : 𝕄 d) + ((v : 𝕄 d) + r • Δ.u 0)) = (xF : 𝕄 d) + ((v : 𝕄 d) + r • Δ.u 1) := by
        have h4 := Δ.add_one 0
        rw [zero_add] at h4
        rw [H.hol, map_add, map_smul, Δ.A.2 _ v.2, h4]
      rw [turn_one]
      refine (coneMap_of_eq (conePt_cylProj ⟨r, hr⟩ ⟨le_rfl, zero_lt_one⟩ v) (h.subset a h2)).trans ?_
      exact (h.cls_eq_iff _ _).2 (Or.inr (Or.inl ⟨a, h2, h3.symm⟩))
    · exact coneMap_of_eq (conePt_cylProj ⟨r, hr⟩ ⟨hθ.1, hθ1⟩ v) _

/-- **`coneMap` is injective** on the parameters whose points are at distance less than `R` of `x`. -/
theorem coneMap_injOn {K ε : ℝ} (hK : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v : P₀,
      ‖(v : 𝕄 d) + r • Δ.u θ‖ ≤ K * max r ‖v‖) (hε : K * ε < R) (hK0 : 0 ≤ K) :
    InjOn (coneMap P σ Δ xF) (Metric.closedBall 0 ε) := by
  -- each point has polar coordinates
  have hpol : ∀ q ∈ Metric.closedBall (0 : ℂ × P₀) ε, ∃ r θ : ℝ, 0 ≤ r ∧ θ ∈ Ico (0 : ℝ) 1 ∧ q = (r • turn θ, q.2) ∧
      (∀ θ' ∈ Icc (0 : ℝ) 1, ‖(q.2 : 𝕄 d) + r • Δ.u θ'‖ < R) ∧ (r = 0 → θ = 0) := by
    intro q hq
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hq
    by_cases h0 : q.1 = 0
    · refine ⟨0, 0, le_rfl, ⟨le_rfl, zero_lt_one⟩, Prod.ext (by simp [h0]) rfl, fun θ' hθ' => ?_, fun _ => rfl⟩
      exact ((hK 0 le_rfl θ' hθ' q.2).trans (mul_le_mul_of_nonneg_left (max_le (norm_nonneg q.2 |>.trans hq.2) hq.2) hK0)).trans_lt hε
    · obtain ⟨r, θ, hθ, v, rfl⟩ := exists_cylProj_Ico h0
      refine ⟨r, θ, r.2.le, hθ, rfl, fun θ' hθ' => ?_, fun h => absurd h (ne_of_gt r.2)⟩
      have h1 : (r : ℝ) ≤ ε := by rw [← norm_cylProj_fst (r, θ, v)]; exact hq.1
      exact ((hK r r.2.le θ' hθ' v).trans (mul_le_mul_of_nonneg_left (max_le h1 hq.2) hK0)).trans_lt hε
  intro q hq q' hq' e
  obtain ⟨r, θ, hr, hθ, hqe, hqR, hr0⟩ := hpol q hq
  obtain ⟨r', θ', hr', hθ', hqe', hqR', hr0'⟩ := hpol q' hq'
  have hI : ∀ {θ : ℝ}, θ ∈ Ico (0 : ℝ) 1 → θ ∈ Icc (0 : ℝ) 1 := fun h => ⟨h.1, h.2.le⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨m1, c1⟩ := coneMap_pt h H hr (hI hθ) q.2 (hqR θ (hI hθ)) (hqR 0 h01)
  obtain ⟨m2, c2⟩ := coneMap_pt h H hr' (hI hθ') q'.2 (hqR' θ' (hI hθ')) (hqR' 0 h01)
  rw [hqe, hqe', c1, c2] at e
  -- the two points are equal
  have key : ∀ {r θ r' θ' : ℝ} {v v' : P₀}, 0 ≤ r → θ ∈ Ico (0 : ℝ) 1 → 0 ≤ r' → θ' ∈ Ico (0 : ℝ) 1 →
      (∀ θ' ∈ Icc (0 : ℝ) 1, ‖(v : 𝕄 d) + r • Δ.u θ'‖ < R) → (∀ θ ∈ Icc (0 : ℝ) 1, ‖(v' : 𝕄 d) + r' • Δ.u θ‖ < R) →
      ∀ b, (xF : 𝕄 d) + ((v : 𝕄 d) + r • Δ.u θ) ∈ P b →
        (xF : 𝕄 d) + ((v' : 𝕄 d) + r' • Δ.u θ') = σ b • ((xF : 𝕄 d) + ((v : 𝕄 d) + r • Δ.u θ)) → False := by
    intro r θ r' θ' v v' hr hθ hr' hθ' hR hR' b hb e
    have hba : b = a := by
      by_contra hne
      exact (H.other _ (by rw [add_sub_cancel_left]; exact hR θ (hI hθ)) b hne).1 hb
    subst hba
    have h1 := H.face' _ (by rw [add_sub_cancel_left]; exact hR' θ' (hI hθ')) (e ▸ smul_mem_smul_set hb)
    rw [add_sub_cancel_left] at h1
    rcases hr'.eq_or_lt with rfl | hr'
    · rw [zero_smul, add_zero] at h1; exact h1.notMem v'.2
    · exact hθ'.2.ne (H.injOn (hI hθ') h11 ((points_add_smul hr' θ' v').unique h1))
  have hpt : (q.2 : 𝕄 d) + r • Δ.u θ = (q'.2 : 𝕄 d) + r' • Δ.u θ' := by
    rcases (h.cls_eq_iff _ _).1 e with e | ⟨b, hb, e⟩ | ⟨b, hb, e⟩
    · exact add_left_cancel (congrArg Subtype.val e)
    · exact (key hr hθ hr' hθ' hqR hqR' b hb e).elim
    · exact (key hr' hθ' hr hθ hqR' hqR b hb e).elim
  -- so the parameters are equal
  have hmk : ∀ (r θ : ℝ) (v : P₀), (Submodule.Quotient.mk ((v : 𝕄 d) + r • Δ.u θ) : 𝕄 d ⧸ P₀) = r • Submodule.Quotient.mk (Δ.u θ) :=
    fun r θ v => by rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero P₀).2 v.2, zero_add]
  have hne : (Submodule.Quotient.mk (Δ.u θ) : 𝕄 d ⧸ P₀) ≠ 0 := fun h => (Δ.points θ).notMem ((Submodule.Quotient.mk_eq_zero P₀).1 h)
  have hne' : (Submodule.Quotient.mk (Δ.u θ') : 𝕄 d ⧸ P₀) ≠ 0 := fun h => (Δ.points θ').notMem ((Submodule.Quotient.mk_eq_zero P₀).1 h)
  have hm := congrArg (Submodule.Quotient.mk : 𝕄 d → 𝕄 d ⧸ P₀) hpt
  rw [hmk, hmk] at hm
  have hrθ : r = r' ∧ θ = θ' := by
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0, zero_smul] at hm
      have h1 : r' = 0 := (smul_eq_zero.1 hm.symm).resolve_right hne'
      exact ⟨h0 ▸ h1.symm, by rw [hr0 h0.symm, hr0' h1]⟩
    · have h0' : 0 < r' := lt_of_le_of_ne hr' fun h1 => by
        rw [← h1, zero_smul] at hm; exact smul_ne_zero h0.ne' hne hm
      have h1 := points_add_smul (Δ := Δ) h0 θ q.2
      rw [hpt] at h1
      have h2 := H.injOn (hI hθ) (hI hθ') (h1.unique (points_add_smul h0' θ' q'.2))
      subst h2
      exact ⟨smul_left_injective ℝ hne hm, rfl⟩
  obtain ⟨rfl, rfl⟩ := hrθ
  rw [hqe, hqe']
  exact Prod.ext rfl (Subtype.ext (add_right_cancel hpt))

/-- **`coneMap` is continuous** on the closed balls of parameters whose points are at distance less than `R` of `x`: the closed ball is a quotient of
`[0, ε] × [0, 1] × B`. -/
theorem coneMap_continuousOn {K ε : ℝ} (hK : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v : P₀,
      ‖(v : 𝕄 d) + r • Δ.u θ‖ ≤ K * max r ‖v‖) (hε : K * ε < R) (hK0 : 0 ≤ K) :
    ContinuousOn (coneMap P σ Δ xF) (Metric.closedBall 0 ε) := by
  rw [continuousOn_iff_continuous_restrict]
  let Q := Icc (0 : ℝ) ε × Icc (0 : ℝ) 1 × Metric.closedBall (0 : P₀) ε
  haveI : CompactSpace (Metric.closedBall (0 : P₀) ε) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hb : ∀ k : Q, ∀ θ ∈ Icc (0 : ℝ) 1, ‖((k.2.2 : P₀) : 𝕄 d) + (k.1 : ℝ) • Δ.u θ‖ < R := fun k θ hθ =>
    ((hK k.1 k.1.2.1 θ hθ k.2.2).trans (mul_le_mul_of_nonneg_left
      (max_le k.1.2.2 (mem_closedBall_zero_iff.1 k.2.2.2)) hK0)).trans_lt hε
  let π : Q → Metric.closedBall (0 : ℂ × P₀) ε := fun k => ⟨((k.1 : ℝ) • turn k.2.1, (k.2.2 : P₀)), by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    refine ⟨?_, mem_closedBall_zero_iff.1 k.2.2.2⟩
    show ‖(k.1 : ℝ) • turn k.2.1‖ ≤ ε
    rw [norm_smul, norm_turn, mul_one, Real.norm_of_nonneg k.1.2.1]; exact k.1.2.2⟩
  have hπ : Continuous π := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_subtype_val.comp continuous_fst).smul (continuous_turn.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd)))).prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hsurj : Function.Surjective π := by
    rintro ⟨q, hq⟩
    have hq' := hq
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hq'
    by_cases h0 : q.1 = 0
    · exact ⟨(⟨0, le_rfl, (norm_nonneg q.2).trans hq'.2⟩, ⟨0, le_rfl, zero_le_one⟩, ⟨q.2, mem_closedBall_zero_iff.2 hq'.2⟩),
        Subtype.ext (Prod.ext (by show (0 : ℝ) • _ = q.1; rw [zero_smul, h0]) rfl)⟩
    · obtain ⟨r, θ, hθ, v, rfl⟩ := exists_cylProj_Ico h0
      exact ⟨(⟨r, r.2.le, by rw [← norm_cylProj_fst (r, θ, v)]; exact hq'.1⟩, ⟨θ, hθ.1, hθ.2.le⟩,
        ⟨v, mem_closedBall_zero_iff.2 hq'.2⟩), rfl⟩
  have hquot : IsQuotientMap π := hπ.isClosedMap.isQuotientMap hπ hsurj
  rw [hquot.continuous_iff]
  have hm : ∀ k : Q, (xF : 𝕄 d) + (((k.2.2 : P₀) : 𝕄 d) + (k.1 : ℝ) • Δ.u k.2.1) ∈ F := fun k =>
    (coneMap_pt h H k.1.2.1 k.2.1.2 k.2.2 (hb k _ k.2.1.2) (hb k 0 ⟨le_rfl, zero_le_one⟩)).1
  have h1 : Continuous fun k : Q => sectorCls F P σ ⟨_, hm k⟩ := by
    refine isQuotientMap_sectorCls.continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_const.add ((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul (Δ.continuous_u.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd)))))
  refine h1.congr fun k => ?_
  exact (coneMap_pt h H k.1.2.1 k.2.1.2 k.2.2 (hb k _ k.2.1.2) (hb k 0 ⟨le_rfl, zero_le_one⟩)).2.symm

/-- **The classes of the points of `F` near `x` are in the image of `coneMap`.** -/
theorem exists_coneMap_eq {K : ℝ} (hK1 : 1 ≤ K) (hK : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v : P₀,
      ‖(v : 𝕄 d) + r • Δ.u θ‖ ≤ K * max r ‖v‖ ∧ max r ‖v‖ ≤ K * ‖(v : 𝕄 d) + r • Δ.u θ‖) {y : F}
    (hy : K * (K * ‖(y : 𝕄 d) - xF‖) < R) :
    ∃ q : ℂ × P₀, ‖q‖ ≤ K * ‖(y : 𝕄 d) - xF‖ ∧ coneMap P σ Δ xF q = sectorCls F P σ y := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hn0 := norm_nonneg ((y : 𝕄 d) - xF)
  have hyR : ‖(y : 𝕄 d) - xF‖ < R := by nlinarith [mul_nonneg hK0 hn0]
  by_cases h0 : (y : 𝕄 d) - xF ∈ P₀
  · refine ⟨(0, ⟨_, h0⟩), ?_, ?_⟩
    · rw [Prod.norm_def, norm_zero]
      refine max_le (mul_nonneg hK0 hn0) ?_
      show ‖(y : 𝕄 d) - xF‖ ≤ _
      nlinarith
    · have h1 : conePt (xF : 𝕄 d) Δ (0, ⟨_, h0⟩) = (y : 𝕄 d) := (conePt_zero _).trans (add_sub_cancel _ _)
      exact coneMap_of_eq h1 y.2
  · obtain ⟨θ, hθ, c, hc, hpt⟩ := (H.mem _ hyR h0).1 y.2
    obtain ⟨c', hc', hpt'⟩ := Δ.points θ
    have hcc : 0 < c * c'⁻¹ := mul_pos hc (inv_pos.2 hc')
    have hv : (y : 𝕄 d) - xF - (c * c'⁻¹) • Δ.u θ ∈ P₀ := by
      refine (Submodule.Quotient.mk_eq_zero P₀).1 ?_
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hpt, hpt', smul_smul, mul_assoc, inv_mul_cancel₀ hc'.ne',
        mul_one, sub_self]
    have he : ((⟨_, hv⟩ : P₀) : 𝕄 d) + (c * c'⁻¹) • Δ.u θ = (y : 𝕄 d) - xF := sub_add_cancel _ _
    have hb := hK _ hcc.le θ hθ ⟨_, hv⟩
    have hb₀ := hK _ hcc.le 0 ⟨le_rfl, zero_le_one⟩ ⟨_, hv⟩
    rw [he] at hb
    have hR₀ : ‖((⟨_, hv⟩ : P₀) : 𝕄 d) + (c * c'⁻¹) • Δ.u 0‖ < R :=
      (hb₀.1.trans (mul_le_mul_of_nonneg_left hb.2 hK0)).trans_lt hy
    obtain ⟨hm, h1⟩ := coneMap_pt h H hcc.le hθ ⟨_, hv⟩ (by rw [he]; exact hyR) hR₀
    refine ⟨((c * c'⁻¹) • turn θ, ⟨_, hv⟩), ?_, h1.trans (congrArg _ (Subtype.ext ?_))⟩
    · rw [Prod.norm_def, norm_smul, norm_turn, mul_one, Real.norm_of_nonneg hcc.le]; exact hb.2
    · show (xF : 𝕄 d) + (((⟨_, hv⟩ : P₀) : 𝕄 d) + (c * c'⁻¹) • Δ.u θ) = y
      rw [he, add_sub_cancel]

/-- **The cone over the circle is a neighbourhood of the edge point**: `coneMap` is a homeomorphism from an open set of `ℂ × P₀` onto an open set of the
glued space; its domain contains the parameters of norm less than `ε` whose points have all their representatives near `x`. -/
theorem exists_coneParam [ProperSpace (𝕄 d)] {K ε : ℝ} (hε0 : 0 < ε) (hK1 : 1 ≤ K) (hK : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ v : P₀, ‖(v : 𝕄 d) + r • Δ.u θ‖ ≤ K * max r ‖v‖ ∧ max r ‖v‖ ≤ K * ‖(v : 𝕄 d) + r • Δ.u θ‖) (hε : K * ε < R) :
    ∃ e : OpenPartialHomeomorph (ℂ × P₀) (SectorQuot F P σ), (∀ q, e q = coneMap P σ Δ xF q) ∧ e.source ⊆ Metric.ball 0 ε ∧
      ∀ q ∈ Metric.ball (0 : ℂ × P₀) ε, (∀ y : F, sectorCls F P σ y = coneMap P σ Δ xF q → ‖(y : 𝕄 d) - xF‖ < ε / (2 * K)) →
        q ∈ e.source := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  haveI := (h.t2Space).1
  haveI : ProperSpace P₀ := FiniteDimensional.proper ℝ P₀
  have hc := coneMap_continuousOn h H (fun r hr θ hθ v => (hK r hr θ hθ v).1) hε hK0.le
  have hi := coneMap_injOn h H (fun r hr θ hθ v => (hK r hr θ hθ v).1) hε hK0.le
  set Φ := coneMap P σ Δ xF with hΦ
  let U : Set F := {y | ‖(y : 𝕄 d) - xF‖ < ε / (2 * K)}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  let N : Set (SectorQuot F P σ) := (sectorCls F P σ '' Uᶜ)ᶜ
  have hN : IsOpen N := (h.isClosedMap_cls _ hU.isClosed_compl).isOpen_compl
  have hNmem : ∀ z, z ∈ N ↔ ∀ y : F, sectorCls F P σ y = z → y ∈ U := fun z =>
    ⟨fun hz y hy => by_contra fun hyU => hz ⟨y, hyU, hy⟩, fun hz ⟨y, hyU, hy⟩ => hyU (hz y hy)⟩
  have hNsub : N ⊆ Φ '' Metric.ball 0 ε := by
    intro z hz
    obtain ⟨y, rfl⟩ := isQuotientMap_sectorCls.surjective z
    have hy : ‖(y : 𝕄 d) - xF‖ < ε / (2 * K) := (hNmem _).1 hz y rfl
    have h1 : K * ‖(y : 𝕄 d) - xF‖ < ε := by
      have := mul_lt_mul_of_pos_left hy hK0
      have h2 : K * (ε / (2 * K)) = ε / 2 := by field_simp
      rw [h2] at this; linarith
    obtain ⟨q, hq, e⟩ := exists_coneMap_eq h H hK1 hK (y := y) ((mul_lt_mul_of_pos_left h1 hK0).trans hε)
    exact ⟨q, mem_ball_zero_iff.2 (hq.trans_lt h1), e⟩
  set O := Metric.ball (0 : ℂ × P₀) ε ∩ Φ ⁻¹' N with hO
  have hOo : IsOpen O := (hc.mono Metric.ball_subset_closedBall).isOpen_inter_preimage Metric.isOpen_ball hN
  have hOsub : O ⊆ Metric.closedBall 0 ε := inter_subset_left.trans Metric.ball_subset_closedBall
  have hopen : ∀ O' ⊆ O, IsOpen O' → IsOpen (Φ '' O') := by
    intro O' hO' hO'o
    have h1 : IsCompact (Metric.closedBall (0 : ℂ × P₀) ε \ O') := (isCompact_closedBall _ _).diff hO'o
    have h2 : IsClosed (Φ '' (Metric.closedBall 0 ε \ O')) := (h1.image_of_continuousOn (hc.mono sdiff_subset)).isClosed
    have h3 : Φ '' O' = N \ Φ '' (Metric.closedBall 0 ε \ O') := by
      ext z
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨(hO' hq).2, ?_⟩
        rintro ⟨q', ⟨hq', hqn⟩, e⟩
        exact hqn (hi hq' (hOsub (hO' hq)) e ▸ hq)
      · rintro ⟨hz, hz'⟩
        obtain ⟨q, hq, rfl⟩ := hNsub hz
        by_contra hcon
        exact hz' ⟨q, ⟨Metric.ball_subset_closedBall hq, fun hq' => hcon ⟨q, hq', rfl⟩⟩, rfl⟩
    rw [h3]; exact hN.sdiff h2
  let e : OpenPartialHomeomorph (ℂ × P₀) (SectorQuot F P σ) := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((hi.mono hOsub).toPartialEquiv Φ O) (hc.mono hOsub) (by
      intro V hV
      obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
      have : (O.restrict Φ) '' (Subtype.val ⁻¹' V') = Φ '' (O ∩ V') := by
        rw [Set.restrict_eq, image_comp, Subtype.image_preimage_coe]
      show IsOpen ((O.restrict Φ) '' (Subtype.val ⁻¹' V'))
      rw [this]
      exact hopen _ inter_subset_left (hOo.inter hV')) hOo
  exact ⟨e, fun _ => rfl, inter_subset_left, fun q hq hq' => ⟨hq, (hNmem _).2 hq'⟩⟩

/-- **The cone over the circle carries the structure of the model**: a homeomorphism given by `coneMap` on an open set of small parameters is an
isomorphism of the model along `P₀`, its sheet marked, onto its image in the glued space, the edges marked. -/
theorem isIso_coneMap {K ε : ℝ} (hK1 : 1 ≤ K) (hK : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ v : P₀, ‖(v : 𝕄 d) + r • Δ.u θ‖ ≤ K * max r ‖v‖) (hε : K * ε < R) {e : OpenPartialHomeomorph (ℂ × P₀) (SectorQuot F P σ)}
    (he : ∀ q, e q = coneMap P σ Δ xF q) (hs : e.source ⊆ Metric.ball 0 ε) : Δ.presentation.IsIso h.presentation e := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hb : ∀ {r : ℝ} {v : P₀}, 0 ≤ r → r < ε → ‖v‖ < ε → ∀ θ ∈ Icc (0 : ℝ) 1, ‖(v : 𝕄 d) + r • Δ.u θ‖ < R :=
    fun hr h1 h2 θ hθ => ((hK _ hr θ hθ _).trans (mul_le_mul_of_nonneg_left (max_le h1.le h2.le) hK0)).trans_lt hε
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- a point off the axis
  have hoff : ∀ (r : Ioi (0 : ℝ)) (θ : ℝ) (v : P₀), θ ∈ Ico (0 : ℝ) 1 → (r : ℝ) < ε → ‖v‖ < ε →
      (xF : 𝕄 d) + leafDev P₀ Δ.u (r, θ, v) ∈ sectorPiece F Λ P σ (if θ = 0 then some a else none) := by
    intro r θ v hθ hr hv
    have hR := hb r.2.le hr hv θ ⟨hθ.1, hθ.2.le⟩
    have hpt := points_add_smul (Δ := Δ) r.2 θ v
    have hd : (xF : 𝕄 d) + leafDev P₀ Δ.u (r, θ, v) - xF = (v : 𝕄 d) + (r : ℝ) • Δ.u θ := add_sub_cancel_left _ _
    have hR' : ‖(xF : 𝕄 d) + leafDev P₀ Δ.u (r, θ, v) - xF‖ < R := by rw [hd]; exact hR
    have hn : (xF : 𝕄 d) + leafDev P₀ Δ.u (r, θ, v) - xF ∉ P₀ := by rw [hd]; exact hpt.notMem
    have hf := H.face _ hR' hn
    rw [hd] at hf
    split_ifs with h0
    · exact hf.2 (by rw [h0] at hpt ⊢; exact hpt)
    · refine ⟨(H.mem _ hR' hn).2 ⟨θ, ⟨hθ.1, hθ.2.le⟩, by rw [hd]; exact hpt⟩, fun h' => hn ((H.edge _ hR').1 h'), fun b => ?_⟩
      by_cases hba : b = a
      · subst hba
        refine ⟨fun h' => h0 (H.injOn ⟨hθ.1, hθ.2.le⟩ h01 (hpt.unique (hf.1 h'))), fun h' => ?_⟩
        have h1 := H.face' _ hR' h'
        rw [hd] at h1
        exact hθ.2.ne (H.injOn ⟨hθ.1, hθ.2.le⟩ ⟨zero_le_one, le_rfl⟩ (hpt.unique h1))
      · exact H.other _ hR' b hba
  have hsrc : ∀ {r : Ioi (0 : ℝ)} {θ : ℝ} {v : P₀}, cylProj P₀ (r, θ, v) ∈ e.source → (r : ℝ) < ε ∧ ‖v‖ < ε := fun hq => by
    have h1 := hs hq
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, norm_cylProj_fst] at h1
    exact h1
  have hval : ∀ {r : Ioi (0 : ℝ)} {θ : ℝ} {v : P₀}, θ ∈ Icc (0 : ℝ) 1 → (r : ℝ) < ε → ‖v‖ < ε →
      ∃ hm, coneMap P σ Δ xF (cylProj P₀ (r, θ, v)) = sectorCls F P σ ⟨(xF : 𝕄 d) + leafDev P₀ Δ.u (r, θ, v), hm⟩ :=
    fun {r θ v} hθ hr hv => coneMap_pt h H r.2.le hθ v (hb r.2.le hr hv θ hθ) (hb r.2.le hr hv 0 h01)
  constructor
  · intro q hq
    by_cases h0 : q.1 = 0
    · refine iff_of_true ?_ h0
      obtain ⟨z, v⟩ := q
      have hz : z = 0 := h0
      subst hz
      have h1 := hs hq
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at h1
      have h2 := hb le_rfl ((norm_nonneg _).trans_lt h1.2) h1.2 0 h01
      rw [zero_smul, add_zero] at h2
      have h3 : (xF : 𝕄 d) + v ∈ Λ := (H.edge _ (by rw [add_sub_cancel_left]; exact h2)).2 (by rw [add_sub_cancel_left]; exact v.2)
      exact ⟨⟨_, h.edge_subset h3⟩, h3, by rw [he]; exact (coneMap_of_eq (conePt_zero v) _).symm⟩
    · refine iff_of_false ?_ h0
      obtain ⟨r, θ, hθ, v, rfl⟩ := exists_cylProj_Ico h0
      obtain ⟨hr, hv⟩ := hsrc hq
      obtain ⟨hm, h1⟩ := hval ⟨hθ.1, hθ.2.le⟩ hr hv
      rintro ⟨y, hy, e1⟩
      rw [he, h1] at e1
      have h2 := congrArg Subtype.val ((h.cls_eq_iff_of_edge hy _).1 e1)
      have h3 := h.piece_notMem_edge (hoff r θ v hθ hr hv)
      exact h3 (by rw [← show (y : 𝕄 d) = (xF : 𝕄 d) + leafDev P₀ Δ.u (r, θ, v) from h2]; exact hy)
  · rintro q hq hq0 c hc hqc _ ⟨k, τ, hτ, rfl⟩ hqτ
    obtain ⟨r, θ, hθ, v, rfl⟩ := exists_cylProj_Ico hq0
    obtain ⟨hr, hv⟩ := hsrc hq
    have hp := hoff r θ v hθ hr hv
    obtain ⟨τ₀, hy₀, hτ₀⟩ := h.exists_param hp
    have hcont : Continuous fun y : Ioi (0 : ℝ) × ℝ × P₀ => (xF : 𝕄 d) + leafDev P₀ Δ.u y :=
      continuous_const.add Δ.isLocalHomeomorph_leafDev.continuous
    -- near the point, `coneMap` is read by the parametrisation
    have hev : ∀ᶠ y in 𝓝 ((r, θ, v) : Ioi (0 : ℝ) × ℝ × P₀), e (cylProj P₀ y) = τ₀ ((xF : 𝕄 d) + leafDev P₀ Δ.u y) := by
      have h1 : ∀ᶠ y : Ioi (0 : ℝ) × ℝ × P₀ in 𝓝 (r, θ, v), (y.1 : ℝ) < ε :=
        (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).mem_nhds hr
      have h2 : ∀ᶠ y : Ioi (0 : ℝ) × ℝ × P₀ in 𝓝 (r, θ, v), ‖y.2.2‖ < ε :=
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const).mem_nhds hv
      have h3 := hcont.continuousAt.eventually (τ₀.open_source.mem_nhds hy₀)
      have hθc : ContinuousAt (fun y : Ioi (0 : ℝ) × ℝ × P₀ => y.2.1) (r, θ, v) := (continuous_fst.comp continuous_snd).continuousAt
      have hpos : ∀ y : Ioi (0 : ℝ) × ℝ × P₀, (y.1 : ℝ) < ε → ‖y.2.2‖ < ε → (xF : 𝕄 d) + leafDev P₀ Δ.u y ∈ τ₀.source →
          y.2.1 ∈ Icc (0 : ℝ) 1 → e (cylProj P₀ y) = τ₀ ((xF : 𝕄 d) + leafDev P₀ Δ.u y) := by
        rintro ⟨r', θ', v'⟩ h1 h2 h3 h4
        obtain ⟨hm, h5⟩ := hval h4 h1 h2
        rw [he, h5]; exact (hτ₀.eq₁ _ h3 hm).symm
      by_cases h0 : θ = 0
      · subst h0
        have h4 := hθc.eventually (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by constructor <;> norm_num))
        rw [if_pos rfl] at hτ₀
        filter_upwards [h1, h2, h3, h4] with y h1 h2 h3 h4
        by_cases h5 : 0 ≤ y.2.1
        · exact hpos y h1 h2 h3 ⟨h5, h4.2.le⟩
        · obtain ⟨r', θ', v'⟩ := y
          have h6 : θ' + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h4.1], by linarith [not_le.1 h5]⟩
          obtain ⟨hm, h7⟩ := hval h6 h1 h2
          have h8 : cylProj P₀ (r', θ', v') = cylProj P₀ (r', θ' + 1, v') := cylProj_eq_iff.2 ⟨1, by simp [cylShift]⟩
          have h9 : sectorElt σ (some a) • ((xF : 𝕄 d) + leafDev P₀ Δ.u (r', θ', v')) = (xF : 𝕄 d) + leafDev P₀ Δ.u (r', θ' + 1, v') := by
            refine (H.hol _).trans ?_
            congr 1
            exact (leafDev_add_one Δ.A Δ.add_one r' θ' v').symm
          rw [he, h8, h7, hτ₀.eq₂ _ h3 (by rw [h9]; exact hm)]
          exact congrArg _ (Subtype.ext h9.symm)
      · have h4 := hθc.eventually (isOpen_Ioo.mem_nhds (show θ ∈ Ioo (0 : ℝ) 1 from ⟨lt_of_le_of_ne hθ.1 (Ne.symm h0), hθ.2⟩))
        filter_upwards [h1, h2, h3, h4] with y h1 h2 h3 h4
        exact hpos y h1 h2 h3 ⟨h4.1.le, h4.2.le⟩
    have hz : τ₀ ((xF : 𝕄 d) + leafDev P₀ Δ.u (r, θ, v)) ∈ τ.target := by rw [← hev.self_of_nhds]; exact hqτ
    obtain ⟨g, hg⟩ := h.param_compat hτ hτ₀ hp hy₀ hz
    obtain ⟨c₀, hc₀, hqc₀, hev₀⟩ := exists_mem_cylCharts_eventually Δ.isLocalHomeomorph_leafDev (r, θ, v)
    obtain ⟨b, hb'⟩ := eventually_smul_eq_of_mem_gxGroupoid (Δ.presentation.compatible c hc c₀ hc₀) hqc hqc₀
    let t : 𝐈 d := ⟨AffineEquiv.constVAdd ℝ (𝕄 d) (xF : 𝕄 d), Causal.Flat.constVAdd_mem_isom _⟩
    refine ⟨g * t * b, ?_⟩
    have hmap := isLocalHomeomorph_cylProj.map_nhds_eq ((r, θ, v) : Ioi (0 : ℝ) × ℝ × P₀)
    rw [← hmap, eventually_map] at hb' ⊢
    filter_upwards [hev, hcont.continuousAt.eventually hg, hev₀, hb'] with y h1 ⟨h2, h3⟩ h4 h5
    have h6 : t • leafDev P₀ Δ.u y = (xF : 𝕄 d) + leafDev P₀ Δ.u y := rfl
    rw [h1, ← h3, τ.left_inv h2, mul_smul, mul_smul, ← h5, h4, h6]

omit h in
theorem edge_mem (hR : 0 < R) : (xF : 𝕄 d) ∈ Λ := (H.edge _ (by rwa [sub_self, norm_zero])).2 (by rw [sub_self]; exact P₀.zero_mem)

end On

/-- **A chart at an edge**: an open neighbourhood of `(0, 0)` in the model along `P₀` over the circle is isomorphic to an open neighbourhood of the edge
point in the glued space. -/
theorem exists_edge_chart {xF : F} (h : SectorData F Λ P σ) (hc : IsConeAt F Λ P σ (xF : 𝕄 d) Δ) :
    ∃ e : OpenPartialHomeomorph (ℂ × P₀) (SectorQuot F P σ), (0 : ℂ × P₀) ∈ e.source ∧ e 0 = sectorCls F P σ xF ∧
      Δ.presentation.IsIso h.presentation e := by
  haveI : ProperSpace (𝕄 d) := FiniteDimensional.proper ℝ (𝕄 d)
  obtain ⟨a, R, hR, H⟩ := hc.exists_isConeOn fun a => (h.disj_edge a).1
  obtain ⟨K, hK1, hK⟩ := exists_coneBound Δ
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hε : K * (R / (2 * K)) < R := by
    have : K * (R / (2 * K)) = R / 2 := by field_simp
    rw [this]; linarith
  have hε0 : 0 < R / (2 * K) := by positivity
  obtain ⟨e, he, hs, hmem⟩ := exists_coneParam h H hε0 hK1 hK hε
  have hx : (xF : 𝕄 d) ∈ Λ := edge_mem H hR
  have h0 : coneMap P σ Δ xF (0 : ℂ × P₀) = sectorCls F P σ xF :=
    coneMap_of_eq (y := (xF : 𝕄 d)) ((conePt_zero 0).trans (by simp)) xF.2
  refine ⟨e, hmem 0 (Metric.mem_ball_self hε0) fun y hy => ?_, (he 0).trans h0,
    isIso_coneMap h H hK1 (fun r hr θ hθ v => (hK r hr θ hθ v).1) hε he hs⟩
  rw [h0] at hy
  rw [← (h.cls_eq_iff_of_edge hx y).1 hy.symm, sub_self, norm_zero]
  positivity

end Cone

/-! ## 3. The theorem -/

section Main

variable {d : ℕ} {A : Type*} {F Λ : Set (𝕄 d)} {P : A → Set (𝕄 d)} {σ : A → 𝐈 d}

/-- `F` is a cone over a circle along each edge. -/
def IsConeAlong (F Λ : Set (𝕄 d)) (P : A → Set (𝕄 d)) (σ : A → 𝐈 d) : Prop :=
  ∀ x ∈ Λ, ∃ (P₀ : Submodule ℝ (𝕄 d)) (L : Type) (_ : TopologicalSpace L) (_ : ChartedSpace (Dir P₀) L) (Δ : SheetDev P₀ L),
    IsConeAt F Λ P σ x Δ

/-- **The edges are skeletal in the glued space.** -/
theorem isSkeletal_edges (h : SectorData F Λ P σ) (hc : IsConeAlong F Λ P σ) :
    IsSkeletal (sectorCls F P σ '' {x : F | (x : 𝕄 d) ∈ Λ}) := by
  refine (h.presentation).isSkeletal_sing_of_local fun z hz U hU => ?_
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨P₀, L, _, _, Δ, hx'⟩ := hc x hx
  obtain ⟨e, h0, he0, hiso⟩ := exists_edge_chart h hx'
  have h1 : e.source ∩ e ⁻¹' U ∈ 𝓝 (0 : ℂ × P₀) :=
    inter_mem (e.open_source.mem_nhds h0) ((e.continuousAt h0).preimage_mem_nhds (by rw [he0]; exact hU))
  obtain ⟨B, hB, hBo, h0B, hBc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance _ _ h1
  refine ⟨e '' B, by rintro _ ⟨q, hq, rfl⟩; exact (hB hq).2, e.isOpen_image_of_subset_source hBo fun q hq => (hB hq).1,
    ⟨0, h0B, he0⟩, ?_⟩
  have h2 : e '' B \ (h.presentation).sing = e '' (B ∩ {q : ℂ × P₀ | q.1 = 0}ᶜ) := by
    ext z
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hz⟩
      exact ⟨q, ⟨hq, fun h' => hz ((hiso.1 q (hB hq).1).2 h')⟩, rfl⟩
    · rintro ⟨q, ⟨hq, h'⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, fun hz => h' ((hiso.1 q (hB hq).1).1 hz)⟩
  rw [h2]
  have hP : IsPortly {q : ℂ × P₀ | q.1 = 0}ᶜ := isSkeletal_axis
  exact (hP.isConnected_inter hBo hBc).image e (e.continuousOn.mono fun q hq => (hB hq.1).1)

/-- At an edge point the structure of the glued space is the one of the model. -/
theorem exists_edge_isIso (h : SectorData F Λ P σ) (hΛ : IsSkeletal (sectorCls F P σ '' {x : F | (x : 𝕄 d) ∈ Λ})) {x : F}
    {P₀ : Submodule ℝ (𝕄 d)} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P₀) L] {Δ : SheetDev P₀ L}
    (hc : IsConeAt F Λ P σ (x : 𝕄 d) Δ) :
    ∃ e : OpenPartialHomeomorph (ℂ × P₀) (SectorQuot F P σ), (0 : ℂ × P₀) ∈ e.source ∧ e 0 = sectorCls F P σ x ∧
      Δ.model.toChartStructure.IsIso ((h.presentation).toSingularGXStructure hΛ).toChartStructure e := by
  obtain ⟨e, h0, he0, hiso⟩ := exists_edge_chart h hc
  exact ⟨e, h0, he0, ((SingularChartStructure.isIso_iff_toChartStructure (A := Δ.presentation) (B := h.presentation)
    isSkeletal_axis hΛ).1 hiso).1⟩

/-- **Sectors, in every dimension.** Let `F` be a closed part of `ℝ^{1,d}` whose faces, in a locally finite family, are glued by isometries of
`Isom₀(ℝ^{1,d})` which fix their ends, the edges, and which near each edge point is a sector of the pages of a circle around a
subspace, glued by the holonomy of this circle. One and only one structure of singular flat manifold on the glued space reads `F`,
and its singular points are exactly the edges. -/
theorem sector_gluing_of_cone (h : SectorData F Λ P σ) (hc : IsConeAlong F Λ P σ) :
    (∃! S : SingularGXStructure (𝐈 d) (𝕄 d) (SectorQuot F P σ), IsSectorStr (Λ := Λ) S) ∧
    ∀ S : SingularGXStructure (𝐈 d) (𝕄 d) (SectorQuot F P σ), IsSectorStr (Λ := Λ) S →
      S.toChartStructure.sing = sectorCls F P σ '' {x : F | (x : 𝕄 d) ∈ Λ} := by
  have hΛ := isSkeletal_edges h hc
  obtain ⟨h1, h2⟩ := h.existsUnique_str hΛ
  refine ⟨h1, fun S hS => Subset.antisymm (h2 S hS).2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨P₀, L, _, _, Δ, hx'⟩ := hc x hx
  obtain ⟨e, h0, he0, hiso⟩ := exists_edge_isIso h hΛ hx'
  rw [(h2 S hS).1, ← he0]
  refine (hiso.1 0 h0).2 ?_
  have h3 : Δ.model.toChartStructure.sing = {q : ℂ × P₀ | q.1 = 0} := Δ.sing_eq_of_ne_one (hol_ne_one hx'.1)
  rw [h3]; rfl

variable {m : ℕ} {F' Λ' : Set (𝕄 (2 + m))} {P' : A → Set (𝕄 (2 + m))} {σ' : A → 𝐈 (2 + m)}

/-- **Sectors, flat, in every dimension `n + 1`, `n = 2 + m`.** Let `F` be a closed part of `ℝ^{1,n}` with faces (`GX.SectorData`) which, near each
edge point, is a sector of the pages of a circle around a subspace, of less than one turn, glued by the holonomy of the circle. Then:
one and only one structure of singular flat manifold on the glued space reads `F`; its singular points are exactly the edges; and at an
edge point where `F` is a sector of the circle `L` around `P₀`, a neighbourhood is isomorphic to an open set of the model along `P₀` over `L`,
the point going to the sheet. So the point is on a sheet of the type of `L`, and the whole link is kept. -/
theorem sector_gluing (h : SectorData F' Λ' P' σ') (hc : IsConeAlong F' Λ' P' σ') :
    (∃! S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (SectorQuot F' P' σ'), IsSectorStr (Λ := Λ') S) ∧
    ∀ S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (SectorQuot F' P' σ'), IsSectorStr (Λ := Λ') S →
      S.toChartStructure.sing = sectorCls F' P' σ' '' {x : F' | (x : 𝕄 (2 + m)) ∈ Λ'} ∧
      ∀ x : F', (x : 𝕄 (2 + m)) ∈ Λ' → ∀ (P₀ : Submodule ℝ (𝕄 (2 + m))) (hP : finrank ℝ P₀ = m + 1) (L : Type) (_ : TopologicalSpace L)
        (_ : ChartedSpace (Dir P₀) L) (_ : HasGroupoid L (gxGroupoid (fixer P₀) (Dir P₀))) (hL : IsCircle L) (Δ : SheetDev P₀ L),
        IsConeAt F' Λ' P' σ' (x : 𝕄 (2 + m)) Δ →
          HasSheetType m (M := SectorQuot F' P' σ') (S := S) (sectorCls F' P' σ' x) (sheetClass hP hL) ∧
          ∃ φ : OpenPartialHomeomorph (SectorQuot F' P' σ') (ℂ × P₀), sectorCls F' P' σ' x ∈ φ.source ∧
            (φ (sectorCls F' P' σ' x)).1 = 0 ∧ S.toChartStructure.IsIso Δ.model.toChartStructure φ := by
  have h0 := sector_gluing_of_cone h hc
  refine ⟨h0.1, fun S hS => ⟨h0.2 S hS, fun x hx P₀ hP L _ _ _ hL Δ hx' => ?_⟩⟩
  have hΛ := isSkeletal_edges h hc
  obtain ⟨e, he, he0, hiso⟩ := exists_edge_isIso h hΛ hx'
  rw [← ((h.existsUnique_str hΛ).2 S hS).1] at hiso
  have hx1 : sectorCls F' P' σ' x ∈ e.symm.source := by rw [← he0]; exact e.map_source he
  have hx2 : (e.symm (sectorCls F' P' σ' x)).1 = 0 := by rw [← he0, e.left_inv he]; rfl
  refine ⟨⟨?_, P₀, hP, L, _, _, _, hL, Δ, e.symm, hx1, hx2, hiso.symm, rfl⟩, e.symm, hx1, hx2, hiso.symm⟩
  show _ ∈ S.toChartStructure.sing
  rw [h0.2 S hS]; exact ⟨x, hx, rfl⟩

/-- **The type of a sheet is kept by an isomorphism** between open parts of two singular flat manifolds. -/
theorem HasSheetType.iff_of_isIso {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) M} {S' : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) M'} {ψ : OpenPartialHomeomorph M M'}
    (hψ : S.toChartStructure.IsIso S'.toChartStructure ψ) {x : M} (hx : x ∈ ψ.source) (c : Set LinkType) :
    HasSheetType m (S := S) x c ↔ HasSheetType m (S := S') (ψ x) c := by
  constructor
  · rintro ⟨hs, P₀, hP, L, i₁, i₂, i₃, hL, Δ, φ, hxφ, h0, hφ, hc⟩
    refine ⟨(hψ.1 x hx).2 hs, P₀, hP, L, i₁, i₂, i₃, hL, Δ, ψ.symm.trans φ, ?_, ?_, hψ.symm.trans hφ, hc⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨ψ.map_source hx, by rw [mem_preimage, ψ.left_inv hx]; exact hxφ⟩
    · show (φ (ψ.symm (ψ x))).1 = 0
      rw [ψ.left_inv hx]; exact h0
  · rintro ⟨hs, P₀, hP, L, i₁, i₂, i₃, hL, Δ, φ, hxφ, h0, hφ, hc⟩
    exact ⟨(hψ.1 x hx).1 hs, P₀, hP, L, i₁, i₂, i₃, hL, Δ, ψ.trans φ, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hxφ⟩, h0,
      hψ.trans hφ, hc⟩

/-- **An open part keeps the types of its sheets**: for the sheets adjoined by `GX.Adjoin.existsUnique_gx`, they are the types in the pieces. -/
theorem HasSheetType.of_isIsoEmbedding {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) M} {S' : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) M'} {f : M → M'}
    (hf : S.toChartStructure.IsIsoEmbedding S'.toChartStructure f) {x : M} {c : Set LinkType} :
    HasSheetType m (S := S) x c ↔ HasSheetType m (S := S') (f x) c := by
  obtain ⟨ψ, hs, rfl, hψ⟩ := hf
  exact iff_of_isIso hψ (by rw [hs]; trivial) c

end Main

end Leaf

end GX
