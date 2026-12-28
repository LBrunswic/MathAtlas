import Causal.ClopenCurves
import Causal.Remarks.SingularBTZExists

/-!
# Singular flat spacetimes in pieces

Programme target `T-loc-singular-btz-components` (layer 3). No label is marked.

`IsMassManifold C`: a Hausdorff, second countable `E_{≥0}`-manifold with its natural causality, as `BTZ_HAL_1.tex:742` defines it: not asked
connected. `Pieces C e`: a family of singular flat spacetimes `X j`, connected, embedded by `e j : X j → M` with disjoint images that cover `M`.

* `Pieces.rel_iff`, `Pieces.globallyHyperbolic_iff`, `Pieces.isCauchySurface_iff`: the order, global hyperbolicity and the Cauchy surfaces of `M`
  are those of the pieces.
* **`Pieces.isCauchy_iff`**, **`Pieces.isBTZ_iff`**: a map that sends the piece `j` of `M` in the piece `j` of `N` is a Cauchy embedding, or a
  BTZ-embedding, if and only if each of its restrictions is.
* `Pieces.exists_glue`: morphisms of the pieces glue. `pieces_components`: the connected components are pieces. `exists_sum`: the sum of
  countably many spacetimes.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral SingularCBG ClopenCurves

namespace SingularComponents

universe u v v' w

/-- **A singular flat spacetime, not asked connected** (`BTZ_HAL_1.tex:742`). -/
structure IsMassManifold {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] (C : Causality M) : Prop where
  t2 : T2Space M
  secondCountable : SecondCountableTopology M
  covered : MassCovered M (Ici 0)
  causality_eq : C = atlasCausality covered

/-- **`M` in pieces.** -/
structure Pieces {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] (C : Causality M) {J : Type w} {X : J → Type v}
    [∀ j, TopologicalSpace (X j)] [∀ j, SingularGXStructure (Flat.isom 2) (Minkowski 2) (X j)] (CX : ∀ j, Causality (X j)) (e : ∀ j, X j → M) :
    Prop where
  manifold : IsMassManifold C
  space : ∀ j, IsMassSpacetime (Ici 0) (CX j)
  mor : ∀ j, IsAEMorphism (Flat.isom 2) (Minkowski 2) (e j)
  inj : ∀ j, Injective (e j)
  disj : ∀ i j x y, e i x = e j y → i = j
  cover : ∀ m, ∃ j x, e j x = m

section

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} {J : Type w} {X : J → Type v}
  [∀ j, TopologicalSpace (X j)] [∀ j, SingularGXStructure (Flat.isom 2) (Minkowski 2) (X j)] {CX : ∀ j, Causality (X j)} {e : ∀ j, X j → M}

theorem IsMassManifold.isoChartsCover (h : IsMassManifold C) : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality :=
  (eq_atlasCausality_iff_isoChartsCover h.covered).1 h.causality_eq

theorem IsMassManifold.arcs (h : IsMassManifold C) : C.CausallyArcConnected := SFALocal.causallyArcConnected C.absolutelyMinimal h.isoChartsCover

theorem IsMassManifold.space [hc : ConnectedSpace M] (h : IsMassManifold C) : IsMassSpacetime (Ici 0) C := ⟨hc, h.t2, h.secondCountable, h.covered, h.causality_eq⟩

theorem _root_.Causal.SingularGeneral.IsMassSpacetime.manifold (h : IsMassSpacetime (Ici 0) C) : IsMassManifold C := ⟨h.t2, h.secondCountable, h.covered, h.causality_eq⟩

/-- An open set, with the induced structure. -/
theorem IsMassManifold.onOpen (h : IsMassManifold C) (W : Opens M) : IsMassManifold (GluedCausality.onOpen C W) := by
  haveI := h.t2; haveI := h.secondCountable
  have hc : MassCovered W (Ici 0) := massCovered_Ici.2 (massACovered_opens (massCovered_Ici.1 h.covered) W)
  refine ⟨inferInstance, inferInstance, hc, (eq_atlasCausality_iff_isoChartsCover hc).2 fun x ↦ ?_⟩
  rcases h.isoChartsCover x with ⟨e, he, hxe, hiso⟩ | ⟨o, e, he, hxe, hiso⟩
  · refine Or.inl ⟨_, (CupCapBTZCounterexample.isAEChart_subtypeCoe W ⟨x⟩).trans_chart_mem_aeAtlas he, ?_, chartIso_onOpen hiso W ⟨x⟩⟩
    rw [OpenPartialHomeomorph.trans_source]; exact ⟨mem_univ _, hxe⟩
  · refine Or.inr ⟨o, _, (CupCapBTZCounterexample.isAEChart_subtypeCoe W ⟨x⟩).trans he, ?_, chartIso_onOpen hiso W ⟨x⟩⟩
    rw [OpenPartialHomeomorph.trans_source]; exact ⟨mem_univ _, hxe⟩

namespace Pieces

variable (h : Pieces C CX e)

include h

theorem isOpenEmbedding (j : J) : IsOpenEmbedding (e j) := isOpenEmbedding_of_injective (h.space j).covered h.manifold.covered (h.mor j) (h.inj j)

/-- The image of a piece. -/
def im (j : J) : Opens M := ⟨range (e j), (h.isOpenEmbedding j).isOpen_range⟩

theorem isClosed_im (j : J) : IsClosed (h.im j : Set M) := by
  have h1 : (h.im j : Set M)ᶜ = ⋃ i ∈ {i | i ≠ j}, range (e i) := by
    ext m
    obtain ⟨i, x, rfl⟩ := h.cover m
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, exists_prop]
    exact ⟨fun hm ↦ ⟨i, fun hij ↦ hm (hij ▸ ⟨x, rfl⟩), x, rfl⟩, fun ⟨k, hk, y, hy⟩ ⟨z, hz⟩ ↦ hk (h.disj k j y z (hy.trans hz.symm))⟩
  rw [← isOpen_compl_iff, h1]
  exact isOpen_biUnion fun i _ ↦ (h.isOpenEmbedding i).isOpen_range

theorem rel_iff (j : J) (x y : X j) : C.le ⊤ (e j x) (e j y) ↔ (CX j).le ⊤ x y := by
  have h1 := (rel_range_iff (h.space j).covered h.manifold.covered (h.space j).causality_eq h.manifold.causality_eq (h.mor j) (h.inj j)
    (V := h.im j) rfl x y).1
  exact ⟨fun h2 ↦ h1.1 (mem_of_le h.manifold.arcs (h.isClosed_im j) h2 ⟨x, rfl⟩).2, fun h2 ↦ C.le_mono le_top (h1.2 h2)⟩

theorem mem_im_of_le {j : J} {x : X j} {m : M} (hm : C.le ⊤ (e j x) m) : ∃ y, e j y = m :=
  (mem_of_le h.manifold.arcs (h.isClosed_im j) hm ⟨x, rfl⟩).1

theorem image_diamond (j : J) (x y : X j) : C.diamond ⊤ (e j x) (e j y) = e j '' (CX j).diamond ⊤ x y := by
  ext m
  constructor
  · intro hm
    obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hm
    obtain ⟨z, rfl⟩ := h.mem_im_of_le h1
    exact ⟨z, Causality.mem_diamond.2 ⟨(h.rel_iff j x z).1 h1, (h.rel_iff j z y).1 h2⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hz
    exact Causality.mem_diamond.2 ⟨(h.rel_iff j x z).2 h1, (h.rel_iff j z y).2 h2⟩

theorem globallyHyperbolic_iff : C.GloballyHyperbolic ↔ ∀ j, (CX j).GloballyHyperbolic := by
  constructor
  · refine fun hG j ↦ ⟨fun x y h1 h2 ↦ h.inj j (hG.1 ((h.rel_iff j x y).2 h1) ((h.rel_iff j y x).2 h2)), fun x y ↦ ?_⟩
    rw [(h.isOpenEmbedding j).isInducing.isCompact_iff, ← h.image_diamond]
    exact hG.2 _ _
  · refine fun hG ↦ ⟨fun m m' h1 h2 ↦ ?_, fun m m' ↦ ?_⟩
    · obtain ⟨j, x, rfl⟩ := h.cover m
      obtain ⟨y, rfl⟩ := h.mem_im_of_le h1
      exact congrArg _ ((hG j).1 ((h.rel_iff j x y).1 h1) ((h.rel_iff j y x).1 h2))
    · obtain ⟨j, x, rfl⟩ := h.cover m
      by_cases h1 : C.le ⊤ (e j x) m'
      · obtain ⟨y, rfl⟩ := h.mem_im_of_le h1
        rw [h.image_diamond]
        exact ((hG j).2 x y).image (h.isOpenEmbedding j).continuous
      · convert isCompact_empty (X := M)
        exact eq_empty_of_forall_notMem fun r hr ↦ h1 (C.le_trans (Causality.mem_diamond.1 hr).1 (Causality.mem_diamond.1 hr).2)

theorem isCauchySurface_iff {S : Set M} : C.IsCauchySurface S ↔ ∀ j, (CX j).IsCauchySurface (e j ⁻¹' S) := by
  have h1 : ∀ j, (CX j).IsCauchySurface (e j ⁻¹' S) ↔ C.IsCauchySurfaceOn (h.im j) S := fun j ↦ by
    have hE := isEMorphism_of_injective (h.space j).covered h.manifold.covered (h.space j).causality_eq h.manifold.causality_eq (h.mor j) (h.inj j)
    have h2 := IsEMorphismOn.isCauchySurfaceOn_image_iff hE (h.inj j).injOn (V := ⊤) le_rfl (U := h.im j) (by rw [Opens.coe_top, image_univ]; rfl)
      (subset_univ (e j ⁻¹' S))
    rw [image_preimage_eq_inter_range] at h2
    exact h2.trans ⟨fun h3 ↦ h3.of_inter_eq (by rw [show (h.im j : Set M) = range (e j) from rfl, inter_assoc, inter_self]),
      fun h3 ↦ h3.of_inter_eq (by rw [show (h.im j : Set M) = range (e j) from rfl, inter_assoc, inter_self])⟩
  simp only [h1]
  constructor
  · exact fun hS j I c hc ↦ hS I c ((inextensible_iff_of_clopen (h.isClosed_im j) fun t ht ↦ hc.1.mem ht).1 hc)
  · intro hS I c hc
    obtain ⟨t₀, ht₀⟩ := hc.1.nonempty
    obtain ⟨j, x, hx⟩ := h.cover (c t₀)
    exact hS j I c ((inextensible_iff_of_clopen (h.isClosed_im j) (mem_of_curve (h.isClosed_im j) hc.1 ht₀ ⟨x, hx⟩)).2 hc)

/-- **Morphisms of the pieces glue.** -/
theorem exists_glue {N : Type v'} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (hN : MassCovered N (Ici 0)) (f : ∀ j, X j → N)
    (hf : ∀ j, IsAEMorphism (Flat.isom 2) (Minkowski 2) (f j)) (hfi : ∀ j, Injective (f j)) (hd : ∀ i j x y, f i x = f j y → i = j) :
    ∃ φ : M → N, IsAEMorphism (Flat.isom 2) (Minkowski 2) φ ∧ Injective φ ∧ ∀ j x, φ (e j x) = f j x := by
  choose j x hx using h.cover
  have key' : ∀ k (z : X k) i (y : X i), e k z = e i y → f k z = f i y := fun k z i y h1 ↦ by
    obtain rfl := h.disj _ _ _ _ h1
    rw [h.inj _ h1]
  have key : ∀ i (y : X i), f (j (e i y)) (x (e i y)) = f i y := fun i y ↦ key' _ _ _ _ (hx (e i y))
  refine ⟨fun m ↦ f (j m) (x m), (isMorOn_top_iff.1 fun m _ ↦ ?_).1, fun m m' hm ↦ ?_, key⟩
  · obtain ⟨i, y, rfl⟩ := h.cover m
    haveI : Nonempty (X i) := ⟨y⟩
    have h1 := (isMorOn_top_of_injective (h.space i).covered h.manifold.covered (h.mor i) (h.inj i)).inv (h.inj i).injOn (V := h.im i)
      (by rw [Opens.coe_top, image_univ]; rfl)
    refine (((isMorOn_top_of_injective (h.space i).covered hN (hf i) (hfi i)).comp h1 fun _ _ ↦ trivial).congr ?_) (e i y) ⟨y, rfl⟩
    rintro _ ⟨z, rfl⟩
    have h2 : invFunOn (e i) (⊤ : Opens (X i)) (e i z) = z := (h.inj i).injOn.leftInvOn_invFunOn (mem_univ z)
    show f i (invFunOn (e i) (⊤ : Opens (X i)) (e i z)) = _
    rw [h2]; exact (key i z).symm
  · obtain ⟨i, y, rfl⟩ := h.cover m
    obtain ⟨i', y', rfl⟩ := h.cover m'
    simp only [key] at hm
    obtain rfl := hd _ _ _ _ hm
    rw [hfi _ hm]

/-! ### Embeddings, piece by piece -/

variable {N : Type v'} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {D : Causality N} {Y : J → Type v'}
  [∀ j, TopologicalSpace (Y j)] [∀ j, SingularGXStructure (Flat.isom 2) (Minkowski 2) (Y j)] {DY : ∀ j, Causality (Y j)} {e' : ∀ j, Y j → N}
  {φ : M → N} {f : ∀ j, X j → Y j}

/-- A map that sends the piece `j` in the piece `j`: morphism and injective when its restrictions are. -/
theorem mor_iff (h' : Pieces D DY e') (hφ : ∀ j x, φ (e j x) = e' j (f j x)) :
    (IsAEMorphism (Flat.isom 2) (Minkowski 2) φ ∧ Injective φ) ↔ ∀ j, IsAEMorphism (Flat.isom 2) (Minkowski 2) (f j) ∧ Injective (f j) := by
  haveI := fun j ↦ locallyConnectedSpace_of_covered (massCovered_Ici.1 (h.space j).covered)
  constructor
  · rintro ⟨h1, h2⟩ j
    have hinj : Injective (f j) := fun x y hxy ↦ h.inj j (h2 (by rw [hφ, hφ, hxy]))
    refine ⟨?_, hinj⟩
    haveI : Nonempty (Y j) := (h'.space j).connected.toNonempty
    have h3 := (isMorOn_top_of_injective (h'.space j).covered h'.manifold.covered (h'.mor j) (h'.inj j)).inv (h'.inj j).injOn (V := h'.im j)
      (by rw [Opens.coe_top, image_univ]; rfl)
    have h4 := isMorOn_top_of_injective (h.space j).covered h'.manifold.covered (h1.comp (h.mor j)) (h2.comp (h.inj j))
    refine (isMorOn_top_iff.1 ((h3.comp h4 fun x _ ↦ ⟨f j x, (hφ j x).symm⟩).congr fun x _ ↦ ?_)).1
    show invFunOn (e' j) (⊤ : Opens (Y j)) (φ (e j x)) = f j x
    rw [hφ]; exact (h'.inj j).injOn.leftInvOn_invFunOn (mem_univ _)
  · intro hf
    obtain ⟨ψ, h1, h2, h3⟩ := h.exists_glue h'.manifold.covered (fun j ↦ e' j ∘ f j) (fun j ↦ (h'.mor j).comp (hf j).1)
      (fun j ↦ (h'.inj j).comp (hf j).2) fun i j x y hxy ↦ h'.disj i j _ _ hxy
    have h4 : φ = ψ := funext fun m ↦ by
      obtain ⟨j, x, rfl⟩ := h.cover m
      rw [hφ, h3]; rfl
    rw [h4]; exact ⟨h1, h2⟩

/-- **A Cauchy embedding is one on each piece.** -/
theorem isCauchy_iff (h' : Pieces D DY e') (hφ : ∀ j x, φ (e j x) = e' j (f j x)) :
    IsMassCauchyEmbedding C D φ ↔ ∀ j, IsMassCauchyEmbedding (CX j) (DY j) (f j) := by
  have hpre : ∀ (S : Set M) j, e' j ⁻¹' (φ '' S) = f j '' (e j ⁻¹' S) := fun S j ↦ by
    ext y
    constructor
    · rintro ⟨m, hm, hmy⟩
      obtain ⟨i, x, rfl⟩ := h.cover m
      rw [hφ] at hmy
      obtain rfl := h'.disj _ _ _ _ hmy
      exact ⟨x, hm, h'.inj _ hmy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e j x, hx, hφ j x⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, S, hS, hS'⟩ j
    have h5 := (h.mor_iff h' hφ).1 ⟨h3, h4⟩ j
    refine ⟨h.globallyHyperbolic_iff.1 h1 j, h'.globallyHyperbolic_iff.1 h2 j, h5.1, h5.2, e j ⁻¹' S, h.isCauchySurface_iff.1 hS j, ?_⟩
    rw [← hpre]; exact h'.isCauchySurface_iff.1 hS' j
  · intro hf
    have h5 := (h.mor_iff h' hφ).2 fun j ↦ ⟨(hf j).3, (hf j).4⟩
    choose S hS hS' using fun j ↦ (hf j).5
    have h6 : ∀ j, e j ⁻¹' (⋃ i, e i '' S i) = S j := fun j ↦ by
      ext x
      constructor
      · intro hx
        obtain ⟨i, y, hy, hyx⟩ := mem_iUnion.1 hx
        obtain rfl := h.disj _ _ _ _ hyx
        rwa [← h.inj _ hyx]
      · exact fun hx ↦ mem_iUnion.2 ⟨j, x, hx, rfl⟩
    refine ⟨h.globallyHyperbolic_iff.2 fun j ↦ (hf j).1, h'.globallyHyperbolic_iff.2 fun j ↦ (hf j).2, h5.1, h5.2, ⋃ i, e i '' S i,
      h.isCauchySurface_iff.2 fun j ↦ by rw [h6]; exact hS j, h'.isCauchySurface_iff.2 fun j ↦ by rw [hpre, h6]; exact hS' j⟩

/-- **A BTZ-embedding is one on each piece.** -/
theorem isBTZ_iff (h' : Pieces D DY e') (hφ : ∀ j x, φ (e j x) = e' j (f j x)) :
    IsMassBTZEmbedding C D φ ↔ ∀ j, IsMassBTZEmbedding (CX j) (DY j) (f j) := by
  have hmem : ∀ j y, e' j y ∈ range φ ↔ y ∈ range (f j) := fun j y ↦ by
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨i, x, rfl⟩ := h.cover m
      rw [hφ] at hm
      obtain rfl := h'.disj _ _ _ _ hm
      exact ⟨x, h'.inj _ hm⟩
    · rintro ⟨x, rfl⟩; exact ⟨e j x, hφ j x⟩
  have hs : ∀ j y, y ∈ SFALocal.sing (Y j) 0 ↔ e' j y ∈ SFALocal.sing N 0 := fun j y ↦
    mem_sing_iff_of_injective (h'.space j).covered h'.manifold.covered (h'.mor j) (h'.inj j) y 0
  constructor
  · rintro ⟨h1, h2, h3, h4, h6⟩ j
    have h5 := (h.mor_iff h' hφ).1 ⟨h3, h4⟩ j
    exact ⟨h.globallyHyperbolic_iff.1 h1 j, h'.globallyHyperbolic_iff.1 h2 j, h5.1, h5.2, fun y hy ↦ (hs j y).2 (h6 fun hr ↦ hy ((hmem j y).1 hr))⟩
  · intro hf
    have h5 := (h.mor_iff h' hφ).2 fun j ↦ ⟨(hf j).3, (hf j).4⟩
    refine ⟨h.globallyHyperbolic_iff.2 fun j ↦ (hf j).1, h'.globallyHyperbolic_iff.2 fun j ↦ (hf j).2, h5.1, h5.2, fun n hn ↦ ?_⟩
    obtain ⟨j, y, rfl⟩ := h'.cover n
    exact (hs j y).1 ((hf j).5 fun hr ↦ hn ((hmem j y).2 hr))

/-- Pieces, with other names. -/
theorem reindex {I : Type*} {b : I → J} (hb : Bijective b) : Pieces C (fun i ↦ CX (b i)) fun i ↦ e (b i) where
  manifold := h.manifold
  space i := h.space (b i)
  mor i := h.mor (b i)
  inj i := h.inj (b i)
  disj i j x y hxy := hb.1 (h.disj _ _ x y hxy)
  cover m := by
    obtain ⟨j, x, hx⟩ := h.cover m
    obtain ⟨i, rfl⟩ := hb.2 j
    exact ⟨i, x, hx⟩

end Pieces

/-! ### The connected components, and the sum -/

/-- The component `c`, open. -/
def comp (h : IsMassManifold C) (c : ConnectedComponents M) : Opens M :=
  ⟨ConnectedComponents.mk ⁻¹' {c}, by
    haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 h.covered)
    exact (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩

theorem isConnected_comp (h : IsMassManifold C) (c : ConnectedComponents M) : IsConnected (comp h c : Set M) := by
  obtain ⟨m, rfl⟩ := ConnectedComponents.surjective_coe c
  show IsConnected (ConnectedComponents.mk ⁻¹' {(m : ConnectedComponents M)})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

/-- **The connected components are pieces.** -/
theorem pieces_components (h : IsMassManifold C) :
    Pieces C (X := fun c : ConnectedComponents M ↦ comp h c) (fun c ↦ GluedCausality.onOpen C (comp h c)) fun _ ↦ Subtype.val where
  manifold := h
  space c := haveI : ConnectedSpace (comp h c) := isConnected_iff_connectedSpace.1 (isConnected_comp h c); (h.onOpen _).space
  mor _ := isAEMorphism_opensSingular_val _
  inj _ := Subtype.val_injective
  disj _ _ x y hxy := (show ConnectedComponents.mk (x : M) = _ from x.2).symm.trans ((congrArg ConnectedComponents.mk hxy).trans y.2)
  cover m := ⟨ConnectedComponents.mk m, ⟨m, rfl⟩, rfl⟩

theorem countable_components (h : IsMassManifold C) : Countable (ConnectedComponents M) := by
  haveI := h.secondCountable
  exact Pairwise.countable_of_isOpen_disjoint (s := fun c ↦ (comp h c : Set M))
    (fun c c' hcc ↦ disjoint_left.2 fun m hm hm' ↦ hcc ((hm : ConnectedComponents.mk m = c).symm.trans hm')) (fun c ↦ (comp h c).isOpen)
    fun c ↦ (isConnected_comp h c).nonempty

end

/-- **The sum of countably many spacetimes.** -/
theorem exists_sum {J : Type u} [Countable J] {X : J → Type u} [∀ j, TopologicalSpace (X j)] [∀ j, SingularGXStructure (Flat.isom 2) (Minkowski 2) (X j)]
    {CX : ∀ j, Causality (X j)} (hX : ∀ j, IsMassSpacetime (Ici 0) (CX j)) :
    ∃ (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) (Σ j, X j)) (D : Causality (Σ j, X j)), Pieces D CX fun j ↦ Sigma.mk j := by
  classical
  haveI := fun j ↦ (hX j).t2; haveI := fun j ↦ (hX j).secondCountable; haveI := fun j ↦ (hX j).connected
  let s : ∀ j, massPreGeometry.{u}.Str (X j) := fun j ↦ ⟨inferInstance, massCovered_Ici.1 (hX j).covered⟩
  obtain ⟨t, ht⟩ := exists_massGlue s (fun j ↦ Sigma.mk j) (fun _ ↦ IsOpenEmbedding.sigmaMk) (fun z ↦ ⟨z.1, z.2, rfl⟩) fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      exact ⟨id, isMorOn_id _, fun _ _ ↦ rfl⟩
    · have h1 : ∀ x : X i, (⟨i, x⟩ : Σ j, X j) ∉ range (Sigma.mk j) := fun x ⟨y, hy⟩ ↦ hij (congrArg Sigma.fst hy).symm
      exact ⟨fun _ ↦ Classical.arbitrary _, fun x hx ↦ absurd hx (h1 x), fun x hx ↦ absurd hx (h1 x)⟩
  letI := t.1
  have hc : MassCovered (Σ j, X j) (Ici 0) := massCovered_Ici.2 t.2
  have ht' : ∀ j, IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens (X j)) (Sigma.mk j : X j → Σ j, X j) := ht
  exact ⟨t.1, atlasCausality hc,
    { manifold := ⟨inferInstance, inferInstance, hc, rfl⟩
      space := hX
      mor := fun j ↦ (isMorOn_top_iff.1 (ht' j)).1
      inj := fun _ ↦ sigma_mk_injective
      disj := fun _ _ _ _ hxy ↦ congrArg Sigma.fst hxy
      cover := fun z ↦ ⟨z.1, z.2, rfl⟩ }⟩

end SingularComponents

end Causal
