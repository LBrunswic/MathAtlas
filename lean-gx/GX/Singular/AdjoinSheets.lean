import GX.BBS.AdjoinLines
import GX.BBS.AdSPhotonSpace
import GX.Singular.Compare

/-!
# Adjoining sheets, for any rigid `(G, X)`: singular manifolds glued to a manifold along their regular parts

Target `T-gx-adjoin-sheets` (`roadmap/roadmap.toml`; research target, kind `research`, no ledger label), Theorem A of Chapter 5 of
`lectures/particles`; by hand in `lectures/particles/audit/dossier-2-lines.md`, § 8.3, Theorem 1, (2) and (4). 0 `sorry`, standard axioms only.
No row of a paper is claimed.

`N` and the `E i`, `i ∈ I`, are singular `(G, X)`-manifolds (`GX.SingularGXStructure`, one maximal almost everywhere atlas), and `j i` is an
isomorphism of the regular part of `E i` onto an open set of `N`. The glued space is `GX.Adjoin.Space hj`, built in `GX.BBS.AdjoinLines` with its
structure as a marked set and an atlas; here it is a singular manifold in the sense of the maximal atlas.

## Main declarations (namespace `GX.Adjoin`)

* **`existsUnique_gx`**: one and only one structure of singular `(G, X)`-manifold on the glued space makes `N` and the `E i` open parts; its singular
  points are those of `N` and those of the `E i`; it has a countable basis if `I` is countable and the pieces have one.
* **`existsUnique_gx_of_regular`**, `N` without singular point: the regular part is `N`, open and dense, and the singular set is the disjoint union of the
  `Sing(E i)`.
* `isSkeletal_glued`: the adjoined points are skeletal. `hasNoRemovableMark_glued`: none of them becomes regular, since a chart around one would be
  a chart of `E i`. `gxStructure`, the structure; `gx_unique`.
* `GX.SingularChartStructure.eq_of_isIsoEmbedding`: two structures for which the same maps, which cover the space, are embeddings of the same structures are
  equal; `GX.SingularChartStructure.eq_of_isIso_refl`.
* Hausdorff or not: `GX.Adjoin.t2Space_iff`, in `GX.BBS.AdjoinLines`.
* `exists_instance`: all the hypotheses at once.

## Hypothesis checklist

| target | here |
|---|---|
| « any `(G, X)` » | ✓ rigid, `X` locally connected and Hausdorff, as for maximal atlases |
| « a `(G, X)`-manifold `N` » | ⚠ weakened: `N` may have singular points, so one can adjoin again; then `N` is locally connected, which is automatic without singular point |
| « countably many » | ⚠ weakened: any `I`; countable only for the countable basis |
| « when the gluing is Hausdorff » | ⚠ not needed: existence, uniqueness and the singular set hold without it. It is a property of the space, `t2Space_iff` |
| `N` and the `E i` not empty | ⚠ not needed. If `N` is not empty, a family with an empty `E i` does not exist: an isomorphism onto an open set has an inverse |
| the `E i` locally connected | ✓ carried; it is in the definition of a singular manifold |
| « its regular part is `N` and its singular set the disjoint union of the `Sing(E i)` » | ✓ |

## SCOPE (disclosed)

* **(a)** The types of the adjoined points are those they have in `E i`, since the `E i` are open parts; for sheets this is
  `GX.Leaf.HasSheetType.of_isIsoEmbedding`, in `GX.BBS.SectorGluing`.
* **(b)** That every singular manifold covered by compatible embeddings of `N` and of the `E i`, with disjoint singular sets, is the glued space is
  `GX.Adjoin.exists_homeomorph`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace

universe u w

namespace GX

namespace SingularChartStructure

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] {M : Type*} [TopologicalSpace M]

/-- Two singular `(G, X)`-structures for which the identity is an isomorphism are equal. -/
theorem eq_of_isIso_refl {U U' : SingularGXStructure G X M}
    (h : U.toChartStructure.IsIso U'.toChartStructure (OpenPartialHomeomorph.refl M)) : U = U' := by
  rw [← U.toSingularGXStructure_toChartStructure, ← U'.toSingularGXStructure_toChartStructure]
  exact (toSingularGXStructure_eq_iff _ _).2 (isIso_refl_iff.1 h).1

/-- Two singular `(G, X)`-structures on `M` for which the same family of maps, which cover `M`, are embeddings of the same
structures are equal. -/
theorem eq_of_isIsoEmbedding {K : Type*} {P : K → Type*} [∀ k, TopologicalSpace (P k)]
    {A : ∀ k, SingularChartStructure G X (P k)} {f : ∀ k, P k → M} (hcov : ∀ z, ∃ k x, f k x = z)
    {U U' : SingularGXStructure G X M} (h : ∀ k, (A k).IsIsoEmbedding U.toChartStructure (f k))
    (h' : ∀ k, (A k).IsIsoEmbedding U'.toChartStructure (f k)) : U = U' := by
  refine eq_of_isIso_refl (isIso_of_eventually_eq fun z _ => ?_)
  obtain ⟨k, x, rfl⟩ := hcov z
  obtain ⟨χ, hs, hχ, hi⟩ := h' k
  exact (h k).exists_isIso_eventually_eq (hs ▸ mem_univ x) hi fun w => by rw [hχ]; rfl

end SingularChartStructure

namespace Adjoin

section General

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {I : Type w} {N : Type u} [TopologicalSpace N] {E : I → Type u} [∀ i, TopologicalSpace (E i)]

/-- Each `E i` is not empty: `j i` has an inverse defined on `N`. -/
theorem nonempty_piece [Nonempty N] {A : SingularChartStructure G X N} {B : ∀ i, SingularChartStructure G X (E i)}
    {j : ∀ i, (B i).regOpens → N} (hj : ∀ i, ((B i).restrictOpens (B i).regOpens).IsIsoEmbedding A (j i)) (i : I) :
    Nonempty (E i) := by
  obtain ⟨ψ, -⟩ := hj i
  exact ⟨(ψ.symm (Classical.arbitrary N)).1⟩

end General

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] {I : Type w} {N : Type u} [TopologicalSpace N]
  {E : I → Type u} [∀ i, TopologicalSpace (E i)]
  {S : SingularGXStructure G X N} {T : ∀ i, SingularGXStructure G X (E i)}
  {j : ∀ i, (T i).toChartStructure.regOpens → N}
  (hj : ∀ i, ((T i).toChartStructure.restrictOpens (T i).toChartStructure.regOpens).IsIsoEmbedding S.toChartStructure (j i))

omit [T2Space X] [IsRigidAction G X] in
/-- **The marks of the glued structure are skeletal.** -/
theorem isSkeletal_glued [LocallyConnectedSpace N] [∀ i, LocallyConnectedSpace (E i)] : IsSkeletal (glued hj).sing := by
  -- each point has small open neighbourhoods which meet the regular part in a connected set
  have key : ∀ z : Space hj, ∀ W ∈ 𝓝 z, ∃ O ⊆ W, IsOpen O ∧ z ∈ O ∧ IsPreconnected (O ∩ (glued hj).singᶜ) ∧
      (O ∩ (glued hj).singᶜ).Nonempty := by
    have step : ∀ {Q : Type u} [TopologicalSpace Q] [LocallyConnectedSpace Q] (U : SingularGXStructure G X Q)
        {f : Q → Space hj} (_ : IsOpenEmbedding f) (_ : ∀ x, f x ∈ (glued hj).sing ↔ x ∈ U.toChartStructure.sing) (x : Q),
        ∀ W ∈ 𝓝 (f x), ∃ O ⊆ W, IsOpen O ∧ f x ∈ O ∧ IsPreconnected (O ∩ (glued hj).singᶜ) ∧
          (O ∩ (glued hj).singᶜ).Nonempty := by
      intro Q _ _ U f hf hs x W hW
      obtain ⟨B, hB, hBo, hxB, hBc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance x _
        (hf.continuous.continuousAt.preimage_mem_nhds hW)
      have hP : IsPortly (U.toChartStructure.sing)ᶜ := U.isSkeletal_toChartStructure
      have he : f '' B ∩ (glued hj).singᶜ = f '' (B ∩ (U.toChartStructure.sing)ᶜ) := by
        ext z
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, h⟩
          exact ⟨y, ⟨hy, fun h' => h ((hs y).2 h')⟩, rfl⟩
        · rintro ⟨y, ⟨hy, h⟩, rfl⟩
          exact ⟨⟨y, hy, rfl⟩, fun h' => h ((hs y).1 h')⟩
      refine ⟨f '' B, image_subset_iff.2 hB, hf.isOpenMap _ hBo, mem_image_of_mem f hxB, ?_, ?_⟩
      · rw [he]
        exact (hP.isPreconnected_inter hBo hBc.isPreconnected).image f hf.continuous.continuousOn
      · rw [he]
        exact (hP.dense.inter_open_nonempty B hBo ⟨x, hxB⟩).image f
    intro z
    rcases exists_rep hj z with ⟨y, rfl⟩ | ⟨i, x, -, rfl⟩
    · exact step S (isOpenEmbedding_inM hj) (inM_mem_sing_iff hj) y
    · exact step (T i) (isOpenEmbedding_inN hj i) (inN_mem_sing_iff hj i) x
  refine isSkeletal_of_local (glued hj).isClosed_sing fun z W hW => ?_
  obtain ⟨O, hO, hOo, hzO, hOc, hOn⟩ := key z W hW
  exact ⟨O, hOo, hzO, hO, hOn, hOc⟩

omit [T2Space X] in
/-- **No adjoined point becomes regular.** -/
theorem hasNoRemovableMark_glued [Nonempty N] : (glued hj).HasNoRemovableMark := by
  intro z hz hr
  rcases exists_rep hj z with ⟨y, rfl⟩ | ⟨i, x, -, rfl⟩
  · obtain ⟨ψ, hs, hψ, hI⟩ := isIsoEmbedding_inM hj
    have h1 := (hI.isRemovable_iff (hs ▸ mem_univ y)).1 (by rw [hψ]; exact hr)
    exact S.hasNoRemovableMark_toChartStructure y ((inM_mem_sing_iff hj y).1 hz) h1
  · haveI := nonempty_piece hj i
    obtain ⟨ψ, hs, hψ, hI⟩ := isIsoEmbedding_inN hj i
    have h1 := (hI.isRemovable_iff (hs ▸ mem_univ x)).1 (by rw [hψ]; exact hr)
    exact (T i).hasNoRemovableMark_toChartStructure x ((inN_mem_sing_iff hj i x).1 hz) h1

variable [LocallyConnectedSpace N] [∀ i, LocallyConnectedSpace (E i)]

/-- **The singular `(G, X)`-manifold obtained by adjoining the `E i` to `N`.** -/
@[reducible] def gxStructure : SingularGXStructure G X (Space hj) :=
  (glued hj).toSingularGXStructure (isSkeletal_glued hj)

theorem isIso_gxStructure [Nonempty N] :
    (glued hj).IsIso (gxStructure hj).toChartStructure (OpenPartialHomeomorph.refl _) := by
  refine SingularChartStructure.isIso_refl_iff.2 ⟨SingularChartStructure.isCompatible_toChartStructure _, ?_⟩
  exact ((SingularChartStructure.sing_toSingularGXStructure_eq_iff (isSkeletal_glued hj)).2
    (hasNoRemovableMark_glued hj)).symm

omit [TopologicalSpace N] [T2Space X] [IsRigidAction G X] [LocallyConnectedSpace N] [∀ i, LocallyConnectedSpace (E i)] in
/-- If `N` is empty, the `E i` are empty. -/
theorem isEmpty_piece [IsEmpty N] (j : ∀ i, (T i).toChartStructure.regOpens → N) (i : I) : IsEmpty (E i) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨y, hy⟩ := ((T i).isSkeletal_toChartStructure.dense).nonempty_iff.2 ⟨x⟩
  exact IsEmpty.false (j i ⟨y, hy⟩)

omit [T2Space X] [IsRigidAction G X] [LocallyConnectedSpace N] [∀ i, LocallyConnectedSpace (E i)] in
/-- If `N` is empty, so is the glued space. -/
theorem isEmpty_space [IsEmpty N] : IsEmpty (Space hj) := by
  refine ⟨fun z => ?_⟩
  rcases exists_rep hj z with ⟨y, -⟩ | ⟨i, x, -, -⟩
  · exact IsEmpty.false y
  · exact (isEmpty_piece j i).false x

omit [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] in
theorem isIsoEmbedding_of_isEmpty {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] [IsEmpty P] [IsEmpty Q]
    (A : SingularChartStructure G X P) (B : SingularChartStructure G X Q) (f : P → Q) : A.IsIsoEmbedding B f :=
  ⟨(Homeomorph.empty : P ≃ₜ Q).toOpenPartialHomeomorph, rfl, funext fun x => isEmptyElim x,
    fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- `N` embeds as a structure. -/
theorem isIsoEmbedding_gx_inM : S.toChartStructure.IsIsoEmbedding (gxStructure hj).toChartStructure (inM hj) := by
  rcases isEmpty_or_nonempty N with h | h
  · haveI := isEmpty_space hj
    exact isIsoEmbedding_of_isEmpty _ _ _
  · obtain ⟨ψ, hs, hψ, hI⟩ := isIsoEmbedding_inM hj
    refine ⟨ψ.trans (OpenPartialHomeomorph.refl _), ?_, by rw [OpenPartialHomeomorph.trans_refl]; exact hψ,
      hI.trans (isIso_gxStructure hj)⟩
    rw [OpenPartialHomeomorph.trans_refl]; exact hs

/-- The `E i` embed as structures. -/
theorem isIsoEmbedding_gx_inN (i : I) :
    (T i).toChartStructure.IsIsoEmbedding (gxStructure hj).toChartStructure (inN hj i) := by
  rcases isEmpty_or_nonempty N with h | h
  · haveI := isEmpty_space hj
    haveI := isEmpty_piece j i
    exact isIsoEmbedding_of_isEmpty _ _ _
  · haveI := nonempty_piece hj i
    obtain ⟨ψ, hs, hψ, hI⟩ := isIsoEmbedding_inN hj i
    refine ⟨ψ.trans (OpenPartialHomeomorph.refl _), ?_, by rw [OpenPartialHomeomorph.trans_refl]; exact hψ,
      hI.trans (isIso_gxStructure hj)⟩
    rw [OpenPartialHomeomorph.trans_refl]; exact hs

omit [LocallyConnectedSpace N] [∀ i, LocallyConnectedSpace (E i)] in
/-- **Uniqueness**: two structures on the glued space for which `N` and the `E i` embed are equal. -/
theorem gx_unique {U U' : SingularGXStructure G X (Space hj)}
    (h : S.toChartStructure.IsIsoEmbedding U.toChartStructure (inM hj) ∧
      ∀ i, (T i).toChartStructure.IsIsoEmbedding U.toChartStructure (inN hj i))
    (h' : S.toChartStructure.IsIsoEmbedding U'.toChartStructure (inM hj) ∧
      ∀ i, (T i).toChartStructure.IsIsoEmbedding U'.toChartStructure (inN hj i)) : U = U' := by
  refine SingularChartStructure.eq_of_isIsoEmbedding (K := Option I) (P := Piece N E)
    (A := str S.toChartStructure fun i => (T i).toChartStructure)
    (f := fun o => match o with | none => inM hj | some i => inN hj i) (fun z => ?_) ?_ ?_
  · rcases exists_rep hj z with ⟨y, hy⟩ | ⟨i, x, -, hx⟩
    · exact ⟨none, y, hy⟩
    · exact ⟨some i, x, hx⟩
  · rintro (_ | i)
    · exact h.1
    · exact h.2 i
  · rintro (_ | i)
    · exact h'.1
    · exact h'.2 i

omit [T2Space X] [IsRigidAction G X] [LocallyConnectedSpace N] [∀ i, LocallyConnectedSpace (E i)] in
/-- **The singular set**: the singular points of `N` and those of the `E i`. -/
theorem gx_sing {U : SingularGXStructure G X (Space hj)}
    (h : S.toChartStructure.IsIsoEmbedding U.toChartStructure (inM hj))
    (h' : ∀ i, (T i).toChartStructure.IsIsoEmbedding U.toChartStructure (inN hj i)) :
    U.toChartStructure.sing = inM hj '' S.toChartStructure.sing ∪ ⋃ i, inN hj i '' (T i).toChartStructure.sing := by
  ext z
  constructor
  · intro hz
    rcases exists_rep hj z with ⟨y, rfl⟩ | ⟨i, x, hx, rfl⟩
    · exact Or.inl ⟨y, (h.mem_sing_iff y).1 hz, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨i, x, hx, rfl⟩)
  · rintro (⟨y, hy, rfl⟩ | hz)
    · exact (h.mem_sing_iff y).2 hy
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hz
      exact ((h' i).mem_sing_iff x).2 hx

omit [T2Space X] [IsRigidAction G X] [LocallyConnectedSpace N] [∀ i, LocallyConnectedSpace (E i)] in
/-- Countably many pieces with a countable basis give a space with a countable basis. -/
theorem secondCountableTopology_space [Countable I] [SecondCountableTopology N] [∀ i, SecondCountableTopology (E i)] :
    SecondCountableTopology (Space hj) := by
  let f : ∀ o : Option I, Piece N E o → Space hj := fun o => match o with | none => inM hj | some i => inN hj i
  have hf : ∀ o, IsOpenEmbedding (f o)
    | none => isOpenEmbedding_inM hj
    | some i => isOpenEmbedding_inN hj i
  haveI : ∀ o, SecondCountableTopology (Piece N E o)
    | none => inferInstanceAs (SecondCountableTopology N)
    | some i => inferInstanceAs (SecondCountableTopology (E i))
  haveI : ∀ o, SecondCountableTopology (range (f o)) := fun o =>
    (hf o).isEmbedding.toHomeomorph.symm.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (fun o => (hf o).isOpen_range) (eq_univ_of_forall fun z => ?_)
  rcases exists_rep hj z with ⟨y, hy⟩ | ⟨i, x, -, hx⟩
  · exact mem_iUnion.2 ⟨none, y, hy⟩
  · exact mem_iUnion.2 ⟨some i, x, hx⟩

/-- **Adjoining singular pieces, for any rigid `(G, X)`.** Let `N` and the `E i`, `i ∈ I`, be singular `(G, X)`-manifolds, and `j i` an
isomorphism of the regular part of `E i` onto an open set of `N`. On the space `Space hj`, `N` and the `E i` glued by the
`j i`, there is one and only one structure of singular `(G, X)`-manifold for which `N` and the `E i` are open parts. Its
singular points are those of `N` and those of the `E i`. It has a countable basis if `I` is countable and the pieces have one. -/
theorem existsUnique_gx :
    (∃! U : SingularGXStructure G X (Space hj), S.toChartStructure.IsIsoEmbedding U.toChartStructure (inM hj) ∧
      ∀ i, (T i).toChartStructure.IsIsoEmbedding U.toChartStructure (inN hj i)) ∧
    (∀ U : SingularGXStructure G X (Space hj), (S.toChartStructure.IsIsoEmbedding U.toChartStructure (inM hj) ∧
      ∀ i, (T i).toChartStructure.IsIsoEmbedding U.toChartStructure (inN hj i)) →
        U.toChartStructure.sing = inM hj '' S.toChartStructure.sing ∪ ⋃ i, inN hj i '' (T i).toChartStructure.sing) ∧
    (Countable I → SecondCountableTopology N → (∀ i, SecondCountableTopology (E i)) → SecondCountableTopology (Space hj)) :=
  ⟨⟨gxStructure hj, ⟨isIsoEmbedding_gx_inM hj, isIsoEmbedding_gx_inN hj⟩, fun _ h =>
    gx_unique hj h ⟨isIsoEmbedding_gx_inM hj, isIsoEmbedding_gx_inN hj⟩⟩, fun _ h => gx_sing hj h.1 h.2,
    fun _ _ _ => secondCountableTopology_space hj⟩

omit [T2Space X] [IsRigidAction G X] [LocallyConnectedSpace N] [∀ i, LocallyConnectedSpace (E i)] in
include S in
/-- A manifold without singular point is locally connected. -/
theorem locallyConnectedSpace_of_sing_eq_empty (hS : S.toChartStructure.sing = ∅) : LocallyConnectedSpace N := by
  have h : ∀ x : N, ∃ e ∈ S.toChartStructure.atlas, x ∈ e.source := fun x =>
    S.toChartStructure.exists_chart (by rw [hS]; exact notMem_empty x)
  choose e he hxe using h
  letI : ChartedSpace X N := ⟨S.toChartStructure.atlas, e, hxe, he⟩
  exact ChartedSpace.locallyConnectedSpace X N

omit [LocallyConnectedSpace N] in
/-- **Adjoining sheets to a `(G, X)`-manifold.** The same when `N` has no singular point: the regular part of the new manifold is
`N`, an open dense part of it, and its singular set is the disjoint union of the `Sing(E i)`. The space is Hausdorff iff the
pieces are and the gluing is separated, `GX.Adjoin.t2Space_iff`. -/
theorem existsUnique_gx_of_regular (hS : S.toChartStructure.sing = ∅) :
    (∃! U : SingularGXStructure G X (Space hj), S.toChartStructure.IsIsoEmbedding U.toChartStructure (inM hj) ∧
      ∀ i, (T i).toChartStructure.IsIsoEmbedding U.toChartStructure (inN hj i)) ∧
    (∀ U : SingularGXStructure G X (Space hj), (S.toChartStructure.IsIsoEmbedding U.toChartStructure (inM hj) ∧
      ∀ i, (T i).toChartStructure.IsIsoEmbedding U.toChartStructure (inN hj i)) →
        U.toChartStructure.sing = ⋃ i, inN hj i '' (T i).toChartStructure.sing ∧
        U.toChartStructure.singᶜ = range (inM hj) ∧ Dense (range (inM hj))) ∧
    (Pairwise fun i k => Disjoint (inN hj i '' (T i).toChartStructure.sing) (inN hj k '' (T k).toChartStructure.sing)) ∧
    (Countable I → SecondCountableTopology N → (∀ i, SecondCountableTopology (E i)) → SecondCountableTopology (Space hj)) := by
  haveI := locallyConnectedSpace_of_sing_eq_empty hS
  obtain ⟨h1, h2, h3⟩ := existsUnique_gx hj
  refine ⟨h1, fun U hU => ?_, fun i k hik => disjoint_images hj hik, h3⟩
  have h4 := h2 U hU
  rw [hS, image_empty, empty_union] at h4
  have h5 : U.toChartStructure.singᶜ = range (inM hj) := by
    ext z
    constructor
    · intro hz
      rcases exists_rep hj z with ⟨y, rfl⟩ | ⟨i, x, hx, rfl⟩
      · exact ⟨y, rfl⟩
      · exact absurd ((hU.2 i).mem_sing_iff x |>.2 hx) hz
    · rintro ⟨y, rfl⟩ hy
      have := (hU.1.mem_sing_iff y).1 hy
      rw [hS] at this; exact this
  exact ⟨h4, h5, h5 ▸ U.isSkeletal_toChartStructure.dense⟩

/-! ## An instance -/

section Instance

variable {Q : Type u} [TopologicalSpace Q]

/-- The regular part of a singular manifold, as a manifold without singular point. -/
@[reducible] def regManifold (U : SingularGXStructure G X Q) : SingularGXStructure G X U.toChartStructure.regOpens :=
  (U.toChartStructure.restrictOpens U.toChartStructure.regOpens).toSingularGXStructure (by
    have h : (U.toChartStructure.restrictOpens U.toChartStructure.regOpens).sing = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx => x.2 hx
    rw [h]; exact isSkeletal_empty)

/-- **All the hypotheses at once, with as many pieces as one wants**: for a singular manifold `Q` with a regular point, `N` its regular part,
`E i = Q` for every `i ∈ I`, and the identity as gluing maps. For one piece this gives back `Q`; for two it is not Hausdorff if
`Q` has a singular point (by hand, `GX.Adjoin.t2Space_iff`). -/
theorem exists_instance (U : SingularGXStructure G X Q) [Nonempty U.toChartStructure.regOpens] (I : Type w) :
    (regManifold U).toChartStructure.sing = ∅ ∧
      ∀ _ : I, (U.toChartStructure.restrictOpens U.toChartStructure.regOpens).IsIsoEmbedding (regManifold U).toChartStructure id := by
  have h : (U.toChartStructure.restrictOpens U.toChartStructure.regOpens).sing = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx => x.2 hx
  have hs : (regManifold U).toChartStructure.sing = ∅ := subset_empty_iff.1
    ((SingularChartStructure.sing_toSingularGXStructure_subset _).trans h.subset)
  refine ⟨hs, fun _ => ⟨OpenPartialHomeomorph.refl _, rfl, rfl, ?_⟩⟩
  exact SingularChartStructure.isIso_refl_iff.2 ⟨SingularChartStructure.isCompatible_toChartStructure _, h.trans hs.symm⟩

end Instance

end Adjoin

end GX
