import Causal.GXSingularGlue
import Causal.Remarks.SingularRigid
import Causal.Remarks.BranchedOpen.Fibres
import Causal.Remarks.SingularRowsDiamondPast
import Causal.CBG.A2Facts

/-!
# The `E_{≥0}`-structures satisfy every field of `Causal.CBG.Geometry` but the restart

Programme target `T-loc-singular-pregeometry`, for `theo:CBG` (`ETT.tex:1884`) at every singular flat spacetime, BTZ lines
included. **No label is marked.** Cited, `ETT.tex:2000–2001`, of the gluing of two Cauchy extensions:

> The quotient $\ppcm$ is a $\mass{\geq0}$-manifold by construction --- the charts of $M_1$ and $M_2$
> descend

The pre-geometry is `Causal.SingularRigid.massPreGeometry` as it stands: the singular `(Isom(E^{1,2}), E^{1,2})`-structures of
DEC-25 covered by the models `E_κ`, `κ ≥ 0`, their natural causality, and the morphisms `IsMorOn`.

* **`exists_massStr_of_charts`**: charts `σ i : N ⇀ E i` into `E_{≥0}`-manifolds, covering `N`, with changes a.e.
  isomorphism charts, give `N` an `E_{≥0}`-structure for which they are a.e. isomorphism charts.
* `massRestrict`, `isMor_massRestrict_iff`; `massTransport`, `isMor_massTransport`; **`exists_massGlue`**: the fields `restrict`,
  `isMor_corestrict_iff`, `transport`, `isMor_transport`, `glue`. The gluing asks neither a Hausdorff nor a connected space.
* **The causality of the glued structure is the glued causality**: `causality_eq_generated_of_glue` (it is generated, in the
  sense of `def:precausality_generated_notation_lemma`, by the causalities of the pieces carried along the embeddings)
  and `eq_causality_of_glue` (it is the only causality for which the embeddings are abstract `𝕄≥0`-morphisms).
* `massGlue_restrict`: the open subsets of a cover satisfy the hypotheses of the gluing, which gives back the structure.
* `massStr_a2Facts` and `massStr_secondCountable_of_cauchy`: the facts A2.
* **`massGeometry hf hp`**: the `Causal.CBG.Geometry` of all `E_{≥0}`-manifolds, from the two restarts `RestartFuture`,
  `RestartPast`, which are the fields `restart_future`, `restart_past` of `Causal.CBG.Geometry` word for word. Every other field,
  `rigid` included, is proved.

## Hypothesis checklist

| paper, or field | here |
|---|---|
| singular flat spacetimes, `E_{≥0}`-manifolds | ✓ `MassStr` (DEC-25); natural causality `atlasCausality` |
| `glue`: `Z` Hausdorff, preconnected | ⚠ weakened: not used (`exists_massGlue`) |
| `glue`: the transitions are morphisms `M i → M j` on `e_i⁻¹(e_j(M_j))` | ✓ carried |
| `glue`: a piece may be empty | ✓ the empty pieces are dropped, their embedding is a morphism vacuously |
| A2: globally hyperbolic, Hausdorff, connected, second countable | ✓ carried by the field; global hyperbolicity used for the time function, the slabs and `K⁻`; second countability not asked by `secondCountable_of_cauchy` |
| the restarts | hypotheses of `massGeometry` (T-loc-singular-restart), nothing else is |

## SCOPE (disclosed)

* `massGeometry` is no instance of `theo:CBG`: the restarts are not proved here, and it is not shown here that
  they can be. They are asked of all `E_{≥0}`-manifolds at once: one manifold for which they fail would make
  `massGeometry` void.
* `transport` and the glued structure are chosen (`Classical.choose`); they are unique
  (`massStr_ext_of_isMor`: at most one `E_{≥0}`-structure makes a covering family of open embeddings morphisms).
* The gluing of the atlases, for any `(G,X)`, is `Causal.exists_singularGXStructure_of_charts_family`
  (`Causal.GXSingularGlue`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Function

namespace SingularRigid

universe u v

/-! ### `E_{≥0}`-manifolds: topology, open subsets, charts into several pieces -/

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

/-- An `E_{≥0}`-manifold is locally connected: it is locally homeomorphic to `ℝ × ℂ`. -/
theorem locallyConnectedSpace_of_covered (hcov : SFALocal.MassACovered M) : LocallyConnectedSpace M := by
  obtain ⟨C, hC, -⟩ := EModelsBPrime.massA_singular_all hcov
  choose χ hχ _ _ _ using BranchedOpen.exists_target_chart hcov hC
  letI : ChartedSpace (ℝ × ℂ) M :=
    { atlas := range χ
      chartAt := χ
      mem_chart_source := hχ
      chart_mem_atlas := fun x => mem_range_self x }
  exact ChartedSpace.locallyConnectedSpace (ℝ × ℂ) M

/-- An open subset of an `E_{≥0}`-manifold is one. -/
theorem massACovered_opens (hcov : SFALocal.MassACovered M) (W : Opens M) : SFALocal.MassACovered W := by
  intro x hx
  have hx' : (x : M) ∈ Sing (Flat.isom 2) (Minkowski 2) M := by rw [sing_opensSingular] at hx; exact hx
  obtain ⟨o, e, he, hxe⟩ := hcov _ hx'
  have hv : IsAEChart (Flat.isom 2) (Minkowski 2) (W.openPartialHomeomorphSubtypeCoe ⟨x⟩) :=
    isAEChart_of_isAEMorphism_of_isLocalHomeomorph (isAEMorphism_opensSingular_val W)
      W.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph rfl
  refine ⟨o, (W.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans e, hv.trans he, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨by simp, hxe⟩

end Manifold

section Charts

variable {N : Type u} [TopologicalSpace N] {ι : Type*} {E : ι → Type v} [∀ i, TopologicalSpace (E i)]
  [∀ i, SingularGXStructure (Flat.isom 2) (Minkowski 2) (E i)]

/-- **An `E_{≥0}`-structure from charts into `E_{≥0}`-manifolds**, which cover `N` and whose changes are a.e.
isomorphism charts. -/
theorem exists_massStr_of_charts (hE : ∀ i, SFALocal.MassACovered (E i))
    (σ : ∀ i, OpenPartialHomeomorph N (E i)) (hcov : ∀ x, ∃ i, x ∈ (σ i).source)
    (hσ : ∀ i j, IsAEChart (Flat.isom 2) (Minkowski 2) ((σ i).symm.trans (σ j))) :
    ∃ t : MassStr N, letI := t.1; ∀ i, IsAEChart (Flat.isom 2) (Minkowski 2) (σ i) := by
  haveI := fun i => locallyConnectedSpace_of_covered (hE i)
  obtain ⟨S, hS⟩ := exists_singularGXStructure_of_charts_family (G := Flat.isom 2) (X := Minkowski 2) σ hσ
    (isPortly_of_charts σ hcov hσ)
  letI := S
  refine ⟨⟨S, fun x hx => ?_⟩, hS⟩
  obtain ⟨i, hi⟩ := hcov x
  obtain ⟨o, ψ, hψ, hxψ⟩ := hE i (σ i x) fun h => hx (((hS i).mem_reg_iff hi).2 h)
  exact ⟨o, (σ i).trans ψ, (hS i).trans hψ, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hi, hxψ⟩⟩

end Charts

/-! ### Restriction and transport -/

section Structures

variable {M M' N : Type u} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N]

/-- **The structure induced on an open subset** (field `restrict`). -/
noncomputable def massRestrict (s : massPreGeometry.{u}.Str M) (W : Opens M) : massPreGeometry.{u}.Str W :=
  letI := s.1; ⟨opensSingularGXStructure W, massACovered_opens s.2 W⟩

/-- Field `isMor_corestrict_iff`. -/
theorem isMor_massRestrict_iff (s : massPreGeometry.{u}.Str M) (W : Opens M) (t : massPreGeometry.{u}.Str N)
    (V : Opens N) (g : N → W) :
    massPreGeometry.IsMor t (massRestrict s W) V g ↔ massPreGeometry.IsMor t s V (Subtype.val ∘ g) := by
  letI := s.1; letI := t.1
  exact isMorOn_corestrict_iff

theorem exists_massTransport (e : M ≃ₜ M') (s : massPreGeometry.{u}.Str M) :
    ∃ t : massPreGeometry.{u}.Str M', massPreGeometry.IsMor s t ⊤ e := by
  letI := s.1
  have hid : (e.symm.toOpenPartialHomeomorph.symm.trans e.symm.toOpenPartialHomeomorph) =
      OpenPartialHomeomorph.refl M := by
    ext x <;> simp
  obtain ⟨t, ht⟩ := exists_massStr_of_charts (ι := Unit) (E := fun _ => M) (fun _ => s.2)
    (fun _ => e.symm.toOpenPartialHomeomorph) (fun x => ⟨(), trivial⟩)
    (fun _ _ => by rw [hid]; exact isAEChart_refl)
  letI := t.1
  exact ⟨t, fun x _ => ⟨_, (ht ()).symm, trivial, Eventually.of_forall fun _ => rfl⟩⟩

/-- **The structure transported by a homeomorphism** (field `transport`). -/
noncomputable def massTransport (e : M ≃ₜ M') (s : massPreGeometry.{u}.Str M) : massPreGeometry.{u}.Str M' :=
  (exists_massTransport e s).choose

/-- Field `isMor_transport`. -/
theorem isMor_massTransport (e : M ≃ₜ M') (s : massPreGeometry.{u}.Str M) :
    massPreGeometry.IsMor s (massTransport e s) ⊤ e :=
  (exists_massTransport e s).choose_spec

end Structures

/-! ### Gluing -/

section Glue

/-- The inverse of an open embedding of a non-empty piece, as a chart of `Z`. -/
theorem exists_pieceChart {A Z : Type u} [TopologicalSpace A] [TopologicalSpace Z] {k : A → Z}
    (hk : IsOpenEmbedding k) [Nonempty A] : ∃ σ : OpenPartialHomeomorph Z A, σ.source = range k ∧
      σ.target = univ ∧ (∀ a, σ (k a) = a) ∧ ∀ a, σ.symm a = k a := by
  refine ⟨(hk.toOpenPartialHomeomorph k).symm, ?_, ?_, fun a => hk.toOpenPartialHomeomorph_left_inv k, fun a => ?_⟩
  · simp
  · simp
  · simp

variable {Z : Type u} [TopologicalSpace Z] {ι : Type u} {M : ι → Type u} [∀ i, TopologicalSpace (M i)]
  {s : ∀ i, massPreGeometry.{u}.Str (M i)} {e : ∀ i, M i → Z}

/-- A chart inverse to a morphism which is an open embedding is an a.e. isomorphism chart. -/
theorem isAEChart_pieceChart {A : Type u} [TopologicalSpace A] {s : massPreGeometry.{u}.Str A}
    {t : massPreGeometry.{u}.Str Z} {k : A → Z} (h : massPreGeometry.IsMor s t ⊤ k)
    {σ : OpenPartialHomeomorph Z A} (hσ : ∀ a, σ.symm a = k a) :
    letI := s.1; letI := t.1; IsAEChart (Flat.isom 2) (Minkowski 2) σ := by
  letI := s.1; letI := t.1
  have : IsAEChart (Flat.isom 2) (Minkowski 2) σ.symm := isAEChart_of_locally fun a _ => by
    obtain ⟨χ, hχ, haχ, he⟩ := h a trivial
    exact ⟨χ, hχ, haχ, he.mono fun b hb => (hσ b).trans hb⟩
  exact this.symm

/-- **Gluing** (field `glue`, for any space `Z`): pieces with `E_{≥0}`-structures, open-embedded in `Z`, covering it, with
transitions which are morphisms, glue to an `E_{≥0}`-structure on `Z` for which the embeddings are morphisms. -/
theorem exists_massGlue (s : ∀ i, massPreGeometry.{u}.Str (M i)) (e : ∀ i, M i → Z)
    (he : ∀ i, IsOpenEmbedding (e i)) (hcov : ∀ z, ∃ i, z ∈ range (e i))
    (htrans : ∀ i j, ∃ φ : M i → M j,
      massPreGeometry.IsMor (s i) (s j)
        ⟨e i ⁻¹' range (e j), (he j).isOpen_range.preimage (he i).continuous⟩ φ ∧
        ∀ x, e i x ∈ range (e j) → e j (φ x) = e i x) :
    ∃ t : massPreGeometry.{u}.Str Z, ∀ i, massPreGeometry.IsMor (s i) t ⊤ (e i) := by
  -- the non-empty pieces
  let J := {i : ι // Nonempty (M i)}
  letI : ∀ j : J, SingularGXStructure (Flat.isom 2) (Minkowski 2) (M j.1) := fun j => (s j.1).1
  have hch : ∀ j : J, ∃ σ : OpenPartialHomeomorph Z (M j.1), σ.source = range (e j.1) ∧ σ.target = univ ∧
      (∀ a, σ (e j.1 a) = a) ∧ ∀ a, σ.symm a = e j.1 a := fun j =>
    haveI := j.2; exists_pieceChart (he j.1)
  choose σ hσs hσt hσ hσi using hch
  have hchange : ∀ i j : J, IsAEChart (Flat.isom 2) (Minkowski 2) ((σ i).symm.trans (σ j)) := by
    intro i j
    obtain ⟨φ, hφ, hφe⟩ := htrans i.1 j.1
    have hφ' : IsMorOn (Flat.isom 2) (Minkowski 2)
      (⟨e i.1 ⁻¹' range (e j.1), (he j.1).isOpen_range.preimage (he i.1).continuous⟩ : Opens (M i.1)) φ := hφ
    refine isAEChart_of_locally fun x hx => ?_
    rw [OpenPartialHomeomorph.trans_source] at hx
    have hxr : e i.1 x ∈ range (e j.1) := by
      have h1 : (σ i).symm x ∈ (σ j).source := hx.2
      rwa [hσi, hσs] at h1
    obtain ⟨χ, hχ, hxχ, hev⟩ := hφ' x hxr
    refine ⟨χ, hχ, hxχ, ?_⟩
    filter_upwards [hev, ((he j.1).isOpen_range.preimage (he i.1).continuous).mem_nhds hxr] with y h1 h2
    show σ j ((σ i).symm y) = χ y
    rw [hσi, ← h1, ← hφe y h2, hσ]
  obtain ⟨t, ht⟩ := exists_massStr_of_charts (fun j : J => (s j.1).2) σ (fun z => by
    obtain ⟨i, x, hx⟩ := hcov z
    exact ⟨⟨i, ⟨x⟩⟩, by rw [hσs]; exact ⟨x, hx⟩⟩) hchange
  letI := t.1
  refine ⟨t, fun i x _ => ?_⟩
  exact ⟨(σ ⟨i, ⟨x⟩⟩).symm, (ht ⟨i, ⟨x⟩⟩).symm, by
    show x ∈ (σ ⟨i, ⟨x⟩⟩).target; rw [hσt]; trivial, Eventually.of_forall fun y => (hσi ⟨i, ⟨x⟩⟩ y).symm⟩

/-- **Uniqueness**: at most one `E_{≥0}`-structure on `Z` makes a covering family of open embeddings morphisms. -/
theorem massStr_ext_of_isMor (he : ∀ i, IsOpenEmbedding (e i)) (hcov : ∀ z, ∃ i, z ∈ range (e i))
    {t t' : massPreGeometry.{u}.Str Z} (h : ∀ i, massPreGeometry.IsMor (s i) t ⊤ (e i))
    (h' : ∀ i, massPreGeometry.IsMor (s i) t' ⊤ (e i)) : t = t' := by
  letI : ∀ j : {i : ι // Nonempty (M i)}, SingularGXStructure (Flat.isom 2) (Minkowski 2) (M j.1) :=
    fun j => (s j.1).1
  have hch : ∀ j : {i : ι // Nonempty (M i)}, ∃ σ : OpenPartialHomeomorph Z (M j.1), σ.source = range (e j.1) ∧
      σ.target = univ ∧ (∀ a, σ (e j.1 a) = a) ∧ ∀ a, σ.symm a = e j.1 a := fun j =>
    haveI := j.2; exists_pieceChart (he j.1)
  choose σ hσs hσt hσ hσi using hch
  refine Subtype.ext (singularGXStructure_ext_of_charts (G := Flat.isom 2) (X := Minkowski 2) σ (fun z => ?_)
    (fun j => isAEChart_pieceChart (h j.1) (hσi j)) fun j => isAEChart_pieceChart (h' j.1) (hσi j))
  obtain ⟨i, x, hx⟩ := hcov z
  exact ⟨⟨i, ⟨x⟩⟩, by rw [hσs]; exact ⟨x, hx⟩⟩

/-! ### The causality of the glued structure -/

/-- **The relations of the glued structure on a piece are those of the piece.** -/
theorem rel_iff_of_glue (he : ∀ i, IsOpenEmbedding (e i)) {C : Causality Z}
    (h : ∀ i, IsEMorphism (massPreGeometry.causality (s i)) C (e i)) (i : ι) {V : Opens Z}
    (hV : (V : Set Z) ⊆ range (e i)) (x y : M i) :
    (C.le V (e i x) (e i y) ↔
      (massPreGeometry.causality (s i)).le ⟨e i ⁻¹' V, V.isOpen.preimage (he i).continuous⟩ x y) ∧
    (C.lt V (e i x) (e i y) ↔
      (massPreGeometry.causality (s i)).lt ⟨e i ⁻¹' V, V.isOpen.preimage (he i).continuous⟩ x y) := by
  set V' : Opens (M i) := ⟨e i ⁻¹' V, V.isOpen.preimage (he i).continuous⟩
  have himg : (V : Set Z) = e i '' V' := by
    show (V : Set Z) = e i '' (e i ⁻¹' V)
    rw [image_preimage_eq_inter_range, inter_eq_left.2 hV]
  have hback := fun hx hy => IsEMorphismOn.rel_of_glues (h i) (he i).injective.injOn (V := V') le_top himg (C.glues V)
    (x := x) (y := y) hx hy
  exact ⟨⟨fun hr => (hback (C.le_mem_left hr) (C.le_mem_right hr)).1 hr,
      fun hr => (h i).map_le V' V le_top (fun _ hz => hz) hr⟩,
    ⟨fun hr => (hback (C.lt_mem_left hr) (C.lt_mem_right hr)).2 hr,
      fun hr => (h i).map_lt V' V le_top (fun _ hz => hz) hr⟩⟩

/-- **The causality of the glued structure is the only one** for which the embeddings of the pieces are abstract
`𝕄≥0`-morphisms. -/
theorem eq_causality_of_glue (he : ∀ i, IsOpenEmbedding (e i)) (hcov : ∀ z, ∃ i, z ∈ range (e i))
    {t : massPreGeometry.{u}.Str Z} (ht : ∀ i, massPreGeometry.IsMor (s i) t ⊤ (e i)) {C : Causality Z}
    (h : ∀ i, IsEMorphism (massPreGeometry.causality (s i)) C (e i)) : C = massPreGeometry.causality t := by
  refine eq_of_agreeOn_locally C.absolutelyMinimal (Causality.absolutelyMinimal _) fun z => ?_
  obtain ⟨i, hi⟩ := hcov z
  refine ⟨⟨range (e i), (he i).isOpen_range⟩, hi, fun V hV a b => ?_⟩
  have key : ∀ a ∈ V, ∀ b ∈ V, (C.le V a b ↔ (massPreGeometry.causality t).le V a b) ∧
      (C.lt V a b ↔ (massPreGeometry.causality t).lt V a b) := by
    intro a ha b hb
    obtain ⟨x, rfl⟩ := hV ha
    obtain ⟨y, rfl⟩ := hV hb
    have h1 := rel_iff_of_glue he h i hV x y
    have h2 := rel_iff_of_glue he (fun i => massPreGeometry_isEMorphismOn (ht i)) i hV x y
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  exact ⟨⟨fun hr => (key _ (C.le_mem_left hr) _ (C.le_mem_right hr)).1.1 hr,
      fun hr => (key _ (Precausality.le_mem_left _ hr) _ (Precausality.le_mem_right _ hr)).1.2 hr⟩,
    ⟨fun hr => (key _ (C.lt_mem_left hr) _ (C.lt_mem_right hr)).2.1 hr,
      fun hr => (key _ (Precausality.lt_mem_left _ hr) _ (Precausality.lt_mem_right _ hr)).2.2 hr⟩⟩

/-- **The causality of the glued structure is the glued causality**: it is generated
(`def:precausality_generated_notation_lemma`) by the causalities of the pieces, carried to their images along charts
`σ i` inverse to the embeddings (so no piece is empty if `Z` is not; with empty pieces, `eq_causality_of_glue`). -/
theorem causality_eq_generated_of_glue {t : massPreGeometry.{u}.Str Z}
    (ht : ∀ i, massPreGeometry.IsMor (s i) t ⊤ (e i)) (σ : ∀ i, OpenPartialHomeomorph Z (M i))
    (hσi : ∀ i a, (σ i).symm a = e i a) (hσ : ∀ z, ∃ i, z ∈ chartSource (σ i)) :
    massPreGeometry.causality t = Causality.generated (fun i => chartSource (σ i)) hσ
      fun i => (massPreGeometry.causality (s i)).chartTransport (σ i) := by
  refine SingularGeneral.eq_generated_of_agreeOn hσ fun i V hV x y => ?_
  letI := t.1; letI := (s i).1
  exact (chartIso_of_isAEChart (s i).2 (isAtlas_massPreGeometry t) (isAtlas_massPreGeometry (s i))
    (isAEChart_pieceChart (ht i) (hσi i))).agree
      ((massPreGeometry.causality (s i)).chartTransport_chartIso (σ i)) hV x y

/-- The inclusion of an open subset is a morphism. -/
theorem isMor_massRestrict_val {N : Type u} [TopologicalSpace N] (s : massPreGeometry.{u}.Str N) (W : Opens N) :
    massPreGeometry.IsMor (massRestrict s W) s ⊤ (Subtype.val : W → N) :=
  (isMor_massRestrict_iff s W (massRestrict s W) ⊤ id).1 (massPreGeometry_laws.2.2.1 _ ⊤)

/-- **The hypotheses of the gluing are satisfiable, and it gives back the structure**: the open subsets of a cover of an
`E_{≥0}`-manifold, with the induced structures, satisfy the hypotheses of `exists_massGlue`, and the glued structure is
the given one. -/
theorem massGlue_restrict {N : Type u} [TopologicalSpace N] (s : massPreGeometry.{u}.Str N) (W : ι → Opens N)
    [∀ i, Nonempty (W i)] (hW : ∀ z, ∃ i, z ∈ W i) :
    (∀ i j, ∃ φ : W i → W j, massPreGeometry.IsMor (massRestrict s (W i)) (massRestrict s (W j))
      ⟨(Subtype.val : W i → N) ⁻¹' range (Subtype.val : W j → N),
        (W j).isOpen.isOpenEmbedding_subtypeVal.isOpen_range.preimage continuous_subtype_val⟩ φ ∧
        ∀ x : W i, (x : N) ∈ range (Subtype.val : W j → N) → (φ x : N) = x) ∧
    ∀ t : massPreGeometry.{u}.Str N, (∀ i, massPreGeometry.IsMor (massRestrict s (W i)) t ⊤ (Subtype.val : W i → N)) →
      t = s := by
  classical
  refine ⟨fun i j => ?_, fun t ht => massStr_ext_of_isMor
    (fun i => (W i).isOpen.isOpenEmbedding_subtypeVal) (fun z => ?_) ht fun i => isMor_massRestrict_val s (W i)⟩
  · let φ : W i → W j := fun x => if hx : (x : N) ∈ W j then ⟨x, hx⟩ else Classical.arbitrary _
    have hφ : ∀ x : W i, (x : N) ∈ range (Subtype.val : W j → N) → (φ x : N) = x := by
      rintro x ⟨y, hy⟩
      have hx : (x : N) ∈ W j := hy ▸ y.2
      simp only [φ, dif_pos hx]
    refine ⟨φ, (isMor_massRestrict_iff _ _ _ _ _).2 ?_, hφ⟩
    exact massPreGeometry_laws.2.2.2.2.1 (massPreGeometry_laws.1 (isMor_massRestrict_val s (W i)) le_top)
      fun x hx => (hφ x hx).symm
  · obtain ⟨i, hi⟩ := hW z
    exact ⟨i, ⟨z, hi⟩, rfl⟩

end Glue

/-! ### The facts A2 -/

section A2

variable {M : Type u} [TopologicalSpace M]

/-- **The facts A2 at every globally hyperbolic `E_{≥0}`-manifold** (Hausdorff, second countable), BTZ points
included: the fields `causallyArcConnected`, …, `isCompact_Jminus_inter_Jplus` of `Causal.CBG.Geometry`. -/
theorem massStr_a2Facts [T2Space M] [SecondCountableTopology M] (s : massPreGeometry.{u}.Str M)
    (hG : (massPreGeometry.causality s).GloballyHyperbolic) :
    CBG.A2Facts (massPreGeometry.causality s) (massSing s 0) := by
  letI := s.1
  have hC := isAtlas_massPreGeometry s
  have h := SFAManifolds.singularFlatAxioms_of_isAtlasCausalityDEC25 s.2 hC
  exact
  { causallyArcConnected := h.causallyArcConnected
    tarentin := h.tarentin
    pushUp := h.pushUp
    stronglyTarentinFuture := h.mem_Zplus
    stronglyTarentinPast := fun p hp => (h.mem_Zminus_iff p).2 hp
    chronalPastEmpty := h.Iminus_eq_empty
    kPast := fun p hp => Causality.Kminus_eq_Jminus_diff hG.1 (h.singularPastAt p hp)
    kPastDense := fun _ _ x hpx => (h.K_densite_sing x).2 (Precausality.mem_Jminus_singleton.2 hpx)
    timeFunction := hG.hasTimeFunction h.tarentin
    isCompact_Jplus_inter_Jminus := fun _ hS p =>
      SingularRowsDiamond.isCompact_Jplus_inter_Jminus_of_isAtlasCausalityDEC25 s.2 hC hG hS p
    isCompact_Jminus_inter_Jplus := fun _ hS p =>
      SingularRowsDiamondPast.isCompact_Jminus_inter_Jplus_of_isAtlasCausalityDEC25 s.2 hC hG hS p }

/-- Field `secondCountable_of_cauchy`: second countability from a Cauchy surface, not asked of `M`. -/
theorem massStr_secondCountable_of_cauchy [T2Space M] [ConnectedSpace M] (s : massPreGeometry.{u}.Str M)
    (hG : (massPreGeometry.causality s).GloballyHyperbolic) (S : Set M)
    (hS : (massPreGeometry.causality s).IsCauchySurface S) (hSc : SecondCountableTopology S) :
    SecondCountableTopology M :=
  letI := s.1
  SingularRowsSecondCountable.secondCountable_of_cauchy_of_isAtlasCausalityDEC25 s.2 (isAtlas_massPreGeometry s)
    hG S hS hSc

end A2

/-! ### The geometry, from the two restarts -/

/-- **The restart in the future** for the `E_{≥0}`-structures: the field `restart_future` of `Causal.CBG.Geometry`
(`prop:Cauchy_non_max`, `ETT.tex:2178`). -/
def RestartFuture : Prop :=
  ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
    [SecondCountableTopology N] (s : massPreGeometry.{u}.Str M) (t : massPreGeometry.{u}.Str N) (U : Opens M)
    (ψ : M → N) (S : Set M) (h : massPreGeometry.IsMor s t U ψ), InjOn ψ U →
    (massPreGeometry.causality s).GloballyHyperbolic → (massPreGeometry.causality t).GloballyHyperbolic →
    (massPreGeometry.causality s).GloballyHyperbolicOn U →
    (massPreGeometry.causality t).GloballyHyperbolicOn
      ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl) →
    S ⊆ U → (massPreGeometry.causality s).IsCauchySurface S →
    (massPreGeometry.causality s).IsCauchySurfaceOn U S →
    (massPreGeometry.causality t).IsCauchySurface (ψ '' S) →
    (massPreGeometry.causality t).IsCauchySurfaceOn
      ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl) (ψ '' S) →
    ∀ p : M, ∀ q : N, p ∈ frontier (U : Set M) →
      (massPreGeometry.causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩
        (massPreGeometry.causality s).Jplus ⊤ S = {p} →
      MapClusterPt q (𝓝[(U : Set M)] p) ψ →
      ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ massPreGeometry.IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
        (massPreGeometry.causality s).GloballyHyperbolicOn U' ∧
        (massPreGeometry.causality s).IsCauchySurfaceOn U' S

/-- **The restart in the past**: the field `restart_past` of `Causal.CBG.Geometry`. -/
def RestartPast : Prop :=
  ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
    [SecondCountableTopology N] (s : massPreGeometry.{u}.Str M) (t : massPreGeometry.{u}.Str N) (U : Opens M)
    (ψ : M → N) (S : Set M) (h : massPreGeometry.IsMor s t U ψ), InjOn ψ U →
    (massPreGeometry.causality s).GloballyHyperbolic → (massPreGeometry.causality t).GloballyHyperbolic →
    (massPreGeometry.causality s).GloballyHyperbolicOn U →
    (massPreGeometry.causality t).GloballyHyperbolicOn
      ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl) →
    S ⊆ U → (massPreGeometry.causality s).IsCauchySurface S →
    (massPreGeometry.causality s).IsCauchySurfaceOn U S →
    (massPreGeometry.causality t).IsCauchySurface (ψ '' S) →
    (massPreGeometry.causality t).IsCauchySurfaceOn
      ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl) (ψ '' S) →
    ∀ p : M, ∀ q : N, p ∈ frontier (U : Set M) →
      (massPreGeometry.causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩
        (massPreGeometry.causality s).Jminus ⊤ S = {p} →
      MapClusterPt q (𝓝[(U : Set M)] p) ψ →
      ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ massPreGeometry.IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
        (massPreGeometry.causality s).GloballyHyperbolicOn U' ∧
        (massPreGeometry.causality s).IsCauchySurfaceOn U' S

/-- **The geometry of all `E_{≥0}`-manifolds, massive and BTZ lines together, from the two restarts**: every other field of
`Causal.CBG.Geometry` is proved. -/
noncomputable def massGeometry (hf : RestartFuture.{u}) (hp : RestartPast.{u}) : CBG.Geometry.{u} where
  toPreGeometry := massPreGeometry
  isMor_mono := massPreGeometry_laws.1
  isMor_of_locally := massPreGeometry_laws.2.1
  isMor_id := massPreGeometry_laws.2.2.1
  isMor_comp := massPreGeometry_laws.2.2.2.1
  isMor_congr := massPreGeometry_laws.2.2.2.2.1
  isEMorphismOn_of_isMor := massPreGeometry_isEMorphismOn
  absolutelyMinimalOn := massPreGeometry_laws.2.2.2.2.2.1
  isMor_inv := massPreGeometry_laws.2.2.2.2.2.2.1
  restrict := massRestrict
  isMor_corestrict_iff := isMor_massRestrict_iff
  transport := massTransport
  isMor_transport := isMor_massTransport
  glue _ _ s e he hcov htrans := exists_massGlue s e he hcov htrans
  rigid := massPreGeometry_laws.2.2.2.2.2.2.2.1
  sing := massSing
  isMor_sing := massPreGeometry_laws.2.2.2.2.2.2.2.2
  causallyArcConnected s hG := (massStr_a2Facts s hG).causallyArcConnected
  tarentin s hG := (massStr_a2Facts s hG).tarentin
  pushUp s hG := (massStr_a2Facts s hG).pushUp
  stronglyTarentinFuture s hG := (massStr_a2Facts s hG).stronglyTarentinFuture
  stronglyTarentinPast s hG := (massStr_a2Facts s hG).stronglyTarentinPast
  chronalPastEmpty s hG := (massStr_a2Facts s hG).chronalPastEmpty
  kPast s hG := (massStr_a2Facts s hG).kPast
  kPastDense s hG := (massStr_a2Facts s hG).kPastDense
  timeFunction s hG := (massStr_a2Facts s hG).timeFunction
  isCompact_Jplus_inter_Jminus s hG := (massStr_a2Facts s hG).isCompact_Jplus_inter_Jminus
  isCompact_Jminus_inter_Jplus s hG := (massStr_a2Facts s hG).isCompact_Jminus_inter_Jplus
  secondCountable_of_cauchy := massStr_secondCountable_of_cauchy
  restart_future := hf
  restart_past := hp

end SingularRigid

end Causal
