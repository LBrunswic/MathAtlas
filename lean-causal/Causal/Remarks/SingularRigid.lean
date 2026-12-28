import Causal.Remarks.SingularRigid.Morphism
import Causal.Remarks.SingularGeneral
import Causal.CBG.Geometry

/-!
# Rigidity of the morphisms of `E_{≥0}`-manifolds, and invariance of the type of a point

Programme target `T-loc-singular-rigid`, for `theo:CBG` (`ETT.tex:1884`) at every singular flat spacetime, BTZ lines
included. **No label is marked.** Cited, `rem:CBG_analytique` (`ETT.tex:1903–1911`):

> the structure $\left(\isom(\mass{}),\mass{},\mass{\geq0}\right)$ is analytic, so two
> $\mass{\geq0}$-morphisms defined on a connected manifold and agreeing on a non-empty open set agree
> everywhere.

The morphisms on an open `W` are `IsMorOn` (`SingularRigid.Morphism`): near each point an a.e.
`(Isom(E^{1,2}), E^{1,2})`-isomorphism chart (DEC-25, DEC-60).

* **`isRigidFor_isMorOn`**: the field `rigid` (A1) of `Causal.CBG.Geometry`: two morphisms on a connected open set
  into a Hausdorff space which agree on a non-empty open subset agree. Nothing is asked of the source. On the regular
  part, connected and dense, they are locally isometries; the singular points follow by continuity.
* **`IsMorOn.mem_sing_iff`**: the field `isMor_sing`: a morphism keeps each `sing_α`, so the type of a point:
  regular (`IsMorOn.mem_reg_iff`), massive of angle `α`, BTZ (`α = 0`).
* **`chartIso_of_isAEChart`**, **`isEMorphismOn_of_isMorOn`** (field `isEMorphismOn_of_isMor`): a morphism is an
  abstract `𝕄≥0`-morphism of the natural causalities.
* **`massPreGeometry`**: the `E_{≥0}`-structures as a `Causal.CBG.PreGeometry`, in every universe. The fields of
  `Causal.CBG.Geometry` proved for it here are assembled in `massPreGeometry_laws`.

## Hypothesis checklist

| paper | here |
|---|---|
| "`E_{≥0}`-morphism": reads as an element of `Isom(E)` in the charts (`ETT.tex:1852`), a local homeomorphism | ✓ read (DEC-25, DEC-60; (b) of OQ-207, open): `IsMorOn`, near each point an a.e. isomorphism chart; at a singular point such a chart is a rotation after a translation along the line (`BPrimeEAlpha.exists_eqOn_rotShift`, `BPrimeE0.exists_eqOn_rotE0_tauShift`) |
| "defined on a connected manifold" | ✓ and on a connected open subset of one |
| Hausdorff, second countable | ⚠ weakened: the target Hausdorff only (`Causal.CBG.not_isRigidFor_branchingLine`: needed) |
| "the structure is analytic" (thesis, Prop. 2.3.14) | not restated here; its local form is `Causal.EModelsBPrime.hiso_massAModel` and the two lemmas above |

## SCOPE (disclosed)

* The first sentence of the remark, that the glued space is Hausdorff by rigidity, is not here: the proof also needs the
  restart (`Causal.CBG.Geometry.restart_future`, `restart_past`).
* The fields `restrict`, `transport`, `glue` and the A2 facts are not here (T-loc-singular-pregeometry, T-loc-singular-cbg);
  `isMorOn_corestrict_iff` is stated for the structure induced on an open subset, not yet read in
  `massPreGeometry`.
* « Morphism » excludes the branched maps, which are not local isomorphisms. Two a.e. `(G,X)`-morphisms, branched or
  not, are equal too as soon as they agree on a non-empty open set (`IsAEMorphism.eq_of_eqOn`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Function

namespace SingularRigid

universe u v

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]
  {W : Opens M} {f g : M → N}

/-- **Rigidity** (`rem:CBG_analytique`; field `rigid` of `Causal.CBG.Geometry`): two morphisms of a singular
`(Isom(E^{1,2}), E^{1,2})`-manifold into a Hausdorff one, on a connected open set, which agree on a non-empty open
subset agree (`IsMorOn.eqOn`). Nothing is asked of the source. -/
theorem isRigidFor_isMorOn [T2Space N] :
    CBG.IsRigidFor fun (V : Opens M) (f : M → N) => IsMorOn (Flat.isom 2) (Minkowski 2) V f :=
  fun _ hV _ _ hf hg O hOV hO heq => hf.eqOn hg hV.isPreconnected O.isOpen hOV hO heq

/-- **A morphism keeps the type of a point** (field `isMor_sing` of `Causal.CBG.Geometry`): `sing_α` for every `α`,
massive (`α > 0`) or BTZ (`α = 0`). -/
theorem IsMorOn.mem_sing_iff (h : IsMorOn (Flat.isom 2) (Minkowski 2) W f) {x : M} (hx : x ∈ W) (α : ℝ) :
    x ∈ SFALocal.sing M α ↔ f x ∈ SFALocal.sing N α := by
  obtain ⟨χ, hχ, hxχ, he⟩ := h x hx
  rw [he.self_of_nhds]
  constructor
  · rintro ⟨o, ho, e, hea, hxe, hs⟩
    refine ⟨o, ho, χ.symm.trans e, hχ.symm.trans hea, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨χ.map_source hxχ, by show χ.symm (χ x) ∈ e.source; rwa [χ.left_inv hxχ]⟩
    · show e (χ.symm (χ x)) ∈ _
      rwa [χ.left_inv hxχ]
  · rintro ⟨o, ho, e, hea, hxe, hs⟩
    exact ⟨o, ho, χ.trans e, hχ.trans hea, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxχ, hxe⟩, hs⟩

/-! ### The natural causalities -/

variable {C : Causality M} {C' : Causality N}

/-- **An a.e. isomorphism chart between `E_{≥0}`-manifolds is a chart isomorphism** of their natural causalities. -/
theorem chartIso_of_isAEChart (hcovN : SFALocal.MassACovered N)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hC' : IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) massAModelCausality)
    {χ : OpenPartialHomeomorph M N} (hχ : IsAEChart (Flat.isom 2) (Minkowski 2) χ) : ChartIso C C' χ := by
  have hT := C'.chartTransport_chartIso χ
  -- `C` and the transported causality agree near each point: compare in a chart of `N`
  have main : ∀ {Z : Type} [TopologicalSpace Z] {D : Causality Z} {ψ : OpenPartialHomeomorph N Z},
      ChartIso C D (χ.trans ψ) → ChartIso C' D ψ →
      AgreeOn C (C'.chartTransport χ) (chartSource (χ.trans ψ)) := by
    intro Z _ D ψ h1 h2 V hV a b
    have hVχ : V ≤ chartSource χ := fun z hz => by
      have : z ∈ (χ.trans ψ).source := hV hz
      rw [OpenPartialHomeomorph.trans_source] at this
      exact this.1
    have key : a ∈ V → b ∈ V → (C.le V a b ↔ (C'.chartTransport χ).le V a b) ∧
        (C.lt V a b ↔ (C'.chartTransport χ).lt V a b) := fun ha hb => by
      have h3 := h1.rel_iff_of_trans h2 hV ha hb
      have h4 := hT V hVχ a ha b hb
      exact ⟨h3.1.trans h4.1.symm, h3.2.trans h4.2.symm⟩
    exact ⟨⟨fun h => (key (C.le_mem_left h) (C.le_mem_right h)).1.1 h,
        fun h => (key ((C'.chartTransport χ).le_mem_left h) ((C'.chartTransport χ).le_mem_right h)).1.2 h⟩,
      ⟨fun h => (key (C.lt_mem_left h) (C.lt_mem_right h)).2.1 h,
        fun h => (key ((C'.chartTransport χ).lt_mem_left h) ((C'.chartTransport χ).lt_mem_right h)).2.2 h⟩⟩
  have hloc : ∀ x ∈ chartSource χ, ∃ O : Opens M, x ∈ O ∧ AgreeOn C (C'.chartTransport χ) O := by
    intro x hx
    by_cases hy : χ x ∈ Reg (Flat.isom 2) (Minkowski 2) N
    · obtain ⟨r, hr, hxr⟩ := mem_support.1 hy
      exact ⟨_, by rw [mem_chartSource, OpenPartialHomeomorph.trans_source]; exact ⟨hx, hxr⟩,
        main (hC.1 _ (hχ.trans_chart_mem_aeAtlas hr)) (hC'.1 r hr)⟩
    · obtain ⟨o, ψ, hψ, hxψ⟩ := hcovN _ hy
      exact ⟨_, by rw [mem_chartSource, OpenPartialHomeomorph.trans_source]; exact ⟨hx, hxψ⟩,
        main (hC.2.1 o _ (hχ.trans hψ)) (hC'.2.1 o ψ hψ)⟩
  refine hT.congr fun V hV a b => ?_
  have h1 := imp_of_agree_locally (C.absolutelyMinimalOn (chartSource χ)) hloc hV (x := a) (y := b)
  have h2 := imp_of_agree_locally ((C'.chartTransport χ).absolutelyMinimalOn (chartSource χ))
    (fun x hx => (hloc x hx).imp fun O hO => ⟨hO.1, hO.2.symm⟩) hV (x := a) (y := b)
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- **A morphism between `E_{≥0}`-manifolds is an abstract `𝕄≥0`-morphism** of their natural causalities (field
`isEMorphismOn_of_isMor` of `Causal.CBG.Geometry`; DEC-17). -/
theorem IsMorOn.isEMorphismOn (h : IsMorOn (Flat.isom 2) (Minkowski 2) W f) (hcovN : SFALocal.MassACovered N)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hC' : IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) massAModelCausality) :
    IsEMorphismOn C C' W f :=
  isEMorphismOn_of_isMorOn (fun _ hχ => chartIso_of_isAEChart hcovN hC hC' hχ) h

end Manifold

/-! ### The pre-geometry of the `E_{≥0}`-structures -/

/-- An `E_{≥0}`-structure on `M`: a singular `(Isom(E^{1,2}), E^{1,2})`-structure (DEC-25) whose singular points lie in
`X_A`-charts into the models `E_κ`, `κ ≥ 0`. -/
def MassStr (M : Type u) [TopologicalSpace M] : Type u :=
  {S : SingularGXStructure (Flat.isom 2) (Minkowski 2) M // @SFALocal.MassACovered M _ S}

/-- **The `E_{≥0}`-structures as a pre-geometry**: their natural causality, and the morphisms `IsMorOn`. -/
noncomputable def massPreGeometry : CBG.PreGeometry.{u} where
  Str M := MassStr M
  causality s := letI := s.1; SingularGeneral.atlasCausality (SingularGeneral.massCovered_Ici.2 s.2)
  IsMor s t W f := letI := s.1; letI := t.1; IsMorOn (Flat.isom 2) (Minkowski 2) W f

/-- The singular loci of an `E_{≥0}`-structure. -/
def massSing {M : Type u} [TopologicalSpace M] (s : massPreGeometry.{u}.Str M) (α : ℝ) : Set M :=
  @SFALocal.sing M _ s.1 α

section Laws

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : massPreGeometry.{u}.Str M}
  {t : massPreGeometry.{u}.Str N} {W : Opens M} {f : M → N}

/-- The causality of the pre-geometry is the natural one. -/
theorem isAtlas_massPreGeometry (s : massPreGeometry.{u}.Str M) :
    @IsAtlasCausalityDEC25 (Flat.isom 2) (Minkowski 2) _ _ _ M _ s.1 _ MassAModel _ _
      (massPreGeometry.causality s) (minkowski 2) massAModelCausality :=
  letI := s.1; SingularGeneral.isAtlasCausalityDEC25_atlasCausality (SingularGeneral.massCovered_Ici.2 s.2)

theorem massPreGeometry_isEMorphismOn (h : massPreGeometry.IsMor s t W f) :
    IsEMorphismOn (massPreGeometry.causality s) (massPreGeometry.causality t) W f :=
  letI := s.1; letI := t.1
  IsMorOn.isEMorphismOn h t.2 (isAtlas_massPreGeometry s) (isAtlas_massPreGeometry t)

/-- **The fields of `Causal.CBG.Geometry` proved for `massPreGeometry`**, in the words of the structure:
`isMor_mono`, `isMor_of_locally`, `isMor_id`, `isMor_comp`, `isMor_congr`, `isEMorphismOn_of_isMor` (used in
`isMor_inv`), `absolutelyMinimalOn`, `isMor_inv`, `rigid`, `isMor_sing`. -/
theorem massPreGeometry_laws :
    (∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : massPreGeometry.{u}.Str M}
      {t : massPreGeometry.{u}.Str N} {W W' : Opens M} {f : M → N}, massPreGeometry.IsMor s t W f → W' ≤ W →
      massPreGeometry.IsMor s t W' f) ∧
    (∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : massPreGeometry.{u}.Str M}
      {t : massPreGeometry.{u}.Str N} {W : Opens M} {f : M → N},
      (∀ x ∈ W, ∃ V : Opens M, V ≤ W ∧ x ∈ V ∧ massPreGeometry.IsMor s t V f) →
      massPreGeometry.IsMor s t W f) ∧
    (∀ {M : Type u} [TopologicalSpace M] (s : massPreGeometry.{u}.Str M) (W : Opens M),
      massPreGeometry.IsMor s s W id) ∧
    (∀ {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
      {s : massPreGeometry.{u}.Str M} {t : massPreGeometry.{u}.Str N} {r : massPreGeometry.{u}.Str P}
      {W : Opens M} {V : Opens N} {f : M → N} {g : N → P}, massPreGeometry.IsMor t r V g →
      massPreGeometry.IsMor s t W f → MapsTo f W V → massPreGeometry.IsMor s r W (g ∘ f)) ∧
    (∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : massPreGeometry.{u}.Str M}
      {t : massPreGeometry.{u}.Str N} {W : Opens M} {f g : M → N}, massPreGeometry.IsMor s t W f →
      EqOn f g W → massPreGeometry.IsMor s t W g) ∧
    (∀ {M : Type u} [TopologicalSpace M] (s : massPreGeometry.{u}.Str M) (W : Opens M),
      (massPreGeometry.causality s).AbsolutelyMinimalOn W) ∧
    (∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [Nonempty M]
      {s : massPreGeometry.{u}.Str M} {t : massPreGeometry.{u}.Str N} {W : Opens M} {f : M → N}
      (h : massPreGeometry.IsMor s t W f), InjOn f W → massPreGeometry.IsMor t s
        ((massPreGeometry_isEMorphismOn h).imageOpens W le_rfl) (invFunOn f W)) ∧
    (∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]
      (s : massPreGeometry.{u}.Str M) (t : massPreGeometry.{u}.Str N),
      CBG.IsRigidFor (massPreGeometry.IsMor s t)) ∧
    (∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : massPreGeometry.{u}.Str M}
      {t : massPreGeometry.{u}.Str N} {W : Opens M} {f : M → N}, massPreGeometry.IsMor s t W f →
      ∀ {x : M}, x ∈ W → ∀ {α : ℝ}, 0 ≤ α → (x ∈ massSing s α ↔ f x ∈ massSing t α)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M N _ _ s t W W' f h hW
    letI := s.1; letI := t.1; exact IsMorOn.mono h hW
  · intro M N _ _ s t W f h
    letI := s.1; letI := t.1; exact IsMorOn.of_locally h
  · intro M _ s W
    letI := s.1; exact isMorOn_id W
  · intro M N P _ _ _ s t r W V f g hg hf hWV
    letI := s.1; letI := t.1; letI := r.1; exact IsMorOn.comp hg hf hWV
  · intro M N _ _ s t W f g h he
    letI := s.1; letI := t.1; exact IsMorOn.congr h he
  · intro M _ s W
    exact (massPreGeometry.causality s).absolutelyMinimalOn W
  · intro M N _ _ _ s t W f h hinj
    letI := s.1; letI := t.1; exact IsMorOn.inv h hinj rfl
  · intro M N _ _ _ s t
    letI := s.1; letI := t.1; exact isRigidFor_isMorOn
  · intro M N _ _ s t W f h x hx α _
    letI := s.1; letI := t.1; exact IsMorOn.mem_sing_iff h hx α

end Laws

/-- **Instances with singular points**: every model `E_κ`, `κ ≥ 0`, is an `E_{≥0}`-structure; at `E₀` the BTZ line
is `sing_0`, not empty. -/
theorem nonvacuous (o : Option {κ : ℝ // 0 < κ}) : Nonempty (massPreGeometry.{0}.Str (MassAModel o)) ∧
    ∃ s : massPreGeometry.{0}.Str E0, (massSing s 0).Nonempty :=
  ⟨⟨⟨MassAModelsInstance.massAModelSingularGX o, (EModelsBPrime.massA_singular_model o).1⟩⟩,
    ⟨E0GX.singularGX, (EModelsBPrime.massA_singular_model none).1⟩, SFALocal.nonvacuous_e0.2.2.2⟩

end SingularRigid

end Causal
