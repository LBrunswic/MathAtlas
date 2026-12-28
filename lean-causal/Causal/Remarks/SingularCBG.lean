import Causal.Remarks.SingularCBG.Extension
import Causal.CBG.ETTSection4

/-!
# The Choquet-Bruhat–Geroch theorem for singular flat spacetimes

**`theo:CBG`** — `ETT.tex:1884`, for every singular flat spacetime, massive and BTZ lines together. Programme target `T-loc-singular-cbg` (layer 3). Cited, unmarked: `rem:CBG_analytique` — `ETT.tex:1903`, `rem:CBG_manquant` — `ETT.tex:2343`,
`def:cauchy_embedding_cauchy_extension` — `ETT.tex:1858`.

> Let $M_0$ be a globally hyperbolic singular flat spacetime. Then $M_0$ admits a maximal Cauchy extension, and that extension is unique up to isomorphism.

* The geometry is `Causal.SingularRestart.massStr_geometry`, that of all `E_{≥0}`-manifolds, massive and BTZ lines together, with no hypothesis, in every universe.
* **`exists_maximal_cauchyExtension`**: `theo:CBG` as printed. `M₀` is a singular flat spacetime (`IsMassSpacetime (Ici 0) C₀`, `def:singular_spacetime`), globally hyperbolic. There is a maximal Cauchy extension, second countable; and every maximal one
  is isomorphic to it over `M₀`, by a unique isomorphism.
* **`exists_isUniversal`**: it is universal: every Cauchy extension, with its carrier in any universe, has exactly one morphism over `M₀` to it (DEC-59).
* Three forms of « maximal » are one: every morphism from `M̄` over `M₀` is bijective (`IsMaximal`, the form ETT writes for sub-extensions, `ETT.tex:1928`); `M̄` is universal (`isMaximal_iff_isUniversal`); every Cauchy extension of `M̄` itself is onto
  (`isMaximal_iff_forall_surjective`).
* `IsHom.injective`, `IsHom.isMassCauchyEmbedding`: a morphism over `M₀`, a branched map a priori, is a Cauchy embedding.

## Hypothesis checklist

| `theo:CBG` | here |
|---|---|
| `M₀` a singular flat spacetime | ✓ `IsMassSpacetime (Ici 0) C₀`: connected, Hausdorff, second countable `E_{≥0}`-manifold (DEC-25) with the causality of its atlas |
| `M₀` globally hyperbolic | ✓ carried; a Cauchy surface is not asked, `theo:geroch_sing` (i) ⇒ (iii) gives one |
| « Cauchy extension » | ✓ `CauchyExtension`; the extensions are Hausdorff and connected, not asked to be second countable; carriers in any universe |
| « maximal » | ✓ DEC-59, and the two other forms; the morphisms tested are a priori branched, which changes nothing (`IsHom.injective`, `isMorOn_top_of_injective`) |
| « unique up to isomorphism » | ✓ and more: the isomorphism is over `M₀`, and unique |

## The words, and the rulings

| words | here | ruled by |
|---|---|---|
| « singular flat spacetime » | `IsMassSpacetime (Ici 0) C₀` | DEC-25; DEC-150, DEC-151, DEC-152 (`E₀`, the group); DEC-167 (the causality) |
| « globally hyperbolic », « Cauchy surface » | `GloballyHyperbolic`, `IsCauchySurface` | as `def:globally_hyperbolic`; DEC-14 |
| « `𝕄≥0`-morphism » | an a.e. morphism; injective, it is near each point an isometry read in the charts | DEC-60, DEC-25 |
| « maximal », « unique up to isomorphism » | `IsMaximal`, equivalent to universal; `∃!` over `M₀` | DEC-59 |

## SCOPE (disclosed)

* The proof is that of `Causal.CBG.cbg` (Sbierski's gluing, DEC-60), not the inductive limit of `ETT.tex:2336`.
* The morphisms are those of DEC-60 and DEC-25. For the wider causal morphisms of DEC-17 the theorem is not claimed.
* `M₀ → M̄` is not asked to be onto, nor is it in general (`Causal.Remarks.SingularCBG.Examples`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u v w z

/-- The causalities of a Cauchy embedding, up to equality. -/
theorem congr_causality {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {C C' : Causality M} {D D' : Causality N} {φ : M → N}
    (h : IsCauchyEmbedding C D φ) (hC : C' = C) (hD : D' = D) : IsCauchyEmbedding C' D' φ := by
  subst hC hD; exact h

namespace CauchyExtension

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}

/-- **Universal**: every Cauchy extension with its carrier in the universe `z` has exactly one morphism over `M₀` to `E`. The universe does not matter (`IsUniversal.univ`). -/
def IsUniversal (E : CauchyExtension.{u, v} C₀) : Prop := ∀ N : CauchyExtension.{u, z} C₀, ∃! f : N.carrier → E.carrier, N.IsHom E f

/-- **Maximal**: every morphism over `M₀` from `E` to a Cauchy extension is bijective. -/
def IsMaximal (E : CauchyExtension.{u, v} C₀) : Prop := ∀ (N : CauchyExtension.{u, z} C₀) (f : E.carrier → N.carrier), E.IsHom N f → Bijective f

/-- The universe of the extensions does not matter. -/
theorem IsUniversal.univ {E : CauchyExtension.{u, v} C₀} (h : E.IsUniversal.{u, v, z}) (h₀ : IsMassSpacetime (Ici 0) C₀) : E.IsUniversal.{u, v, w} := fun N ↦ by
  obtain ⟨N', e, he, -⟩ := exists_copy.{u, w, z} N h₀
  obtain ⟨f, hf, -⟩ := h N'
  have := hf.comp he
  exact ⟨f ∘ e, this, fun g hg ↦ hg.unique h₀ this⟩

theorem IsMaximal.univ {E : CauchyExtension.{u, v} C₀} (h : E.IsMaximal.{u, v, z}) (h₀ : IsMassSpacetime (Ici 0) C₀) : E.IsMaximal.{u, v, w} := fun N f hf ↦ by
  obtain ⟨N', e, he, -⟩ := exists_copy.{u, w, z} N h₀
  have := h N' _ (he.comp hf)
  exact (e.bijective.of_comp_iff' f).1 this

/-! ### From and to the developments of `Causal.CBG` -/

/-- The library's extension, universal for the extensions with their carriers in the universe of `M₀`; the morphisms to it are injective. -/
theorem exists_isUniversal_injective (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) : ∃ E : CauchyExtension.{u, u} C₀,
    E.IsUniversal.{u, u, u} ∧ ∀ (N : CauchyExtension.{u, u} C₀) (f : N.carrier → E.carrier), N.IsHom E f → Injective f := by
  haveI := h₀.t2; haveI := h₀.connected; haveI := h₀.secondCountable
  obtain ⟨S, hS⟩ := SingularRowsGeroch.geroch_sing_i_imp_iii C₀.absolutelyMinimal h₀.isoChartsCover hG
  let s₀ : massPreGeometry.{u}.Str M₀ := ⟨inferInstance, massCovered_Ici.1 h₀.covered⟩
  have hs₀ : massPreGeometry.causality s₀ = C₀ := h₀.causality_eq.symm
  obtain ⟨Mb, hMb⟩ := CBG.cbg (𝔊 := SingularRestart.massStr_geometry) (M₀ := M₀) s₀ (show (massPreGeometry.causality s₀).GloballyHyperbolic by rwa [hs₀])
    (S := S) (show (massPreGeometry.causality s₀).IsCauchySurface S by rwa [hs₀])
  letI := Mb.str.1
  have hMcov : MassCovered Mb.carrier (Ici 0) := massCovered_Ici.2 Mb.str.2
  have hCE : IsCauchyEmbedding C₀ (massPreGeometry.causality Mb.str) Mb.emb := hs₀ ▸ Mb.isCauchyEmbedding
  have hemb : IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens M₀) Mb.emb := Mb.isMor
  let E : CauchyExtension.{u, u} C₀ :=
    { carrier := Mb.carrier, covered := hMcov, causality := massPreGeometry.causality Mb.str, causality_eq := rfl, emb := Mb.emb
      isCauchy := ⟨hCE.1, hCE.2, (isMorOn_top_iff.1 hemb).1, hCE.4, hCE.5⟩ }
  have hE : ∀ N : CauchyExtension.{u, u} C₀, ∃ f : N.carrier → E.carrier, N.IsHom E f ∧ Injective f := fun N ↦ by
    haveI := N.secondCountable h₀
    let D : CBG.Dev SingularRestart.massStr_geometry.{u}.toPreGeometry s₀ :=
      { carrier := N.carrier
        str := ⟨inferInstance, massCovered_Ici.1 N.covered⟩
        emb := N.emb
        isCauchyEmbedding := congr_causality (N.isCauchy.isCauchyEmbedding h₀.covered N.covered h₀.causality_eq N.causality_eq) hs₀ N.causality_eq.symm
        isMor := isMorOn_top_of_injective h₀.covered N.covered N.isCauchy.isAEMorphism N.isCauchy.injective }
    obtain ⟨f, hf, -⟩ := hMb D
    have hf1 : IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens N.carrier) f := hf.1
    have hf' : N.IsHom E f := ⟨(isMorOn_top_iff.1 hf1).1, hf.2⟩
    exact ⟨f, hf', hf.injective⟩
  refine ⟨E, fun N ↦ ?_, fun N g hg ↦ ?_⟩ <;> obtain ⟨f, hf, hinj⟩ := hE N
  · exact ⟨f, hf, fun g hg ↦ hg.unique h₀ hf⟩
  · exact hg.unique h₀ hf ▸ hinj

/-- **There is a universal Cauchy extension**, for the extensions with their carriers in any universe. -/
theorem exists_isUniversal (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) : ∃ E : CauchyExtension.{u, u} C₀, E.IsUniversal.{u, u, z} := by
  obtain ⟨E, hE, -⟩ := exists_isUniversal_injective h₀ hG
  exact ⟨E, hE.univ h₀⟩

/-! ### Morphisms over `M₀` are Cauchy embeddings -/

/-- **A morphism over `M₀` is injective**, though it is only asked to be an a.e. morphism (Sbierski, Lemma 3.3). -/
theorem IsHom.injective {E : CauchyExtension.{u, v} C₀} {E' : CauchyExtension.{u, w} C₀} {f : E.carrier → E'.carrier}
    (h₀ : IsMassSpacetime (Ici 0) C₀) (hf : E.IsHom E' f) : Injective f := by
  obtain ⟨Eb, hU, hinj⟩ := exists_isUniversal_injective h₀ E.isCauchy.1
  -- a morphism from `E` to `Eb` is injective, through a copy of `E`
  obtain ⟨E₁, e, he, he'⟩ := exists_copy.{u, v, u} E h₀
  obtain ⟨g, hg, -⟩ := hU E₁
  have h1 : E.IsHom Eb (g ∘ e) := hg.comp he
  obtain ⟨E₁', e', he₁, -⟩ := exists_copy.{u, w, u} E' h₀
  obtain ⟨g', hg', -⟩ := hU E₁'
  have h2 : E.IsHom Eb ((g' ∘ e') ∘ f) := (hg'.comp he₁).comp hf
  have h3 : Injective ((g' ∘ e') ∘ f) := by
    rw [h2.unique h₀ h1]; exact (hinj E₁ g hg).comp e.injective
  exact h3.of_comp

/-- **A morphism over `M₀` is a Cauchy embedding.** -/
theorem IsHom.isMassCauchyEmbedding {E : CauchyExtension.{u, v} C₀} {E' : CauchyExtension.{u, w} C₀} {f : E.carrier → E'.carrier}
    (h₀ : IsMassSpacetime (Ici 0) C₀) (hf : E.IsHom E' f) : IsMassCauchyEmbedding E.causality E'.causality f := by
  obtain ⟨S, hS, hS'⟩ := E.isCauchy.exists_cauchy
  refine ⟨E.isCauchy.2, E'.isCauchy.2, hf.1, hf.injective h₀, _, hS', ?_⟩
  rw [← image_comp, hf.2]
  exact ((isMassCauchyEmbedding_iff_forall h₀ (E'.isMassSpacetime h₀)).1 E'.isCauchy).2.2.2.2 S hS

/-- **A bijective morphism over `M₀` is an isomorphism over `M₀`.** -/
theorem IsHom.exists_homeomorph {E : CauchyExtension.{u, v} C₀} {E' : CauchyExtension.{u, w} C₀} {f : E.carrier → E'.carrier}
    (hf : E.IsHom E' f) (hb : Bijective f) : ∃ e : E.carrier ≃ₜ E'.carrier, ⇑e = f ∧ E'.IsHom E e.symm := by
  have ho := isOpenEmbedding_of_injective E.covered E'.covered hf.1 hb.1
  let e : E.carrier ≃ₜ E'.carrier := (Equiv.ofBijective f hb).toHomeomorphOfIsInducing ho.isInducing
  refine ⟨e, rfl, IsAEMorphism.symm_of_homeomorph (φ := e) hf.1, funext fun x ↦ ?_⟩
  rw [comp_apply, Homeomorph.symm_apply_eq]
  exact (congrFun hf.2 x).symm

/-! ### Maximal and universal -/

/-- **Universal is maximal.** -/
theorem IsUniversal.isMaximal {E : CauchyExtension.{u, v} C₀} (h : E.IsUniversal.{u, v, z}) (h₀ : IsMassSpacetime (Ici 0) C₀) : E.IsMaximal.{u, v, z} := by
  intro N f hf
  obtain ⟨g, hg, -⟩ := h N
  refine ⟨hf.injective h₀, fun y ↦ ⟨g y, ?_⟩⟩
  exact congrFun ((hf.comp hg).unique h₀ N.isHom_id) y

/-- **Maximal is universal.** -/
theorem IsMaximal.isUniversal {E : CauchyExtension.{u, v} C₀} (h : E.IsMaximal.{u, v, u}) (h₀ : IsMassSpacetime (Ici 0) C₀) : E.IsUniversal.{u, v, z} := by
  obtain ⟨Eb, hEb⟩ := exists_isUniversal.{u, v} h₀ E.isCauchy.1
  obtain ⟨f, hf, -⟩ := hEb E
  obtain ⟨e, -, he⟩ := hf.exists_homeomorph (h Eb f hf)
  intro N
  obtain ⟨g, hg, -⟩ := hEb.univ h₀ N
  exact ⟨_, he.comp hg, fun k hk ↦ hk.unique h₀ (he.comp hg)⟩

theorem isMaximal_iff_isUniversal {E : CauchyExtension.{u, v} C₀} (h₀ : IsMassSpacetime (Ici 0) C₀) : E.IsMaximal.{u, v, z} ↔ E.IsUniversal.{u, v, z} :=
  ⟨fun h ↦ (h.univ h₀).isUniversal h₀, fun h ↦ h.isMaximal h₀⟩

/-- **Uniqueness**: between two universal Cauchy extensions there is exactly one isomorphism over `M₀`. -/
theorem IsUniversal.existsUnique_homeomorph {E : CauchyExtension.{u, v} C₀} {E' : CauchyExtension.{u, w} C₀} (h₀ : IsMassSpacetime (Ici 0) C₀)
    (h : E.IsUniversal.{u, v, w}) (h' : E'.IsUniversal.{u, w, v}) : ∃! e : E.carrier ≃ₜ E'.carrier, E.IsHom E' e ∧ E'.IsHom E e.symm := by
  obtain ⟨f, hf, -⟩ := h' E
  obtain ⟨e, he, he'⟩ := hf.exists_homeomorph (h.isMaximal h₀ E' f hf)
  subst he
  exact ⟨e, ⟨hf, he'⟩, fun k hk ↦ Homeomorph.ext fun x ↦ congrFun (hk.1.unique h₀ hf) x⟩

/-- A Cauchy extension of a Cauchy extension of `M₀` is one of `M₀`. -/
def trans (E : CauchyExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) (F : CauchyExtension.{v, w} E.causality) : CauchyExtension.{u, w} C₀ where
  carrier := F.carrier
  covered := F.covered
  causality := F.causality
  causality_eq := F.causality_eq
  emb := F.emb ∘ E.emb
  isCauchy := by
    haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 h₀.covered)
    obtain ⟨S, hS, hS'⟩ := E.isCauchy.exists_cauchy
    have hE := E.isMassSpacetime h₀
    refine ⟨E.isCauchy.1, F.isCauchy.2, F.isCauchy.3.comp E.isCauchy.3, F.isCauchy.4.comp E.isCauchy.4, S, hS, ?_⟩
    rw [image_comp]
    exact ((isMassCauchyEmbedding_iff_forall hE (F.isMassSpacetime hE)).1 F.isCauchy).2.2.2.2 _ hS'

/-- **Maximal is « has no larger Cauchy extension »**: `E` is maximal if and only if every Cauchy extension of `E` itself is onto. -/
theorem isMaximal_iff_forall_surjective {E : CauchyExtension.{u, v} C₀} (h₀ : IsMassSpacetime (Ici 0) C₀) :
    E.IsMaximal.{u, v, z} ↔ ∀ F : CauchyExtension.{v, z} E.causality, Surjective F.emb := by
  constructor
  · intro h F
    exact (h (E.trans h₀ F) F.emb ⟨F.isCauchy.3, rfl⟩).2
  · intro h N f hf
    exact ⟨hf.injective h₀, h
      { carrier := N.carrier, covered := N.covered, causality := N.causality, causality_eq := N.causality_eq, emb := f
        isCauchy := hf.isMassCauchyEmbedding h₀ }⟩

/-! ### `theo:CBG` -/

/-- **`theo:CBG`** (`ETT.tex:1884`): « Let `M₀` be a globally hyperbolic singular flat spacetime. Then `M₀` admits a maximal Cauchy extension, and that extension is unique up to isomorphism. » Massive and BTZ lines together. The
maximal extension is moreover a singular flat spacetime, second countable (`rem:CBG_manquant`, (i)); and the isomorphism is over `M₀`, and unique. The maximal extensions compared may have their carriers in any universe. -/
theorem exists_maximal_cauchyExtension (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) :
    ∃ E : CauchyExtension.{u, u} C₀, E.IsMaximal.{u, u, z} ∧ IsMassSpacetime (Ici 0) E.causality ∧
      ∀ E' : CauchyExtension.{u, v} C₀, E'.IsMaximal.{u, v, z} →
        ∃! e : E.carrier ≃ₜ E'.carrier, E.IsHom E' e ∧ E'.IsHom E e.symm := by
  obtain ⟨E, hE⟩ := exists_isUniversal.{u, u} h₀ hG
  exact ⟨E, (hE.univ h₀).isMaximal h₀, E.isMassSpacetime h₀, fun E' h' ↦
    (hE.univ h₀).existsUnique_homeomorph h₀ ((h'.univ h₀).isUniversal h₀)⟩

end CauchyExtension

end SingularCBG

end Causal
