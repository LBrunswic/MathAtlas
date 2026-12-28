import Causal.Remarks.SingularCBGLimit.Structure
import Causal.Remarks.SingularCBGRows.Over

/-!
# The maximal Cauchy extension as an inductive limit

Programme target `T-loc-singular-cbg-limit` (layer 3). No label of ETT is certified; cited: `theo:CBG` — `ETT.tex:1885`, its proof — `ETT.tex:2335–2341`, `prop:ppcm_Cauchy` — `ETT.tex:1994`,
`rem:CBG_manquant` — `ETT.tex:2343`.

> By Proposition \ref{prop:ppcm_Cauchy} any two Cauchy extensions of $M_0$ admit a common over-extension, so the family of Cauchy extensions of $M_0$ is directed. It admits an inductive limit $\overline{M_0}$ in the
> category of Hausdorff spaces endowed with a $\mass{\geq0}$-structure; the limit is maximal and unique up to equivalence, and the natural map $M_0\rightarrow \overline{M_0}$ is a Cauchy embedding.
> (`ETT.tex:2336–2340`)

| clause | here |
|---|---|
| any two extensions admit a common over-extension | `hasOverExtensions` |
| the family is directed; it is a set | `Skeleton`, `exists_skeleton`, `skeletonSystem` |
| it admits an inductive limit, as a space | `DirectedSystem.Limit`, `DirectedSystem.existsUnique_desc`: for continuous maps to any space |
| Hausdorff | `DirectedSystem.t2Space`: two points lie in one member |
| with an `E_{≥0}`-structure, in that category | `DirectedSystem.str`, `covered`; `DirectedSystem.existsUnique_desc_isAEMorphism`: compatible morphisms from the members to a space with such a structure come from exactly one morphism of the limit |
| (not in the text) globally hyperbolic, with its causality | `DirectedSystem.globallyHyperbolic` |
| `M₀ → M̄₀` is a Cauchy embedding | `DirectedSystem.isCauchySurface`, `limitExt` |
| (« missing », `rem:CBG_manquant` (i)) second countable | `DirectedSystem.secondCountable` |
| maximal | `DirectedSystem.isMaximal`; and `isUniversal`, `exists_embedding_limit` |
| unique up to equivalence | `DirectedSystem.unique_of_isMaximal` |

* **`CBG_of_hasOverExtensions`**: the printed proof, given that any two Cauchy extensions have a common over-extension (`HasOverExtensions C₀`): of `prop:ppcm_Cauchy` it uses the existence, not « minimal » nor « unique ».
* **`exists_maximal_cauchyExtension_limit`**: `theo:CBG` by the limit. It uses no declaration of `Causal.CBG.Maximal`, where the library's proof is (`Causal.CBG.cbg`: all extensions glued along their pairwise largest common
  sub-extensions, with a cocycle), nor anything derived from it (the constants were walked, twice). The two proofs share what comes before: the largest common sub-extension of two extensions, their gluing (`Causal.CBG.Ppcm`), the restart. No
  cocycle is needed here: there is at most one morphism over `M₀` between two extensions, so the arrows commute.

## SCOPE (disclosed)

* « Common over-extension » is with injective maps, as in ETT: `CommonOverExtension` asks for Cauchy embeddings. So the arrows of the system are injective by definition.
* The printed route is followed from `prop:ppcm_Cauchy` on. `prop:ppcm_Cauchy` itself (`hasOverExtensions`) rests on the restart at a corresponding point (`Causal.Remarks.SingularRestart`), not on its printed proof
  (`ETT.tex:2274–2330`).
* `HasOverExtensions` is asked of extensions with carriers in the universe of `M₀`; the conclusion is for extensions in every universe.
* Each member of the skeleton is a subset of `Set ℕ` (as in `Causal.CBG.SmallDev`, here without a geometry); that every extension is isomorphic to one uses that it is second countable.
* No category is defined; the universal properties are stated for the maps. mathlib's colimits are not used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u v w z

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}

/-! ### The small skeleton -/

/-- **The small skeleton**: the Cauchy extensions of `M₀` whose set of points is a subset of `Set ℕ` (lifted to the universe of `M₀`), with the natural causality. They form a set: a type in the universe of `M₀`. -/
structure Skeleton (C₀ : Causality M₀) : Type u where
  /-- The set of points. -/
  A : Set (Set ℕ)
  top : TopologicalSpace (CBG.SmallCarrier.{u} A)
  t2 : T2Space (CBG.SmallCarrier.{u} A)
  conn : ConnectedSpace (CBG.SmallCarrier.{u} A)
  gx : SingularGXStructure (Flat.isom 2) (Minkowski 2) (CBG.SmallCarrier.{u} A)
  covered : MassCovered (CBG.SmallCarrier.{u} A) (Ici 0)
  /-- The embedding of `M₀`. -/
  emb : M₀ → CBG.SmallCarrier.{u} A
  isCauchy : IsMassCauchyEmbedding C₀ (atlasCausality covered) emb

/-- A member of the skeleton, as a Cauchy extension. -/
noncomputable def Skeleton.ext (s : Skeleton C₀) : CauchyExtension.{u, u} C₀ :=
  letI := s.top; letI := s.gx
  { carrier := CBG.SmallCarrier.{u} s.A
    t2 := s.t2
    conn := s.conn
    covered := s.covered
    causality := atlasCausality s.covered
    causality_eq := rfl
    emb := s.emb
    isCauchy := s.isCauchy }

/-- The inverse of a homeomorphism which is a morphism over `M₀` is one. -/
theorem CauchyExtension.IsHom.symm_homeomorph {E : CauchyExtension.{u, v} C₀} {E' : CauchyExtension.{u, w} C₀} {a : E.carrier ≃ₜ E'.carrier} (h : E.IsHom E' a) :
    E'.IsHom E a.symm := by
  have hch : IsAEChart (Flat.isom 2) (Minkowski 2) a.toOpenPartialHomeomorph := isAEChart_of_isAEMorphism_of_isLocalHomeomorph h.1 a.isLocalHomeomorph rfl
  refine ⟨(isMorOn_top_iff.1 fun x _ ↦ ⟨_, hch.symm, trivial, EventuallyEq.rfl⟩).1, funext fun x ↦ ?_⟩
  exact (Homeomorph.symm_apply_eq a).2 (congrFun h.2 x).symm

/-- **Every Cauchy extension, in any universe, is isomorphic over `M₀` to a member of the skeleton.** -/
theorem exists_skeleton (h₀ : IsMassSpacetime (Ici 0) C₀) (E : CauchyExtension.{u, v} C₀) :
    ∃ (s : Skeleton C₀) (e : E.carrier ≃ₜ s.ext.carrier), E.IsHom s.ext e ∧ s.ext.IsHom E e.symm := by
  obtain ⟨E', e, he, he'⟩ := E.exists_copy.{u, v, u} h₀
  haveI := E'.secondCountable h₀
  letI := CBG.setNatTop E'.carrier
  let a := CBG.setNatHomeomorph E'.carrier
  let T := E'.transport h₀ a
  let s : Skeleton C₀ := ⟨range (CBG.basisCode E'.carrier), T.top, T.t2, T.conn, T.gx, T.covered, T.emb, T.isCauchy⟩
  have h1 : E'.IsHom s.ext a := E'.isHom_transport h₀ a
  have hs : s.ext.IsHom E' a.symm := CauchyExtension.IsHom.symm_homeomorph (E' := s.ext) (a := a) h1
  exact ⟨s, e.trans a, h1.comp he, he'.comp hs⟩

/-! ### The inductive limit -/

/-- **« Any two Cauchy extensions of `M₀` admit a common over-extension »**, the conclusion of `prop:ppcm_Cauchy` which the last proof of § 4 uses. -/
def HasOverExtensions (C₀ : Causality M₀) : Prop := ∀ E₁ E₂ : CauchyExtension.{u, u} C₀, Nonempty (CommonOverExtension E₁ E₂)

/-- **« So the family of Cauchy extensions of `M₀` is directed »**: the skeleton. -/
noncomputable def skeletonSystem (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) (hO : HasOverExtensions C₀) :
    DirectedSystem.{u, u, u} C₀ (Skeleton C₀) where
  D := Skeleton.ext
  base := h₀
  nonempty := ⟨(exists_skeleton h₀ (CauchyExtension.self h₀ hG)).choose⟩
  directed i j := by
    obtain ⟨X⟩ := hO i.ext j.ext
    obtain ⟨s, e, he, -⟩ := exists_skeleton h₀ X.ext
    exact ⟨s, e ∘ X.i₁, e ∘ X.i₂, CauchyExtension.Arrow.comp ⟨he, e.injective⟩ ⟨⟨X.isCauchy₁.isAEMorphism, X.comm₁⟩, X.isCauchy₁.injective⟩,
      CauchyExtension.Arrow.comp ⟨he, e.injective⟩ ⟨⟨X.isCauchy₂.isAEMorphism, X.comm₂⟩, X.isCauchy₂.injective⟩⟩

namespace DirectedSystem

variable {J : Type w} {𝒟 : DirectedSystem.{u, v, w} C₀ J}

/-- **The limit of a system which represents every Cauchy extension is universal**: a last object. -/
theorem isUniversal (h : ∀ E : CauchyExtension.{u, z} C₀, ∃ j f, E.IsHom (𝒟.D j) f) : 𝒟.limitExt.IsUniversal.{u, max w v, z} := fun E ↦ by
  obtain ⟨j, f, hf⟩ := h E
  have h1 := (isHom_ι j).comp hf
  exact ⟨_, h1, fun g hg ↦ hg.unique 𝒟.base h1⟩

/-- **It is maximal**: every morphism over `M₀` from it is bijective. The extension reached embeds back in the limit, and there is one endomorphism over `M₀`. -/
theorem isMaximal (h : ∀ E : CauchyExtension.{u, z} C₀, ∃ j f, E.IsHom (𝒟.D j) f) : 𝒟.limitExt.IsMaximal.{u, max w v, z} := fun E g hg ↦ by
  obtain ⟨r, hr, -⟩ := isUniversal h E
  have h1 : r ∘ g = id := (hr.comp hg).unique 𝒟.base (CauchyExtension.isHom_id _)
  have h2 : g ∘ r = id := (hg.comp hr).unique 𝒟.base (CauchyExtension.isHom_id _)
  exact ⟨(leftInverse_iff_comp.2 h1).injective, (rightInverse_iff_comp.2 h2).surjective⟩

/-- **It is unique up to equivalence**: every maximal Cauchy extension has a bijective morphism over `M₀` to it. -/
theorem unique_of_isMaximal (h : ∀ E : CauchyExtension.{u, z} C₀, ∃ j f, E.IsHom (𝒟.D j) f) {E : CauchyExtension.{u, z} C₀} (hE : E.IsMaximal.{u, z, max w v}) :
    ∃ f, E.IsHom 𝒟.limitExt f ∧ Bijective f := by
  obtain ⟨f, hf, -⟩ := isUniversal h E
  exact ⟨f, hf, hE _ f hf⟩

end DirectedSystem

/-- **The last proof of § 4, from `prop:ppcm_Cauchy` alone** (`ETT.tex:2335–2341`): if any two Cauchy extensions of `M₀` have a common over-extension, the inductive limit of the small skeleton is a singular flat spacetime, second countable
included, globally hyperbolic; the natural map `M₀ → M̄₀` is a Cauchy embedding; it is universal, maximal, and unique up to equivalence. -/
theorem CBG_of_hasOverExtensions (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) (hO : HasOverExtensions C₀) :
    let L := (skeletonSystem h₀ hG hO).limitExt
    IsMassSpacetime (Ici 0) L.causality ∧ IsMassCauchyEmbedding C₀ L.causality L.emb ∧ L.IsUniversal.{u, u, z} ∧ L.IsMaximal.{u, u, z} ∧
      ∀ E : CauchyExtension.{u, z} C₀, E.IsMaximal.{u, z, u} → ∃ f, E.IsHom L f ∧ Bijective f := by
  have h : ∀ E : CauchyExtension.{u, z} C₀, ∃ s f, E.IsHom ((skeletonSystem h₀ hG hO).D s) f := fun E ↦ by
    obtain ⟨s, e, he, -⟩ := exists_skeleton h₀ E
    exact ⟨s, e, he⟩
  exact ⟨DirectedSystem.isMassSpacetime, (skeletonSystem h₀ hG hO).limitExt.isCauchy, DirectedSystem.isUniversal h, DirectedSystem.isMaximal h,
    fun E hE ↦ DirectedSystem.unique_of_isMaximal h hE⟩

/-- **Every Cauchy extension embeds in the limit of the skeleton over `M₀`**, and has no other morphism to it. -/
theorem exists_embedding_limit (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) (hO : HasOverExtensions C₀) (E : CauchyExtension.{u, z} C₀) :
    ∃ f, E.IsHom (skeletonSystem h₀ hG hO).limitExt f ∧ Injective f ∧ ∀ g, E.IsHom (skeletonSystem h₀ hG hO).limitExt g → g = f := by
  obtain ⟨s, e, he, -⟩ := exists_skeleton h₀ E
  have h1 := (DirectedSystem.isHom_ι (𝒟 := skeletonSystem h₀ hG hO) s).comp he
  exact ⟨_, h1, (DirectedSystem.ι_injective (𝒟 := skeletonSystem h₀ hG hO) s).comp e.injective, fun g hg ↦ hg.unique h₀ h1⟩

/-- **The hypothesis holds** (`prop:ppcm_Cauchy`), by the gluing along the largest common sub-extension. `nonempty_commonOverExtension` says the same, but its proof goes through `IsHom.injective`, which
uses `theo:CBG`; here the injectivity comes with the gluing. -/
theorem hasOverExtensions (h₀ : IsMassSpacetime (Ici 0) C₀) : HasOverExtensions C₀ := fun E₁ E₂ ↦ by
  haveI := h₀.connected
  let Y := CBG.ppcmOver (E₁.toDev h₀) (E₂.toDev h₀)
  have hY : ∀ {E : CauchyExtension.{u, u} C₀} {f : E.carrier → (CauchyExtension.ofDev Y.P).carrier}, (E.toDev h₀).IsMorphism Y.P f → Injective f →
      E.Arrow (CauchyExtension.ofDev Y.P) f := fun {E f} h hi ↦ by
    have h1 : IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens E.carrier) f := h.1
    exact ⟨⟨(isMorOn_top_iff.1 h1).1, h.2⟩, hi⟩
  have h1 := hY Y.isMorphism₁ Y.injective₁
  have h2 := hY Y.isMorphism₂ Y.injective₂
  exact ⟨{ ext := CauchyExtension.ofDev Y.P, i₁ := Y.f₁, i₂ := Y.f₂, isCauchy₁ := h1.isMassCauchyEmbedding h₀, isCauchy₂ := h2.isMassCauchyEmbedding h₀
           comm₁ := h1.1.2, comm₂ := h2.1.2 }⟩

/-- **`theo:CBG` by the inductive limit** (`ETT.tex:1885`, `2335–2341`): a second proof; the two share `prop:ppcm_Cauchy`, and nothing after it. -/
theorem exists_maximal_cauchyExtension_limit (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) : ∃ L : CauchyExtension.{u, u} C₀,
    IsMassSpacetime (Ici 0) L.causality ∧ L.IsUniversal.{u, u, z} ∧ L.IsMaximal.{u, u, z} ∧ ∀ E : CauchyExtension.{u, z} C₀, E.IsMaximal.{u, z, u} → ∃ f, E.IsHom L f ∧ Bijective f :=
  have h := CBG_of_hasOverExtensions.{u, z} h₀ hG (hasOverExtensions h₀)
  ⟨_, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end SingularCBG

end Causal
