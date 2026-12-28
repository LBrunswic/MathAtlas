import Causal.Remarks.SingularRestart
import Causal.Remarks.BranchedOpen
import Causal.Remarks.SingularRowsCauchy

/-!
# Cauchy extensions of singular flat spacetimes, as printed

Programme target `T-loc-singular-cbg` (layer 3). No label of ETT is certified; cited: `def:cauchy_embedding_cauchy_extension` — `ETT.tex:1858`, `lem:Cauchy_plongement_toutes` — `ETT.tex:1865`, `def:singular_spacetime` — `ETT.tex:1500`.

> Let $M$ and $N$ be globally hyperbolic singular flat spacetimes. A \emph{Cauchy embedding} of $M$ into $N$ is an injective $\mass{\geq0}$-morphism $\phi:M\rightarrow N$ carrying some Cauchy surface of $M$ onto a Cauchy
> surface of $N$. We then say that $N$, together with $\phi$, is a \emph{Cauchy extension} of $M$. (`ETT.tex:1859–1862`)

* `IsMassCauchyEmbedding C D φ`: the definition. A morphism is an a.e. `(Isom(E^{1,2}), E^{1,2})`-morphism (DEC-25), nothing else. **The readings are the same**:
  `isMorOn_top_of_injective`: injective, it is open, an embedding, a local homeomorphism, and near each point an a.e. isomorphism chart, singular points included (« reads as an element of `Isom(E^{1,2})` in the charts »,
  `ETT.tex:1853`); **`isMassCauchyEmbedding_iff_forall`**: « some Cauchy surface » is « every Cauchy surface ».
* **`CauchyExtension C₀`**: a connected Hausdorff `E_{≥0}`-manifold with its natural causality, and a Cauchy embedding of `(M₀, C₀)` in it. Its carrier is in any universe. Second countability is not asked: it is a theorem
  (`CauchyExtension.secondCountable`), so an extension is a singular flat spacetime (`CauchyExtension.isMassSpacetime`).
* `CauchyExtension.IsHom`: an a.e. morphism over `M₀`. Not asked to be injective nor a local homeomorphism; it is (`Causal.Remarks.SingularCBG`).
* **`CauchyExtension.exists_copy`**: every extension is isomorphic to one with its carrier in any other universe.

## SCOPE (disclosed)

* The morphisms are the rigid ones, of singular `(G,X)`-manifolds (DEC-60, DEC-25), as the text of § 4 says (`ETT.tex:1852–1855`). `Causal.IsCauchyEmbedding` (DEC-17) reads the causalities only: it is a consequence
  (`IsMassCauchyEmbedding.isCauchyEmbedding`), and is wider. Which of the two is the definition of record is OQ-207, so `def:cauchy_embedding_cauchy_extension` is not marked.
* « Second countable » is not a field of `CauchyExtension`: these are exactly the printed extensions, by `CauchyExtension.isMassSpacetime`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u v w

/-! ### Morphisms -/

section Morphism

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {φ : M → N}
  {C : Causality M} {D : Causality N}

/-- An injective a.e. morphism of `E_{≥0}`-manifolds is an open embedding. -/
theorem isOpenEmbedding_of_injective (hM : MassCovered M (Ici 0)) (hN : MassCovered N (Ici 0))
    (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hinj : Injective φ) : IsOpenEmbedding φ :=
  .of_continuous_injective_isOpenMap (IsAEMorphismOf.continuous hφ) hinj
    (BranchedOpen.isOpenMap_of_isAEMorphism (massCovered_Ici.1 hM) (massCovered_Ici.1 hN) hφ)

/-- **An injective a.e. morphism is a morphism at every point**: near each point it is an a.e. isomorphism chart, at the singular points too. -/
theorem isMorOn_top_of_injective (hM : MassCovered M (Ici 0)) (hN : MassCovered N (Ici 0))
    (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hinj : Injective φ) :
    IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens M) φ :=
  isMorOn_top_iff.2 ⟨hφ, (isOpenEmbedding_of_injective hM hN hφ hinj).isLocalHomeomorph⟩

/-- An injective a.e. morphism is an abstract `𝕄≥0`-morphism of the natural causalities (DEC-17). -/
theorem isEMorphism_of_injective (hM : MassCovered M (Ici 0)) (hN : MassCovered N (Ici 0)) (hC : C = atlasCausality hM)
    (hD : D = atlasCausality hN) (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hinj : Injective φ) : IsEMorphism C D φ :=
  IsMorOn.isEMorphismOn (isMorOn_top_of_injective hM hN hφ hinj) (massCovered_Ici.1 hN)
    ((eq_atlasCausality_iff hM).1 hC) ((eq_atlasCausality_iff hN).1 hD)

/-- **`def:cauchy_embedding_cauchy_extension`**: between globally hyperbolic spacetimes, an injective a.e. morphism which carries some Cauchy surface of `M` onto a Cauchy surface of `N`. -/
structure IsMassCauchyEmbedding (C : Causality M) (D : Causality N) (φ : M → N) : Prop where
  globallyHyperbolic_source : C.GloballyHyperbolic
  globallyHyperbolic_target : D.GloballyHyperbolic
  isAEMorphism : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ
  injective : Injective φ
  exists_cauchy : ∃ S : Set M, C.IsCauchySurface S ∧ D.IsCauchySurface (φ '' S)

/-- It is a Cauchy embedding of the library, which reads the causalities only. -/
theorem IsMassCauchyEmbedding.isCauchyEmbedding (h : IsMassCauchyEmbedding C D φ) (hM : MassCovered M (Ici 0)) (hN : MassCovered N (Ici 0))
    (hC : C = atlasCausality hM) (hD : D = atlasCausality hN) : IsCauchyEmbedding C D φ :=
  ⟨h.1, h.2, isEMorphism_of_injective hM hN hC hD h.3 h.4, h.4, h.5⟩

/-- **« Some Cauchy surface » is « every Cauchy surface »** (`lem:Cauchy_plongement_toutes`, `ETT.tex:1865`), between singular flat spacetimes. -/
theorem isMassCauchyEmbedding_iff_forall (hM : IsMassSpacetime (Ici 0) C) (hN : IsMassSpacetime (Ici 0) D) :
    IsMassCauchyEmbedding C D φ ↔ C.GloballyHyperbolic ∧ D.GloballyHyperbolic ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) φ ∧ Injective φ ∧
      ∀ S : Set M, C.IsCauchySurface S → D.IsCauchySurface (φ '' S) := by
  haveI := hM.t2; haveI := hM.secondCountable; haveI := hN.t2; haveI := hN.secondCountable
  have key : C.GloballyHyperbolic → D.GloballyHyperbolic → IsAEMorphism (Flat.isom 2) (Minkowski 2) φ → Injective φ →
      ((∃ S : Set M, C.IsCauchySurface S ∧ D.IsCauchySurface (φ '' S)) ↔ ∀ S : Set M, C.IsCauchySurface S → D.IsCauchySurface (φ '' S)) :=
    fun h1 h2 h3 h4 ↦ SingularRowsCauchy.cauchy_plongement_toutes_manifolds C.absolutelyMinimal hM.isoChartsCover h1 D.absolutelyMinimal
      hN.isoChartsCover h2 (isEMorphism_of_injective hM.covered hN.covered hM.causality_eq hN.causality_eq h3 h4) h4
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, (key h.1 h.2 h.3 h.4).1 h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, (key h1 h2 h3 h4).2 h5⟩⟩

/-- **« Injective » is « an embedding »**, for the topologies. -/
theorem IsMassCauchyEmbedding.isOpenEmbedding (h : IsMassCauchyEmbedding C D φ) (hM : MassCovered M (Ici 0)) (hN : MassCovered N (Ici 0)) :
    IsOpenEmbedding φ := isOpenEmbedding_of_injective hM hN h.3 h.4

end Morphism

/-! ### Cauchy extensions -/

/-- **A Cauchy extension of `(M₀, C₀)`** (`def:cauchy_embedding_cauchy_extension`): a connected Hausdorff `E_{≥0}`-manifold, with the causality of `def:singular_spacetime`, and a Cauchy embedding of `M₀`. Its carrier is in any
universe `v`. That it is second countable is not asked, but proved (`CauchyExtension.secondCountable`). -/
structure CauchyExtension {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] (C₀ : Causality M₀) where
  /-- The manifold. -/
  carrier : Type v
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [conn : ConnectedSpace carrier]
  [gx : SingularGXStructure (Flat.isom 2) (Minkowski 2) carrier]
  /-- It is an `E_{≥0}`-manifold. -/
  covered : MassCovered carrier (Ici 0)
  /-- Its causality. -/
  causality : Causality carrier
  /-- The causality is that of `def:singular_spacetime`. -/
  causality_eq : causality = atlasCausality covered
  /-- The Cauchy embedding of `M₀`. -/
  emb : M₀ → carrier
  isCauchy : IsMassCauchyEmbedding C₀ causality emb

attribute [instance] CauchyExtension.top CauchyExtension.t2 CauchyExtension.conn CauchyExtension.gx

namespace CauchyExtension

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}

/-- **A morphism of Cauchy extensions of `M₀`**: an a.e. morphism which commutes with the embeddings of `M₀`. -/
def IsHom (E : CauchyExtension.{u, v} C₀) (E' : CauchyExtension.{u, w} C₀) (f : E.carrier → E'.carrier) : Prop :=
  IsAEMorphism (Flat.isom 2) (Minkowski 2) f ∧ f ∘ E.emb = E'.emb

theorem isAtlas (E : CauchyExtension.{u, v} C₀) :
    IsAtlasCausalityDEC25 (Flat.isom 2) E.causality (minkowski 2) massAModelCausality := (eq_atlasCausality_iff E.covered).1 E.causality_eq

/-- **A Cauchy extension of a singular flat spacetime is second countable** (the point left open in `rem:CBG_manquant` (i), `ETT.tex:2343`, for the maximal one). -/
theorem secondCountable (E : CauchyExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) : SecondCountableTopology E.carrier := by
  haveI := h₀.secondCountable
  obtain ⟨S, hS, hS'⟩ := E.isCauchy.exists_cauchy
  have he := (E.isCauchy.isOpenEmbedding h₀.covered E.covered).isEmbedding
  exact SingularRowsSecondCountable.secondCountable_of_cauchy_of_isAtlasCausalityDEC25 (massCovered_Ici.1 E.covered) E.isAtlas
    E.isCauchy.globallyHyperbolic_target _ hS' (he.homeomorphImage S).symm.secondCountableTopology

/-- **A Cauchy extension is a singular flat spacetime** (`def:singular_spacetime`). -/
theorem isMassSpacetime (E : CauchyExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) : IsMassSpacetime (Ici 0) E.causality :=
  ⟨inferInstance, inferInstance, E.secondCountable h₀, E.covered, E.causality_eq⟩

/-- The image of `M₀` is open and not empty. -/
theorem isOpen_range (E : CauchyExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) : IsOpen (range E.emb) :=
  (E.isCauchy.isOpenEmbedding h₀.covered E.covered).isOpen_range

theorem range_nonempty (E : CauchyExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) : (range E.emb).Nonempty := by
  haveI := h₀.connected; exact Set.range_nonempty _

/-- **`M₀` as an extension of itself.** -/
def self (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) : CauchyExtension.{u, u} C₀ :=
  haveI := h₀.t2; haveI := h₀.connected; haveI := h₀.secondCountable
  { carrier := M₀
    covered := h₀.covered
    causality := C₀
    causality_eq := h₀.causality_eq
    emb := id
    isCauchy := ⟨hG, hG, isAEMorphism_id, injective_id, by
      obtain ⟨S, hS⟩ := SingularRowsGeroch.geroch_sing_i_imp_iii C₀.absolutelyMinimal h₀.isoChartsCover hG
      exact ⟨S, hS, by rwa [image_id]⟩⟩ }

theorem isHom_id (E : CauchyExtension.{u, v} C₀) : E.IsHom E id := ⟨isAEMorphism_id, rfl⟩

theorem IsHom.comp {E₁ : CauchyExtension.{u, v} C₀} {E₂ : CauchyExtension.{u, w} C₀} {E₃ : CauchyExtension.{u} C₀} {f : E₁.carrier → E₂.carrier}
    {g : E₂.carrier → E₃.carrier} (hg : E₂.IsHom E₃ g) (hf : E₁.IsHom E₂ f) : E₁.IsHom E₃ (g ∘ f) := by
  haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 E₁.covered)
  exact ⟨hg.1.comp hf.1, by rw [comp_assoc, hf.2, hg.2]⟩

/-- **At most one morphism over `M₀`** (`rem:CBG_analytique`, rigidity), branched maps included. -/
theorem IsHom.unique {E : CauchyExtension.{u, v} C₀} {E' : CauchyExtension.{u, w} C₀} {f g : E.carrier → E'.carrier} (h₀ : IsMassSpacetime (Ici 0) C₀)
    (hf : E.IsHom E' f) (hg : E.IsHom E' g) : f = g :=
  hf.1.eq_of_eqOn hg.1 (E.isOpen_range h₀) (E.range_nonempty h₀) (by
    rintro _ ⟨x, rfl⟩; exact (congrFun hf.2 x).trans (congrFun hg.2 x).symm)

/-- **Universes**: every Cauchy extension is isomorphic to one whose carrier is in any given universe. -/
theorem exists_copy (E : CauchyExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) :
    ∃ (E' : CauchyExtension.{u, w} C₀) (e : E.carrier ≃ₜ E'.carrier), E.IsHom E' e ∧ E'.IsHom E e.symm := by
  haveI := E.secondCountable h₀
  -- the copy
  let e₀ : E.carrier ≃ ULift.{w} (range (CBG.basisCode E.carrier)) :=
    (Equiv.ofInjective _ (CBG.basisCode_injective E.carrier)).trans Equiv.ulift.symm
  letI : TopologicalSpace (ULift.{w} (range (CBG.basisCode E.carrier))) := TopologicalSpace.induced e₀.symm inferInstance
  let e : E.carrier ≃ₜ ULift.{w} (range (CBG.basisCode E.carrier)) :=
    (e₀.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm
  haveI : T2Space (ULift.{w} (range (CBG.basisCode E.carrier))) := e.t2Space
  haveI : ConnectedSpace (ULift.{w} (range (CBG.basisCode E.carrier))) := e.surjective.connectedSpace e.continuous
  -- its structure
  have hid : e.symm.toOpenPartialHomeomorph.symm.trans e.symm.toOpenPartialHomeomorph = OpenPartialHomeomorph.refl E.carrier := by
    ext x <;> simp
  obtain ⟨t, ht⟩ := exists_massStr_of_charts (ι := Unit) (E := fun _ ↦ E.carrier) (fun _ ↦ massCovered_Ici.1 E.covered)
    (fun _ ↦ e.symm.toOpenPartialHomeomorph) (fun x ↦ ⟨(), trivial⟩) (fun _ _ ↦ by rw [hid]; exact isAEChart_refl)
  letI := t.1
  have hcov : MassCovered (ULift.{w} (range (CBG.basisCode E.carrier))) (Ici 0) := massCovered_Ici.2 t.2
  have hsymm : IsAEChart (Flat.isom 2) (Minkowski 2) e.symm.toOpenPartialHomeomorph := ht ()
  have hchart : IsAEChart (Flat.isom 2) (Minkowski 2) e.toOpenPartialHomeomorph := hsymm.symm
  have h1 : IsAEMorphism (Flat.isom 2) (Minkowski 2) e := (isMorOn_top_iff.1 fun x _ ↦ ⟨_, hchart, trivial, EventuallyEq.rfl⟩).1
  have h2 : IsAEMorphism (Flat.isom 2) (Minkowski 2) e.symm := (isMorOn_top_iff.1 fun x _ ↦ ⟨_, hsymm, trivial, EventuallyEq.rfl⟩).1
  have hiso : IsCausalIso E.causality (atlasCausality hcov) e := isCausalIso_iff_chartIso.2
    (chartIso_of_isAEChart t.2 E.isAtlas (isAtlasCausalityDEC25_atlasCausality hcov) hchart)
  haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 h₀.covered)
  obtain ⟨S, hS, hS'⟩ := E.isCauchy.exists_cauchy
  refine ⟨{ carrier := ULift.{w} (range (CBG.basisCode E.carrier)), covered := hcov, causality := atlasCausality hcov, causality_eq := rfl,
            emb := e ∘ E.emb,
            isCauchy := ⟨E.isCauchy.1, hiso.globallyHyperbolic_iff.1 E.isCauchy.2, h1.comp E.isCauchy.3, e.injective.comp E.isCauchy.4,
              S, hS, by rw [image_comp]; exact hiso.isCauchySurface_image_iff.1 hS'⟩ }, e, ⟨h1, rfl⟩, h2, ?_⟩
  funext x
  exact e.symm_apply_apply _

end CauchyExtension

end SingularCBG

end Causal
