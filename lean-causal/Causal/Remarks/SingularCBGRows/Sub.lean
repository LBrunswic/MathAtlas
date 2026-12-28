import Causal.Remarks.SingularCBGRows.Setting
import Causal.CBG.ETTSubExtension
import Causal.OpenSetDictionary

/-!
# `lem:C_ext_connexe` and `prop:Cauchy_pgcd` for singular flat spacetimes

**`lem:C_ext_connexe`** — `ETT.tex:1932`; **`prop:Cauchy_pgcd`** — `ETT.tex:1945`. For every singular flat spacetime, massive and BTZ lines included. Programme target `T-loc-singular-cbg-rows` (layer 3).

> Let $M$ be a connected globally hyperbolic singular flat spacetime and let $\phi:M\rightarrow N$ be a Cauchy extension. If $A$ and $B$ are open subsets of $N$ containing $\phi(M)$ and such that the inclusions $\phi(M)\rightarrow A$ and
> $\phi(M)\rightarrow B$ are Cauchy embeddings, then $A\cap B$ is connected. (`ETT.tex:1933–1936`)

> There exists a common sub-extension $\pgcd$ of $M_1$ and $M_2$ which is maximal, and it is unique up to equivalence. (`ETT.tex:1947–1948`)

* **`c_ext_connexe`**: the lemma as printed. `c_ext_connexe_causal`: for the causal morphisms of DEC-17, on every Hausdorff second countable topological spacetime; so its truth does not depend on OQ-94 or OQ-207.
* **`cauchy_pgcd`**: the proposition as printed; and the maximal one receives exactly one morphism from every common sub-extension: it is the greatest.

## Hypothesis checklist

| paper | here |
|---|---|
| « globally hyperbolic singular flat spacetime » `M₀` | ✓ `IsMassSpacetime (Ici 0) C₀` (DEC-25), massive and BTZ lines together; its global hyperbolicity is in the data of an extension |
| « Cauchy extensions » `M₁`, `M₂` | ✓ `CauchyExtension`, as in `theo:CBG`; carriers in one universe (`Setting`, SCOPE) |
| « `𝕄≥0`-morphism » | ✓ an a.e. morphism; over `M₀`, `M₁` or `M₂` it is injective, and near each point an isometry read in the charts (DEC-60, DEC-25) |
| `A`, `B` open, `φ(M) → A` and `φ(M) → B` Cauchy embeddings | ✓ between the open sets with their structures and the causality restricted from `N`; ⚠ weakened: `A`, `B` not asked connected |
| « common sub-extension », « maximal », « equivalent » | ✓ `CommonSubExtension`, `.IsMaximal` (every morphism from it is bijective), `.Equivalent` (a bijective morphism), as printed at `ETT.tex:1914–1929` |

## SCOPE (disclosed)

* `c_ext_connexe` does not prove the sentence of the printed proof « `φ(Σ)` is a Cauchy surface of `A ∩ B` » (`ETT.tex:1940`); it is not needed.
* `prop:Cauchy_pgcd` for the causal morphisms of DEC-17 is not claimed. On the timelike line it is false (`Causal.CBG.causal_pgcd_not_unique`); on singular flat spacetimes it is not settled here. DEC-60 rules the morphisms of the theorems of § 4.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u v

/-! ### `lem:C_ext_connexe` -/

section Connexe

/-- What a Cauchy embedding between two open sets, seen as spacetimes, says in the ambient spacetime. -/
theorem isCauchyInclusion_of_onOpen {N : Type u} [TopologicalSpace N] {D : Causality N} {W A : Opens N} (hWA : W ≤ A)
    (hW : (GluedCausality.onOpen D W).GloballyHyperbolic) (hA : (GluedCausality.onOpen D A).GloballyHyperbolic)
    (h : ∃ S : Set W, (GluedCausality.onOpen D W).IsCauchySurface S ∧ (GluedCausality.onOpen D A).IsCauchySurface (inclusion hWA '' S)) :
    IsCauchyInclusion D W A := by
  obtain ⟨S, hS, hS'⟩ := h
  refine ⟨hWA, Causality.globallyHyperbolicOn_iff_toSubtype.2 hW, Causality.globallyHyperbolicOn_iff_toSubtype.2 hA, Subtype.val '' S, ?_, ?_, ?_⟩
  · rintro _ ⟨w, -, rfl⟩; exact w.2
  · refine Causality.isCauchySurfaceOn_iff_toSubtype.2 ?_
    rw [preimage_image_eq _ Subtype.val_injective]; exact hS
  · refine Causality.isCauchySurfaceOn_iff_toSubtype.2 ?_
    have : (Subtype.val : A → N) ⁻¹' (Subtype.val '' S) = inclusion hWA '' S := by
      ext a
      constructor
      · rintro ⟨w, hw, hwa⟩; exact ⟨w, hw, Subtype.ext hwa⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    rw [this]; exact hS'

/-- **`lem:C_ext_connexe` for the causal morphisms** (DEC-17): `φ : M → N` a Cauchy embedding of topological spacetimes in the sense of the causalities, `M` connected, `N` Hausdorff and second countable, as the spacetimes of ETT are (`ETT.tex:255`). -/
theorem c_ext_connexe_causal {M : Type v} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ConnectedSpace M] [T2Space N] [SecondCountableTopology N]
    {C : Causality M} {D : Causality N} {φ : M → N} (hφ : IsCauchyEmbedding C D φ) {A B : Opens N} (hA : hφ.rangeOpens ≤ A) (hB : hφ.rangeOpens ≤ B)
    (hA' : IsCauchyEmbedding (GluedCausality.onOpen D hφ.rangeOpens) (GluedCausality.onOpen D A) (inclusion hA))
    (hB' : IsCauchyEmbedding (GluedCausality.onOpen D hφ.rangeOpens) (GluedCausality.onOpen D B) (inclusion hB)) :
    IsConnected ((A ⊓ B : Opens N) : Set N) :=
  hφ.c_ext_connexe_of_connectedSpace (isCauchyInclusion_of_onOpen hA hA'.1 hA'.2 hA'.5) (isCauchyInclusion_of_onOpen hB hB'.1 hB'.2 hB'.5)
    (Causality.curvesExtend_of_t1_secondCountable _)

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}

/-- `φ(M)`, as an open set of the extension. -/
def CauchyExtension.rangeO (E : CauchyExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) : Opens E.carrier := ⟨range E.emb, E.isOpen_range h₀⟩

/-- **`lem:C_ext_connexe`** (`ETT.tex:1932`): `M` a globally hyperbolic singular flat spacetime, `φ : M → N` a Cauchy extension, `A`, `B` open sets of `N` which contain `φ(M)` and for which the inclusions `φ(M) → A`, `φ(M) → B` are Cauchy
embeddings, the open sets being seen as spacetimes. Then `A ∩ B` is connected. -/
theorem c_ext_connexe (h₀ : IsMassSpacetime (Ici 0) C₀) (E : CauchyExtension.{u, v} C₀) {A B : Opens E.carrier} (hA : E.rangeO h₀ ≤ A) (hB : E.rangeO h₀ ≤ B)
    (hA' : IsMassCauchyEmbedding (GluedCausality.onOpen E.causality (E.rangeO h₀)) (GluedCausality.onOpen E.causality A) (inclusion hA))
    (hB' : IsMassCauchyEmbedding (GluedCausality.onOpen E.causality (E.rangeO h₀)) (GluedCausality.onOpen E.causality B) (inclusion hB)) :
    IsConnected ((A ∩ B : Set E.carrier)) := by
  haveI := h₀.connected; haveI := E.secondCountable h₀
  have hφ := E.isCauchy.isCauchyEmbedding h₀.covered E.covered h₀.causality_eq E.causality_eq
  have hr : hφ.rangeOpens = E.rangeO h₀ := SetLike.coe_injective hφ.coe_rangeOpens
  exact hφ.c_ext_connexe_of_connectedSpace (hr ▸ isCauchyInclusion_of_onOpen hA hA'.1 hA'.2 hA'.5) (hr ▸ isCauchyInclusion_of_onOpen hB hB'.1 hB'.2 hB'.5)
    (Causality.curvesExtend_of_t1_secondCountable _)

end Connexe

/-! ### `prop:Cauchy_pgcd` -/

section Pgcd

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}

/-- **`prop:Cauchy_pgcd`** (`ETT.tex:1945`): two Cauchy extensions of a globally hyperbolic singular flat spacetime have a maximal common sub-extension, and two maximal ones are equivalent. Moreover the maximal one receives exactly one morphism from
every common sub-extension. -/
theorem cauchy_pgcd (h₀ : IsMassSpacetime (Ici 0) C₀) (E₁ E₂ : CauchyExtension.{u, u} C₀) :
    (∃ X : CommonSubExtension E₁ E₂, X.IsMaximal ∧ ∀ Y : CommonSubExtension E₁ E₂, ∃! g, Y.IsHom X g) ∧
      ∀ X Y : CommonSubExtension E₁ E₂, X.IsMaximal → Y.IsMaximal → X.Equivalent Y := by
  haveI := h₀.connected
  obtain ⟨⟨X, hX, hU⟩, huniq⟩ := CBG.ett_cauchy_pgcd (E₁.toDev h₀) (E₂.toDev h₀)
  refine ⟨⟨CommonSubExtension.ofSub X, (CommonSubExtension.isMaximal_toSub_iff h₀).1 hX, fun Y ↦ ?_⟩, fun X Y hX hY ↦ ?_⟩
  · obtain ⟨g, hg, hg'⟩ := hU (Y.toSub h₀)
    exact ⟨g, CommonSubExtension.isMorphism_iff_isHom.1 hg, fun k hk ↦ hg' k (CommonSubExtension.isMorphism_iff_isHom (h₀ := h₀) (Y := CommonSubExtension.ofSub X).2 hk)⟩
  · obtain ⟨g, hg, hb⟩ := huniq (X.toSub h₀) (Y.toSub h₀) ((CommonSubExtension.isMaximal_toSub_iff h₀).2 hX) ((CommonSubExtension.isMaximal_toSub_iff h₀).2 hY)
    exact ⟨g, CommonSubExtension.isMorphism_iff_isHom.1 hg, hb⟩

end Pgcd

end SingularCBG

end Causal
