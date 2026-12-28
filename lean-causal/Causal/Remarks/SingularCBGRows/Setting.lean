import Causal.Remarks.SingularCBG

/-!
# Common sub-extensions and over-extensions of singular flat spacetimes, as printed

Programme target `T-loc-singular-cbg-rows` (layer 3). No label of ETT is certified; cited: `def:common_sub_extension` — `ETT.tex:1914`, `def:common_over_extension` — `ETT.tex:1970`, the setting of `ETT.tex:2004–2014`.

> A \emph{common sub-extension} of $M_1$ and $M_2$ is a singular flat spacetime $M$ equipped with Cauchy embeddings $M_0\rightarrow M$, $M\rightarrow M_1$ and $M\rightarrow M_2$ making the diagram commute. A morphism of common
> sub-extensions $M\rightarrow M'$ is a $\mass{\geq0}$-morphism commuting with the embeddings into $M_1$ and $M_2$; if it is bijective, $M$ and $M'$ are \emph{equivalent}. A common sub-extension $M$ is \emph{maximal} if every morphism of
> common sub-extensions $M\rightarrow M'$ is bijective. (`ETT.tex:1917–1929`)

> A \emph{common over-extension} of $M_1$ and $M_2$ is a singular flat spacetime $M$ equipped with Cauchy embeddings $M_1\rightarrow M$ and $M_2\rightarrow M$ making the diagram commute. Morphisms and equivalence of common over-extensions are
> defined as in Section 4.3, and a common over-extension $M$ is \emph{minimal} if for every common over-extension $M'$ there is a morphism $M\rightarrow M'$. (`ETT.tex:1973–1985`)

The definitions are on `CauchyExtension` and `IsMassCauchyEmbedding` (`Causal.Remarks.SingularCBG.Extension`): connected Hausdorff `E_{≥0}`-manifolds, a.e. morphisms (DEC-25, DEC-60). They are the printed definitions, with the morphisms that DEC-60 rules for the theorems of § 4. The marks of the three definitions themselves wait on OQ-207.

* `CommonSubExtension E₁ E₂`, `.IsHom`, `.IsMaximal`, `.Equivalent`; `CommonOverExtension E₁ E₂`, `.IsHom`, `.IsMinimal`, `.Equivalent`.
* The setting: `CommonSubExtension.f`, the map `f = j₂ ∘ j₁⁻¹` of `ETT.tex:2013`; `C` is `Gluing.C X.j₁ X.j₂`, the printed set of `ETT.tex:2011`, and `Gluing.Cdist X.j₁ X.j₂` the set as ruled by DEC-153, the pairs with distinct images.
* `CauchyExtension.toDev`, `CommonSubExtension.toSub`, `CommonOverExtension.toOver` and back: the dictionary with `Causal.CBG`, over `Causal.SingularRestart.massStr_geometry`. It is not in the statements of the rows.

## SCOPE (disclosed)

* The carriers of `M₀`, `M₁`, `M₂` and of the sub- and over-extensions are in one universe. An extension has an isomorphic copy in each (`CauchyExtension.exists_copy`).
* Second countability is not asked of `M`: it follows (`CauchyExtension.secondCountable`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}

/-! ### The printed definitions -/

/-- **A common sub-extension of `M₁` and `M₂`** (`def:common_sub_extension`). -/
structure CommonSubExtension (E₁ E₂ : CauchyExtension.{u, u} C₀) where
  /-- `M`, with `M₀ → M`. -/
  ext : CauchyExtension.{u, u} C₀
  /-- `M → M₁`. -/
  j₁ : ext.carrier → E₁.carrier
  /-- `M → M₂`. -/
  j₂ : ext.carrier → E₂.carrier
  isCauchy₁ : IsMassCauchyEmbedding ext.causality E₁.causality j₁
  isCauchy₂ : IsMassCauchyEmbedding ext.causality E₂.causality j₂
  comm₁ : j₁ ∘ ext.emb = E₁.emb
  comm₂ : j₂ ∘ ext.emb = E₂.emb

/-- **A common over-extension of `M₁` and `M₂`** (`def:common_over_extension`). The map `M₀ → M` of `ext` is the diagonal of the printed square, `comm₁` and `comm₂` say that the square commutes. -/
structure CommonOverExtension (E₁ E₂ : CauchyExtension.{u, u} C₀) where
  /-- `M`, with the composed map `M₀ → M`. -/
  ext : CauchyExtension.{u, u} C₀
  /-- `M₁ → M`. -/
  i₁ : E₁.carrier → ext.carrier
  /-- `M₂ → M`. -/
  i₂ : E₂.carrier → ext.carrier
  isCauchy₁ : IsMassCauchyEmbedding E₁.causality ext.causality i₁
  isCauchy₂ : IsMassCauchyEmbedding E₂.causality ext.causality i₂
  comm₁ : i₁ ∘ E₁.emb = ext.emb
  comm₂ : i₂ ∘ E₂.emb = ext.emb

variable {E₁ E₂ : CauchyExtension.{u, u} C₀}

namespace CommonSubExtension

/-- A morphism of common sub-extensions: an a.e. morphism which commutes with the embeddings into `M₁` and `M₂`. -/
def IsHom (X Y : CommonSubExtension E₁ E₂) (g : X.ext.carrier → Y.ext.carrier) : Prop :=
  IsAEMorphism (Flat.isom 2) (Minkowski 2) g ∧ Y.j₁ ∘ g = X.j₁ ∧ Y.j₂ ∘ g = X.j₂

/-- Equivalent: a bijective morphism. -/
def Equivalent (X Y : CommonSubExtension E₁ E₂) : Prop := ∃ g, X.IsHom Y g ∧ Bijective g

/-- Maximal: every morphism of common sub-extensions from it is bijective. -/
def IsMaximal (X : CommonSubExtension E₁ E₂) : Prop := ∀ (Y : CommonSubExtension E₁ E₂) (g : X.ext.carrier → Y.ext.carrier), X.IsHom Y g → Bijective g

/-- **`f = j₂ ∘ j₁⁻¹`** (`ETT.tex:2013`), a map on `j₁(N)`; off `j₁(N)` its values mean nothing. -/
noncomputable def f (X : CommonSubExtension E₁ E₂) : E₁.carrier → E₂.carrier :=
  X.j₂ ∘ invFunOn X.j₁ ((⊤ : Opens X.ext.carrier) : Set X.ext.carrier)

end CommonSubExtension

namespace CommonOverExtension

/-- A morphism of common over-extensions: an a.e. morphism which commutes with the embeddings of `M₁` and `M₂`. -/
def IsHom (X Y : CommonOverExtension E₁ E₂) (g : X.ext.carrier → Y.ext.carrier) : Prop :=
  IsAEMorphism (Flat.isom 2) (Minkowski 2) g ∧ g ∘ X.i₁ = Y.i₁ ∧ g ∘ X.i₂ = Y.i₂

/-- Equivalent: a bijective morphism. -/
def Equivalent (X Y : CommonOverExtension E₁ E₂) : Prop := ∃ g, X.IsHom Y g ∧ Bijective g

/-- Minimal: it has a morphism to every common over-extension. -/
def IsMinimal (X : CommonOverExtension E₁ E₂) : Prop := ∀ Y : CommonOverExtension E₁ E₂, ∃ g, X.IsHom Y g

/-- A morphism of common over-extensions is one of Cauchy extensions of `M₀`; so it is a Cauchy embedding (`CauchyExtension.IsHom.isMassCauchyEmbedding`). -/
theorem IsHom.toExt {X Y : CommonOverExtension E₁ E₂} {g : X.ext.carrier → Y.ext.carrier} (hg : X.IsHom Y g) : X.ext.IsHom Y.ext g :=
  ⟨hg.1, by rw [← X.comm₁, ← comp_assoc, hg.2.1, Y.comm₁]⟩

end CommonOverExtension

/-! ### The dictionary with `Causal.CBG` -/

/-- The `E_{≥0}`-structure of `M₀`. -/
abbrev baseStr (h₀ : IsMassSpacetime (Ici 0) C₀) : massPreGeometry.{u}.Str M₀ := ⟨inferInstance, massCovered_Ici.1 h₀.covered⟩

theorem causality_baseStr (h₀ : IsMassSpacetime (Ici 0) C₀) : massPreGeometry.causality (baseStr h₀) = C₀ := h₀.causality_eq.symm

namespace CauchyExtension

/-- A Cauchy extension as a development. -/
def toDev (E : CauchyExtension.{u, u} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) : CBG.Dev SingularRestart.massStr_geometry.{u}.toPreGeometry (baseStr h₀) :=
  haveI := E.secondCountable h₀
  { carrier := E.carrier
    str := ⟨inferInstance, massCovered_Ici.1 E.covered⟩
    emb := E.emb
    isCauchyEmbedding := congr_causality (E.isCauchy.isCauchyEmbedding h₀.covered E.covered h₀.causality_eq E.causality_eq) (causality_baseStr h₀) E.causality_eq.symm
    isMor := isMorOn_top_of_injective h₀.covered E.covered E.isCauchy.isAEMorphism E.isCauchy.injective }

theorem causality_toDev (E : CauchyExtension.{u, u} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) :
    SingularRestart.massStr_geometry.causality (E.toDev h₀).str = E.causality := E.causality_eq.symm

/-- A development as a Cauchy extension. -/
noncomputable def ofDev {h₀ : IsMassSpacetime (Ici 0) C₀} (D : CBG.Dev SingularRestart.massStr_geometry.{u}.toPreGeometry (baseStr h₀)) : CauchyExtension.{u, u} C₀ :=
  letI := D.str.1
  { carrier := D.carrier
    covered := massCovered_Ici.2 D.str.2
    causality := massPreGeometry.causality D.str
    causality_eq := rfl
    emb := D.emb
    isCauchy := by
      have h1 : IsCauchyEmbedding C₀ (massPreGeometry.causality D.str) D.emb := congr_causality D.isCauchyEmbedding (causality_baseStr h₀).symm rfl
      have h2 : IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens M₀) D.emb := D.isMor
      exact ⟨h1.1, h1.2, (isMorOn_top_iff.1 h2).1, h1.4, h1.5⟩ }

theorem toDev_ofDev {h₀ : IsMassSpacetime (Ici 0) C₀} (D : CBG.Dev SingularRestart.massStr_geometry.{u}.toPreGeometry (baseStr h₀)) : (ofDev D).toDev h₀ = D := rfl

theorem isMorphism_iff_isHom {E E' : CauchyExtension.{u, u} C₀} {h₀ : IsMassSpacetime (Ici 0) C₀} {f : E.carrier → E'.carrier} :
    (E.toDev h₀).IsMorphism (E'.toDev h₀) f ↔ E.IsHom E' f := by
  constructor
  · intro h
    have h1 : IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens E.carrier) f := h.1
    have h2 : IsAEMorphism (Flat.isom 2) (Minkowski 2) f := (isMorOn_top_iff.1 h1).1
    exact ⟨h2, h.2⟩
  · intro h
    have h1 : IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens E.carrier) f := isMorOn_top_of_injective E.covered E'.covered h.1 (h.injective h₀)
    exact ⟨h1, h.2⟩

end CauchyExtension

namespace CommonSubExtension

theorem isHom₁ (X : CommonSubExtension E₁ E₂) : X.ext.IsHom E₁ X.j₁ := ⟨X.isCauchy₁.isAEMorphism, X.comm₁⟩

theorem isHom₂ (X : CommonSubExtension E₁ E₂) : X.ext.IsHom E₂ X.j₂ := ⟨X.isCauchy₂.isAEMorphism, X.comm₂⟩

/-- A morphism of common sub-extensions is over `M₀`. -/
theorem IsHom.toExt {X Y : CommonSubExtension E₁ E₂} {g : X.ext.carrier → Y.ext.carrier} (hg : X.IsHom Y g) : X.ext.IsHom Y.ext g :=
  ⟨hg.1, funext fun a ↦ Y.isCauchy₁.injective (by
    have h1 := congrFun hg.2.1 (X.ext.emb a)
    have h2 := congrFun X.comm₁ a
    have h3 := congrFun Y.comm₁ a
    simp only [comp_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3])⟩

/-- A common sub-extension as a common sub-development. -/
def toSub (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) : CBG.CommonSubDev (E₁.toDev h₀) (E₂.toDev h₀) where
  X := X.ext.toDev h₀
  b := X.j₁
  c := X.j₂
  isMorphism_b := CauchyExtension.isMorphism_iff_isHom.2 X.isHom₁
  isMorphism_c := CauchyExtension.isMorphism_iff_isHom.2 X.isHom₂
  injective_b := X.isCauchy₁.injective
  injective_c := X.isCauchy₂.injective

/-- A common sub-development as a common sub-extension. -/
noncomputable def ofSub {h₀ : IsMassSpacetime (Ici 0) C₀} (Y : CBG.CommonSubDev (E₁.toDev h₀) (E₂.toDev h₀)) : CommonSubExtension E₁ E₂ :=
  have h1 : (CauchyExtension.ofDev Y.X).IsHom E₁ Y.b := CauchyExtension.isMorphism_iff_isHom.1 Y.isMorphism_b
  have h2 : (CauchyExtension.ofDev Y.X).IsHom E₂ Y.c := CauchyExtension.isMorphism_iff_isHom.1 Y.isMorphism_c
  { ext := CauchyExtension.ofDev Y.X
    j₁ := Y.b
    j₂ := Y.c
    isCauchy₁ := h1.isMassCauchyEmbedding h₀
    isCauchy₂ := h2.isMassCauchyEmbedding h₀
    comm₁ := h1.2
    comm₂ := h2.2 }

theorem toSub_ofSub {h₀ : IsMassSpacetime (Ici 0) C₀} (Y : CBG.CommonSubDev (E₁.toDev h₀) (E₂.toDev h₀)) : (ofSub Y).toSub h₀ = Y := rfl

theorem isMorphism_iff_isHom {X Y : CommonSubExtension E₁ E₂} {h₀ : IsMassSpacetime (Ici 0) C₀} {g : X.ext.carrier → Y.ext.carrier} :
    (X.toSub h₀).IsMorphism (Y.toSub h₀) g ↔ X.IsHom Y g :=
  ⟨fun h ↦ ⟨(CauchyExtension.isMorphism_iff_isHom.1 h.1).1, h.2⟩, fun h ↦ ⟨CauchyExtension.isMorphism_iff_isHom.2 h.toExt, h.2⟩⟩

theorem isMaximal_toSub_iff {X : CommonSubExtension E₁ E₂} (h₀ : IsMassSpacetime (Ici 0) C₀) : (X.toSub h₀).IsMaximal ↔ X.IsMaximal :=
  ⟨fun h Y g hg ↦ h (Y.toSub h₀) g (isMorphism_iff_isHom.2 hg), fun h Y g hg ↦ h (ofSub Y) g (isMorphism_iff_isHom.1 hg)⟩

theorem f_toSub (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) : haveI := h₀.connected; (X.toSub h₀).f = X.f := rfl

/-- `f (j₁ x) = j₂ x`. -/
theorem f_j₁ (X : CommonSubExtension E₁ E₂) (x : X.ext.carrier) : X.f (X.j₁ x) = X.j₂ x := by
  change X.j₂ (invFunOn X.j₁ _ (X.j₁ x)) = X.j₂ x
  rw [X.isCauchy₁.injective.injOn.leftInvOn_invFunOn (show x ∈ ((⊤ : Opens X.ext.carrier) : Set X.ext.carrier) from trivial)]

theorem isOpenEmbedding₁ (X : CommonSubExtension E₁ E₂) : IsOpenEmbedding X.j₁ := X.isCauchy₁.isOpenEmbedding X.ext.covered E₁.covered

theorem isOpenEmbedding₂ (X : CommonSubExtension E₁ E₂) : IsOpenEmbedding X.j₂ := X.isCauchy₂.isOpenEmbedding X.ext.covered E₂.covered

end CommonSubExtension

namespace CommonOverExtension

/-- A common over-extension as a common over-development. -/
def toOver (X : CommonOverExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) : CBG.CommonOverDev (E₁.toDev h₀) (E₂.toDev h₀) where
  P := X.ext.toDev h₀
  f₁ := X.i₁
  f₂ := X.i₂
  isMorphism₁ := CauchyExtension.isMorphism_iff_isHom.2 ⟨X.isCauchy₁.isAEMorphism, X.comm₁⟩
  isMorphism₂ := CauchyExtension.isMorphism_iff_isHom.2 ⟨X.isCauchy₂.isAEMorphism, X.comm₂⟩
  injective₁ := X.isCauchy₁.injective
  injective₂ := X.isCauchy₂.injective

/-- A common over-development as a common over-extension. -/
noncomputable def ofOver {h₀ : IsMassSpacetime (Ici 0) C₀} (Y : CBG.CommonOverDev (E₁.toDev h₀) (E₂.toDev h₀)) : CommonOverExtension E₁ E₂ :=
  have h1 : E₁.IsHom (CauchyExtension.ofDev Y.P) Y.f₁ := CauchyExtension.isMorphism_iff_isHom.1 Y.isMorphism₁
  have h2 : E₂.IsHom (CauchyExtension.ofDev Y.P) Y.f₂ := CauchyExtension.isMorphism_iff_isHom.1 Y.isMorphism₂
  { ext := CauchyExtension.ofDev Y.P
    i₁ := Y.f₁
    i₂ := Y.f₂
    isCauchy₁ := h1.isMassCauchyEmbedding h₀
    isCauchy₂ := h2.isMassCauchyEmbedding h₀
    comm₁ := h1.2
    comm₂ := h2.2 }

theorem toOver_ofOver {h₀ : IsMassSpacetime (Ici 0) C₀} (Y : CBG.CommonOverDev (E₁.toDev h₀) (E₂.toDev h₀)) : (ofOver Y).toOver h₀ = Y := rfl

theorem isMorphism_iff_isHom {X Y : CommonOverExtension E₁ E₂} {h₀ : IsMassSpacetime (Ici 0) C₀} {g : X.ext.carrier → Y.ext.carrier} :
    (X.toOver h₀).IsMorphism (Y.toOver h₀) g ↔ X.IsHom Y g :=
  ⟨fun h ↦ ⟨(CauchyExtension.isMorphism_iff_isHom.1 h.toDev).1, h.2⟩, fun h ↦ ⟨(CauchyExtension.isMorphism_iff_isHom (h₀ := h₀).2 h.toExt).1, h.2⟩⟩

theorem isMinimal_toOver_iff {X : CommonOverExtension E₁ E₂} (h₀ : IsMassSpacetime (Ici 0) C₀) : (X.toOver h₀).IsMinimal ↔ X.IsMinimal :=
  ⟨fun h Y ↦ (h (Y.toOver h₀)).imp fun _ hg ↦ isMorphism_iff_isHom.1 hg, fun h Y ↦ (h (ofOver Y)).imp fun _ hg ↦ isMorphism_iff_isHom (Y := ofOver Y).2 hg⟩

end CommonOverExtension

end SingularCBG

end Causal
