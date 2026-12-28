import Causal.Remarks.SingularCBGRows.Setting
import Causal.PushoutPairs
import Causal.CBG.ETTSubExtension

/-!
# `prop:ppcm_Cauchy` for singular flat spacetimes

**`prop:ppcm_Cauchy`** — `ETT.tex:1994`, for every singular flat spacetime, massive and BTZ lines included. Programme target `T-loc-singular-cbg-rows` (layer 3). Cited: `defi:ppcm` — `ETT.tex:1987`, `rem:CBG_analytique` — `ETT.tex:1903`.

> $\ppcm := \left(M_1\coprod M_2\right)/\!\sim$, where $p\sim q$ if there is $x\in \pgcd$ whose images in $M_1$ and $M_2$ are $p$ and $q$, in either order. (`ETT.tex:1989–1991`)

> Let $M_0$ be a globally hyperbolic singular flat spacetime and let $M_0\xrightarrow{i_1} M_1$ and $M_0\xrightarrow{i_2} M_2$ be two Cauchy extensions of $M_0$. Then $\ppcm$ is, up to equivalence, the unique minimal common over-extension of
> $M_1$ and $M_2$. (`ETT.tex:1995–1997`)

* **`ppcm`**: for a maximal common sub-extension `X`, the glued space `(M₁ ⊔ M₂)/∼` itself, as a common over-extension: its carrier is `Gluing X.j₁ X.j₂` with the quotient topology, the embeddings are the two canonical maps, which are morphisms (`ppcm_carrier`, `ppcm_top`,
  `ppcm_i₁`, `ppcm_i₂`, by definition). There is a maximal `X` (`cauchy_pgcd`).
* **`ppcm_Cauchy`**: it is minimal, and every minimal common over-extension is equivalent to it.
* **`t2Space_gluing`**: the glued space is Hausdorff, for every maximal `X`.
* `nonempty_commonOverExtension`: two Cauchy extensions have a common over-extension: « the family of Cauchy extensions of `M₀` is directed » (`ETT.tex:2337`).

## Hypothesis checklist

| paper | here |
|---|---|
| « globally hyperbolic singular flat spacetime » `M₀` | ✓ `IsMassSpacetime (Ici 0) C₀` (DEC-25), massive and BTZ lines together; its global hyperbolicity is in the data of an extension |
| « Cauchy extensions » `M₁`, `M₂` | ✓ `CauchyExtension`, as in `theo:CBG`; carriers in one universe (`Setting`, SCOPE) |
| « `𝕄≥0`-morphism » | ✓ an a.e. morphism; over `M₀`, `M₁` or `M₂` it is injective, and near each point an isometry read in the charts (DEC-60, DEC-25) |
| `pgcd` | ✓ any maximal common sub-extension; DEC-156 reads it as the canonical one, a special case |
| « minimal common over-extension », « up to equivalence » | ✓ `CommonOverExtension.IsMinimal` (a morphism to every common over-extension), `.Equivalent` (a bijective morphism), as printed at `ETT.tex:1970–1985` |

## SCOPE (disclosed)

* For the causal morphisms of DEC-17 nothing is claimed. DEC-60 rules the morphisms of the theorems of § 4.
* The Hausdorff property is proved from the restart at a corresponding point (`Causal.Remarks.SingularRestart`), not by the procedure of `ETT.tex:2274–2317`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀} {E₁ E₂ : CauchyExtension.{u, u} C₀}

namespace CauchyExtension

/-- **A Cauchy extension carried to a homeomorphic space.** -/
noncomputable def transport (P : CauchyExtension.{u, u} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) {Z : Type u} [TopologicalSpace Z] (e : P.carrier ≃ₜ Z) :
    CauchyExtension.{u, u} C₀ :=
  let s : massPreGeometry.{u}.Str P.carrier := ⟨inferInstance, massCovered_Ici.1 P.covered⟩
  letI := (massTransport e s).1
  have hm : IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens P.carrier) e := isMor_massTransport e s
  have hcov : MassCovered Z (Ici 0) := massCovered_Ici.2 (massTransport e s).2
  { carrier := Z
    t2 := e.t2Space
    conn := e.surjective.connectedSpace e.continuous
    covered := hcov
    causality := atlasCausality hcov
    causality_eq := rfl
    emb := e ∘ P.emb
    isCauchy := by
      have hae : IsAEMorphism (Flat.isom 2) (Minkowski 2) e := (isMorOn_top_iff.1 hm).1
      have hch : IsAEChart (Flat.isom 2) (Minkowski 2) e.toOpenPartialHomeomorph :=
        isAEChart_of_isAEMorphism_of_isLocalHomeomorph hae e.isLocalHomeomorph rfl
      have hiso : IsCausalIso P.causality (atlasCausality hcov) e := isCausalIso_iff_chartIso.2
        (chartIso_of_isAEChart (massCovered_Ici.1 hcov) P.isAtlas (isAtlasCausalityDEC25_atlasCausality hcov) hch)
      haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 h₀.covered)
      obtain ⟨S, hS, hS'⟩ := P.isCauchy.exists_cauchy
      exact ⟨P.isCauchy.1, hiso.globallyHyperbolic_iff.1 P.isCauchy.2, hae.comp P.isCauchy.3, e.injective.comp P.isCauchy.4,
        S, hS, by rw [image_comp]; exact hiso.isCauchySurface_image_iff.1 hS'⟩ }

theorem isHom_transport (P : CauchyExtension.{u, u} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) {Z : Type u} [TopologicalSpace Z] (e : P.carrier ≃ₜ Z) :
    P.IsHom (P.transport h₀ e) e := by
  let s : massPreGeometry.{u}.Str P.carrier := ⟨inferInstance, massCovered_Ici.1 P.covered⟩
  letI := (massTransport e s).1
  have hm : IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens P.carrier) e := isMor_massTransport e s
  exact ⟨(isMorOn_top_iff.1 hm).1, rfl⟩

end CauchyExtension

/-! ### `ppcm` -/

namespace CommonSubExtension

/-- The library's over-extension, glued along the largest common sub-extension. -/
noncomputable def libOver (h₀ : IsMassSpacetime (Ici 0) C₀) (E₁ E₂ : CauchyExtension.{u, u} C₀) : CommonOverExtension E₁ E₂ :=
  haveI := h₀.connected
  CommonOverExtension.ofOver (CBG.ppcmOver (E₁.toDev h₀) (E₂.toDev h₀))

/-- Its space is that glued along any maximal common sub-extension. -/
theorem exists_libOver_homeomorph (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) (hX : X.IsMaximal) :
    ∃ e : (libOver h₀ E₁ E₂).ext.carrier ≃ₜ Gluing X.j₁ X.j₂, e ∘ (libOver h₀ E₁ E₂).i₁ = Gluing.ι₁ X.j₁ X.j₂ ∧ e ∘ (libOver h₀ E₁ E₂).i₂ = Gluing.ι₂ X.j₁ X.j₂ := by
  haveI := h₀.connected
  let Y := X.toSub h₀
  have hb := ((isMaximal_toSub_iff h₀).2 hX).bijective_toMcghd
  have hf := CBG.mcghd_factor Y.X Y.isMorphism_b Y.injective_b Y.isMorphism_c
  obtain ⟨e, h1, h2⟩ := exists_gluing_homeomorph (k₁ := X.j₁) (k₂ := X.j₂) (l₁ := (Subtype.val : CBG.mcghdOpens (E₁.toDev h₀) (E₂.toDev h₀) → E₁.carrier))
    (l₂ := CBG.mcghdMap (E₁.toDev h₀) (E₂.toDev h₀) ∘ Subtype.val) (fun x ↦ ⟨X.j₁ x, hf.1 x⟩) hb.2 rfl hf.2
  refine ⟨e.symm, ?_, ?_⟩
  · funext x; exact (Homeomorph.symm_apply_eq e).2 (congrFun h1 x).symm
  · funext x; exact (Homeomorph.symm_apply_eq e).2 (congrFun h2 x).symm

/-- **`ppcm := (M₁ ⊔ M₂)/∼`** (`defi:ppcm`), glued along a maximal common sub-extension, as a common over-extension. -/
noncomputable def ppcm (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) (hX : X.IsMaximal) : CommonOverExtension E₁ E₂ :=
  let L := libOver h₀ E₁ E₂
  let e := (X.exists_libOver_homeomorph h₀ hX).choose
  have he₁ : e ∘ L.i₁ = Gluing.ι₁ X.j₁ X.j₂ := (X.exists_libOver_homeomorph h₀ hX).choose_spec.1
  have he₂ : e ∘ L.i₂ = Gluing.ι₂ X.j₁ X.j₂ := (X.exists_libOver_homeomorph h₀ hX).choose_spec.2
  have hL : L.ext.IsHom (L.ext.transport h₀ e) e := L.ext.isHom_transport h₀ e
  have h1 : E₁.IsHom (L.ext.transport h₀ e) (Gluing.ι₁ X.j₁ X.j₂) := he₁ ▸ hL.comp ⟨L.isCauchy₁.isAEMorphism, L.comm₁⟩
  have h2 : E₂.IsHom (L.ext.transport h₀ e) (Gluing.ι₂ X.j₁ X.j₂) := he₂ ▸ hL.comp ⟨L.isCauchy₂.isAEMorphism, L.comm₂⟩
  { ext := L.ext.transport h₀ e
    i₁ := Gluing.ι₁ X.j₁ X.j₂
    i₂ := Gluing.ι₂ X.j₁ X.j₂
    isCauchy₁ := h1.isMassCauchyEmbedding h₀
    isCauchy₂ := h2.isMassCauchyEmbedding h₀
    comm₁ := h1.2
    comm₂ := h2.2 }

section Data

variable (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) (hX : X.IsMaximal)

/-- The space of `ppcm` is the glued space, with the quotient topology. -/
theorem ppcm_carrier : (X.ppcm h₀ hX).ext.carrier = Gluing X.j₁ X.j₂ := rfl

theorem ppcm_top : (X.ppcm h₀ hX).ext.top = (inferInstance : TopologicalSpace (Gluing X.j₁ X.j₂)) := rfl

theorem ppcm_i₁ : (X.ppcm h₀ hX).i₁ = Gluing.ι₁ X.j₁ X.j₂ := rfl

theorem ppcm_i₂ : (X.ppcm h₀ hX).i₂ = Gluing.ι₂ X.j₁ X.j₂ := rfl

end Data

/-- **The glued space is Hausdorff** (`rem:CBG_analytique`, first sentence; `ETT.tex:2323`), for every maximal common sub-extension. -/
theorem t2Space_gluing (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) (hX : X.IsMaximal) : T2Space (Gluing X.j₁ X.j₂) := (X.ppcm h₀ hX).ext.t2

/-- **`prop:ppcm_Cauchy`** (`ETT.tex:1994`): « `ppcm` is, up to equivalence, the unique minimal common over-extension of `M₁` and `M₂`. » It is minimal, and the minimal common over-extensions are those equivalent to it. -/
theorem ppcm_Cauchy (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) (hX : X.IsMaximal) :
    (X.ppcm h₀ hX).IsMinimal ∧ ∀ P : CommonOverExtension E₁ E₂, P.IsMinimal → P.Equivalent (X.ppcm h₀ hX) := by
  haveI := h₀.connected
  let L := libOver h₀ E₁ E₂
  have hLmin : L.IsMinimal := (CommonOverExtension.isMinimal_toOver_iff h₀).1 (CBG.ett_ppcm_Cauchy (N₁ := E₁.toDev h₀) (N₂ := E₂.toDev h₀)).1
  have he₁ := (X.exists_libOver_homeomorph h₀ hX).choose_spec.1
  have he₂ := (X.exists_libOver_homeomorph h₀ hX).choose_spec.2
  set e := (X.exists_libOver_homeomorph h₀ hX).choose with he
  have hL : L.ext.IsHom (L.ext.transport h₀ e) e := L.ext.isHom_transport h₀ e
  obtain ⟨e', he', hsymm⟩ := hL.exists_homeomorph e.bijective
  have hes : (e.symm : Gluing X.j₁ X.j₂ → L.ext.carrier) = e'.symm := by
    have : e' = e := Homeomorph.ext fun x ↦ congrFun he' x
    rw [this]; rfl
  -- the morphism from `ppcm` to the library's space
  have hback : (X.ppcm h₀ hX).IsHom L e.symm := by
    refine ⟨by rw [hes]; exact hsymm.1, ?_, ?_⟩
    · funext x; exact (Homeomorph.symm_apply_eq e).2 (congrFun he₁ x).symm
    · funext x; exact (Homeomorph.symm_apply_eq e).2 (congrFun he₂ x).symm
  have hcomp : ∀ {P Q R : CommonOverExtension E₁ E₂} {f : P.ext.carrier → Q.ext.carrier} {g : Q.ext.carrier → R.ext.carrier}, P.IsHom Q f → Q.IsHom R g → P.IsHom R (g ∘ f) := by
    intro P Q R f g hf hg
    exact ⟨(hg.toExt.comp hf.toExt).1, by rw [comp_assoc, hf.2.1, hg.2.1], by rw [comp_assoc, hf.2.2, hg.2.2]⟩
  have hmin : (X.ppcm h₀ hX).IsMinimal := fun Y ↦ by
    obtain ⟨g, hg⟩ := hLmin Y
    exact ⟨_, hcomp hback hg⟩
  refine ⟨hmin, fun P hP ↦ ?_⟩
  obtain ⟨g, hg, hb⟩ := ((CBG.ett_ppcm_Cauchy (N₁ := E₁.toDev h₀) (N₂ := E₂.toDev h₀)).2.1 (P.toOver h₀) ((X.ppcm h₀ hX).toOver h₀)
    ((CommonOverExtension.isMinimal_toOver_iff h₀).2 hP) ((CommonOverExtension.isMinimal_toOver_iff h₀).2 hmin))
  exact ⟨g, CommonOverExtension.isMorphism_iff_isHom.1 hg, hb⟩

end CommonSubExtension

/-- **Any two Cauchy extensions of `M₀` have a common over-extension** (`ETT.tex:2336`). -/
theorem nonempty_commonOverExtension (h₀ : IsMassSpacetime (Ici 0) C₀) (E₁ E₂ : CauchyExtension.{u, u} C₀) : Nonempty (CommonOverExtension E₁ E₂) :=
  ⟨CommonSubExtension.libOver h₀ E₁ E₂⟩

end SingularCBG

end Causal
