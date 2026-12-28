import Causal.Remarks.SingularBTZMaximal.Extension
import Causal.BTZCauchyMaximal

/-!
# Cauchy, BTZ, Cauchy, for singular flat spacetimes

Programme target `T-loc-singular-btz-cauchy-maximal` (layer 3). No label is marked. The sentence below is a conjecture in the author's arXiv
1605.05530 (`BTZ_HAL_1.tex:1455`), a question in his thesis (`these.tex:8477`), and is not in the published version (arXiv 2108.12631). It is
stated here for the singular flat spacetimes of the library, for any `M₂` that is BTZ-maximal; there is one, `Causal.Remarks.SingularBTZExists`. SCOPE says what separates it from the letter of the paper.

> Let `M₀` be a globally hyperbolic singular manifold, `M₁` its maximal Cauchy-extension, `M₂` the maximal BTZ-extension of
> `M₁`, `M₃` the maximal Cauchy-extension of `M₂`. Then `M₃` is both Cauchy-maximal and BTZ-maximal.

* **`cauchy_btz_cauchy_in`**: for every set `A` of angles, `M₀` an `E_A`-spacetime, and all extensions and all maximalities among the
  `E_A`-manifolds. That `M₂` is an `E_A`-manifold is not used.
* **`cauchy_btz_cauchy`**: for all singular flat spacetimes, with the maximal Cauchy extensions of `theo:CBG`
  (`CauchyExtension.IsMaximal`).
* `cauchy_btz_cauchy_of_zero_mem`: if `M₀` is an `E_A`-spacetime with `0 ∈ A` and the maximalities are among the `E_A`-manifolds, the
  conclusion is among all singular flat spacetimes.

## The argument

`M₃` is Cauchy-maximal by its definition. Let `N` be a BTZ-extension of `M₃`. In `N`, the images of `M₁`, `M₂`, `M₃` and of two Cauchy
surfaces are a `BTZTower` (`isBTZTower`): the points without chronological past are the BTZ points
(`SingularRowsGeroch.Iminus_eq_empty_iff`). By `BTZTower.eq_top_of_maximal`, `N` is the image of `M₃`: an open set `Ω` with the Cauchy
surface of `M₁`, with the induced structure, is a Cauchy extension of `M₁` (`openCauchyExtension`), and an open set `W` whose points
outside `M₂` are BTZ points is a BTZ-extension of `M₂` (`openBTZExtension`). They are open in `N`, so they have no angle that `N` has
not.

## Hypothesis checklist

| `BTZ_HAL_1.tex:1455` | here |
|---|---|
| `M₀` a globally hyperbolic singular manifold | ⚠ strengthened: connected, as in `def:singular_spacetime` of ETT; l.741 does not write it. ⚠ reading: `GloballyHyperbolic` is « causal, with compact diamonds » (SCOPE) |
| `M₁` its maximal Cauchy-extension | ✓ a Cauchy extension, Cauchy-maximal |
| `M₂` the maximal BTZ-extension of `M₁` | ✓ any BTZ-extension that is BTZ-maximal, so its uniqueness is not used; its existence (l.1297) is `exists_maximal_btzExtension` (`Causal.Remarks.SingularBTZExists`) |
| `M₃` the maximal Cauchy-extension of `M₂` | ✓ a Cauchy extension, Cauchy-maximal |
| `M₃` Cauchy-maximal and BTZ-maximal | ✓ every Cauchy extension, every BTZ-extension of `M₃`, in any universe, is onto |
| the set `A` of angles | ✓ any; `0 ∈ A` in the paper (l.1250), not asked |

## SCOPE (disclosed)

* `M₂` is a hypothesis of these theorems. It exists for every connected globally hyperbolic `M₁`, all angles allowed (`Causal.Remarks.SingularBTZExists`): the form with the existence of the three extensions is
  `exists_cauchy_btz_cauchy`, and `exists_cauchy_btz_cauchy_in` among the `E_A`-manifolds.
* « Globally hyperbolic » is « causal, with compact diamonds » for `M₀`, `M₁`, `M₂`, `M₃` and for every competitor; for the paper it is « has a
  Cauchy surface » (l.869). See SCOPE of `Causal.Remarks.SingularBTZMaximal.Extension`. The form with the definition of the paper is in the
  scaffold, `CausalScaffold.SingularBTZMaximalPaper`, on files that wait on OQ-202.
* `M₀` not connected is not covered. By hand the general case is by components: a component of a Cauchy extension meets the surface in that of one
  component, and a BTZ-extension joins no two components, its new points being a closed set of lines.
* If `M₃` is Cauchy-compact, more is known: it is maximal among all globally hyperbolic `E_A`-manifolds in which it embeds (arXiv 2108.12631,
  `prop:cauchy_abs_max`). What is new is the other case.
* Instance: `Causal.Remarks.SingularBTZMaximal.Example`, the example of `BTZ_HAL_1.tex:1434`, with every maximality. There the angles are
  `{0}`. With a massive line: a maximal BTZ-extension that is not onto, `two_lines_not_surjective` (`Causal.Remarks.SingularBTZExists.Example`).
* A mixed extension of `M₃`, neither Cauchy nor BTZ, is not spoken of, here or in the paper.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u v v₁ v₂ v₃ w z z₁ z₂ z₃

/-! ### Open sets of a spacetime as extensions -/

section Opens

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {φ : M → N} {A : Set ℝ}
  {C : Causality M} {D : Causality N}

/-- An injective a.e. morphism, read into an open set that contains its image. -/
theorem isAEMorphism_codRestrict (hM : MassCovered M (Ici 0)) (hN : MassCovered N (Ici 0))
    (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hinj : Injective φ) (W : Opens N) (hW : ∀ x, φ x ∈ W) :
    IsAEMorphism (Flat.isom 2) (Minkowski 2) (fun x ↦ (⟨φ x, hW x⟩ : W)) :=
  (isMorOn_top_iff.1 (isMorOn_corestrict_iff.2
    (show IsMorOn _ _ ⊤ (Subtype.val ∘ fun x ↦ (⟨φ x, hW x⟩ : W)) from isMorOn_top_of_injective hM hN hφ hinj))).1

/-- The image of a Cauchy surface is one of the image. -/
theorem isCauchySurfaceOn_range (hM : IsMassSpacetime (Ici 0) C) (hN : IsMassSpacetime (Ici 0) D)
    (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hinj : Injective φ) {S : Set M} (hS : C.IsCauchySurface S) {U : Opens N}
    (hU : (U : Set N) = range φ) : D.IsCauchySurfaceOn U (φ '' S) :=
  (IsEMorphismOn.isCauchySurfaceOn_image_iff (isEMorphism_of_injective hM.covered hN.covered hM.causality_eq hN.causality_eq hφ hinj)
    hinj.injOn le_rfl (by rw [hU, Opens.coe_top, image_univ]) (subset_univ S)).1 hS

theorem val_mem_sing_iff {W : Opens N} (hN : IsMassSpacetime (Ici 0) D) (hW : IsMassSpacetime (Ici 0) (GluedCausality.onOpen D W))
    (x : W) (α : ℝ) : x ∈ SFALocal.sing W α ↔ (x : N) ∈ SFALocal.sing N α :=
  mem_sing_iff_of_injective hW.covered hN.covered (isAEMorphism_opensSingular_val W) Subtype.val_injective x α

/-- **An open set that contains `M` and keeps a Cauchy surface of it is a Cauchy extension of `M`**, with the induced structure. -/
noncomputable def openCauchyExtension (hM : IsMassSpacetime (Ici 0) C) (hG : C.GloballyHyperbolic) (hN : IsMassSpacetime (Ici 0) D)
    (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hinj : Injective φ) {S : Set M} (hS : C.IsCauchySurface S) (W : Opens N)
    (hW : ∀ x, φ x ∈ W) (hWc : IsPreconnected (W : Set N)) (hGW : D.GloballyHyperbolicOn W) (hSW : D.IsCauchySurfaceOn W (φ '' S)) :
    CauchyExtension.{u, v} C :=
  haveI := hN.t2
  haveI := hM.connected
  haveI : ConnectedSpace W := isConnected_iff_connectedSpace.1 ⟨(inferInstance : Nonempty M).elim fun x ↦ ⟨φ x, hW x⟩, hWc⟩
  { carrier := W
    covered := (hN.onOpen W).covered
    causality := GluedCausality.onOpen D W
    causality_eq := (hN.onOpen W).causality_eq
    emb := fun x ↦ ⟨φ x, hW x⟩
    isCauchy := ⟨hG, Causality.globallyHyperbolic_toSubtype hGW, isAEMorphism_codRestrict hM.covered hN.covered hφ hinj W hW,
      fun _ _ h ↦ hinj (congrArg Subtype.val h), S, hS, by
        have h := hSW.toSubtype
        rwa [show (Subtype.val ⁻¹' (φ '' S) : Set W) = (fun x ↦ (⟨φ x, hW x⟩ : W)) '' S from by
          ext y
          exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩] at h⟩ }

/-- **An open set that contains `M`, and besides BTZ points only, is a BTZ-extension of `M`**, with the induced structure. -/
noncomputable def openBTZExtension (hM : IsMassSpacetime (Ici 0) C) (hG : C.GloballyHyperbolic) (hN : IsMassSpacetime (Ici 0) D)
    (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hinj : Injective φ) (W : Opens N)
    (hW : ∀ x, φ x ∈ W) (hWc : IsPreconnected (W : Set N)) (hGW : D.GloballyHyperbolicOn W)
    (hmiss : ∀ y ∈ W, y ∉ range φ → y ∈ SFALocal.sing N 0) : BTZExtension.{u, v} C :=
  haveI := hN.t2
  haveI := hN.secondCountable
  haveI := hM.connected
  haveI : ConnectedSpace W := isConnected_iff_connectedSpace.1 ⟨(inferInstance : Nonempty M).elim fun x ↦ ⟨φ x, hW x⟩, hWc⟩
  { carrier := W
    covered := (hN.onOpen W).covered
    causality := GluedCausality.onOpen D W
    causality_eq := (hN.onOpen W).causality_eq
    emb := fun x ↦ ⟨φ x, hW x⟩
    isBTZ := ⟨hG, Causality.globallyHyperbolic_toSubtype hGW, isAEMorphism_codRestrict hM.covered hN.covered hφ hinj W hW,
      fun _ _ h ↦ hinj (congrArg Subtype.val h), fun y hy ↦ (val_mem_sing_iff hN (hN.onOpen W) y 0).2
        (hmiss y y.2 fun ⟨x, hx⟩ ↦ hy ⟨x, Subtype.ext hx⟩)⟩ }

end Opens

/-! ### The tower in a BTZ-extension of `M₃` -/

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀} {A : Set ℝ}

theorem noPast_eq {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {D : Causality N}
    (hN : IsMassSpacetime (Ici 0) D) : D.noPast = SFALocal.sing N 0 :=
  ext fun x ↦ SingularRowsGeroch.Iminus_eq_empty_iff D.absolutelyMinimal hN.isoChartsCover x

/-- **Among the `E_A`-manifolds**: `M₁` a Cauchy extension of the `E_A`-spacetime `M₀`, Cauchy-maximal; `M₂` a BTZ-extension of `M₁`,
BTZ-maximal; `M₃` a Cauchy extension of `M₂`, Cauchy-maximal. Then `M₃` is Cauchy-maximal and BTZ-maximal. The statement of
`BTZ_HAL_1.tex:1455` for the `E_A`-spacetimes. -/
theorem cauchy_btz_cauchy_in (h₀ : IsMassSpacetime A C₀)
    (E₁ : CauchyExtension.{u, v₁} C₀) (h₁ : IsCauchyMaximalIn.{v₁, z₁} A E₁.causality)
    (E₂ : BTZExtension.{v₁, v₂} E₁.causality) (h₂ : IsBTZMaximalIn.{v₂, z₂} A E₂.causality)
    (E₃ : CauchyExtension.{v₂, v₃} E₂.causality) (h₃ : IsCauchyMaximalIn.{v₃, z₃} A E₃.causality) :
    IsCauchyMaximalIn.{v₃, w} A E₃.causality ∧ IsBTZMaximalIn.{v₃, w} A E₃.causality := by
  have hM₁ := E₁.isMassSpacetime (isMassSpacetime_iff_sing.1 h₀).1
  have hM₂ := E₂.isMassSpacetime hM₁
  have hM₃ := E₃.isMassSpacetime hM₂
  refine ⟨h₃.univ hM₃, fun F hF ↦ ?_⟩
  have hN := F.isMassSpacetime hM₃
  have hNA : IsMassSpacetime A F.causality := isMassSpacetime_iff_sing.2 ⟨hN, (massCovered_iff.1 hF).2⟩
  haveI := hM₁.t2; haveI := hM₁.secondCountable
  haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 hM₁.covered)
  haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 hM₂.covered)
  -- the maps into `N`
  set a₃ := F.emb with ha₃
  set a₂ := a₃ ∘ E₃.emb with ha₂
  set a₁ := a₂ ∘ E₂.emb with ha₁
  have m₃ : IsAEMorphism (Flat.isom 2) (Minkowski 2) a₃ := F.isBTZ.3
  have m₂ : IsAEMorphism (Flat.isom 2) (Minkowski 2) a₂ := m₃.comp E₃.isCauchy.3
  have m₁ : IsAEMorphism (Flat.isom 2) (Minkowski 2) a₁ := m₂.comp E₂.isBTZ.3
  have i₃ : Injective a₃ := F.isBTZ.4
  have i₂ : Injective a₂ := i₃.comp E₃.isCauchy.4
  have i₁ : Injective a₁ := i₂.comp E₂.isBTZ.4
  let V₁ : Opens F.carrier := ⟨range a₁, (isOpenEmbedding_of_injective hM₁.covered F.covered m₁ i₁).isOpen_range⟩
  let V₂ : Opens F.carrier := ⟨range a₂, (isOpenEmbedding_of_injective hM₂.covered F.covered m₂ i₂).isOpen_range⟩
  let V₃ : Opens F.carrier := ⟨range a₃, (isOpenEmbedding_of_injective hM₃.covered F.covered m₃ i₃).isOpen_range⟩
  obtain ⟨S₁, hS₁⟩ := SingularRowsGeroch.geroch_sing_i_imp_iii E₁.causality.absolutelyMinimal hM₁.isoChartsCover E₂.isBTZ.1
  obtain ⟨S₂, hS₂, hS₂'⟩ := E₃.isCauchy.exists_cauchy
  have hP := noPast_eq hN
  have hS₁N : F.causality.IsCauchySurfaceOn V₁ (a₁ '' S₁) := isCauchySurfaceOn_range hM₁ hN m₁ i₁ hS₁ rfl
  have hT : F.causality.BTZTower V₁ V₂ V₃ (a₁ '' S₁) (a₂ '' S₂) :=
    { le₁₂ := range_comp_subset_range _ _
      le₂₃ := range_comp_subset_range _ _
      miss₁ := by
        rintro _ ⟨x, rfl⟩ hx
        rw [hP]
        refine (mem_sing_iff_of_injective hM₂.covered F.covered m₂ i₂ x 0).1 (E₂.isBTZ.5 ?_)
        rintro ⟨y, rfl⟩
        exact hx ⟨y, rfl⟩
      miss₃ := fun x hx ↦ hP ▸ F.isBTZ.5 hx
      sub₁ := image_subset_range _ _
      cauchy₁ := hS₁N
      sub₂ := image_subset_range _ _
      cauchy₂ := isCauchySurfaceOn_range hM₂ hN m₂ i₂ hS₂ rfl
      cauchy₃ := by
        rw [ha₂, image_comp]
        exact isCauchySurfaceOn_range hM₃ hN m₃ i₃ hS₂' rfl }
  have hax := SFAManifolds.singularFlatAxioms F.causality.absolutelyMinimal hN.isoChartsCover
  have hc₁ : IsPreconnected (V₁ : Set F.carrier) := by
    haveI := hM₁.connected; exact isPreconnected_range (IsAEMorphismOf.continuous m₁)
  have hc₂ : IsPreconnected (V₂ : Set F.carrier) := by
    haveI := hM₂.connected; exact isPreconnected_range (IsAEMorphismOf.continuous m₂)
  have hcovW : ∀ W : Opens F.carrier, MassCovered W A := fun W ↦ by
    refine massCovered_iff.2 ⟨massACovered_opens (massCovered_Ici.1 F.covered) W, fun α ⟨x, hx⟩ ↦ (massCovered_iff.1 hF).2 α ⟨x, ?_⟩⟩
    exact (mem_sing_iff_of_injective (massCovered_Ici.2 (massACovered_opens (massCovered_Ici.1 F.covered) W)) F.covered
      (isAEMorphism_opensSingular_val W) Subtype.val_injective x α).1 hx
  have htop : V₃ = ⊤ := by
    refine hT.eq_top_of_maximal hax.causallyArcConnected hax.pushUp (fun x ↦ ?_) F.isBTZ.2 (fun Ω h1 _ hG hS hc ↦ ?_)
      fun W h1 hG hmiss hc ↦ ?_
    · obtain ⟨y, hy, -⟩ := hax.mem_Zplus x univ univ_mem
      exact ⟨y, hy⟩
    · have hs := h₁.univ hM₁ (openCauchyExtension hM₁ E₂.isBTZ.1 hN m₁ i₁ hS₁ Ω (fun x ↦ h1 ⟨x, rfl⟩) (hc hc₁) hG hS) (hcovW Ω)
      refine le_antisymm (fun y hy ↦ ?_) h1
      obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    · have hs := h₂.univ hM₂ (openBTZExtension hM₂ E₂.isBTZ.2 hN m₂ i₂ W (fun x ↦ h1 ⟨x, rfl⟩) (hc hc₂) hG
        fun y hy hy' ↦ hP ▸ hmiss y hy hy') (hcovW W)
      refine le_antisymm (fun y hy ↦ ?_) h1
      obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  exact fun y ↦ (htop ▸ trivial : y ∈ V₃)

/-- **The statement of `BTZ_HAL_1.tex:1455` for the singular flat spacetimes**: `M₁` the maximal Cauchy extension of `M₀`, `M₂` a
BTZ-maximal BTZ-extension of `M₁`, `M₃` the maximal Cauchy extension of `M₂`. Then every Cauchy extension of `M₃` is onto, and every
BTZ-extension of `M₃` is onto. The universes are independent. -/
theorem cauchy_btz_cauchy (h₀ : IsMassSpacetime (Ici 0) C₀)
    (E₁ : CauchyExtension.{u, v₁} C₀) (h₁ : E₁.IsMaximal.{u, v₁, z₁})
    (E₂ : BTZExtension.{v₁, v₂} E₁.causality) (h₂ : ∀ F : BTZExtension.{v₂, z₂} E₂.causality, Surjective F.emb)
    (E₃ : CauchyExtension.{v₂, v₃} E₂.causality) (h₃ : E₃.IsMaximal.{v₂, v₃, z₃}) :
    (∀ F : CauchyExtension.{v₃, w} E₃.causality, Surjective F.emb) ∧ ∀ F : BTZExtension.{v₃, w} E₃.causality, Surjective F.emb := by
  have hM₁ := E₁.isMassSpacetime h₀
  have hM₂ := E₂.isMassSpacetime hM₁
  obtain ⟨h4, h5⟩ := cauchy_btz_cauchy_in.{u, v₁, v₂, v₃, w, z₁, z₂, z₃} h₀ E₁ ((E₁.isMaximal_iff_isCauchyMaximalIn h₀).1 h₁) E₂
    (fun F _ ↦ h₂ F) E₃ ((E₃.isMaximal_iff_isCauchyMaximalIn hM₂).1 h₃)
  exact ⟨fun F ↦ h4 F F.covered, fun F ↦ h5 F F.covered⟩

/-- **From the `E_A`-manifolds to all**, if `0 ∈ A` (`BTZ_HAL_1.tex:1250`): the maximalities of `M₁`, `M₂`, `M₃` are asked among the
`E_A`-manifolds, and `M₃` is maximal among all singular flat spacetimes. -/
theorem cauchy_btz_cauchy_of_zero_mem (h0 : (0 : ℝ) ∈ A) (h₀ : IsMassSpacetime A C₀)
    (E₁ : CauchyExtension.{u, v₁} C₀) (h₁ : IsCauchyMaximalIn.{v₁, z₁} A E₁.causality)
    (E₂ : BTZExtension.{v₁, v₂} E₁.causality) (h₂ : IsBTZMaximalIn.{v₂, z₂} A E₂.causality)
    (E₃ : CauchyExtension.{v₂, v₃} E₂.causality) (h₃ : IsCauchyMaximalIn.{v₃, z₃} A E₃.causality) :
    IsMassSpacetime A E₃.causality ∧ IsCauchyMaximalIn.{v₃, w} (Ici 0) E₃.causality ∧ IsBTZMaximalIn.{v₃, w} (Ici 0) E₃.causality := by
  have hA₂ := E₂.massCovered (E₁.massCovered h₀) h0
  have hM₁ := E₁.isMassSpacetime (isMassSpacetime_iff_sing.1 h₀).1
  have hM₂ := E₂.isMassSpacetime hM₁
  have hM₂A : IsMassSpacetime A E₂.causality := isMassSpacetime_iff_sing.2 ⟨hM₂, (massCovered_iff.1 hA₂).2⟩
  have hM₃A : IsMassSpacetime A E₃.causality :=
    isMassSpacetime_iff_sing.2 ⟨E₃.isMassSpacetime hM₂, (massCovered_iff.1 (E₃.massCovered hM₂A)).2⟩
  obtain ⟨h4, h5⟩ := cauchy_btz_cauchy_in.{u, v₁, v₂, v₃, w, z₁, z₂, z₃} h₀ E₁ h₁ E₂ h₂ E₃ h₃
  exact ⟨hM₃A, (isCauchyMaximalIn_iff hM₃A).1 h4, (isBTZMaximalIn_iff hM₃A.covered h0).1 h5⟩

end SingularCBG

end Causal
