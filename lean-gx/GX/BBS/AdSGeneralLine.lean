import GX.BBS.AdSMisnerSingular
import GX.BBS.AdSCutGlue
import GX.BBS.AdSTachyonSingular
import GX.BBS.AdSGeneralBTZ

/-!
# The tachyons and the Misner spacetime of BBS § 3.7 for every space-like geodesic `c` of `ũAdS₃`: the glued `D` for every two distinct time-like planes through `c`, and `ũAdS₃` less `V` and `V` glued along every two space-like half-planes bounded by `c`, one above the other; every such pair is a pair `S_a`, `S_{a+ζ}` up to an isometry

Target `T-bbs-ads-general-line` (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.1195–1229, l.1268–1275, l.1351–1355. No label is marked. 0 `sorry`, standard axioms only.

> Consider the closure of $D$, and glue $P_1$ to $P_2$ by a hyperbolic isometry of $\uAdS_3$ fixing every point in $c$ and $c_+$. (l.1220–1223)
>
> start again from a space-like geodesic $c$ in $\uAdS_3$, but now consider two space-like half-planes $S_{1}$, $S_{2}$ with common boundary $c$, such that
> $S_{2}$ lies above $S_{1}$, \textit{i.e.} in the future of $S_{1}$. Then remove the intersection $V$ between the past of $S_{2}$ and the future of $S_{1}$, and
> glue $S_{1}$ to $S_{2}$ by a hyperbolic isometry fixing every point in $c$. (l.1268–1273)
>
> Now, instead of removing the intersection $V$ […], keep it and remove the other part (the main part!) of $\uAdS_3$. Glue its two boundary components
> $S_1$, $S_2$ by an AdS-isometry fixing $c$ pointwise. (l.1352–1354)

## Main declarations (namespace `GX.GeneralLine`)

`c̃ = GX.adsInstLift`, the geodesic of record; `S_a = GX.ShiftQuotient.misnerHalfPlane a`; `B_ζ = GX.adsBoost ζ`; an isometry is a lift of an element of `G₋₁` (`GX.IsAdsLift`).

* **The structure of a glued space: `IsGluedStr F P σ Λ A`**, for a closed `F ⊆ ũAdS₃` with `p ∼ σ p` on the face `P` (`GX.AdSPhotonSpace.LeafQuot`): the singular set of `A` is
  the image of `Λ`, and around every point of `F ∖ Λ` off the upper face there is an open `U ⊆ ũAdS₃` on which the gluing map, `w ↦ [w]` for `w ∈ F` and `w ↦ [σ w]` for
  `w ∉ F`, is an embedding of structures. Unique up to the identity (`IsGluedStr.isIso_refl`). An isometry that carries one gluing to another (`Carries`) induces an isomorphism
  (`IsGluedStr.isIso_homeo`). The three structures of record have it: `isGluedStr_tachyon`, `isGluedStr_cut`, `isGluedStr_wedge`.
* **The glued `D`: `Tachyon.Space D`**, for every datum `D : GX.AdSBTZData`, that is `(c, Q₁, Q₂)`: the closure of the component `D` with `P₁` glued to `P₂` by `γ₀`. `Tachyon.exists_str`,
  `Tachyon.isIso_refl`, **`Tachyon.singular`**, and from `(c, Q₁, Q₂)` in one statement **`tachyon_printed`**. The order of `Q₁`, `Q₂` does not matter (`Tachyon.isIso_swap`).
* **The half-planes: `IsSpacelikeHalfPlane c S`**, a component `S` of `Π ∖ c`, `Π ⊇ c` a space-like totally geodesic plane of `ũAdS₃`; `halfPlane_spec`. At `c̃` they are the `S_a` and
  their images `ρ S_a` by the half-turn (**`isSpacelikeHalfPlane_adsInstLift_iff`**).
* **Two half-planes: `pair_trichotomy`.** Two distinct ones are either one above the other, and then some isometry fixing `c` pointwise takes `S₁` to `S₂`; or on opposite sides of `c`, and then
  no point of one is causally related to a point of the other, `I⁺(S₁) ∩ I⁻(S₂) = ∅` and no such isometry exists. To be in the future of `S₁` and to meet it are the same (`above_iff_meets`).
* **The data `HalfPlanes`**: `c`, `S₁`, `S₂`, `S₂ ⊆ I⁺(S₁)`. **`HalfPlanes.exists_normal`**: for one `ζ > 0` and every `a`, an isometry takes `c̃`, `S_a`, `S_{a+ζ}` to `c`, `S₁`, `S₂`; `ζ` depends on the
  pair only (`Normal.zeta_unique`). `HalfPlanes.existsUnique_glue`: the gluing isometry is no choice. `HalfPlanes.surgery`: the closures, `V`, `ζ`.
* **The two spacetimes: `HalfPlanes.cut_singular`** (`ũAdS₃ ∖ V`, one line, every link `.spacelike true 2`, degree 2) and **`HalfPlanes.misner_singular`** (closure of `V`, one line, every link `.misner`,
  degree 0, closed time-like curves), for every glued structure; existence `exists_cutStr`, `exists_misnerStr`; uniqueness `isIso_refl`.
* **They are images of those of record**: `Tachyon.isIso_record`, `HalfPlanes.isIso_record`, by `[p] ↦ [φ p]`, for every normal form.
* **Instances**, at `c = {(0, b e₂)} ≠ c̃`: `halfPlanes_instance`, `tachyon_instance`; at `c̃`, the side `y₂ < 0` and a pair on opposite sides: `sides_instance`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « a space-like geodesic `c` in `ũAdS₃` » | ✓ every one, `IsAdsSpacelikeGeod` |
| « two time-like totally geodesic planes `Q₁`, `Q₂` containing `c` » | ✓ every two distinct ones, in either order; the order of l.1201–1207 is not used |
| « a hyperbolic isometry fixing every point in `c` » | ✓ it is unique, and conjugate to a boost of rapidity `ζ > 0` |
| « two space-like half-planes with common boundary `c` » | ⚠ reading: `IsSpacelikeHalfPlane` (DEC-374 (a)) |
| « `S₂` lies above `S₁`, i.e. in the future of `S₁` » | ⚠ reading: `S₂ ⊆ I⁺(S₁)` (DEC-374 (a)), equivalent to `S₂ ∩ I⁺(S₁) ≠ ∅` |
| « the resulting singular spacetime » | ⚠ the quotient, with the lines, and `IsGluedStr`: SCOPE (a) |
| « space-like of degree `2` », « degree `0` », « Misner » | ✓ every link |
| « positive », « negative » | ⚠ both conventions, side by side: SCOPE (b) |

## SCOPE (disclosed)

* **(a) The structures.** At `c̃`, on the side `y₂ > 0`, they are those of DEC-320 (a), DEC-371 and DEC-372. For the other data they are those of DEC-374: the quotient, with a structure that has
  `IsGluedStr`; the images of the structures at `c̃` have it, and it leaves no freedom.
* **(b) The signs** are those of the theorems at `c̃`; the transport does not change them: an isomorphism of structures is read in `G₋₁`, which keeps the
  orientation and the time orientation of `ũAdS₃` (`GX.kGroup`), also when it reverses `c`. The author means the convention of record (OQ-179, DEC-388), so `c₊` is positive too, where l.1235 prints « negative » (OQ-187), and « negative », l.1275, is right as printed.
* **(c) Opposite sides of `c`.** The text's words give nothing there: neither half-plane is above the other, `V` is empty, and no lift of an element of `G₋₁` fixes `c` pointwise and takes one to the other. By hand,
  an isometry that reverses the time or the orientation does: `(t, y₂) ↦ (−t, −y₂)`, or `y₂ ↦ −y₂`, followed by a boost. So l.1270–1271 forces one side.
* **(d) Not here**: `L₁⁺` (l.1283–1293) for a general `c`; the insertion of `V` (l.1276–1278); the explicit line charts, for which only existence is stated; the glued `W` of l.1370–1377 (`GX.BBS.AdSGeneralBTZ`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `Homeomorph.image_connectedComponentIn`, `IsPreconnected.subset_left_of_subset_union`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real Module

namespace GX

open AdSCover AdSPhotonSpace

/-! ## 1. The structure of a closed set of `ũAdS₃` glued along a face -/

/-- Regularity in fact is transported by an isomorphism that is a homeomorphism. -/
theorem SingularChartStructure.IsIso.isRegularInFact_homeo {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {A : SingularKStructure κ M} {B : SingularKStructure κ N} {Ψ : M ≃ₜ N} (h : A.IsIso B Ψ.toOpenPartialHomeomorph) {x : M}
    (hx : B.IsRegularInFact (Ψ x)) : A.IsRegularInFact x := by
  obtain ⟨V, hV, φ, H⟩ := hx
  refine ⟨Ψ ⁻¹' V, Ψ.continuous.continuousAt hV, φ ∘ Ψ, fun y hy hys e he hye => ?_⟩
  have hys' : Ψ y ∉ B.sing := fun h1 => hys ((h.1 y trivial).1 h1)
  obtain ⟨e', he', hye'⟩ := B.exists_chart hys'
  obtain ⟨g, hg⟩ := H _ hy hys' e' he' hye'
  obtain ⟨k, hk⟩ := h.2 y trivial hys e he hye e' he' hye'
  refine ⟨g * k, ?_⟩
  filter_upwards [hk, Ψ.continuous.continuousAt.eventually hg] with z h1 h2
  change φ (Ψ z) = _
  change e' (Ψ z) = _ at h1
  rw [h2, h1, mul_smul]

namespace GeneralLine

section Glue

variable {F P Λ F' P' Λ' : Set (AdSCover 2)} {σ σ' : AdSCover 2 ≃ₜ AdSCover 2}

/-- **A gluing map** on an open set `U` of `ũAdS₃`: `k w = [w]` if `w ∈ F`, and `k w = [σ w]` if `w ∉ F`; then `σ w ∈ F`. -/
def IsGlueMap (F P : Set (AdSCover 2)) (σ : AdSCover 2 ≃ₜ AdSCover 2) {U : Opens (AdSCover 2)} (k : U → LeafQuot F P σ) : Prop :=
  ∀ w : U, (∃ h : (w : AdSCover 2) ∈ F, k w = cls F P σ ⟨w, h⟩) ∨
    ((w : AdSCover 2) ∉ F ∧ ∃ h : σ w ∈ F, k w = cls F P σ ⟨σ w, h⟩)

/-- **The structure of the glued space** `F/(p ∼ σ p, p ∈ P)` with the lines `Λ`, of record by DEC-374 (b) for `Tachyon.Space`,
`HalfPlanes.CutSpace` and `HalfPlanes.MisnerSpace`: a singular AdS structure `A` whose singular set is
the image of `Λ`, and for which every point of `F ∖ Λ`, not on the upper face `σ P`, has a neighbourhood `U` in `ũAdS₃` on which the
gluing map is an embedding of structures. -/
structure IsGluedStr (F P : Set (AdSCover 2)) (σ : AdSCover 2 ≃ₜ AdSCover 2) (Λ : Set (AdSCover 2))
    (A : SingularKStructure (-1) (LeafQuot F P σ)) : Prop where
  sing : A.sing = cls F P σ '' {p | (p : AdSCover 2) ∈ Λ}
  glue : ∀ w ∈ F, w ∉ Λ → w ∉ σ '' P → ∃ U : Opens (AdSCover 2), w ∈ U ∧ ∃ k : U → LeafQuot F P σ,
    IsGlueMap F P σ k ∧ (adsCoverStructure.restrictOpens U).IsIsoEmbedding A k

/-- **An isometry `φ` carries the gluing `(F, P, σ, Λ)` to `(F', P', σ', Λ')`.** -/
structure Carries (F P : Set (AdSCover 2)) (σ : AdSCover 2 ≃ₜ AdSCover 2) (Λ F' P' : Set (AdSCover 2))
    (σ' : AdSCover 2 ≃ₜ AdSCover 2) (Λ' : Set (AdSCover 2)) (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2) : Prop where
  isLift : IsAdsLift g φ
  image_F : φ '' F = F'
  image_P : φ '' P = P'
  image_Λ : φ '' Λ = Λ'
  comm : ∀ w, φ (σ w) = σ' (φ w)

namespace Carries

variable {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (H : Carries F P σ Λ F' P' σ' Λ' g φ)
include H

theorem mem_F (w : AdSCover 2) : w ∈ F ↔ φ w ∈ F' := by rw [← H.image_F, φ.injective.mem_set_image]

theorem mem_P (w : AdSCover 2) : w ∈ P ↔ φ w ∈ P' := by rw [← H.image_P, φ.injective.mem_set_image]

theorem mem_Λ (w : AdSCover 2) : w ∈ Λ ↔ φ w ∈ Λ' := by rw [← H.image_Λ, φ.injective.mem_set_image]

theorem mem_σP (w : AdSCover 2) : w ∈ σ '' P ↔ φ w ∈ σ' '' P' := by
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨φ v, (H.mem_P v).1 hv, (H.comm v).symm⟩
  · rintro ⟨v, hv, e⟩
    obtain ⟨v, rfl⟩ := φ.surjective v
    exact ⟨v, (H.mem_P v).2 hv, φ.injective ((H.comm v).trans e)⟩

/-- **The homeomorphism of the glued spaces induced by `φ`**, `[p] ↦ [φ p]`. -/
def homeo : LeafQuot F P σ ≃ₜ LeafQuot F' P' σ' where
  toEquiv := Quot.congr (φ.subtype H.mem_F).toEquiv fun x y => by
    change _ ↔ φ x ∈ P' ∧ φ y = σ' (φ x)
    rw [← H.mem_P, ← H.comm, φ.injective.eq_iff]; rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (φ.subtype H.mem_F).continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp (φ.subtype H.mem_F).symm.continuous)

theorem homeo_cls (w : AdSCover 2) (hw : w ∈ F) : H.homeo (cls F P σ ⟨w, hw⟩) = cls F' P' σ' ⟨φ w, (H.mem_F w).1 hw⟩ := rfl

/-- `[p] ↦ [φ p]` carries the line to the line. -/
theorem homeo_image_line {S S' : Set (AdSCover 2)} (hS : φ '' S = S') :
    H.homeo '' (cls F P σ '' {p | (p : AdSCover 2) ∈ S}) = cls F' P' σ' '' {p | (p : AdSCover 2) ∈ S'} := by
  subst hS
  ext q
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨⟨φ p, (H.mem_F _).1 p.2⟩, mem_image_of_mem φ hp, rfl⟩
  · rintro ⟨⟨p, hp⟩, ⟨v, hv, e⟩, rfl⟩
    obtain rfl : φ v = p := e
    exact ⟨_, ⟨⟨v, (H.mem_F v).2 hp⟩, hv, rfl⟩, rfl⟩

/-- The gluing maps correspond. -/
theorem glueMap_eq {U U' : Opens (AdSCover 2)} {k : U → LeafQuot F P σ} {k' : U' → LeafQuot F' P' σ'}
    (hk : IsGlueMap F P σ k) (hk' : IsGlueMap F' P' σ' k') (w : AdSCover 2) (hw : w ∈ U) (hw' : φ w ∈ U') :
    H.homeo (k ⟨w, hw⟩) = k' ⟨φ w, hw'⟩ := by
  rcases hk ⟨w, hw⟩ with ⟨h, e⟩ | ⟨h, h1, e⟩ <;> rcases hk' ⟨φ w, hw'⟩ with ⟨h', e'⟩ | ⟨h', h1', e'⟩
  · rw [e, e', H.homeo_cls]
  · exact absurd ((H.mem_F w).1 h) h'
  · exact absurd ((H.mem_F w).2 h') h
  · rw [e, e', H.homeo_cls]; exact congrArg _ (Subtype.ext (H.comm w))

end Carries

/-- An isometry embeds `U` in `U'` if it maps `U` into `U'`. -/
theorem isIsoEmbedding_isometry {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (hφ : IsAdsLift g φ) {U V : Opens (AdSCover 2)}
    [Nonempty U] (h : ∀ u ∈ U, φ u ∈ V) :
    (adsCoverStructure.restrictOpens U).IsIsoEmbedding (adsCoverStructure.restrictOpens V) fun u : U => (⟨φ u, h u u.2⟩ : V) :=
  adsCover_isIsoEmbedding_restrictOpens ((IsOpenEmbedding.of_comp_iff _ V.isOpen.isOpenEmbedding_subtypeVal).1
    (φ.isOpenEmbedding.comp U.isOpen.isOpenEmbedding_subtypeVal)) fun _ => ⟨g, Eventually.of_forall fun u' => hφ u'⟩

/-- Every point off the line is the class of a point of `F` off `Λ` and off the upper face. -/
theorem exists_rep (hG : IsLeafGlue F P σ) (x : LeafQuot F P σ) (hx : x ∉ cls F P σ '' {p | (p : AdSCover 2) ∈ Λ}) :
    ∃ (w : AdSCover 2) (hw : w ∈ F), w ∉ Λ ∧ w ∉ σ '' P ∧ cls F P σ ⟨w, hw⟩ = x := by
  obtain ⟨⟨p, hp⟩, rfl⟩ := isQuotientMap_cls.surjective x
  by_cases h : p ∈ σ '' P
  · obtain ⟨v, hv, rfl⟩ := h
    have e : cls F P σ ⟨v, hG.subset hv⟩ = cls F P σ ⟨σ v, hp⟩ := (hG.cls_eq_iff _ _).2 (Or.inr (Or.inl ⟨hv, rfl⟩))
    refine ⟨v, hG.subset hv, fun h1 => hx ⟨_, h1, e⟩, ?_, e⟩
    rintro ⟨u, hu, rfl⟩
    exact hG.disj u hu hv
  · exact ⟨p, hp, fun h1 => hx ⟨_, h1, rfl⟩, h, rfl⟩

/-- A gluing map sends a point of `F` to its class. -/
theorem IsGlueMap.of_mem {U : Opens (AdSCover 2)} {k : U → LeafQuot F P σ} (hk : IsGlueMap F P σ k) {w : AdSCover 2} (hw : w ∈ U)
    (h : w ∈ F) : k ⟨w, hw⟩ = cls F P σ ⟨w, h⟩ := by
  rcases hk ⟨w, hw⟩ with ⟨h, e⟩ | ⟨h', -⟩
  · exact e
  · exact absurd h h'

/-- **An isometry that carries one gluing to another induces an isomorphism of the glued structures.** -/
theorem IsGluedStr.isIso_homeo (hG : IsLeafGlue F P σ) {A : SingularKStructure (-1) (LeafQuot F P σ)}
    {A' : SingularKStructure (-1) (LeafQuot F' P' σ')} (hA : IsGluedStr F P σ Λ A) (hA' : IsGluedStr F' P' σ' Λ' A')
    {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (H : Carries F P σ Λ F' P' σ' Λ' g φ) :
    A.IsIso A' H.homeo.toOpenPartialHomeomorph := by
  refine SingularChartStructure.isIso_of_eventually_eq_reg (fun x _ => ?_) fun x _ hx => ?_
  · rw [hA.sing, hA'.sing, ← H.homeo_image_line H.image_Λ]
    exact H.homeo.injective.mem_set_image
  · rw [hA.sing] at hx
    obtain ⟨w, hw, h1, h2, rfl⟩ := exists_rep hG x hx
    obtain ⟨U, hU, k, hk, hkA⟩ := hA.glue w hw h1 h2
    obtain ⟨U', hU', k', hk', hkA'⟩ := hA'.glue (φ w) ((H.mem_F w).1 hw) (fun h => h1 ((H.mem_Λ w).2 h))
      fun h => h2 ((H.mem_σP w).2 h)
    let V : Opens (AdSCover 2) := ⟨U ∩ φ ⁻¹' U', U.isOpen.inter (U'.isOpen.preimage φ.continuous)⟩
    have hVU : V ≤ U := fun v hv => hv.1
    have hwV : w ∈ V := ⟨hU, hU'⟩
    haveI : Nonempty V := ⟨⟨w, hwV⟩⟩
    obtain ⟨χ, hχs, hχ, hχi⟩ := (isIsoEmbedding_isometry H.isLift (U := V) (V := U') fun v hv => hv.2).comp hkA'
    have := ((adsCoverStructure.isIsoEmbedding_opensIncl hVU).comp hkA).exists_isIso_eventually_eq (f := H.homeo) (w := ⟨w, hwV⟩)
      (hχs ▸ mem_univ _) hχi fun v => by rw [hχ]; exact H.glueMap_eq hk hk' v (hVU v.2) v.2.2
    have e : (k ∘ opensIncl hVU) ⟨w, hwV⟩ = cls F P σ ⟨w, hw⟩ := hk.of_mem hU hw
    rw [e] at this
    exact this

/-- **The glued structure is unique**: between two of them the identity is an isomorphism. -/
theorem IsGluedStr.isIso_refl (hG : IsLeafGlue F P σ) {A B : SingularKStructure (-1) (LeafQuot F P σ)} (hA : IsGluedStr F P σ Λ A)
    (hB : IsGluedStr F P σ Λ B) : A.IsIso B (OpenPartialHomeomorph.refl _) := by
  have H : Carries F P σ Λ F P σ Λ 1 (Homeomorph.refl _) :=
    ⟨fun z => by rw [one_smul]; rfl, image_id _, image_id _, image_id _, fun _ => rfl⟩
  refine (SingularChartStructure.isIso_congr (by simp) (funext fun x => ?_)).1 (hA.isIso_homeo hG hB H)
  obtain ⟨p, rfl⟩ := isQuotientMap_cls.surjective x
  rfl

/-- The gluing passes through an isometry. -/
theorem Carries.isLeafGlue {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (H : Carries F P σ Λ F' P' σ' Λ' g φ)
    (hG : IsLeafGlue F P σ) : IsLeafGlue F' P' σ' where
  isClosed := H.image_F ▸ φ.isClosedMap _ hG.isClosed
  subset := H.image_F ▸ H.image_P ▸ image_mono hG.subset
  image w hw := by
    obtain ⟨w, rfl⟩ := φ.surjective w
    rw [← H.comm, ← H.mem_F]; exact hG.image w ((H.mem_P w).2 hw)
  disj w hw := by
    obtain ⟨w, rfl⟩ := φ.surjective w
    rw [← H.comm, ← H.mem_P]; exact hG.disj w ((H.mem_P w).2 hw)
  fix w hw hw' := by
    obtain ⟨w, rfl⟩ := φ.surjective w
    rw [← H.image_P, ← φ.image_closure, φ.injective.mem_set_image] at hw
    rw [← H.mem_P] at hw'
    rw [← H.comm, hG.fix w hw hw']

/-- **The glued structure passes through an isometry.** -/
theorem IsGluedStr.carry {A : SingularKStructure (-1) (LeafQuot F P σ)} (hA : IsGluedStr F P σ Λ A)
    {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (H : Carries F P σ Λ F' P' σ' Λ' g φ) :
    IsGluedStr F' P' σ' Λ' (A.carry H.homeo.toOpenPartialHomeomorph) := by
  have hI : A.IsIso (A.carry H.homeo.toOpenPartialHomeomorph) H.homeo.toOpenPartialHomeomorph := SingularChartStructure.isIso_carry _ _
  refine ⟨by rw [hI.sing_eq_image, hA.sing, H.homeo_image_line H.image_Λ], fun w hw h1 h2 => ?_⟩
  obtain ⟨w, rfl⟩ := φ.surjective w
  obtain ⟨U, hU, k, hk, hkA⟩ := hA.glue w ((H.mem_F w).2 hw) (fun h => h1 ((H.mem_Λ w).1 h)) fun h => h2 ((H.mem_σP w).1 h)
  let U' : Opens (AdSCover 2) := ⟨φ.symm ⁻¹' U, U.isOpen.preimage φ.symm.continuous⟩
  have hs : φ.symm (φ w) ∈ U := by rwa [φ.symm_apply_apply]
  haveI : Nonempty U' := ⟨⟨φ w, hs⟩⟩
  refine ⟨U', hs, fun v => H.homeo (k ⟨φ.symm v, v.2⟩), fun v => ?_, ?_⟩
  · have hv : φ (φ.symm (v : AdSCover 2)) = v := φ.apply_symm_apply _
    rcases hk ⟨φ.symm v, v.2⟩ with ⟨h, e⟩ | ⟨h, h', e⟩
    · refine Or.inl ⟨hv ▸ (H.mem_F _).1 h, ?_⟩
      exact (congrArg H.homeo e).trans (congrArg (cls F' P' σ') (Subtype.ext hv))
    · have e' : φ (σ (φ.symm v)) = σ' v := by rw [H.comm, hv]
      refine Or.inr ⟨fun h3 => h ((H.mem_F _).2 (hv.symm ▸ h3)), e' ▸ (H.mem_F _).1 h', ?_⟩
      exact (congrArg H.homeo e).trans (congrArg (cls F' P' σ') (Subtype.ext e'))
  · exact ((isIsoEmbedding_isometry H.isLift.symm (U := U') (V := U) fun v hv => hv).comp hkA).comp ⟨_, rfl, rfl, hI⟩

end Glue

/-- A gluing map restricted to a smaller open set. -/
theorem exists_glueMap {F P : Set (AdSCover 2)} {σ : AdSCover 2 ≃ₜ AdSCover 2} {A : SingularKStructure (-1) (LeafQuot F P σ)}
    {U V : Opens (AdSCover 2)} (hVU : V ≤ U) {k : U → LeafQuot F P σ}
    (hk : (adsCoverStructure.restrictOpens U).IsIsoEmbedding A k) {w : AdSCover 2} (hw : w ∈ V)
    (h : ∀ v (hv : v ∈ V), (∃ h : v ∈ F, k ⟨v, hVU hv⟩ = cls F P σ ⟨v, h⟩) ∨
      (v ∉ F ∧ ∃ h : σ v ∈ F, k ⟨v, hVU hv⟩ = cls F P σ ⟨σ v, h⟩)) :
    ∃ U : Opens (AdSCover 2), w ∈ U ∧ ∃ k : U → LeafQuot F P σ,
      IsGlueMap F P σ k ∧ (adsCoverStructure.restrictOpens U).IsIsoEmbedding A k :=
  haveI : Nonempty V := ⟨⟨w, hw⟩⟩
  ⟨V, hw, k ∘ opensIncl hVU, fun v => h v v.2, (adsCoverStructure.isIsoEmbedding_opensIncl hVU).comp hk⟩

/-! ## 2. The structures of record are the glued structures -/

section Record

open ShiftQuotient WedgeGlue SpacelikeWedge

/-- **The structure of record of `ũAdS₃ ∖ V` with `S_{a₁}` glued to `S_{a₂}`** (DEC-371) is the glued structure. -/
theorem isGluedStr_cut {a₁ a₂ : ℝ} (h12 : a₁ < a₂) :
    IsGluedStr (wedge a₁ a₂)ᶜ (misnerHalfPlane a₁) (adsBoost (a₂ - a₁)) adsInstLift (SpacelikeWedge.str h12) := by
  refine ⟨SpacelikeWedge.str_sing h12, fun w hw h1 h2 => ?_⟩
  obtain ⟨k, e₁, e₂, k1, k2, -⟩ := str_pieces h12
  have hS2 : adsBoost (a₂ - a₁) '' misnerHalfPlane a₁ = misnerHalfPlane a₂ := by
    rw [adsBoost_image_misnerHalfPlane, add_sub_cancel]
  rcases (mem_compl_wedge_iff w).1 hw with h | ⟨h, h3 | h3⟩ | h
  · exact exists_glueMap le_rfl e₁ h fun v hv => Or.inl ⟨_, rfl⟩
  · let V : Opens (AdSCover 2) := ⟨misnerDomain ∩ misnerRapidity ⁻¹' Iio a₂,
      continuousOn_misnerRapidity.isOpen_inter_preimage isOpen_misnerDomain isOpen_Iio⟩
    have hV : V ≤ side := fun v hv => hv.1
    refine exists_glueMap hV e₂ (show w ∈ V from ⟨h, h3.trans_lt h12⟩) fun v hv => ?_
    rcases le_or_gt (misnerRapidity v) a₁ with h4 | h4
    · exact Or.inl (k1 ⟨v, hv.1⟩ h4)
    · exact Or.inr ⟨fun h5 => h5 ⟨hv.1, h4, hv.2⟩, k2 ⟨v, hv.1⟩ h4.le⟩
  · exact absurd (hS2 ▸ ⟨h, h3⟩) h2
  · exact absurd h h1

/-- **The structure of record of `closure V` with `S_a` glued to `S_{a+ζ}`** (DEC-372) is the glued structure. -/
theorem isGluedStr_wedge (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    IsGluedStr (closure (misnerWedge a (a + ζ))) (misnerHalfPlane a) (misner.Φ ζ) adsInstLift (MisnerWedge.str a hζ) := by
  have hG := isSlabGlue_misner a hζ
  refine ⟨MisnerWedge.str_sing hζ, fun w hw h1 h2 => ?_⟩
  have hU : w ∈ misnerDomain := by
    by_contra h; exact h1 ((hG.notMem_iff hw).1 h)
  obtain ⟨h3, h4⟩ := hG.f_mem hw hU
  have h5 : misnerRapidity w < a + ζ := lt_of_le_of_ne h4 fun h => h2 ((hG.mem_image_P w).2 ⟨hU, h⟩)
  have h3' : a ≤ misnerRapidity w := h3
  obtain ⟨hb, e, -⟩ := hG.isIsoEmbedding_band hU
  have e' := e.comp (hG.isIsoEmbedding_coe MisnerWedge.nonempty_domain)
  let V : Opens (AdSCover 2) := band misner (max (a - ζ) (misnerRapidity w - ζ / 2)) (min (a + ζ) (misnerRapidity w + ζ / 2))
  have hV : V ≤ band misner (misnerRapidity w - ζ / 2) (misnerRapidity w + ζ / 2) := fun v hv =>
    ⟨hv.1, (max_lt_iff.1 hv.2.1).2, (lt_min_iff.1 hv.2.2).2⟩
  refine exists_glueMap hV e' (show w ∈ V from ⟨hU, max_lt (by show _ < misnerRapidity w; linarith) (by
    show _ < misnerRapidity w; linarith), lt_min h5 (by show misnerRapidity w < _; linarith)⟩) fun v hv => ?_
  have k1 : a - ζ < misnerRapidity v := (max_lt_iff.1 hv.2.1).1
  have k2 : misnerRapidity v < a + ζ := (lt_min_iff.1 hv.2.2).1
  rcases le_or_gt a (misnerRapidity v) with h6 | h6
  · have hv' : v ∈ closure (misnerWedge a (a + ζ)) := hG.mem_F_of_mem hv.1 ⟨h6, k2.le⟩
    exact Or.inl ⟨hv', hG.cov_of_mem (Datum.Dom.mk v hv.1) hv'⟩
  · have hv' : misner.Φ ζ v ∈ closure (misnerWedge a (a + ζ)) := hG.mem_F_of_mem (adsBoost_mem_misner ζ hv.1) (by
      show misnerRapidity (adsBoost ζ v) ∈ _
      rw [misnerRapidity_adsBoost ζ hv.1]; constructor <;> linarith)
    exact Or.inr ⟨fun h7 => absurd (hG.f_mem h7 hv.1).1 (not_le.2 h6), hv', hG.cov_of_apply_mem (Datum.Dom.mk v hv.1) hv'⟩

variable (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)

include hζ in
/-- The gluing of the closure of `D(φ₁, ζ)`, `P(φ₁)` to `P(φ₁ + ζ)` by the boost, has the form of `GX.AdSPhotonSpace.IsLeafGlue`. -/
theorem isLeafGlue_tachyon : IsLeafGlue (closure (adsBTZOther φ₁ ζ)) (adsBTZHalfPlane φ₁) (adsBoost ζ) where
  isClosed := isClosed_closure
  subset w hw := by rw [closure_adsBTZOther_eq φ₁ hζ]; exact Or.inl (Or.inl (Or.inr hw))
  image w hw := by
    rw [closure_adsBTZOther_eq φ₁ hζ, ← adsBoost_image_halfPlane]
    exact Or.inl (Or.inr (mem_image_of_mem _ hw))
  disj w hw hw' := by
    have h := adsBoost_image_halfPlane ζ φ₁ ▸ mem_image_of_mem (adsBoost ζ) hw
    linarith [h.2, hw'.2]
  fix w hw hw' := by
    rw [closure_adsBTZHalfPlane] at hw
    exact adsBoost_line ζ (hw.resolve_left hw')

/-- The space of record `𝒯(φ₁, ζ)`, whose gluing is written with `adsBTZMap ζ`, is the space glued by the boost: `[p] ↦ [p]`. -/
def tachyonHomeo (ζ : ℝ) : AdSTachyonSpace φ₁ ζ ≃ₜ LeafQuot (closure (adsBTZOther φ₁ ζ)) (adsBTZHalfPlane φ₁) (adsBoost ζ) where
  toEquiv := Quot.congr (Equiv.refl _) fun x y => by
    change (x : AdSCover 2) ∈ _ ∧ (y : AdSCover 2) = _ ↔ (x : AdSCover 2) ∈ _ ∧ (y : AdSCover 2) = _
    exact and_congr_right fun hx => by rw [← adsBoost_eq ζ (Or.inl hx.1)]; rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

theorem tachyonHomeo_mk (p : closure (adsBTZOther φ₁ ζ)) : tachyonHomeo φ₁ ζ (AdSTachyonSpace.mk φ₁ ζ p) = cls _ _ _ p := rfl

/-- **The structure of record of the tachyon spacetime** (DEC-320 (a)), read by `[p] ↦ [p]`, is the glued structure. -/
theorem isGluedStr_tachyon : IsGluedStr (closure (adsBTZOther φ₁ ζ)) (adsBTZHalfPlane φ₁) (adsBoost ζ)
    (adsInstLift ∪ adsConjGeod adsInstLift)
    ((adsTachyonSpaceStructure φ₁ hζ).carry (tachyonHomeo φ₁ ζ).toOpenPartialHomeomorph) := by
  have hI : (adsTachyonSpaceStructure φ₁ hζ).IsIso _ (tachyonHomeo φ₁ ζ).toOpenPartialHomeomorph :=
    SingularChartStructure.isIso_carry _ _
  have hE := closure_adsBTZOther_eq φ₁ hζ
  refine ⟨?_, fun w hw h1 h2 => ?_⟩
  · rw [hI.sing_eq_image, adsTachyonSpaceStructure, adsTachyonSpaceStructureOf_sing]
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩
      · exact ⟨p, Or.inl hp, rfl⟩
      · exact ⟨p, Or.inr hp, rfl⟩
    · rintro ⟨p, hp | hp, rfl⟩
      · exact ⟨_, Or.inl ⟨p, hp, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
  · rw [adsBoost_image_halfPlane] at h2
    rw [hE] at hw
    rcases hw with ((hw | hw) | hw) | hw
    · exact exists_glueMap le_rfl ((isIsoEmbedding_adsTachyonSpace_mk φ₁ hζ hζ).comp ⟨_, rfl, rfl, hI⟩) hw fun v hv => Or.inl ⟨_, rfl⟩
    · obtain ⟨k, hk, k1, k2⟩ := exists_isIsoEmbedding_adsTachyonStrip φ₁ hζ hζ
      refine exists_glueMap le_rfl (hk.comp ⟨_, rfl, rfl, hI⟩) (show w ∈ (adsTachyonD φ₁ hζ hζ).strip from
        ⟨hw.1, by rw [hw.2]; exact ⟨show φ₁ - ζ < φ₁ by linarith, show φ₁ < φ₁ + ζ by linarith⟩⟩) fun v hv => ?_
      have hv' : adsRapidity v ∈ Ioo (φ₁ - ζ) (φ₁ + ζ) := hv.2
      rcases le_or_gt (adsRapidity v) φ₁ with h3 | h3
      · obtain ⟨h4, e⟩ := k1 ⟨v, hv⟩ h3
        exact Or.inl ⟨h4, congrArg (tachyonHomeo φ₁ ζ) e⟩
      · obtain ⟨h4, e⟩ := k2 ⟨v, hv⟩ h3.le
        have hb : adsBoost ζ v = adsBTZMap ζ v := adsBoost_eq ζ (Or.inl hv.1)
        refine Or.inr ⟨fun h5 => ?_, hb.symm ▸ h4, (congrArg (tachyonHomeo φ₁ ζ) e).trans (congrArg (cls _ _ _) (Subtype.ext hb.symm))⟩
        have hvW : v ∈ adsBTZW φ₁ ζ := ⟨hv.1, h3, hv'.2⟩
        obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 h5 _ (isOpen_adsBTZW φ₁ ζ) hvW
        exact (Set.disjoint_left.1 (compl_adsBTZCut_eq φ₁ ζ).2) hu hu'
    · exact absurd hw h2
    · exact absurd hw h1

end Record

/-! ## 3. The tachyon spacetime for every space-like geodesic `c` (l.1195–1229) -/

/-- If `γ₀` is the lift of `g γ_ζ g⁻¹` that fixes `φ(c̃)` pointwise, then `φ` carries the boost to `γ₀`, on the whole of `ũAdS₃`. -/
theorem comm_boost {g γ : kGroup (-1) 2} {φ γ₀ : AdSCover 2 ≃ₜ AdSCover 2} (hφ : IsAdsLift g φ) (hγ : IsAdsLift γ γ₀) {ζ : ℝ}
    (hc : γ = g * adsBTZGamma ζ * g⁻¹) (hfix : ∀ z ∈ φ '' adsInstLift, γ₀ z = z) (w : AdSCover 2) :
    φ (adsBoost ζ w) = γ₀ (φ w) := by
  have h1 := (isAdsLift_adsBoost ζ).trans hφ
  have h2 := hφ.trans hγ
  rw [show γ * g = g * adsBTZGamma ζ by rw [hc]; group] at h2
  have h0 : adsGeodPt 0 ∈ adsInstLift := by rw [adsInstLift_eq_range]; exact ⟨0, rfl⟩
  exact DFunLike.congr_fun (h1.eq_of_apply_eq h2 (z := adsGeodPt 0) (by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, adsBoost_line ζ (Or.inl h0), hfix _ (mem_image_of_mem φ h0)])) w

/-- The class map on an open part `D` of `F`, an embedding of structures for one gluing, is one for the image of the gluing. -/
theorem Carries.isIsoEmbedding_cls {F P Λ F' P' Λ' : Set (AdSCover 2)} {σ σ' : AdSCover 2 ≃ₜ AdSCover 2} {g : kGroup (-1) 2}
    {φ : AdSCover 2 ≃ₜ AdSCover 2} (H : Carries F P σ Λ F' P' σ' Λ' g φ) {A : SingularKStructure (-1) (LeafQuot F P σ)}
    {A' : SingularKStructure (-1) (LeafQuot F' P' σ')} (hI : A.IsIso A' H.homeo.toOpenPartialHomeomorph) {D D' : Opens (AdSCover 2)}
    (hD : φ '' D = D') (hne : (D : Set (AdSCover 2)).Nonempty) (h : (D : Set (AdSCover 2)) ⊆ F)
    (hA : (adsCoverStructure.restrictOpens D).IsIsoEmbedding A fun w => cls F P σ ⟨w, h w.2⟩) :
    ∃ h' : (D' : Set (AdSCover 2)) ⊆ F', (adsCoverStructure.restrictOpens D').IsIsoEmbedding A' fun w => cls F' P' σ' ⟨w, h' w.2⟩ := by
  have h' : (D' : Set (AdSCover 2)) ⊆ F' := by rw [← hD, ← H.image_F]; exact image_mono h
  have hs : ∀ u ∈ D', φ.symm u ∈ D := fun u hu => by
    obtain ⟨v, hv, rfl⟩ := hD.symm.subset hu
    rw [φ.symm_apply_apply]; exact hv
  haveI : Nonempty D' := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨⟨φ v, hD.subset (mem_image_of_mem φ hv)⟩⟩
  refine ⟨h', ?_⟩
  have := ((isIsoEmbedding_isometry H.isLift.symm hs).comp hA).comp ⟨_, rfl, rfl, hI⟩
  convert this using 1
  funext w
  exact congrArg (cls F' P' σ') (Subtype.ext (φ.apply_symm_apply _).symm)

namespace Tachyon

variable (D : AdSBTZData)

/-- **The tachyon spacetime of the data `(c, Q₁, γ₀)`**, or `(c, Q₁, Q₂)` (`GX.existsUnique_adsBTZData`), as a space (l.1220–1223): the closure
of `D` (`GX.AdSBTZData.other`) in `ũAdS₃`, with `P₁` glued to `P₂` by `γ₀`; the quotient topology. -/
abbrev Space : Type := LeafQuot (closure D.other) D.P₁ D.γ₀

/-- The line `c`. -/
def pastLine : Set (Space D) := cls _ _ _ '' {p | (p : AdSCover 2) ∈ D.c}

/-- The line `c₊`. -/
def futureLine : Set (Space D) := cls _ _ _ '' {p | (p : AdSCover 2) ∈ D.cf}

/-- **The singular AdS structures of the tachyon spacetime**: the glued structures, with lines `c ∪ c₊`. -/
def IsStr (A : SingularKStructure (-1) (Space D)) : Prop := IsGluedStr (closure D.other) D.P₁ D.γ₀ (D.c ∪ D.cf) A

variable {D} in
/-- **A normal form carries the gluing of record to that of the data.** -/
theorem carries {φ₁ ζ : ℝ} (N : D.Normal φ₁ ζ) : Carries (closure (adsBTZOther φ₁ ζ)) (adsBTZHalfPlane φ₁) (adsBoost ζ)
    (adsInstLift ∪ adsConjGeod adsInstLift) (closure D.other) D.P₁ D.γ₀ (D.c ∪ D.cf) N.g N.φ where
  isLift := N.isLift
  image_F := by rw [N.φ.image_closure, N.image_other]
  image_P := N.image_P₁
  image_Λ := by rw [image_union, N.image_c, N.image_cf]
  comm := comm_boost N.isLift D.isLift N.conj (N.image_c ▸ D.fix)

theorem isLeafGlue : IsLeafGlue (closure D.other) D.P₁ D.γ₀ := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  exact (carries N).isLeafGlue (isLeafGlue_tachyon 0 hζ)

theorem isOpen_other : IsOpen D.other := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  rw [← N.image_other]
  exact N.φ.isOpenMap _ (isOpen_adsBTZOther 0 hζ)

/-- **The structure exists**, for all the data. -/
theorem exists_str : ∃ A, IsStr D A := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  exact ⟨_, (isGluedStr_tachyon 0 hζ).carry (carries N)⟩

/-- **The structure is unique**, up to the identity. -/
theorem isIso_refl {A B : SingularKStructure (-1) (Space D)} (hA : IsStr D A) (hB : IsStr D B) :
    A.IsIso B (OpenPartialHomeomorph.refl _) := IsGluedStr.isIso_refl (isLeafGlue D) hA hB

/-- No point of the lines `c`, `c₊` of the spacetime of record is regular in fact: the holonomy of the links is not `1`. -/
theorem record_no_regular_extension (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) {x : AdSTachyonSpace φ₁ ζ}
    (hx : x ∈ AdSTachyonSpace.pastLine φ₁ ζ ∪ AdSTachyonSpace.futureLine φ₁ ζ) : ¬ (adsTachyonSpaceStructure φ₁ hζ).IsRegularInFact x := by
  obtain ⟨η, hη, hx'⟩ := (mem_adsTachyonSpaceStructureOf_sing_iff φ₁ hζ hζ x).1 ((adsTachyonSpaceStructureOf_sing φ₁ hζ hζ).symm.subset hx)
  obtain ⟨L, _, C, Δ, h⟩ := exists_isTachyonLine φ₁ hη hζ
  refine (h.isSingLinePointVia hζ hζ hx').no_regular_extension fun h1 => ?_
  have key : ∀ c : ℝ, (1 : Causal.Flat.lorentz 2) = HS.boost 1 c → c = 0 := fun c h2 => by
    have h3 := congrArg (fun A : Causal.Flat.lorentz 2 => ((A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) CutGlueAdS.nullVec).1) h2
    obtain ⟨b0, -, -⟩ := adsBTZBoost_coords c CutGlueAdS.nullVec
    obtain ⟨h0, -, h4⟩ := CutGlueAdS.nullVec_coords
    change CutGlueAdS.nullVec.1 = (((HS.boost 1 c : Causal.Flat.lorentz 2) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) CutGlueAdS.nullVec).1 at h3
    rw [b0, h0, h4] at h3
    exact Real.exp_eq_one_iff c |>.1 (by rw [← Real.cosh_add_sinh]; linarith)
  rcases h.ends with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h1] at h2 <;> have := key _ h2 <;> linarith

/-- **BBS § 3.7, l.1218–1229, for every datum `(c, Q₁, γ₀)`.** -/
theorem singular {A : SingularKStructure (-1) (Space D)} (hA : IsStr D A) :
    (A.sing = pastLine D ∪ futureLine D ∧ Disjoint (pastLine D) (futureLine D)) ∧
    (adsCoverStructure.restrictOpens ⟨D.other, isOpen_other D⟩).IsIsoEmbedding A
      (fun w => cls _ _ _ ⟨w, subset_closure w.2⟩) ∧
    (IsSingularAdSSpacetime (Space D) A ∧ IsSingularKSpacetimeCentred (-1) (Space D) A ∧
      IsSingularKSpacetimeLiteral (-1) (Space D) A) ∧
    (A.IsSingularLine (pastLine D) ∧ A.IsSingularLine (futureLine D) ∧
      ∀ ℓ, A.IsSingularLine ℓ → ℓ ⊆ pastLine D ∨ ℓ ⊆ futureLine D) ∧
    (∀ x, ¬ A.IsInteraction x) ∧
    (∀ ℓ, ℓ = pastLine D ∨ ℓ = futureLine D → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (Θ : OpenPartialHomeomorph (Susp (BiSusp L)) (Space D)), (Δ.liftedSusp.kSuspStructure (-1)).IsIso A Θ ∧
        Θ.source = univ ∧ ℓ ⊆ Θ.target) ∧
    ∀ x ∈ pastLine D ∪ futureLine D, A.HasLineClass x {.spacelike false 2} ∧ ¬ A.IsRegularInFact x ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ →
        C.HasType (.spacelike false 2) ∧ C.linkType.degree = 2 ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  have H := carries N
  have hR := isGluedStr_tachyon 0 hζ
  have h0 : (adsTachyonSpaceStructure 0 hζ).IsIso _ (tachyonHomeo 0 ζ).toOpenPartialHomeomorph :=
    SingularChartStructure.isIso_carry _ _
  have h1 := hR.isIso_homeo (isLeafGlue_tachyon 0 hζ) hA H
  let Ψ : AdSTachyonSpace 0 ζ ≃ₜ Space D := (tachyonHomeo 0 ζ).trans H.homeo
  have hI : (adsTachyonSpaceStructure 0 hζ).IsIso A Ψ.toOpenPartialHomeomorph :=
    (SingularChartStructure.isIso_congr (by simp) (by funext x; rfl)).1 (h0.trans h1)
  have hp : Ψ '' AdSTachyonSpace.pastLine 0 ζ = pastLine D := by
    rw [show (Ψ : _ → _) = H.homeo ∘ tachyonHomeo 0 ζ from rfl, image_comp, pastLine, ← H.homeo_image_line N.image_c]
    exact congrArg _ (image_image _ _ _)
  have hf : Ψ '' AdSTachyonSpace.futureLine 0 ζ = futureLine D := by
    rw [show (Ψ : _ → _) = H.homeo ∘ tachyonHomeo 0 ζ from rfl, image_comp, futureLine, ← H.homeo_image_line N.image_cf]
    exact congrArg _ (image_image _ _ _)
  obtain ⟨⟨a1, a2⟩, -, -, -, ⟨-, b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2, d3⟩, e, f1, f2, -⟩ := adsTachyonSpace_singular 0 hζ
  have hC := hI.isSingularKSpacetimeCentred_homeo b1
  have el : ∀ η : ℝ, (η = 1 ∨ η = -1) → Ψ '' adsTachyonLine 0 ζ η = if η = 1 then pastLine D else futureLine D := by
    rintro η (rfl | rfl)
    · rw [adsTachyonLine, if_pos rfl, if_pos rfl, hp]
    · rw [adsTachyonLine, if_neg (by norm_num), if_neg (by norm_num), hf]
  refine ⟨⟨?_, ?_⟩, ?_, ⟨hC.isSingularKSpacetime, hC, hI.isSingularKSpacetimeLiteral_homeo b2⟩, ⟨?_, ?_, fun ℓ hℓ => ?_⟩, fun x hx => ?_,
    ?_, ?_⟩
  · rw [hI.sing_eq_image, a1, image_union, hp, hf]
  · rw [← hp, ← hf]; exact (disjoint_image_iff Ψ.injective).2 a2
  · exact (H.isIsoEmbedding_cls h1 (D := ⟨adsBTZOther 0 ζ, isOpen_adsBTZOther 0 hζ⟩) (D' := ⟨D.other, isOpen_other D⟩) N.image_other
      (⟨_, (mem_adsBTZOther_iff 0 hζ (AdSCover.mk (-1) 0)).2 (Or.inl (by simp))⟩) subset_closure
      ((isIsoEmbedding_adsTachyonSpace_mk 0 hζ hζ).comp ⟨_, rfl, rfl, h0⟩)).2
  · rw [← hp]; exact hI.isSingularLine_homeo.2 d1
  · rw [← hf]; exact hI.isSingularLine_homeo.2 d2
  · have e : ℓ = Ψ '' (Ψ ⁻¹' ℓ) := (image_preimage_eq _ Ψ.surjective).symm
    rw [e] at hℓ ⊢
    rw [← hp, ← hf]
    exact (d3 _ (hI.isSingularLine_homeo.1 hℓ)).imp (fun h => image_mono h) fun h => image_mono h
  · obtain ⟨y, rfl⟩ := Ψ.surjective x
    exact e y (hI.isInteraction_homeo.1 hx)
  · have key : ∀ η : ℝ, (η = 1 ∨ η = -1) → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
        (Θ : OpenPartialHomeomorph (Susp (BiSusp L)) (Space D)), (Δ.liftedSusp.kSuspStructure (-1)).IsIso A Θ ∧
          Θ.source = univ ∧ (if η = 1 then pastLine D else futureLine D) ⊆ Θ.target := by
      intro η hη
      obtain ⟨g1, L, _, C, Δ, g2⟩ := c2 η hη
      obtain ⟨g3, g4, g5, -⟩ := c1 η L _ C Δ g2
      refine ⟨L, inferInstance, C, Δ, (g2.lineChart hζ).trans Ψ.toOpenPartialHomeomorph, g3.trans hI, ?_, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source, g4]; exact eq_univ_of_forall fun _ => ⟨trivial, trivial⟩
      · rw [← el η hη]
        rintro _ ⟨x, hx, rfl⟩
        rw [OpenPartialHomeomorph.trans_target, g5]
        refine ⟨trivial, ?_⟩
        change Ψ.symm (Ψ x) ∈ adsTachyonNhd 0 ζ η
        rw [Ψ.symm_apply_apply]; exact g1 hx
    rintro ℓ (rfl | rfl)
    · simpa using key 1 (Or.inl rfl)
    · have := key (-1) (Or.inr rfl)
      rwa [if_neg (by norm_num)] at this
  · rw [← hp, ← hf, ← image_union]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k1, k2⟩ := f1 x hx
    refine ⟨hI.hasLineClass_homeo.2 (f2 ▸ k1), fun h => record_no_regular_extension 0 hζ hx (hI.isRegularInFact_homeo h), fun L _ C Δ h => ?_⟩
    obtain ⟨k3, k4, k5⟩ := k2 L _ C Δ (hI.isSingLinePointVia_homeo.1 h)
    exact ⟨k3, by rw [GammaLinkCircle.hasType_iff.1 k3]; rfl, k4, k5⟩

/-- For every normal form of the data, `[p] ↦ [φ p]` is an isomorphism of the structure of record of `𝒯(φ₁, ζ)` with every structure of the
general space: the general tachyon spacetime is an image of that of record. -/
theorem isIso_record {φ₁ ζ : ℝ} (N : D.Normal φ₁ ζ) {A : SingularKStructure (-1) (Space D)} (hA : IsStr D A) :
    (adsTachyonSpaceStructure φ₁ N.ζ_pos).IsIso A ((tachyonHomeo φ₁ ζ).trans (carries N).homeo).toOpenPartialHomeomorph := by
  have h0 : (adsTachyonSpaceStructure φ₁ N.ζ_pos).IsIso _ (tachyonHomeo φ₁ ζ).toOpenPartialHomeomorph :=
    SingularChartStructure.isIso_carry _ _
  exact (SingularChartStructure.isIso_congr (by simp) (by funext x; rfl)).1
    (h0.trans ((isGluedStr_tachyon φ₁ N.ζ_pos).isIso_homeo (isLeafGlue_tachyon φ₁ N.ζ_pos) hA (carries N)))

/-- Near a point of `P₁`, a point `u` of the closure of `D` whose image `γ₀ u` is in the closure of `D` is on `P₁`. -/
theorem exists_nhd_face {u : AdSCover 2} (hu : u ∈ D.P₁) :
    ∃ V : Opens (AdSCover 2), u ∈ V ∧ ∀ v ∈ V, v ∈ closure D.other → D.γ₀ v ∈ closure D.other → v ∈ D.P₁ := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  have H := carries N
  have hW : ∀ w ∈ adsBTZW 0 ζ, w ∉ closure (adsBTZOther 0 ζ) := fun w hw h => by
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 h _ (isOpen_adsBTZW 0 ζ) hw
    exact (Set.disjoint_left.1 (compl_adsBTZCut_eq 0 ζ).2) hv hv'
  refine ⟨⟨N.φ '' adsTachyonBand (-ζ) ζ, N.φ.isOpenMap _ (isOpen_adsTachyonBand _ _)⟩, ?_, ?_⟩
  · rw [← N.image_P₁] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    exact mem_image_of_mem _ ⟨hw.1, by rw [hw.2]; constructor <;> linarith⟩
  · rintro _ ⟨w, ⟨hw, h1, h2⟩, rfl⟩ h3 h4
    rw [← H.comm, ← H.mem_F] at h4
    rw [← H.mem_F] at h3
    rw [← H.mem_P]
    refine ⟨hw, le_antisymm (not_lt.1 fun h => hW w ⟨hw, h, by linarith⟩ h3) (not_lt.1 fun h => ?_)⟩
    have hb : adsBoost ζ w = adsBTZMap ζ w := adsBoost_eq ζ (Or.inl hw)
    rw [hb] at h4
    exact hW _ ⟨adsBTZMap_mem ζ hw, by rw [adsRapidity_adsBTZMap ζ hw]; constructor <;> linarith⟩ h4

theorem swap_other : D.swap.other = D.other := D.swap_spec.2.2.2.2.2.2.1

/-- The spaces of `(c, Q₂, γ₀⁻¹)` and of `(c, Q₁, γ₀)` are the same, by `[p] ↦ [p]`. -/
def swapHomeo : Space D.swap ≃ₜ Space D where
  toEquiv := {
    toFun := Quot.lift (fun p => cls _ _ _ ⟨p, swap_other D ▸ p.2⟩) fun x y h =>
      ((isLeafGlue D).cls_eq_iff _ _).2 (Or.inr (Or.inr ((D.swap_spec.2.2.2.2.2.2.2 x y).1 h)))
    invFun := Quot.lift (fun p => cls _ _ _ ⟨p, (swap_other D).symm ▸ p.2⟩) fun x y h =>
      ((isLeafGlue D.swap).cls_eq_iff _ _).2 (Or.inr (Or.inr ((D.swap_spec.2.2.2.2.2.2.2 y x).2 h)))
    left_inv := by rintro ⟨p⟩; rfl
    right_inv := by rintro ⟨p⟩; rfl }
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_subtype_val.subtype_mk _))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_subtype_val.subtype_mk _))

theorem swapHomeo_cls (w : AdSCover 2) (h : w ∈ closure D.swap.other) :
    swapHomeo D (cls _ _ _ ⟨w, h⟩) = cls _ _ _ ⟨w, swap_other D ▸ h⟩ := rfl

theorem swapHomeo_line : swapHomeo D '' pastLine D.swap = pastLine D ∧ swapHomeo D '' futureLine D.swap = futureLine D := by
  constructor <;> ext q <;> constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨_, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨⟨p, (swap_other D).symm ▸ p.2⟩, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨_, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨⟨p, (swap_other D).symm ▸ p.2⟩, hp, rfl⟩, rfl⟩

/-- **The order of `Q₁` and `Q₂` does not matter** (l.1201–1207): the tachyon spacetimes of `(c, Q₁, Q₂)` and `(c, Q₂, Q₁)` are isomorphic by `[p] ↦ [p]`. -/
theorem isIso_swap {A : SingularKStructure (-1) (Space D)} {B : SingularKStructure (-1) (Space D.swap)} (hA : IsStr D A)
    (hB : IsStr D.swap B) : B.IsIso A (swapHomeo D).toOpenPartialHomeomorph := by
  have hs := (singular D hA).1.1
  have hs' := (singular D.swap hB).1.1
  refine SingularChartStructure.isIso_of_eventually_eq_reg (fun x _ => ?_) fun x _ hx => ?_
  · rw [hs, hs', ← (swapHomeo_line D).1, ← (swapHomeo_line D).2, ← image_union]
    exact (swapHomeo D).injective.mem_set_image
  rw [hs', pastLine, futureLine, ← image_union] at hx
  obtain ⟨w, hw, h1, h2, rfl⟩ := exists_rep (Λ := D.c ∪ D.cf) (isLeafGlue D.swap) x hx
  by_cases hP : w ∈ D.P₂
  · -- the glued face
    obtain ⟨U', hU', k', hk', hkB⟩ := hB.glue w hw h1 h2
    rw [← D.image_P₁] at hP
    obtain ⟨u, hu, rfl⟩ := hP
    have huF : u ∈ closure D.other := (isLeafGlue D).subset hu
    have hu1 : u ∉ D.c ∪ D.cf := fun h => h1 (by
      rcases h with h | h
      · rw [D.fix u h]; exact Or.inl h
      · rw [D.fix_cf u h]; exact Or.inr h)
    have hu2 : u ∉ D.γ₀ '' D.P₁ := by
      rintro ⟨v, hv, rfl⟩; exact (isLeafGlue D).disj v hv hu
    obtain ⟨U, hU, k, hk, hkA⟩ := hA.glue u huF hu1 hu2
    obtain ⟨O, hO, hO'⟩ := exists_nhd_face D hu
    let V : Opens (AdSCover 2) := ⟨U ∩ D.γ₀ ⁻¹' U' ∩ O, (U.isOpen.inter (U'.isOpen.preimage D.γ₀.continuous)).inter O.isOpen⟩
    have hVU : V ≤ U := fun v hv => hv.1.1
    have huV : u ∈ V := ⟨⟨hU, hU'⟩, hO⟩
    haveI : Nonempty V := ⟨⟨u, huV⟩⟩
    have hVe := (isIsoEmbedding_isometry D.isLift (U := V) (V := U') fun v hv => hv.1.2).comp hkB
    obtain ⟨χ, hχs, hχ, hχi⟩ := (adsCoverStructure.isIsoEmbedding_opensIncl hVU).comp hkA
    have := hVe.exists_isIso_eventually_eq (f := swapHomeo D) (w := ⟨u, huV⟩) (hχs ▸ mem_univ _) hχi fun v => by
      rw [hχ]
      change swapHomeo D (k' ⟨D.γ₀ v, v.2.1.2⟩) = k ⟨v, v.2.1.1⟩
      have hγ : D.swap.γ₀ (D.γ₀ v) = v := D.γ₀.symm_apply_apply _
      rcases hk ⟨v, v.2.1.1⟩ with ⟨h, e⟩ | ⟨h, h', e⟩ <;> rcases hk' ⟨D.γ₀ v, v.2.1.2⟩ with ⟨g, e'⟩ | ⟨g, g', e'⟩ <;> rw [e, e', swapHomeo_cls]
      · exact ((isLeafGlue D).cls_eq_iff _ _).2 (Or.inr (Or.inr ⟨hO' v v.2.2 h (swap_other D ▸ g), rfl⟩))
      · exact congrArg _ (Subtype.ext hγ)
      · exact absurd h' (swap_other D ▸ g)
    have e : ((k' : U' → Space D.swap) ∘ fun v : V => (⟨D.γ₀ v, v.2.1.2⟩ : U')) ⟨u, huV⟩ = cls _ _ _ ⟨D.γ₀ u, hw⟩ := hk'.of_mem hU' hw
    rw [e] at this
    exact this
  · -- the points of `D`
    have hwD : w ∈ D.other := by
      have hw' : w ∈ closure D.other := swap_other D ▸ hw
      by_contra h
      obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
      obtain ⟨N⟩ := hN 0
      rw [← N.image_other, ← N.φ.image_closure] at hw'
      obtain ⟨v, hv, rfl⟩ := hw'
      rw [closure_adsBTZOther_eq 0 hζ] at hv
      rcases hv with ((hv | hv) | hv) | hv
      · exact h (N.image_other ▸ mem_image_of_mem _ hv)
      · refine h2 ?_
        rw [D.swap.image_P₁, D.swap_spec.2.2.2.1, ← N.image_P₁]; exact mem_image_of_mem _ hv
      · exact hP (N.image_P₂ ▸ mem_image_of_mem _ hv)
      · refine h1 ?_
        rw [← N.image_c, ← N.image_cf, ← image_union]; exact mem_image_of_mem _ hv
    have hB' := (singular D.swap hB).2.1
    obtain ⟨χ, hχs, hχ, hχi⟩ := (singular D hA).2.1
    have hle : (⟨D.other, isOpen_other D⟩ : Opens (AdSCover 2)) ≤ ⟨D.swap.other, isOpen_other D.swap⟩ := (swap_other D).symm.subset
    haveI : Nonempty (⟨D.other, isOpen_other D⟩ : Opens (AdSCover 2)) := ⟨⟨w, hwD⟩⟩
    exact ((adsCoverStructure.isIsoEmbedding_opensIncl hle).comp hB').exists_isIso_eventually_eq (f := swapHomeo D) (w := ⟨w, hwD⟩)
      (hχs ▸ mem_univ _) hχi fun v => by rw [hχ]; rfl

end Tachyon

/-! ## 4. The space-like half-planes bounded by `c` (l.1269–1270) -/

section HalfPlane

open ShiftQuotient

/-- The points of `ũAdS₃` over the totally geodesic plane of the 3-plane `V`. -/
def planeSet (V : Submodule ℝ (KAmb 2)) : Set (AdSCover 2) := {w | (adsCover w : KAmb 2) ∈ kSection (-1) V}

/-- `S` is a half, bounded by `c`, of a component `Π` of `planeSet V`: `c ⊆ Π`, and `S` is a component of `Π ∖ c`. -/
def IsHalfOf (V : Submodule ℝ (KAmb 2)) (c S : Set (AdSCover 2)) : Prop :=
  ∃ z ∈ c, c ⊆ connectedComponentIn (planeSet V) z ∧
    ∃ w ∈ connectedComponentIn (planeSet V) z \ c, S = connectedComponentIn (connectedComponentIn (planeSet V) z \ c) w

/-- **A space-like half-plane with boundary `c`** (l.1269–1270): a component `S` of `Π ∖ c`, where `Π` is a space-like totally geodesic plane
of `ũAdS₃`, that is a component of the preimage of a space-like plane section of `X₋₁`, and `Π` contains `c`. -/
def IsSpacelikeHalfPlane (c S : Set (AdSCover 2)) : Prop :=
  ∃ V : Submodule ℝ (KAmb 2), finrank ℝ V = 3 ∧ IsKSpacelikeTGPlane (-1) V ∧ IsHalfOf V c S

theorem isKSpacelikeTGPlane_kMap (g : kGroup (-1) 2) {V : Submodule ℝ (KAmb 2)} (h : IsKSpacelikeTGPlane (-1) V) :
    IsKSpacelikeTGPlane (-1) (kMap g V) := by
  intro P hP h2 ⟨q, hq⟩
  have e : kMap g (kMap g⁻¹ P) = P := by rw [← kMap_mul, mul_inv_cancel, kMap_one]
  rw [← e]
  refine isKSpacelikePlane_kMap g (h _ ?_ ((finrank_kMap _ _).trans h2) ⟨_, kGroup_mem_kModel (g⁻¹ : kGroup (-1) 2).2 hq.1, mem_kMap.2 hq.2⟩)
  have : kMap g⁻¹ (kMap g V) = V := by rw [← kMap_mul, inv_mul_cancel, kMap_one]
  rw [← this]; exact Submodule.map_mono hP

theorem IsHalfOf.image {V : Submodule ℝ (KAmb 2)} {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (hφ : IsAdsLift g φ)
    {c S : Set (AdSCover 2)} (h : IsHalfOf V c S) : IsHalfOf (kMap g V) (φ '' c) (φ '' S) := by
  obtain ⟨z, hz, hc, w, hw, rfl⟩ := h
  have e : φ '' connectedComponentIn (planeSet V) z = connectedComponentIn (planeSet (kMap g V)) (φ z) := by
    rw [φ.image_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hw.1⟩)]
    exact congrArg (connectedComponentIn · _) (hφ.image_section V)
  have e' : φ '' (connectedComponentIn (planeSet V) z \ c) = connectedComponentIn (planeSet (kMap g V)) (φ z) \ φ '' c := by
    rw [image_sdiff φ.injective, e]
  exact ⟨φ z, mem_image_of_mem φ hz, e ▸ image_mono hc, φ w,
    e' ▸ mem_image_of_mem φ hw, by rw [φ.image_connectedComponentIn hw, e']⟩

/-- **Isometries map half-planes bounded by `c` to half-planes bounded by the image of `c`.** -/
theorem IsSpacelikeHalfPlane.image {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (hφ : IsAdsLift g φ) {c S : Set (AdSCover 2)}
    (h : IsSpacelikeHalfPlane c S) : IsSpacelikeHalfPlane (φ '' c) (φ '' S) := by
  obtain ⟨V, h3, hV, h⟩ := h
  exact ⟨kMap g V, (finrank_kMap g V).trans h3, isKSpacelikeTGPlane_kMap g hV, h.image hφ⟩

/-- **The half-turn** `ρ : (θ, y) ↦ (θ, −y)`, an isometry with `ρ(c̃) = c̃` that exchanges the two sides of `c̃`. -/
def halfTurn : AdSCover 2 ≃ₜ AdSCover 2 := exists_isAdsLift_adsRhoGamma.choose

theorem isAdsLift_halfTurn : IsAdsLift adsRhoGamma halfTurn := exists_isAdsLift_adsRhoGamma.choose_spec.1

theorem halfTurn_apply (w : AdSCover 2) : halfTurn w = AdSCover.mk w.angle (-w.space) := exists_isAdsLift_adsRhoGamma.choose_spec.2.1 w

theorem halfTurn_image_line : halfTurn '' adsInstLift = adsInstLift := exists_isAdsLift_adsRhoGamma.choose_spec.2.2.2.1

/-- `ρ B_s = B_{−s} ρ`. -/
theorem halfTurn_adsBoost (s : ℝ) (w : AdSCover 2) : halfTurn (adsBoost s w) = adsBoost (-s) (halfTurn w) := by
  have h1 := (isAdsLift_adsBoost s).trans isAdsLift_halfTurn
  have h2 := isAdsLift_halfTurn.trans (isAdsLift_adsBoost (-s))
  rw [adsRhoGamma_mul] at h1
  have h0 : adsGeodPt 0 ∈ adsInstLift := by rw [adsInstLift_eq_range]; exact ⟨0, rfl⟩
  exact DFunLike.congr_fun (h1.eq_of_apply_eq h2 (z := adsGeodPt 0) (by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, adsBoost_line s (Or.inl h0),
      adsBoost_line (-s) (Or.inl (halfTurn_image_line ▸ mem_image_of_mem _ h0))])) w

theorem image_adsBoost_halfTurn (s : ℝ) (A : Set (AdSCover 2)) : adsBoost s '' (halfTurn '' A) = halfTurn '' (adsBoost (-s) '' A) := by
  rw [image_image, image_image]
  exact image_congr fun w _ => by rw [halfTurn_adsBoost, neg_neg]

theorem adsBoost_image_line' (s : ℝ) : adsBoost s '' adsInstLift = adsInstLift := adsBoost_image_line s subset_union_left

/-- The plane `{θ = 0}`. -/
theorem misnerHalfPlane_zero : misnerHalfPlane 0 = {w | w.angle = 0 ∧ 0 < w.space 1} := by
  have hpi := Real.pi_pos
  ext w
  rw [mem_misnerHalfPlane_iff, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : Real.sin w.angle = 0 := (mul_eq_zero.1 h3).resolve_left (adsRad_pos _).ne'
    exact ⟨(Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h4, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1]; constructor <;> linarith, h2, ?_⟩
    change adsRad _ * Real.sin w.angle = 0
    rw [h1, Real.sin_zero, mul_zero]

theorem halfTurn_image_zero : halfTurn '' misnerHalfPlane 0 = {w | w.angle = 0 ∧ w.space 1 < 0} := by
  rw [misnerHalfPlane_zero]
  ext w
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    rw [halfTurn_apply]
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨AdSCover.mk w.angle (-w.space), ⟨h1, by simpa using h2⟩, ?_⟩
    rw [halfTurn_apply]; exact ext_iff'.2 ⟨rfl, by simp⟩

/-- The points over a plane that has the equation `t = 0`: the component of a point of `θ = 0` is `{θ = 0}`. -/
theorem component_zero {V : Submodule ℝ (KAmb 2)} (hV : ∀ q : KAmb 2, q ∈ V ↔ q.2.1 = 0) {z : AdSCover 2} (hz : z.angle = 0) :
    connectedComponentIn (planeSet V) z = {w | w.angle = 0} := by
  have hpi := Real.pi_pos
  have hS : planeSet V = {w | Real.sin w.angle = 0} := by
    ext w
    refine (adsCover_mem_kSection_iff.trans (hV _)).trans ?_
    change adsRad _ * Real.sin w.angle = 0 ↔ _
    exact mul_eq_zero_iff_left (adsRad_pos _).ne'
  have hsub : {w : AdSCover 2 | w.angle = 0} ⊆ planeSet V := fun w (hw : w.angle = 0) => by
    rw [hS]; show Real.sin w.angle = 0; rw [hw, Real.sin_zero]
  refine Subset.antisymm ?_ (IsPreconnected.subset_connectedComponentIn ?_ hz hsub)
  · have h1 : connectedComponentIn (planeSet V) z ⊆ {w | -(π / 2) < w.angle ∧ w.angle < π / 2} := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        ((isOpen_lt continuous_const continuous_angle).inter (isOpen_lt continuous_angle continuous_const))
        (v := {w | w.angle < -(π / 2) ∨ π / 2 < w.angle})
        ((isOpen_lt continuous_angle continuous_const).union (isOpen_lt continuous_const continuous_angle)) ?_ ?_
        ⟨z, mem_connectedComponentIn (hsub hz), by show _ ∧ _; rw [hz]; constructor <;> linarith⟩
      · rw [Set.disjoint_left]
        rintro w ⟨h1, h2⟩ (h | h) <;> linarith
      · intro w hw
        have h0 : Real.sin w.angle = 0 := hS.subset (connectedComponentIn_subset _ _ hw)
        by_cases h1 : w.angle < -(π / 2)
        · exact Or.inr (Or.inl h1)
        by_cases h2 : π / 2 < w.angle
        · exact Or.inr (Or.inr h2)
        refine Or.inl ⟨lt_of_le_of_ne (not_lt.1 h1) fun h => ?_, lt_of_le_of_ne (not_lt.1 h2) fun h => ?_⟩
        · rw [← h, Real.sin_neg, Real.sin_pi_div_two] at h0; norm_num at h0
        · rw [h, Real.sin_pi_div_two] at h0; norm_num at h0
    intro w hw
    have h0 : Real.sin w.angle = 0 := hS.subset (connectedComponentIn_subset _ _ hw)
    obtain ⟨h2, h3⟩ := h1 hw
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h0
  · have : {w : AdSCover 2 | w.angle = 0} = range fun y => AdSCover.mk 0 y := by
      ext w; exact ⟨fun h => ⟨w.space, ext_iff'.2 ⟨Eq.symm h, rfl⟩⟩, by rintro ⟨y, rfl⟩; rfl⟩
    rw [this]
    exact isPreconnected_range (AdSCover.continuous_mk' continuous_const continuous_id)

/-- The two components of `{θ = 0} ∖ c̃`. -/
theorem component_zero_diff {w : AdSCover 2} (hw : w.angle = 0) (h1 : w ∉ adsInstLift) :
    (connectedComponentIn ({w | w.angle = 0} \ adsInstLift) w = misnerHalfPlane 0 ∧ w ∈ misnerHalfPlane 0) ∨
      (connectedComponentIn ({w | w.angle = 0} \ adsInstLift) w = halfTurn '' misnerHalfPlane 0 ∧ w ∈ halfTurn '' misnerHalfPlane 0) := by
  have hy : Continuous fun w : AdSCover 2 => w.space 1 := continuous_space_apply 1
  have hne : ∀ v : AdSCover 2, v.angle = 0 → v ∉ adsInstLift → v.space 1 ≠ 0 := fun v hv h h0 =>
    h (SpacelikeWedge.mem_line_iff.2 ⟨hv, h0⟩)
  have hO : IsOpen {w : AdSCover 2 | 0 < w.space 1} := isOpen_lt continuous_const hy
  have hO' : IsOpen {w : AdSCover 2 | w.space 1 < 0} := isOpen_lt hy continuous_const
  have hd : Disjoint {w : AdSCover 2 | 0 < w.space 1} {w | w.space 1 < 0} := by
    rw [Set.disjoint_left]; intro v (h : 0 < v.space 1) (h' : v.space 1 < 0); exact lt_asymm h h'
  have hcov : ∀ {C : Set (AdSCover 2)}, C ⊆ {w | w.angle = 0} \ adsInstLift → C ⊆ {w | 0 < w.space 1} ∪ {w | w.space 1 < 0} :=
    fun hC v hv => (hne v (hC hv).1 (hC hv).2).lt_or_gt.symm
  have hpre : IsPreconnected (misnerHalfPlane 0) := by
    have : misnerHalfPlane 0 = (fun y => AdSCover.mk 0 y) '' {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1} := by
      rw [misnerHalfPlane_zero]
      ext v
      exact ⟨fun ⟨h, h'⟩ => ⟨v.space, h', ext_iff'.2 ⟨h.symm, rfl⟩⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨rfl, hy⟩⟩
    rw [this]
    refine (Convex.isPreconnected ?_).image _ (AdSCover.continuous_mk' continuous_const continuous_id).continuousOn
    exact convex_halfSpace_gt (f := fun y : EuclideanSpace ℝ (Fin 2) => y 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have hs := connectedComponentIn_subset ({w | w.angle = 0} \ adsInstLift) w
  have hwm : w ∈ connectedComponentIn ({w | w.angle = 0} \ adsInstLift) w := mem_connectedComponentIn ⟨hw, h1⟩
  have hsub : misnerHalfPlane 0 ⊆ {w | w.angle = 0} \ adsInstLift := fun v hv => by
    rw [misnerHalfPlane_zero] at hv
    exact ⟨hv.1, fun h => hv.2.ne' (SpacelikeWedge.mem_line_iff.1 h).2⟩
  have hsub' : halfTurn '' misnerHalfPlane 0 ⊆ {w | w.angle = 0} \ adsInstLift := fun v hv => by
    rw [halfTurn_image_zero] at hv
    exact ⟨hv.1, fun h => hv.2.ne (SpacelikeWedge.mem_line_iff.1 h).2⟩
  rcases (hne w hw h1).lt_or_gt with h2 | h2
  · have hw' : w ∈ halfTurn '' misnerHalfPlane 0 := by rw [halfTurn_image_zero]; exact ⟨hw, h2⟩
    refine Or.inr ⟨Subset.antisymm (fun v hv => ?_)
      ((hpre.image _ halfTurn.continuous.continuousOn).subset_connectedComponentIn hw' hsub'), hw'⟩
    rw [halfTurn_image_zero]
    exact ⟨(hs hv).1, isPreconnected_connectedComponentIn.subset_right_of_subset_union hO hO' hd (hcov hs) ⟨w, hwm, h2⟩ hv⟩
  · have hw' : w ∈ misnerHalfPlane 0 := by rw [misnerHalfPlane_zero]; exact ⟨hw, h2⟩
    refine Or.inl ⟨Subset.antisymm (fun v hv => ?_) (hpre.subset_connectedComponentIn hw' hsub), hw'⟩
    rw [misnerHalfPlane_zero]
    exact ⟨(hs hv).1, isPreconnected_connectedComponentIn.subset_left_of_subset_union hO hO' hd (hcov hs) ⟨w, hwm, h2⟩ hv⟩

/-- A space-like 3-plane that contains `c̃` has the equation `t cosh a = y₂ sinh a` for one `a`. -/
theorem exists_eq_plane {V : Submodule ℝ (KAmb 2)} (h3 : finrank ℝ V = 3) (hV : IsKSpacelikeTGPlane (-1) V)
    (hc : ∀ z ∈ adsInstLift, (adsCover z : KAmb 2) ∈ kSection (-1) V) :
    ∃ a : ℝ, ∀ q : KAmb 2, q ∈ V ↔ q.2.1 * Real.cosh a = q.2.2 1 * Real.sinh a := by
  obtain ⟨h0, h1⟩ := adsBTZ_base_mem hc
  obtain ⟨u, hu, hu0⟩ := adsBTZ_exists_dir h3
  have hpar := fun q (hq : q ∈ V) => adsBTZ_parallel h3 h0 h1 hu hq
  have hQ := (adsBTZ_mem_iff h0 h1 u).1 hu
  set α := u.2.1
  set β := u.2.2 1
  have hm := ((kTGPlane_type_iff (by norm_num) (p := kBase 2) ⟨kBase_mem _, h0⟩).1.1 hV) (adsBTZQ α β)
    (mem_kTangentAt.2 ⟨hQ, by rw [kPolar_kBase]; simp [adsBTZQ]⟩) (fun h => by
      have e1 := congrArg (fun q : KAmb 2 => q.2.1) h
      have e2 := congrArg (fun q : KAmb 2 => q.2.2 1) h
      simp [adsBTZQ, eSp] at e1 e2
      exact hu0.elim (fun h => h e1) fun h => h e2)
  rw [kMetric_adsBTZQ] at hm
  have hβ : β ≠ 0 := fun h => by rw [h] at hm; nlinarith [sq_nonneg α]
  have hne : β - α ≠ 0 := fun h => by
    have : β = α := by linarith
    rw [this] at hm; linarith
  have hq : 0 < (β + α) / (β - α) := by
    have : (β + α) / (β - α) = (β + α) * (β - α) / (β - α) ^ 2 := by field_simp
    rw [this]; exact div_pos (by nlinarith) (by positivity)
  set a := Real.log ((β + α) / (β - α)) / 2
  have ha : β * Real.sinh a - α * Real.cosh a = 0 := (adsBTZ_log_div_eq_iff hne hq).1 rfl
  refine ⟨a, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h2 := hpar q h
    have : β * (q.2.1 * Real.cosh a - q.2.2 1 * Real.sinh a) = 0 := by linear_combination (-Real.cosh a) * h2 - q.2.2 1 * ha
    linarith [(mul_eq_zero.1 this).resolve_left hβ]
  · rw [adsBTZ_mem_iff h0 h1]
    have hC := (Real.cosh_pos a).ne'
    have e : adsBTZQ q.2.1 (q.2.2 1) = (q.2.2 1 / β) • adsBTZQ α β := by
      refine kAmb2_ext ?_ ?_ ?_ ?_
      · simp [adsBTZQ]
      · simp [adsBTZQ, eSp]
        rw [div_mul_eq_mul_div, eq_div_iff hβ]
        refine mul_right_cancel₀ hC ?_
        linear_combination β * h + q.2.2 1 * ha
      · simp [adsBTZQ, eSp]
      · simp [adsBTZQ, eSp]; field_simp
    rw [e]; exact V.smul_mem _ hQ

/-- The 3-plane `{t = 0}`. -/
def planeT : Submodule ℝ (KAmb 2) := LinearMap.ker ((LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))) ∘ₗ LinearMap.snd ℝ ℝ (Causal.Minkowski 2))

theorem mem_planeT (q : KAmb 2) : q ∈ planeT ↔ q.2.1 = 0 := by simp [planeT]

theorem planeT_spec : finrank ℝ planeT = 3 ∧ IsKSpacelikeTGPlane (-1) planeT := by
  constructor
  · set f := (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))) ∘ₗ LinearMap.snd ℝ ℝ (Causal.Minkowski 2)
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 (fun x => ⟨(0, (x, 0)), by simp [f]⟩), finrank_top, Module.finrank_self, finrank_kAmb_two] at h1
    have h2 : finrank ℝ (LinearMap.ker f) = 3 := by omega
    exact h2
  · refine (kTGPlane_type_iff (by norm_num) (p := kBase 2) ⟨kBase_mem _, (mem_planeT _).2 (by simp [kBase])⟩).1.2 fun v hv hv0 => ?_
    obtain ⟨h1, h2⟩ := mem_kTangentAt.1 hv
    rw [kPolar_kBase] at h2
    rw [mem_planeT] at h1
    rw [kMetric_neg_one, h2]
    have h3 : v.2.2 ≠ 0 := fun h => hv0 (Prod.ext h2 (Prod.ext h1 h))
    have := norm_pos_iff.2 h3
    simp only [Causal.Flat.minkQ, h1]
    nlinarith

/-- **`S₀` is a half-plane bounded by `c̃`.** -/
theorem isSpacelikeHalfPlane_zero : IsSpacelikeHalfPlane adsInstLift (misnerHalfPlane 0) := by
  have h0 : adsGeodPt 0 ∈ adsInstLift := by rw [adsInstLift_eq_range]; exact ⟨0, rfl⟩
  have hC := component_zero mem_planeT (z := adsGeodPt 0) rfl
  have hw : misnerPoint.pt.angle = 0 := rfl
  have hwS : misnerPoint.pt ∈ misnerHalfPlane 0 := misner_instance.1.2
  have hwc : misnerPoint.pt ∉ adsInstLift := fun h => SpacelikeWedge.line_notMem_domain h hwS.1
  refine ⟨planeT, planeT_spec.1, planeT_spec.2, _, h0, ?_, misnerPoint.pt, ?_, ?_⟩
  · rw [hC]; exact fun w hw => (SpacelikeWedge.mem_line_iff.1 hw).1
  · rw [hC]; exact ⟨hw, hwc⟩
  · rw [hC]
    rcases component_zero_diff hw hwc with h | h
    · exact h.1.symm
    · have h1 := misnerHalfPlane_zero.subset hwS
      have h2 := halfTurn_image_zero.subset h.2
      exact absurd h1.2 (lt_asymm h2.2)

/-- **The space-like half-planes with boundary `c̃`** are the `S_a` and their images `ρ S_a` on the other side of `c̃`. -/
theorem isSpacelikeHalfPlane_adsInstLift_iff {S : Set (AdSCover 2)} : IsSpacelikeHalfPlane adsInstLift S ↔
    ∃ a : ℝ, S = misnerHalfPlane a ∨ S = halfTurn '' misnerHalfPlane a := by
  constructor
  · rintro ⟨V, h3, hV, h⟩
    obtain ⟨a, ha⟩ := exists_eq_plane h3 hV fun v hv => connectedComponentIn_subset (planeSet V) _ (h.choose_spec.2.1 hv)
    obtain ⟨z, hz, hc, w, hw, e⟩ := h.image (isAdsLift_adsBoost (-a))
    rw [adsBoost_image_line'] at hz hc hw e
    have hinv : ∀ q : KAmb 2, (adsBTZGamma (-a) : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((adsBTZGamma a : KAmb 2 ≃ₗ[ℝ] KAmb 2) q) = q := fun q => by
      rw [← kGroup_mul_apply, ← adsBTZGamma_add, neg_add_cancel, adsBTZGamma_zero]; rfl
    have hV0 : ∀ q : KAmb 2, q ∈ kMap (adsBTZGamma (-a)) V ↔ q.2.1 = 0 := fun q => by
      have h1 := adsBTZGamma_eq_toLp a q
      rw [← hinv q, mem_kMap, ha, hinv q, h1]
      have hs := Real.cosh_sq a
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      constructor
      · intro h; linear_combination h - q.2.1 * hs
      · intro h; rw [h]; ring
    have hz0 := (SpacelikeWedge.mem_line_iff.1 hz).1
    rw [component_zero hV0 hz0] at hw e
    have hb : ∀ A : Set (AdSCover 2), adsBoost a '' (adsBoost (-a) '' A) = A := fun A => by
      rw [image_image]
      refine (image_congr fun w _ => ?_).trans (image_id' A)
      rw [← adsBoost_add, add_neg_cancel, adsBoost_zero]; rfl
    rcases component_zero_diff hw.1 hw.2 with h | h
    · refine ⟨a, Or.inl ?_⟩
      rw [← hb S, e, h.1, adsBoost_image_misnerHalfPlane, zero_add]
    · refine ⟨-a, Or.inr ?_⟩
      rw [← hb S, e, h.1, image_adsBoost_halfTurn, adsBoost_image_misnerHalfPlane, zero_add]
  · have h1 : ∀ a, IsSpacelikeHalfPlane adsInstLift (misnerHalfPlane a) := fun a => by
      have := isSpacelikeHalfPlane_zero.image (isAdsLift_adsBoost a)
      rwa [adsBoost_image_line', adsBoost_image_misnerHalfPlane, zero_add] at this
    rintro ⟨a, rfl | rfl⟩
    · exact h1 a
    · have := (h1 a).image isAdsLift_halfTurn
      rwa [halfTurn_image_line] at this

end HalfPlane

/-! ## 5. Two half-planes with common boundary `c` (l.1269–1272) -/

section Pairs

open ShiftQuotient WedgeGlue SpacelikeWedge

/-- **The two sides of `c̃` are not causally related**: no point of `U = {|θ| < π/2, |t| < y₂}` is causally related to a point of `ρ U`. -/
theorem sides_acausal {u v : AdSCover 2} (hu : u ∈ misnerDomain) (hv : v ∈ misnerDomain) :
    ¬ adsCoverCausality.le ⊤ u (halfTurn v) ∧ ¬ adsCoverCausality.le ⊤ (halfTurn v) u := by
  have hpi := Real.pi_pos
  have ha : (halfTurn v).angle = v.angle := by rw [halfTurn_apply v]; rfl
  have hk : 1 < kPolar (-1) (adsCover u : KAmb 2) (adsCover (halfTurn v) : KAmb 2) := by
    have e : (adsCover (halfTurn v) : KAmb 2) = ((adsCoverMap v).1, ((adsCoverMap v).2.1, -v.space)) := by
      rw [isAdsLift_halfTurn.coe, adsRhoGamma_apply]; rfl
    have h1 := (misner_spec hu).1
    have h2 := (misner_spec hv).1
    have h3 := abs_lt.1 hu.2.2
    have h4 := abs_lt.1 hv.2.2
    have p1 : √(1 + u.space 0 ^ 2) * √(1 + v.space 0 ^ 2) < (adsCoverMap u).1 * (adsCoverMap v).1 :=
      mul_lt_mul'' h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have p2 : 1 - u.space 0 * v.space 0 ≤ √(1 + u.space 0 ^ 2) * √(1 + v.space 0 ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (u.space 0 + v.space 0)]
    have p3 : 0 < (adsCoverMap u).2.1 * (adsCoverMap v).2.1 + u.space 1 * v.space 1 := by
      nlinarith [mul_pos (by linarith : 0 < u.space 1 + (adsCoverMap u).2.1) (by linarith : 0 < v.space 1 + (adsCoverMap v).2.1),
        mul_pos (by linarith : 0 < u.space 1 - (adsCoverMap u).2.1) (by linarith : 0 < v.space 1 - (adsCoverMap v).2.1)]
    have e2 : kPolar (-1) (adsCover u : KAmb 2) (adsCover (halfTurn v) : KAmb 2) = (adsCoverMap u).1 * (adsCoverMap v).1 +
        (adsCoverMap u).2.1 * (adsCoverMap v).2.1 + u.space 0 * v.space 0 + u.space 1 * v.space 1 := by
      rw [e]
      simp only [kPolar, minkB_coords, coe_adsCover, PiLp.neg_apply]
      have e3 : ∀ i, (adsCoverMap u).2.2 i = u.space i := fun _ => rfl
      rw [e3, e3]; ring
    rw [e2]; linarith
  have key : ∀ x y : AdSCover 2, |y.angle - x.angle| < π → 1 < kPolar (-1) (adsCover x : KAmb 2) (adsCover y : KAmb 2) →
      ¬ adsCoverCausality.le ⊤ x y := by
    intro x y hxy hk h
    have h1 := (adsCoverCausality_le_iff_adsSphDist (U := ⊤) fun _ _ _ => trivial).1 h
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (adsSphDist_nonneg x y) (abs_lt.1 hxy).2.le h1
    rw [kPolar_adsCover] at hk
    nlinarith [mul_nonneg (mul_pos (adsRad_pos x.space) (adsRad_pos y.space)).le (sub_nonneg.2 h2)]
  have h1 := hu.1
  have h2 := hu.2.1
  have h3 := hv.1
  have h4 := hv.2.1
  refine ⟨key _ _ (by rw [ha, abs_lt]; constructor <;> linarith) hk, key _ _ (by rw [ha, abs_lt]; constructor <;> linarith) ?_⟩
  have e : ∀ p q : KAmb 2, kPolar (-1) p q = kPolar (-1) q p := fun p q => by
    simp only [kPolar, minkB_coords]; ring
  rwa [e]

theorem image_trans (φ ψ : AdSCover 2 ≃ₜ AdSCover 2) (A : Set (AdSCover 2)) : φ.trans ψ '' A = ψ '' (φ '' A) := image_comp ψ φ A

theorem nonempty_misnerHalfPlane (a : ℝ) : (misnerHalfPlane a).Nonempty := (isSlopeGlue (lt_add_one a)).nonempty

/-- **`S_b` meets the future of `S_a` iff `a < b`**, and then it lies in it. -/
theorem meets_iff {a b : ℝ} : (misnerHalfPlane b ∩ adsCoverCausality.Iplus ⊤ (misnerHalfPlane a)).Nonempty ↔ a < b := by
  constructor
  · rintro ⟨w, hw, v, hv, h⟩
    by_contra hab
    have h1 : adsBoost (a - b) w ∈ misnerHalfPlane a := by
      have := mem_image_of_mem (adsBoost (a - b)) hw
      rwa [adsBoost_image_misnerHalfPlane, add_sub_cancel] at this
    have h2 : adsCoverCausality.le ⊤ w (adsBoost (a - b) w) := by
      rcases (not_lt.1 hab).eq_or_lt with h3 | h3
      · rw [h3, sub_self, adsBoost_zero]; exact adsCoverCausality.le_refl trivial
      · exact adsCoverCausality.le_of_lt (lt_adsBoost hw.1 (sub_pos.2 h3))
    have h3 := halfPlane_acausal a hv h1 (adsCoverCausality.le_trans (adsCoverCausality.le_of_lt h) h2)
    have h4 := angle_lt_of_adsCoverCausality_lt h
    have h5 := angle_le_of_adsCoverCausality_le h2
    rw [← h3] at h5
    linarith
  · intro h
    obtain ⟨w, hw⟩ := nonempty_misnerHalfPlane b
    exact ⟨w, hw, (surgery_printed h).1.2.2 hw⟩

variable {c S₁ S₂ : Set (AdSCover 2)}

/-- Some isometry takes `c̃` to `c` and `S_a` to a given half-plane bounded by `c`, for every `a`. -/
theorem exists_isometry (hc : IsAdsSpacelikeGeod c) (h₁ : IsSpacelikeHalfPlane c S₁) (a : ℝ) :
    ∃ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ ∧ φ '' adsInstLift = c ∧ φ '' misnerHalfPlane a = S₁ := by
  obtain ⟨g, φ, hφ, rfl⟩ := isAdsSpacelikeGeod_iff_exists_lift.1 hc
  have h := h₁.image hφ.symm
  rw [← image_comp, show φ.symm ∘ φ = id from funext φ.symm_apply_apply, image_id] at h
  have hS : φ '' (φ.symm '' S₁) = S₁ := by rw [← image_comp, show φ ∘ φ.symm = id from funext φ.apply_symm_apply, image_id]
  obtain ⟨b, hb | hb⟩ := isSpacelikeHalfPlane_adsInstLift_iff.1 h
  · refine ⟨_, _, (isAdsLift_adsBoost (b - a)).trans hφ, ?_, ?_⟩
    · rw [image_trans, adsBoost_image_line']
    · rw [image_trans, adsBoost_image_misnerHalfPlane, add_sub_cancel, ← hb, hS]
  · refine ⟨_, _, ((isAdsLift_adsBoost (b - a)).trans isAdsLift_halfTurn).trans hφ, ?_, ?_⟩
    · rw [image_trans, image_trans, adsBoost_image_line', halfTurn_image_line]
    · rw [image_trans, image_trans, adsBoost_image_misnerHalfPlane, add_sub_cancel, ← hb, hS]

/-- **A space-like half-plane `S` with boundary `c`** is not empty, does not meet `c`, has closure `S ∪ c`, and no two of its points are causally related. -/
theorem halfPlane_spec (hc : IsAdsSpacelikeGeod c) (h : IsSpacelikeHalfPlane c S₁) :
    S₁.Nonempty ∧ Disjoint S₁ c ∧ closure S₁ = S₁ ∪ c ∧ ∀ v ∈ S₁, ∀ w ∈ S₁, adsCoverCausality.le ⊤ v w → v = w := by
  obtain ⟨g, φ, hφ, rfl, rfl⟩ := exists_isometry hc h 0
  refine ⟨(nonempty_misnerHalfPlane 0).image φ, (disjoint_image_iff φ.injective).2 (closure_misnerHalfPlane 0).2, ?_, ?_⟩
  · rw [← φ.image_closure, (closure_misnerHalfPlane 0).1, image_union]
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact congrArg φ (halfPlane_acausal 0 hv hw ((hφ.le_top_iff v w).1 h))

/-- **The normal form of a pair**: with `S₁` at rapidity `a`, the second half-plane is an `S_b`, or is on the other side of `c`. -/
theorem exists_isometry_pair (hc : IsAdsSpacelikeGeod c) (h₁ : IsSpacelikeHalfPlane c S₁) (h₂ : IsSpacelikeHalfPlane c S₂) (a : ℝ) :
    ∃ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ ∧ φ '' adsInstLift = c ∧ φ '' misnerHalfPlane a = S₁ ∧
      ∃ b, φ '' misnerHalfPlane b = S₂ ∨ φ '' (halfTurn '' misnerHalfPlane b) = S₂ := by
  obtain ⟨g, φ, hφ, h1, h2⟩ := exists_isometry hc h₁ a
  refine ⟨g, φ, hφ, h1, h2, ?_⟩
  have h := h₂.image hφ.symm
  rw [← h1, ← image_comp, show φ.symm ∘ φ = id from funext φ.symm_apply_apply, image_id] at h
  have hS : φ '' (φ.symm '' S₂) = S₂ := by rw [← image_comp, show φ ∘ φ.symm = id from funext φ.apply_symm_apply, image_id]
  obtain ⟨b, hb | hb⟩ := isSpacelikeHalfPlane_adsInstLift_iff.1 h
  · exact ⟨b, Or.inl (by rw [← hb, hS])⟩
  · exact ⟨b, Or.inr (by rw [← hb, hS])⟩

/-- The future of an image. -/
theorem image_subset_iplus_iff {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (hφ : IsAdsLift g φ) (A B : Set (AdSCover 2)) :
    (φ '' B ⊆ adsCoverCausality.Iplus ⊤ (φ '' A) ↔ B ⊆ adsCoverCausality.Iplus ⊤ A) ∧
      ((φ '' B ∩ adsCoverCausality.Iplus ⊤ (φ '' A)).Nonempty ↔ (B ∩ adsCoverCausality.Iplus ⊤ A).Nonempty) := by
  rw [← hφ.image_iplus, image_subset_image_iff φ.injective, ← image_inter φ.injective, image_nonempty]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **« `S₂` lies above `S₁`, i.e. in the future of `S₁` »** (l.1270): to lie in the future of `S₁` and to meet it are the same. -/
theorem above_iff_meets (hc : IsAdsSpacelikeGeod c) (h₁ : IsSpacelikeHalfPlane c S₁) (h₂ : IsSpacelikeHalfPlane c S₂) :
    S₂ ⊆ adsCoverCausality.Iplus ⊤ S₁ ↔ (S₂ ∩ adsCoverCausality.Iplus ⊤ S₁).Nonempty := by
  obtain ⟨g, φ, hφ, -, rfl, b, rfl | rfl⟩ := exists_isometry_pair hc h₁ h₂ 0
  · rw [(image_subset_iplus_iff hφ _ _).1, (image_subset_iplus_iff hφ _ _).2]
    refine ⟨fun h => ?_, fun h => (surgery_printed (meets_iff.1 h)).1.2.2⟩
    obtain ⟨w, hw⟩ := nonempty_misnerHalfPlane b
    exact ⟨w, hw, h hw⟩
  · rw [(image_subset_iplus_iff hφ _ _).1, (image_subset_iplus_iff hφ _ _).2]
    have key : ∀ w ∈ halfTurn '' misnerHalfPlane b, w ∉ adsCoverCausality.Iplus ⊤ (misnerHalfPlane 0) := by
      rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, h⟩
      exact (sides_acausal hv.1 hw.1).1 (adsCoverCausality.le_of_lt h)
    obtain ⟨w, hw⟩ := nonempty_misnerHalfPlane b
    exact iff_of_false (fun h => key _ (mem_image_of_mem _ hw) (h (mem_image_of_mem _ hw))) fun ⟨w, hw, h⟩ => key w hw h

/-- **Two distinct space-like half-planes with common boundary `c`.** Either one of them is above the other, and exactly one; then they are on one side
of `c`: an isometry fixing `c` pointwise takes one to the other. Or they are on opposite sides of `c`: then no point of one is causally
related to a point of the other, the printed `V` is empty for both orders, and no lift of an element of `G₋₁` fixes `c` pointwise and takes
`S₁` to `S₂`. -/
theorem pair_trichotomy (hc : IsAdsSpacelikeGeod c) (h₁ : IsSpacelikeHalfPlane c S₁) (h₂ : IsSpacelikeHalfPlane c S₂) (hne : S₁ ≠ S₂) :
    ((S₂ ⊆ adsCoverCausality.Iplus ⊤ S₁ ∧ ¬ S₁ ⊆ adsCoverCausality.Iplus ⊤ S₂ ∨
        S₁ ⊆ adsCoverCausality.Iplus ⊤ S₂ ∧ ¬ S₂ ⊆ adsCoverCausality.Iplus ⊤ S₁) ∧
      ∃ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ ∧ (∀ z ∈ c, φ z = z) ∧ φ '' S₁ = S₂) ∨
    ((∀ v ∈ S₁, ∀ w ∈ S₂, ¬ adsCoverCausality.le ⊤ v w ∧ ¬ adsCoverCausality.le ⊤ w v) ∧
      adsCoverCausality.Iplus ⊤ S₁ ∩ adsCoverCausality.Iminus ⊤ S₂ = ∅ ∧
      adsCoverCausality.Iplus ⊤ S₂ ∩ adsCoverCausality.Iminus ⊤ S₁ = ∅ ∧
      ¬ ∃ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ ∧ (∀ z ∈ c, φ z = z) ∧ φ '' S₁ = S₂) := by
  obtain ⟨g, φ, hφ, rfl, rfl, b, rfl | rfl⟩ := exists_isometry_pair hc h₁ h₂ 0
  · have key : ∀ x y : ℝ, φ '' misnerHalfPlane y ⊆ adsCoverCausality.Iplus ⊤ (φ '' misnerHalfPlane x) ↔ x < y := fun x y => by
      rw [above_iff_meets hc ((isSpacelikeHalfPlane_adsInstLift_iff.2 ⟨x, Or.inl rfl⟩).image hφ)
        ((isSpacelikeHalfPlane_adsInstLift_iff.2 ⟨y, Or.inl rfl⟩).image hφ), (image_subset_iplus_iff hφ _ _).2, meets_iff]
    refine Or.inl ⟨?_, _, _, (hφ.symm.trans (isAdsLift_adsBoost b)).trans hφ, ?_, ?_⟩
    · rw [key, key]
      have hb : (0 : ℝ) ≠ b := fun h => hne (by rw [h])
      rcases hb.lt_or_gt with h | h
      · exact Or.inl ⟨h, h.not_gt⟩
      · exact Or.inr ⟨h, h.not_gt⟩
    · rintro _ ⟨z, hz, rfl⟩
      change φ (adsBoost b (φ.symm (φ z))) = φ z
      rw [φ.symm_apply_apply, adsBoost_line b (Or.inl hz)]
    · rw [image_image]
      change (fun z => φ (adsBoost b (φ.symm (φ z)))) '' _ = _
      simp only [φ.symm_apply_apply]
      rw [← image_image φ, adsBoost_image_misnerHalfPlane, zero_add]
  · have hac : ∀ v ∈ φ '' misnerHalfPlane 0, ∀ w ∈ φ '' (halfTurn '' misnerHalfPlane b),
        ¬ adsCoverCausality.le ⊤ v w ∧ ¬ adsCoverCausality.le ⊤ w v := by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hφ.le_top_iff, hφ.le_top_iff]
      exact sides_acausal hv.1 hw.1
    refine Or.inr ⟨hac, ?_, ?_, ?_⟩
    · refine eq_empty_of_forall_notMem ?_
      rintro x ⟨⟨v, hv, h1⟩, w, hw, h2⟩
      exact (hac v hv w hw).1 (adsCoverCausality.le_of_lt (adsCoverCausality.lt_trans h1 h2))
    · refine eq_empty_of_forall_notMem ?_
      rintro x ⟨⟨v, hv, h1⟩, w, hw, h2⟩
      exact (hac w hw v hv).2 (adsCoverCausality.le_of_lt (adsCoverCausality.lt_trans h1 h2))
    · rintro ⟨g', γ, hγ, hfix, h⟩
      obtain ⟨s, hs, -⟩ := CutGlueAdS.exists_eq_adsBoost ((hφ.trans hγ).trans hφ.symm) (fun w hw => by
        change φ.symm (γ (φ w)) = w
        rw [hfix _ (mem_image_of_mem φ hw), φ.symm_apply_apply])
      obtain ⟨w, hw⟩ := nonempty_misnerHalfPlane 0
      have h1 : γ (φ w) = φ (adsBoost s w) := by
        rw [← hs]; exact (φ.apply_symm_apply _).symm
      have h2 := h.subset (mem_image_of_mem γ (mem_image_of_mem φ hw))
      rw [h1, φ.injective.mem_set_image] at h2
      obtain ⟨v, hv, e⟩ := h2
      exact (sides_acausal (adsBoost_mem_misner s hw.1) hv.1).1 (e ▸ adsCoverCausality.le_refl trivial)

end Pairs

/-! ## 6. The surgeries on two half-planes, for every space-like geodesic `c` -/

/-- **The data of l.1268–1272 and l.1351–1352**: a space-like geodesic `c` of `ũAdS₃` and two space-like half-planes `S₁`, `S₂` with common
boundary `c`, `S₂` above `S₁`, that is in the future of `S₁`. -/
structure HalfPlanes where
  /-- The space-like geodesic `c`. -/
  c : Set (AdSCover 2)
  isGeod : IsAdsSpacelikeGeod c
  /-- The lower half-plane. -/
  S₁ : Set (AdSCover 2)
  /-- The upper half-plane. -/
  S₂ : Set (AdSCover 2)
  half₁ : IsSpacelikeHalfPlane c S₁
  half₂ : IsSpacelikeHalfPlane c S₂
  above : S₂ ⊆ adsCoverCausality.Iplus ⊤ S₁

namespace HalfPlanes

open ShiftQuotient WedgeGlue SpacelikeWedge

variable (D : HalfPlanes)

/-- **`V`**, the intersection of the future of `S₁` and the past of `S₂` (l.1271–1272, l.1352–1353). -/
def V : Set (AdSCover 2) := adsCoverCausality.Iplus ⊤ D.S₁ ∩ adsCoverCausality.Iminus ⊤ D.S₂

/-- **A normal form**: an isometry `φ`, a lift of `g`, with `φ(c̃) = c`, `φ(S_a) = S₁`, `φ(S_{a+ζ}) = S₂`. -/
structure Normal (a ζ : ℝ) where
  /-- The element of `G₋₁`. -/
  g : kGroup (-1) 2
  /-- Its lift. -/
  φ : AdSCover 2 ≃ₜ AdSCover 2
  isLift : IsAdsLift g φ
  image_c : φ '' adsInstLift = D.c
  image_S₁ : φ '' misnerHalfPlane a = D.S₁
  image_S₂ : φ '' misnerHalfPlane (a + ζ) = D.S₂

/-- **Every pair is a pair `(S_a, S_{a+ζ})`, up to an isometry**, for one `ζ > 0` and every `a`. -/
theorem exists_normal : ∃ ζ : ℝ, 0 < ζ ∧ ∀ a : ℝ, Nonempty (D.Normal a ζ) := by
  obtain ⟨g, φ, hφ, h1, h2, b, h3⟩ := exists_isometry_pair D.isGeod D.half₁ D.half₂ 0
  have hm := (above_iff_meets D.isGeod D.half₁ D.half₂).1 D.above
  rw [← h2] at hm
  have h3 : φ '' misnerHalfPlane b = D.S₂ := by
    refine h3.resolve_right fun h => ?_
    rw [← h, (image_subset_iplus_iff hφ _ _).2] at hm
    obtain ⟨_, ⟨w, hw, rfl⟩, v, hv, h4⟩ := hm
    exact (sides_acausal hv.1 hw.1).1 (adsCoverCausality.le_of_lt h4)
  rw [← h3, (image_subset_iplus_iff hφ _ _).2, meets_iff] at hm
  refine ⟨b, hm, fun a => ⟨⟨_, _, (isAdsLift_adsBoost (-a)).trans hφ, ?_, ?_, ?_⟩⟩⟩
  · rw [image_trans, adsBoost_image_line', h1]
  · rw [image_trans, adsBoost_image_misnerHalfPlane, add_neg_cancel, h2]
  · rw [image_trans, adsBoost_image_misnerHalfPlane, show a + b + -a = b by ring, h3]

namespace Normal

variable {D} {a ζ : ℝ} (N : D.Normal a ζ)

/-- The isometry `φ B_ζ φ⁻¹`. -/
def glue : AdSCover 2 ≃ₜ AdSCover 2 := (N.φ.symm.trans (adsBoost ζ)).trans N.φ

theorem glue_apply (w : AdSCover 2) : N.glue (N.φ w) = N.φ (adsBoost ζ w) := by
  change N.φ (adsBoost ζ (N.φ.symm (N.φ w))) = _
  rw [N.φ.symm_apply_apply]

theorem isLift_glue : IsAdsLift (N.g * (adsBTZGamma ζ * N.g⁻¹)) N.glue := (N.isLift.symm.trans (isAdsLift_adsBoost ζ)).trans N.isLift

theorem glue_spec : (∃ g, IsAdsLift g N.glue) ∧ (∀ z ∈ D.c, N.glue z = z) ∧ N.glue '' D.S₁ = D.S₂ := by
  refine ⟨⟨_, N.isLift_glue⟩, ?_, ?_⟩
  · rw [← N.image_c]
    rintro _ ⟨z, hz, rfl⟩
    rw [N.glue_apply, adsBoost_line ζ (Or.inl hz)]
  · rw [← N.image_S₁, image_image, image_congr fun w _ => N.glue_apply w, ← image_image N.φ, adsBoost_image_misnerHalfPlane, N.image_S₂]

theorem image_V : N.φ '' misnerWedge a (a + ζ) = D.V := by
  rw [misnerWedge, image_inter N.φ.injective, N.isLift.image_iplus, N.isLift.image_iminus, N.image_S₁, N.image_S₂]; rfl

include N in
/-- `ζ > 0` for every normal form. -/
theorem ζ_pos : 0 < ζ := by
  have hm := (above_iff_meets D.isGeod D.half₁ D.half₂).1 D.above
  rw [← N.image_S₁, ← N.image_S₂, (image_subset_iplus_iff N.isLift _ _).2, meets_iff] at hm
  linarith

end Normal

/-- **The gluing isometry is no choice** (l.1272–1273, l.1354): exactly one isometry of `ũAdS₃`, lift of an element of `G₋₁`, fixes every point of `c` and
carries `S₁` onto `S₂`. -/
theorem existsUnique_glue : ∃! γ : AdSCover 2 ≃ₜ AdSCover 2, (∃ g, IsAdsLift g γ) ∧ (∀ z ∈ D.c, γ z = z) ∧ γ '' D.S₁ = D.S₂ := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  refine ⟨N.glue, N.glue_spec, ?_⟩
  rintro γ ⟨⟨g, hγ⟩, hfix, h⟩
  have h1 := SpacelikeWedge.glue_unique (a₁ := 0) (a₂ := 0 + ζ) ((N.isLift.trans hγ).trans N.isLift.symm) (fun w hw => by
    change N.φ.symm (γ (N.φ w)) = w
    rw [hfix _ (N.image_c ▸ mem_image_of_mem _ hw), N.φ.symm_apply_apply]) (by
    rw [image_trans, image_trans, N.image_S₁, h, ← N.image_S₂, ← image_trans, Homeomorph.self_trans_symm]
    exact image_id _)
  rw [add_sub_cancel_left] at h1
  refine Homeomorph.ext fun w => ?_
  obtain ⟨w, rfl⟩ := N.φ.surjective w
  rw [N.glue_apply, ← h1]
  exact (N.φ.apply_symm_apply _).symm

variable {D} in
/-- `ζ` depends on the pair only. -/
theorem Normal.zeta_unique {a a' ζ ζ' : ℝ} (N : D.Normal a ζ) (N' : D.Normal a' ζ') : ζ = ζ' := by
  have h := D.existsUnique_glue.unique N.glue_spec N'.glue_spec
  have h1 := N.isLift_glue.gElt_unique (h ▸ N'.isLift_glue)
  exact adsBTZGamma_zeta_unique N.isLift N'.isLift (N.image_c.trans N'.image_c.symm) N.ζ_pos N'.ζ_pos (by
    rw [mul_assoc, h1, mul_assoc])

/-- **The gluing isometry `γ`** of `S₁` to `S₂`. -/
def glue : AdSCover 2 ≃ₜ AdSCover 2 := D.existsUnique_glue.exists.choose

theorem glue_spec : (∃ g, IsAdsLift g D.glue) ∧ (∀ z ∈ D.c, D.glue z = z) ∧ D.glue '' D.S₁ = D.S₂ := D.existsUnique_glue.exists.choose_spec

variable {D} in
theorem Normal.glue_eq {a ζ : ℝ} (N : D.Normal a ζ) : D.glue = N.glue := D.existsUnique_glue.unique D.glue_spec N.glue_spec

/-- **The second construction of a tachyon** (l.1271–1274), as a space: `ũAdS₃ ∖ V` with `S₁` glued to `S₂` by `γ`; the quotient topology. -/
abbrev CutSpace : Type := LeafQuot D.Vᶜ D.S₁ D.glue

/-- **The Misner gluing** (l.1352–1354), as a space: the closure of `V` with `S₁` glued to `S₂` by `γ`; the quotient topology. -/
abbrev MisnerSpace : Type := LeafQuot (closure D.V) D.S₁ D.glue

/-- The line `c` of `CutSpace`. -/
def cutLine : Set D.CutSpace := cls _ _ _ '' {p | (p : AdSCover 2) ∈ D.c}

/-- The line `c` of `MisnerSpace`. -/
def misnerLine : Set D.MisnerSpace := cls _ _ _ '' {p | (p : AdSCover 2) ∈ D.c}

/-- **The singular AdS structures of `CutSpace`**: the glued structures, with line `c`. -/
def IsCutStr (A : SingularKStructure (-1) D.CutSpace) : Prop := IsGluedStr D.Vᶜ D.S₁ D.glue D.c A

/-- **The singular AdS structures of `MisnerSpace`**: the glued structures, with line `c`. -/
def IsMisnerStr (A : SingularKStructure (-1) D.MisnerSpace) : Prop := IsGluedStr (closure D.V) D.S₁ D.glue D.c A

variable {D} {a ζ : ℝ} (N : D.Normal a ζ)

theorem Normal.carries_cut : Carries (wedge a (a + ζ))ᶜ (misnerHalfPlane a) (adsBoost (a + ζ - a)) adsInstLift
    D.Vᶜ D.S₁ D.glue D.c N.g N.φ where
  isLift := N.isLift
  image_F := by rw [image_compl_eq N.φ.bijective, wedge_eq (by linarith [N.ζ_pos]), ← N.image_V]; rfl
  image_P := N.image_S₁
  image_Λ := N.image_c
  comm w := by rw [add_sub_cancel_left, N.glue_eq, N.glue_apply]

theorem Normal.carries_misner : Carries (closure (misnerWedge a (a + ζ))) (misnerHalfPlane a) (misner.Φ ζ) adsInstLift
    (closure D.V) D.S₁ D.glue D.c N.g N.φ where
  isLift := N.isLift
  image_F := by rw [N.φ.image_closure, N.image_V]
  image_P := N.image_S₁
  image_Λ := N.image_c
  comm w := by rw [N.glue_eq, N.glue_apply]; rfl

variable (D)

/-- **The surgery** (l.1268–1273, l.1351–1354). `S₁`, `S₂` are acausal, disjoint from `c`, with closure `S_i ∪ c`; `V` is open, its closure is
`V ∪ S₁ ∪ S₂ ∪ c`, and what is left when `V` is removed is the closure of the complement of the closure of `V`. `γ` is a lift of a conjugate of a boost of
rapidity `ζ > 0`, and `ζ` depends on the data only. -/
theorem surgery :
    ((closure D.S₁ = D.S₁ ∪ D.c ∧ closure D.S₂ = D.S₂ ∪ D.c) ∧ (Disjoint D.S₁ D.c ∧ Disjoint D.S₂ D.c) ∧
      ∀ S, S = D.S₁ ∨ S = D.S₂ → ∀ v ∈ S, ∀ w ∈ S, adsCoverCausality.le ⊤ v w → v = w) ∧
    (IsOpen D.V ∧ D.V.Nonempty ∧ closure D.V = D.V ∪ D.S₁ ∪ D.S₂ ∪ D.c ∧ closure (closure D.V)ᶜ = D.Vᶜ) ∧
    (∃! ζ : ℝ, 0 < ζ ∧ (∀ a, Nonempty (D.Normal a ζ)) ∧
      ∃ g h : kGroup (-1) 2, IsAdsLift g D.glue ∧ g = h * adsBTZGamma ζ * h⁻¹) ∧
    (IsLeafGlue D.Vᶜ D.S₁ D.glue ∧ IsLeafGlue (closure D.V) D.S₁ D.glue) ∧
    (T2Space D.CutSpace ∧ T2Space D.MisnerSpace) := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  have h12 : (0 : ℝ) < 0 + ζ := by linarith
  have hcl : ∀ a, closure (N.φ '' misnerHalfPlane a) = N.φ '' misnerHalfPlane a ∪ D.c := fun a => by
    rw [← N.φ.image_closure, (closure_misnerHalfPlane a).1, image_union, N.image_c]
  have hdj : ∀ a, Disjoint (N.φ '' misnerHalfPlane a) D.c := fun a => by
    rw [← N.image_c]; exact (disjoint_image_iff N.φ.injective).2 (closure_misnerHalfPlane a).2
  have hac : ∀ a, ∀ v ∈ N.φ '' misnerHalfPlane a, ∀ w ∈ N.φ '' misnerHalfPlane a, adsCoverCausality.le ⊤ v w → v = w := by
    rintro a _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact congrArg N.φ (halfPlane_acausal a hv hw ((N.isLift.le_top_iff v w).1 h))
  have hV : N.φ '' wedge 0 (0 + ζ) = D.V := by rw [wedge_eq h12, ← N.image_V]; rfl
  obtain ⟨c1, c2, c3⟩ := closure_wedge h12
  have l1 := N.carries_cut.isLeafGlue (isSlopeGlue h12).isLeafGlue
  have l2 := N.carries_misner.isLeafGlue (isSlabGlue_misner 0 hζ).isLeafGlue
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨ζ, ⟨hζ, hN, _, N.g, N.glue_eq ▸ N.isLift_glue, by group⟩, ?_⟩, ⟨l1, l2⟩, l1.t2Space, l2.t2Space⟩
  · rw [← N.image_S₁]; exact hcl _
  · rw [← N.image_S₂]; exact hcl _
  · rw [← N.image_S₁]; exact hdj _
  · rw [← N.image_S₂]; exact hdj _
  · rintro S (rfl | rfl)
    · rw [← N.image_S₁]; exact hac _
    · rw [← N.image_S₂]; exact hac _
  · rw [← hV]; exact N.φ.isOpenMap _ (isOpen_wedge _ _)
  · obtain ⟨w, hw⟩ := nonempty_misnerHalfPlane (ζ / 2)
    rw [← hV]
    exact ⟨_, mem_image_of_mem _ (show w ∈ wedge 0 (0 + ζ) from ⟨hw.1, by rw [hw.2]; constructor <;> linarith⟩)⟩
  · rw [← hV, ← N.φ.image_closure, c1, image_union, image_union, image_union, N.image_S₁, N.image_S₂, N.image_c]
  · rw [← hV, ← N.φ.image_closure, ← image_compl_eq N.φ.bijective, ← c3, ← N.φ.image_closure, c2, image_compl_eq N.φ.bijective]
  · rintro ζ' ⟨-, h, -⟩
    obtain ⟨N'⟩ := h 0
    exact N'.zeta_unique N

/-! ### The two spacetimes -/

/-- **The structure of `CutSpace` exists**, for all the data. -/
theorem exists_cutStr : ∃ A, D.IsCutStr A := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  exact ⟨_, (isGluedStr_cut (by linarith : (0 : ℝ) < 0 + ζ)).carry N.carries_cut⟩

/-- **The structure of `MisnerSpace` exists**, for all the data. -/
theorem exists_misnerStr : ∃ A, D.IsMisnerStr A := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  exact ⟨_, (isGluedStr_wedge 0 hζ).carry N.carries_misner⟩

/-- **They are unique**, up to the identity. -/
theorem isIso_refl : (∀ A B, D.IsCutStr A → D.IsCutStr B → A.IsIso B (OpenPartialHomeomorph.refl _)) ∧
    ∀ A B, D.IsMisnerStr A → D.IsMisnerStr B → A.IsIso B (OpenPartialHomeomorph.refl _) :=
  ⟨fun _ _ => IsGluedStr.isIso_refl D.surgery.2.2.2.1.1, fun _ _ => IsGluedStr.isIso_refl D.surgery.2.2.2.1.2⟩

/-- `ũAdS₃` less the closure of `V`, as an open set. -/
def rest : Opens (AdSCover 2) := ⟨(closure D.V)ᶜ, isClosed_closure.isOpen_compl⟩

theorem rest_subset : (D.rest : Set (AdSCover 2)) ⊆ D.Vᶜ := compl_subset_compl.2 subset_closure

/-- `V` as an open set. -/
def VOpens : Opens (AdSCover 2) := ⟨D.V, D.surgery.2.1.1⟩

/-- **BBS § 3.7, l.1268–1275, for every space-like geodesic `c` and every two space-like half-planes `S₁`, `S₂` with boundary `c`, `S₂` above `S₁`.** For every
glued structure `A` on `ũAdS₃ ∖ V` with `S₁` glued to `S₂` by the isometry that fixes `c` pointwise. -/
theorem cut_singular {A : SingularKStructure (-1) D.CutSpace} (hA : D.IsCutStr A) :
    (A.sing = D.cutLine ∧ IsClosed D.cutLine ∧ Nonempty (ℝ ≃ₜ D.cutLine)) ∧
    (adsCoverStructure.restrictOpens D.rest).IsIsoEmbedding A (fun w => cls _ _ _ ⟨w, D.rest_subset w.2⟩) ∧
    (IsSingularAdSSpacetime D.CutSpace A ∧ IsSingularKSpacetimeCentred (-1) D.CutSpace A ∧
      IsSingularKSpacetimeLiteral (-1) D.CutSpace A) ∧
    (A.IsSingularLine D.cutLine ∧ ∀ l, A.IsSingularLine l → l ⊆ D.cutLine) ∧
    (∀ x, ¬ A.IsInteraction x) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (Θ : OpenPartialHomeomorph (Susp (BiSusp L)) D.CutSpace), (Δ.liftedSusp.kSuspStructure (-1)).IsIso A Θ ∧
        Θ.source = univ ∧ D.cutLine ⊆ Θ.target) ∧
    (∀ x ∈ D.cutLine, A.IsSingLinePoint x ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ →
        C.HasType (.spacelike true 2) ∧ C.linkType.degree = 2 ∧ C.IsPositive ∧ ¬ C.IsPositiveGlue ∧ ¬ C.IsRegular) ∧
    ∀ x ∈ D.cutLine, ¬ A.IsRegularInFact x := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  have h12 : (0 : ℝ) < 0 + ζ := by linarith
  have H := N.carries_cut
  have hI := (isGluedStr_cut h12).isIso_homeo (isSlopeGlue h12).isLeafGlue hA H
  have hl : H.homeo '' SpacelikeWedge.line 0 (0 + ζ) = D.cutLine := H.homeo_image_line N.image_c
  obtain ⟨⟨a1, a2, ⟨a3⟩⟩, b, ⟨-, c1, c2⟩, ⟨d1, d2⟩, e, ⟨⟨L, _, C, Δ, f1⟩, f2⟩, g, k⟩ := spacelikeWedge_singular h12
  have hC := hI.isSingularKSpacetimeCentred_homeo c1
  have hrest : N.φ '' (SpacelikeWedge.rest 0 (0 + ζ) : Set (AdSCover 2)) = D.rest := by
    have hV : N.φ '' wedge 0 (0 + ζ) = D.V := by rw [wedge_eq h12, ← N.image_V]; rfl
    rw [(closure_wedge h12).2.2, image_compl_eq N.φ.bijective, N.φ.image_closure, hV]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨hC.isSingularKSpacetime, hC, hI.isSingularKSpacetimeLiteral_homeo c2⟩, ⟨?_, fun l hl' => ?_⟩, fun x hx => ?_,
    ⟨L, inferInstance, C, Δ, (SpacelikeWedge.lineChart h12 f1).trans H.homeo.toOpenPartialHomeomorph, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hI.sing_eq_image, a1, hl]
  · rw [← hl]; exact H.homeo.isClosedMap _ a2
  · rw [← hl]; exact ⟨a3.trans (H.homeo.image _)⟩
  · have hne : (SpacelikeWedge.rest 0 (0 + ζ) : Set (AdSCover 2)).Nonempty := by
      obtain ⟨w, hw⟩ := nonempty_misnerHalfPlane (-1)
      exact ⟨w, (mem_rest_iff_of_domain hw.1).2 (Or.inl (by rw [hw.2]; norm_num))⟩
    exact (H.isIsoEmbedding_cls hI hrest hne (fun w hw h => hw (wedge_subset_hull _ _ h)) b).2
  · rw [← hl]; exact hI.isSingularLine_homeo.2 d1
  · have e : l = H.homeo '' (H.homeo ⁻¹' l) := (image_preimage_eq _ H.homeo.surjective).symm
    rw [e] at hl' ⊢
    rw [← hl]; exact image_mono (d2 _ (hI.isSingularLine_homeo.1 hl'))
  · obtain ⟨y, rfl⟩ := H.homeo.surjective x
    exact e y (hI.isInteraction_homeo.1 hx)
  · exact (f2 L _ C Δ f1).1.trans hI
  · rw [OpenPartialHomeomorph.trans_source, (f2 L _ C Δ f1).2.1]; exact eq_univ_of_forall fun _ => ⟨trivial, trivial⟩
  · rw [← hl]
    rintro _ ⟨x, hx, rfl⟩
    rw [OpenPartialHomeomorph.trans_target]
    refine ⟨trivial, ?_⟩
    change H.homeo.symm (H.homeo x) ∈ (SpacelikeWedge.lineChart h12 f1).target
    rw [H.homeo.symm_apply_apply]; exact (f2 L _ C Δ f1).2.2 hx
  · rw [← hl]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hI.isSingLinePoint_homeo.2 (g x hx).1, fun L _ C Δ h => (g x hx).2 L _ C Δ (hI.isSingLinePointVia_homeo.1 h)⟩
  · rw [← hl]
    rintro _ ⟨x, hx, rfl⟩ h
    exact k x hx (hI.isRegularInFact_homeo h)

/-- **BBS § 3.7, l.1351–1355 and footnote (l.1358), for every space-like geodesic `c` and every two space-like half-planes `S₁`, `S₂` with boundary `c`, `S₂` above
`S₁`: the Misner gluing.** For every glued structure `A` on the closure of `V` with `S₁` glued to `S₂` by the isometry that fixes `c` pointwise. -/
theorem misner_singular {A : SingularKStructure (-1) D.MisnerSpace} (hA : D.IsMisnerStr A) :
    (A.sing = D.misnerLine ∧ IsClosed D.misnerLine ∧ Nonempty (ℝ ≃ₜ D.misnerLine)) ∧
    (adsCoverStructure.restrictOpens D.VOpens).IsIsoEmbedding A (fun w => cls _ _ _ ⟨w, subset_closure w.2⟩) ∧
    (IsSingularAdSSpacetime D.MisnerSpace A ∧ IsSingularKSpacetimeCentred (-1) D.MisnerSpace A ∧
      IsSingularKSpacetimeLiteral (-1) D.MisnerSpace A) ∧
    (A.IsSingularLine D.misnerLine ∧ ∀ l, A.IsSingularLine l → l ⊆ D.misnerLine) ∧
    (∀ x, ¬ A.IsInteraction x) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (Θ : OpenPartialHomeomorph (Susp (BiSusp L)) D.MisnerSpace), (Δ.liftedSusp.kSuspStructure (-1)).IsIso A Θ ∧
        Θ.source = univ ∧ Θ.target = univ) ∧
    (∀ x ∈ D.misnerLine, (A.IsSingLinePoint x ∧ A.HasLineType x .misner) ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ →
        C.HasType .misner ∧ C.linkType.degree = 0 ∧ C.iPlusL = ∅ ∧ C.iMinusL = ∅) ∧
    (∀ x ∈ D.misnerLine, ¬ A.IsRegularInFact x) ∧
    (∀ z ∉ D.misnerLine, ∃ γ, A.IsClosedCurve (KLt (-1)) γ ∧ γ 0 = z) ∧
    (∀ x ∈ D.misnerLine, ∀ N ∈ 𝓝 x, ∃ γ, A.IsClosedCurve (KLt (-1)) γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ N) ∧
    Nonempty (D.MisnerSpace ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  have hG := isSlabGlue_misner 0 hζ
  have H := N.carries_misner
  have hI := (isGluedStr_wedge 0 hζ).isIso_homeo hG.isLeafGlue hA H
  have hl : H.homeo '' MisnerWedge.line 0 ζ = D.misnerLine := H.homeo_image_line N.image_c
  obtain ⟨⟨a1, a2, ⟨a3⟩⟩, ⟨-, b⟩, ⟨-, c1, c2⟩, ⟨d1, d2⟩, e, ⟨⟨L, _, C, Δ, f1⟩, f2⟩, g, ⟨k, -⟩, m1, m2⟩ := MisnerWedge.misnerWedge_singular 0 hζ
  have hC := hI.isSingularKSpacetimeCentred_homeo c1
  have hV : N.φ '' (band misner 0 (0 + ζ) : Set (AdSCover 2)) = D.VOpens := by
    have : (band misner 0 (0 + ζ) : Set (AdSCover 2)) = misnerWedge 0 (0 + ζ) := by ext w; exact MisnerWedge.mem_band_iff hζ
    rw [this, N.image_V]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨hC.isSingularKSpacetime, hC, hI.isSingularKSpacetimeLiteral_homeo c2⟩, ⟨?_, fun l hl' => ?_⟩, fun x hx => ?_,
    ⟨L, inferInstance, C, Δ, (MisnerWedge.lineChart hζ f1).trans H.homeo.toOpenPartialHomeomorph, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hI.sing_eq_image, a1, hl]
  · rw [← hl]; exact H.homeo.isClosedMap _ a2
  · rw [← hl]; exact ⟨a3.trans (H.homeo.image _)⟩
  · have hne := (nonempty_band (𝒟 := misner) MisnerWedge.nonempty_domain (show (0 : ℝ) < 0 + ζ by linarith))
    exact (H.isIsoEmbedding_cls hI hV (nonempty_coe_sort.1 hne) (fun w hw => subset_closure ((MisnerWedge.mem_band_iff hζ).1 hw)) b).2
  · rw [← hl]; exact hI.isSingularLine_homeo.2 d1
  · have e : l = H.homeo '' (H.homeo ⁻¹' l) := (image_preimage_eq _ H.homeo.surjective).symm
    rw [e] at hl' ⊢
    rw [← hl]; exact image_mono (d2 _ (hI.isSingularLine_homeo.1 hl'))
  · obtain ⟨y, rfl⟩ := H.homeo.surjective x
    exact e y (hI.isInteraction_homeo.1 hx)
  · exact (f2 L _ C Δ f1).1.trans hI
  · rw [OpenPartialHomeomorph.trans_source, (f2 L _ C Δ f1).2.1]; exact eq_univ_of_forall fun _ => ⟨trivial, trivial⟩
  · rw [OpenPartialHomeomorph.trans_target, (f2 L _ C Δ f1).2.2]; exact eq_univ_of_forall fun _ => ⟨trivial, trivial⟩
  · rw [← hl]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨g1, L, _, C, Δ, g2, g3⟩, g4⟩ := g x hx
    exact ⟨⟨hI.isSingLinePoint_homeo.2 g1, L, inferInstance, C, Δ, hI.isSingLinePointVia_homeo.2 g2, g3⟩,
      fun L _ C Δ h => g4 L _ C Δ (hI.isSingLinePointVia_homeo.1 h)⟩
  · rw [← hl]
    rintro _ ⟨x, hx, rfl⟩ h
    exact k x hx (hI.isRegularInFact_homeo h)
  · intro z hz
    obtain ⟨y, rfl⟩ := H.homeo.surjective z
    obtain ⟨γ, h1, h2⟩ := m1 y fun h => hz (hl ▸ mem_image_of_mem _ h)
    exact ⟨_, hI.isClosedCurve (isKInvariant_klt (-1)) h1 fun _ _ => trivial, congrArg H.homeo h2⟩
  · rw [← hl]
    rintro _ ⟨x, hx, rfl⟩ O hO
    obtain ⟨γ, h1, h2⟩ := m2 x hx _ (H.homeo.continuous.continuousAt hO)
    exact ⟨_, hI.isClosedCurve (isKInvariant_klt (-1)) h1 fun _ _ => trivial, h2⟩
  · obtain ⟨h⟩ := MisnerWedge.nonempty_homeo_R3 0 hζ
    exact ⟨H.homeo.symm.trans h⟩

variable {D} in
/-- For every normal form of the pair, `[p] ↦ [φ p]` is an isomorphism of the structures of record at the geodesic of record (DEC-371, DEC-372) with every structure
of the general spaces: the general spacetimes are images of those of record. -/
theorem isIso_record {a ζ : ℝ} (N : D.Normal a ζ) :
    (∀ A, D.IsCutStr A → (SpacelikeWedge.str (show a < a + ζ by linarith [N.ζ_pos])).IsIso A N.carries_cut.homeo.toOpenPartialHomeomorph) ∧
      ∀ A, D.IsMisnerStr A → (MisnerWedge.str a N.ζ_pos).IsIso A N.carries_misner.homeo.toOpenPartialHomeomorph :=
  ⟨fun _ hA => (isGluedStr_cut _).isIso_homeo (SpacelikeWedge.isSlopeGlue (by linarith [N.ζ_pos])).isLeafGlue hA N.carries_cut,
    fun _ hA => (isGluedStr_wedge a N.ζ_pos).isIso_homeo (isSlabGlue_misner a N.ζ_pos).isLeafGlue hA N.carries_misner⟩

end HalfPlanes

/-- **BBS § 3.7, l.1195–1229, from the text's data**: for every space-like geodesic `c` of `ũAdS₃` and every two distinct time-like totally geodesic planes `V₁`, `V₂`
that contain it, in either order, there is exactly one datum `(c, Q₁, γ₀)` with `Q₁ = V₁`, `γ₀ Q₁ = V₂`; its tachyon spacetime has a glued structure, unique up
to the identity, and every such structure has the conclusions of `GX.GeneralLine.Tachyon.singular`: in particular it is a singular AdS spacetime with exactly the
two singular lines `c` and `c₊`. -/
theorem tachyon_printed {c : Set (AdSCover 2)} (hc : IsAdsSpacelikeGeod c) {V₁ V₂ : Submodule ℝ (KAmb 2)} (h₁ : finrank ℝ V₁ = 3)
    (h₂ : finrank ℝ V₂ = 3) (t₁ : IsKTimelikeTGPlane (-1) V₁) (t₂ : IsKTimelikeTGPlane (-1) V₂)
    (c₁ : ∀ z ∈ c, (adsCover z : KAmb 2) ∈ kSection (-1) V₁) (c₂ : ∀ z ∈ c, (adsCover z : KAmb 2) ∈ kSection (-1) V₂) (hne : V₁ ≠ V₂) :
    ∃ D : AdSBTZData, (D.c = c ∧ D.Q₁ = V₁ ∧ D.Q₂ = V₂) ∧ (∀ D' : AdSBTZData, D'.c = c ∧ D'.Q₁ = V₁ ∧ D'.Q₂ = V₂ → D' = D) ∧
      (∃ A, Tachyon.IsStr D A) ∧ (∀ A B, Tachyon.IsStr D A → Tachyon.IsStr D B → A.IsIso B (OpenPartialHomeomorph.refl _)) ∧
      ∀ A, Tachyon.IsStr D A → IsSingularAdSSpacetime (Tachyon.Space D) A ∧ A.sing = Tachyon.pastLine D ∪ Tachyon.futureLine D ∧
        (A.IsSingularLine (Tachyon.pastLine D) ∧ A.IsSingularLine (Tachyon.futureLine D) ∧
          ∀ ℓ, A.IsSingularLine ℓ → ℓ ⊆ Tachyon.pastLine D ∨ ℓ ⊆ Tachyon.futureLine D) ∧
        ∀ x ∈ Tachyon.pastLine D ∪ Tachyon.futureLine D, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
          A.IsSingLinePointVia x Δ → C.HasType (.spacelike false 2) ∧ C.linkType.degree = 2 ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive := by
  obtain ⟨D, hD, hu⟩ := existsUnique_adsBTZData hc h₁ h₂ t₁ t₂ c₁ c₂ hne
  refine ⟨D, hD, hu, Tachyon.exists_str D, fun _ _ => Tachyon.isIso_refl D, fun A hA => ?_⟩
  obtain ⟨⟨a, -⟩, -, ⟨b, -⟩, d, -, -, e⟩ := Tachyon.singular D hA
  exact ⟨b, a, d, fun x hx => (e x hx).2.2⟩

/-! ## 7. Instances -/

section Instances

open ShiftQuotient SpacelikeWedge

/-- An isometry from `c̃` to the geodesic `{(0, b e₂)}`, in coordinates: `(θ, y) ↦ (θ, T y)`, `(T y)₁ = y₂`. -/
theorem exists_isometry_e2 : ∃ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ ∧ φ '' adsInstLift = adsGeodE2 ∧
    ∀ w, (φ w).angle = w.angle ∧ adsRad (φ w).space = adsRad w.space ∧ (φ w).space 0 = w.space 1 := by
  obtain ⟨R, hR⟩ := HS.exists_rot_axis (d := 2) le_rfl ⟨eSp 1, mem_sphere_zero_iff_norm.2 (by simp [eSp])⟩
  have hR' : (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] _) (eSp 0) = eSp 1 := hR
  set T := (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) with hT
  set g := kLinGroup (-1) 2 (HS.rot R)
  have hcov : ∀ w : AdSCover 2, adsCover (AdSCover.mk w.angle (T w.space)) = g • adsCover w := fun w => Subtype.ext (by
    change adsCoverMap _ = ((adsCoverMap w).1, _)
    simp [adsCoverMap, adsRad, HS.rot_apply, hT])
  obtain ⟨φ, hφ, hφ0⟩ := exists_isAdsLift g (hcov (adsCentre 0))
  have hφw : ∀ w, φ w = AdSCover.mk w.angle (T w.space) :=
    fun w => congrFun (isCoveringMap_adsCover.eq_of_comp_eq φ.continuous
      (AdSCover.continuous_mk' continuous_angle ((LinearIsometryEquiv.continuous _).comp
        continuous_space)) (funext fun z => (hφ z).trans (hcov z).symm) (adsCentre 0) hφ0) w
  -- `T e₂ = s e₁`, `s = ±1`
  have hn : ‖T (eSp 1)‖ = 1 := by rw [T.norm_map]; simp [eSp]
  have hi : inner ℝ (T (eSp 0)) (T (eSp 1)) = 0 := by
    rw [T.inner_map_map]; simp [eSp, PiLp.inner_apply]
  rw [hR'] at hi
  have h1 : (T (eSp 1)) 1 = 0 := by simpa [eSp, PiLp.inner_apply] using hi
  have h0 : (T (eSp 1)) 0 = 1 ∨ (T (eSp 1)) 0 = -1 := by
    have := Causal.Flat.norm_sq_fin_two (T (eSp 1))
    rw [hn, h1] at this
    exact sq_eq_one_iff.1 (by linarith)
  have hy : ∀ y : EuclideanSpace ℝ (Fin 2), (T y) 0 = y 1 * (T (eSp 1)) 0 := fun y => by
    have e : y = y 0 • eSp 0 + y 1 • eSp 1 := by ext i; fin_cases i <;> simp [eSp]
    conv_lhs => rw [e, map_add, map_smul, map_smul, hR']
    simp [eSp]
  have hline : φ '' adsInstLift = adsGeodE2 := by
    rw [adsInstLift_eq_range, ← range_comp, adsGeodE2]
    congr 1
    funext b
    change φ (adsGeodPt b) = _
    rw [hφw]
    simp only [adsGeodPt, angle_mk, space_mk, map_smul, hR']
  rcases h0 with h0 | h0
  · refine ⟨g, φ, hφ, hline, fun w => ?_⟩
    rw [hφw]
    exact ⟨rfl, by simp [adsRad], by change (T w.space) 0 = _; rw [hy, h0, mul_one]⟩
  · refine ⟨_, _, isAdsLift_halfTurn.trans hφ, by rw [image_trans, halfTurn_image_line, hline], fun w => ?_⟩
    rw [Homeomorph.trans_apply, hφw, halfTurn_apply]
    refine ⟨rfl, by simp [adsRad], ?_⟩
    change (T (-w.space)) 0 = _
    rw [hy, h0]; simp

/-- **Instance, `c = {(0, b e₂)}`, which is not the geodesic of record.** `S₁ = {θ = 0, y₁ > 0}` and `S₂ = {|θ| < π/2, y₁ > 0, t cosh 1 = y₁ sinh 1}` are space-like
half-planes with boundary `c`, `S₂` above `S₁`, and `ζ = 1`. Both surgeries give singular AdS spacetimes with the singular line `c`; the class of `(0, 2e₂)` is a singular point
of both, not regular in fact, with links of type `.spacelike true 2` in the first and `.misner` in the second. -/
theorem halfPlanes_instance :
    ∃ D : HalfPlanes, (D.c = adsGeodE2 ∧ D.c ≠ adsInstLift ∧ D.S₁ = {w | w.angle = 0 ∧ 0 < w.space 0} ∧
      D.S₂ = {w | (-(π / 2) < w.angle ∧ w.angle < π / 2) ∧ 0 < w.space 0 ∧ (adsCoverMap w).2.1 * Real.cosh 1 = w.space 0 * Real.sinh 1} ∧
      ∀ a, Nonempty (D.Normal a 1)) ∧
    (∃ A, D.IsCutStr A ∧ IsSingularAdSSpacetime D.CutSpace A ∧ ∃ h : AdSCover.mk 0 ((2 : ℝ) • eSp 1) ∈ D.Vᶜ,
      cls _ _ _ ⟨_, h⟩ ∈ A.sing ∧ ¬ A.IsRegularInFact (cls _ _ _ ⟨_, h⟩) ∧ A.HasLineType (cls _ _ _ ⟨_, h⟩) (LinkType.spacelike true 2).toLine) ∧
    ∃ A, D.IsMisnerStr A ∧ IsSingularAdSSpacetime D.MisnerSpace A ∧ ∃ h : AdSCover.mk 0 ((2 : ℝ) • eSp 1) ∈ closure D.V,
      cls _ _ _ ⟨_, h⟩ ∈ A.sing ∧ ¬ A.IsRegularInFact (cls _ _ _ ⟨_, h⟩) ∧ A.HasLineType (cls _ _ _ ⟨_, h⟩) .misner := by
  obtain ⟨g, φ, hφ, hc, hw⟩ := exists_isometry_e2
  have hS : ∀ a, φ '' misnerHalfPlane a = {w | (-(π / 2) < w.angle ∧ w.angle < π / 2) ∧ 0 < w.space 0 ∧
      (adsCoverMap w).2.1 * Real.cosh a = w.space 0 * Real.sinh a} := fun a => by
    ext w
    obtain ⟨w, rfl⟩ := φ.surjective w
    obtain ⟨h1, h2, h3⟩ := hw w
    have h4 : (adsCoverMap (φ w)).2.1 = (adsCoverMap w).2.1 := by
      change adsRad (φ w).space * Real.sin (φ w).angle = adsRad w.space * Real.sin w.angle
      rw [h1, h2]
    rw [φ.injective.mem_set_image, mem_misnerHalfPlane_iff, mem_setOf_eq, h1, h3, h4]
  have hS0 : φ '' misnerHalfPlane 0 = {w | w.angle = 0 ∧ 0 < w.space 0} := by
    ext w
    obtain ⟨w, rfl⟩ := φ.surjective w
    obtain ⟨h1, -, h3⟩ := hw w
    rw [φ.injective.mem_set_image, misnerHalfPlane_zero, mem_setOf_eq, mem_setOf_eq, h1, h3]
  have hh : ∀ a, IsSpacelikeHalfPlane adsGeodE2 (φ '' misnerHalfPlane a) := fun a =>
    hc ▸ (isSpacelikeHalfPlane_adsInstLift_iff.2 ⟨a, Or.inl rfl⟩).image hφ
  let D : HalfPlanes := ⟨adsGeodE2, adsGeodE2_spec.1, φ '' misnerHalfPlane 0, φ '' misnerHalfPlane (0 + 1), hh _, hh _,
    (image_subset_iplus_iff hφ _ _).1.2 (surgery_printed (by norm_num)).1.2.2⟩
  let N : D.Normal 0 1 := ⟨g, φ, hφ, hc, rfl, rfl⟩
  have hN : ∀ a, Nonempty (D.Normal a 1) := by
    obtain ⟨ζ, -, h⟩ := D.exists_normal
    obtain ⟨N'⟩ := h 0
    rwa [N'.zeta_unique N] at h
  have hx : (AdSCover.mk 0 ((2 : ℝ) • eSp 1) : AdSCover 2) ∈ D.c := ⟨2, rfl⟩
  obtain ⟨A, hA⟩ := D.exists_cutStr
  obtain ⟨B, hB⟩ := D.exists_misnerStr
  obtain ⟨⟨a1, -⟩, -, ⟨a2, -⟩, -, -, -, a3, a4⟩ := D.cut_singular hA
  obtain ⟨⟨b1, -⟩, -, ⟨b2, -⟩, -, -, -, b3, b4, -⟩ := D.misner_singular hB
  have hV : AdSCover.mk 0 ((2 : ℝ) • eSp 1) ∈ D.Vᶜ := (N.carries_cut.image_F ▸ image_mono (fun w hw h => line_notMem_domain hw h.1) :
    φ '' adsInstLift ⊆ D.Vᶜ) (hc.symm ▸ hx)
  have hV' : AdSCover.mk 0 ((2 : ℝ) • eSp 1) ∈ closure D.V := by rw [D.surgery.2.1.2.2.1]; exact Or.inr hx
  have k1 : cls D.Vᶜ D.S₁ D.glue ⟨_, hV⟩ ∈ D.cutLine := ⟨_, hx, rfl⟩
  have k2 : cls (closure D.V) D.S₁ D.glue ⟨_, hV'⟩ ∈ D.misnerLine := ⟨_, hx, rfl⟩
  refine ⟨D, ⟨rfl, adsGeodE2_spec.2.1, hS0, (hS _).trans (by rw [zero_add]), hN⟩, ⟨A, hA, a2, hV, a1.symm ▸ k1, a4 _ k1, ?_⟩,
    B, hB, b2, hV', b1.symm ▸ k2, b4 _ k2, (b3 _ k2).1.2⟩
  obtain ⟨⟨-, L, _, C, Δ, h⟩, h'⟩ := a3 _ k1
  exact ⟨L, inferInstance, C, Δ, h, by rw [GammaLinkCircle.hasType_iff.1 (h' L _ C Δ h).1]⟩

/-- **Instances at `c̃`: the side `y₂ < 0`, and a pair on opposite sides.** `ρ S₀ = {θ = 0, y₂ < 0}` and `ρ S₁` are data of the surgeries. `S₀` and `ρ S₀`, the two halves of
the plane `{θ = 0}`, are two distinct half-planes with boundary `c̃`, neither above the other. -/
theorem sides_instance :
    (∃ D : HalfPlanes, D.c = adsInstLift ∧ D.S₁ = {w | w.angle = 0 ∧ w.space 1 < 0} ∧ D.S₂ = halfTurn '' misnerHalfPlane 1) ∧
    IsSpacelikeHalfPlane adsInstLift {w | w.angle = 0 ∧ 0 < w.space 1} ∧ IsSpacelikeHalfPlane adsInstLift {w | w.angle = 0 ∧ w.space 1 < 0} ∧
    ¬ {w : AdSCover 2 | w.angle = 0 ∧ w.space 1 < 0} ⊆ adsCoverCausality.Iplus ⊤ {w | w.angle = 0 ∧ 0 < w.space 1} ∧
    ¬ {w : AdSCover 2 | w.angle = 0 ∧ 0 < w.space 1} ⊆ adsCoverCausality.Iplus ⊤ {w | w.angle = 0 ∧ w.space 1 < 0} := by
  rw [← misnerHalfPlane_zero, ← halfTurn_image_zero]
  have h : ∀ a, IsSpacelikeHalfPlane adsInstLift (halfTurn '' misnerHalfPlane a) := fun a =>
    isSpacelikeHalfPlane_adsInstLift_iff.2 ⟨a, Or.inr rfl⟩
  obtain ⟨w, hw⟩ := nonempty_misnerHalfPlane 0
  refine ⟨⟨⟨adsInstLift, isAdsSpacelikeGeod_adsInstLift, _, _, h 0, h 1,
    (image_subset_iplus_iff isAdsLift_halfTurn _ _).1.2 (surgery_printed one_pos).1.2.2⟩, rfl, rfl, rfl⟩, isSpacelikeHalfPlane_zero, h 0,
    fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, hv, h1⟩ := h (mem_image_of_mem _ hw)
    exact (sides_acausal hv.1 hw.1).1 (adsCoverCausality.le_of_lt h1)
  · obtain ⟨_, ⟨v, hv, rfl⟩, h1⟩ := h hw
    exact (sides_acausal hw.1 hv.1).2 (adsCoverCausality.le_of_lt h1)

/-- **Instance of the tachyon spacetime, `c = {(0, b e₂)}`, `Q₁ = {y₁ = 0}`**, `γ₀` over the boost of rapidity `1` of `(t, y₁)`: a singular AdS spacetime; the classes of `(0, 2e₂)`, on `c`, and
of `(π, −2e₂)`, on `c₊`, are singular points of class `{.spacelike false 2}`. -/
theorem tachyon_instance :
    ∃ D : AdSBTZData, D.c = adsGeodE2 ∧ D.c ≠ adsInstLift ∧ D.Q₁ = adsPlaneY1 ∧ D.γ = kLinGroup (-1) 2 (HS.boost 0 1) ∧
      ∃ A, Tachyon.IsStr D A ∧ IsSingularAdSSpacetime (Tachyon.Space D) A ∧
        ∀ w, w = AdSCover.mk 0 ((2 : ℝ) • eSp 1) ∨ w = adsNegLift (AdSCover.mk 0 ((2 : ℝ) • eSp 1)) → ∃ h : w ∈ closure D.other,
          cls _ _ _ ⟨w, h⟩ ∈ A.sing ∧ ¬ A.IsRegularInFact (cls _ _ _ ⟨w, h⟩) ∧ A.HasLineClass (cls _ _ _ ⟨w, h⟩) {.spacelike false 2} := by
  obtain ⟨D, h1, h2, h3, -⟩ := adsGeneralData_instance_e2
  obtain ⟨A, hA⟩ := Tachyon.exists_str D
  obtain ⟨⟨a, -⟩, -, ⟨b, -⟩, -, -, -, e⟩ := Tachyon.singular D hA
  refine ⟨D, h1, h1 ▸ adsGeodE2_spec.2.1, h2, h3, A, hA, b, fun w hw => ?_⟩
  have hx : (AdSCover.mk 0 ((2 : ℝ) • eSp 1) : AdSCover 2) ∈ D.c := h1 ▸ ⟨2, rfl⟩
  have hw' : w ∈ D.c ∪ D.cf := by
    rcases hw with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr (mem_image_of_mem _ hx)
  have hF : w ∈ closure D.other := by
    obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
    obtain ⟨N⟩ := hN 0
    have H := Tachyon.carries N
    rw [← H.image_Λ] at hw'
    rw [← H.image_F]
    refine image_mono ?_ hw'
    rw [closure_adsBTZOther_eq 0 hζ]; exact subset_union_right
  have k : cls _ _ _ ⟨w, hF⟩ ∈ Tachyon.pastLine D ∪ Tachyon.futureLine D := hw'.imp (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, rfl⟩
  exact ⟨hF, a.symm ▸ k, (e _ k).2.1, (e _ k).1⟩

end Instances

end GeneralLine

end GX
