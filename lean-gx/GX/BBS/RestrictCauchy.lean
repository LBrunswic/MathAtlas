import GX.BBS.RestrictOpen

/-!
# BBS § 6.5 infrastructure, the Cauchy surface of record of an open restriction, every κ: a space-like, acausal surface which is a Cauchy surface of the open set `U` is a Cauchy surface of record of `A.restrictOpens U`; and Cauchy surfaces of every open `W` of `U` transport along the inclusion, for every Causality

Target `T-bbs-s6-restrict-cauchy` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-273 (b),
DEC-274 (b); `papers/bbs/NOTES-3+1.md` N22 § 2). Source `papers/bbs/legacy/labeled/colI_v1.tex`,
§ 6.5. Imports the strict `GX.BBS.RestrictOpen` only (DEC-33: no `Causal.*` import).

No label is marked: the target is infrastructure (kind `research`), not a paper statement. It
factors the slab proof `GX.slabStructure_isCauchySurfaceFor_slice` (`RestrictOpen.lean` § 4) into
a lemma for every κ, and serves the instances of `bbsdef:space_like_surface_cauchy_surface` on
open subsets (T-bbs-ads-cauchy-record, T-bbs-ads-cauchy-embedding).

## Main declarations

* § 1 every Causality `C` of every space `M`, every open `U` (no `κ`-structure):
  `GX.isEMorphism_restrict_toSubtype_val`: the inclusion `Subtype.val` is an abstract
  morphism (`Causal.IsEMorphism`) from `(C.restrict U).toSubtype` to `C`;
  `GX.isCauchySurfaceOn_inter_iff`: only the part of `S` inside `W` matters;
  **the transport** `GX.isCauchySurfaceOn_restrict_toSubtype_iff`: for every open `W` of `U`
  and every `T ⊆ U` (no hypothesis `T ⊆ W`),
  `(C.restrict U).toSubtype.IsCauchySurfaceOn W T ↔ C.IsCauchySurfaceOn (Causal.imageOpens W) (val '' T)`;
  `GX.isCauchySurface_restrict_toSubtype_iff` (`W = ⊤`, whose image is `U`).
* § 2 every κ, **the main lemma**
  `GX.SingularChartStructure.isCauchySurfaceFor_restrictOpens`: with `A.sing ∩ U = ∅`,
  `IsLocTrans κ (KLe κ)`, `IsLocTrans κ (KLt κ)`, `C` of record, `U` nonempty, `S ⊆ U`,
  `A.IsSpacelikeSurface S`, `A.IsAcausalIn U S` and `C.IsCauchySurfaceOn U S`, the set
  `Subtype.val ⁻¹' S` is a Cauchy surface of record (`IsCauchySurfaceFor`) of
  `A.restrictOpens U` for `(C.restrict U).toSubtype`;
  `…isCauchySurfaceFor_restrictOpens_of_sing_eq_empty`: the form of the target
  (`A.sing = ∅`, `A.IsAcausal S`).
* § 3 instances: the slab re-derived (`GX.slabStructure_isCauchySurfaceFor_slice_of_restrict`,
  κ = 0, the statement of `GX.slabStructure_isCauchySurfaceFor_slice`); the transport at an open
  `W ≠ ⊤` of the slab, the sub-slab `|t| < 1/2` (`GX.subSlabOpens`,
  `GX.slabCausality_isCauchySurfaceOn_subSlab`, `GX.subSlabOpens_ne_top`).

## Hypothesis checklist

| N22 § 2 / target | here |
|---|---|
| `A.sing = ∅` | ⚠ weakened: `A.sing ∩ U = ∅` (only the singular points in `U` matter); the printed form is the corollary `…_of_sing_eq_empty` |
| `IsLocTrans κ (KLe κ)`, `IsLocTrans κ (KLt κ)` | ✓ carried (instances: `isLocTrans_kle_zero`, `isLocTrans_kle_of_nonpos`, `isLocTrans_kle_neg`) |
| `C.toPrecausality = A.precausality` | ✓ carried |
| `U` open, nonempty | ✓ carried (`[Nonempty U]`) |
| `S ⊆ U`, `A.IsSpacelikeSurface S` | ✓ carried |
| `A.IsAcausal S` | ⚠ weakened: `A.IsAcausalIn U S` (acausal for the curves inside `U`) |
| `C.IsCauchySurfaceOn U S` | ✓ carried |
| transport, every open `W` of `U` | ✓ for every Causality `C` of `M` (no `κ`-structure, no `T ⊆ W`) |

## SCOPE (disclosed)

* **(a) Reading.** The Opens `val '' W` of the target is lean-causal's `Causal.imageOpens W`
  (`Causal/Morphism.lean`), whose carrier is `Subtype.val '' W` by definition.
* **(b) Route.** The transport is lean-causal's `IsEMorphismOn.isCauchySurfaceOn_image_iff`
  (`Causal/CauchyExtension.lean` at the pin `51cbb00`) along the inclusion, proved here an
  abstract morphism for every Causality (so the Cauchy clause of the main lemma needs neither
  the κ-structure nor the isometric embedding `isIsometricEmbedding_restrictOpens`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`.
-/

noncomputable section

open Set Function

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Every Causality: the inclusion is an abstract morphism, the transport -/

section Transport

variable {M : Type*} [TopologicalSpace M] (C : Causal.Causality M) (U : TopologicalSpace.Opens M)

/-- **The inclusion of an open set is an abstract morphism** (`Causal.IsEMorphism`) from
lean-causal's restriction `(C.restrict U).toSubtype` to `C`, for every Causality `C`. -/
theorem isEMorphism_restrict_toSubtype_val :
    Causal.IsEMorphism (C.restrict U).toSubtype C (Subtype.val : U → M) where
  continuousOn := continuous_subtype_val.continuousOn
  isOpen_image V _ := U.isOpen.isOpenMap_subtype_val _ V.isOpen
  map_le V U' _ hmaps x y h :=
    C.le_mono (show Causal.imageOpens V ≤ U' by rintro _ ⟨z, hz, rfl⟩; exact hmaps hz) h
  map_lt V U' _ hmaps x y h :=
    C.lt_mono (show Causal.imageOpens V ≤ U' by rintro _ ⟨z, hz, rfl⟩; exact hmaps hz) h
  locally _ _ := by
    refine ⟨⊤, le_rfl, trivial, Subtype.val_injective.injOn, fun V' _ U' hU' y _ z _ => ?_⟩
    have : Causal.imageOpens V' = U' := SetLike.coe_injective hU'.symm
    subst this
    exact ⟨Iff.rfl, Iff.rfl⟩

variable {C}

/-- **Only the part of `S` inside `W` matters** for a Cauchy surface of `W`: an inextensible
causal curve of `W` stays in `W`. -/
theorem isCauchySurfaceOn_inter_iff {W : TopologicalSpace.Opens M} {S : Set M} :
    C.IsCauchySurfaceOn W (S ∩ W) ↔ C.IsCauchySurfaceOn W S := by
  constructor
  · intro h I c hc
    obtain ⟨x, ⟨hxc, hxS, -⟩, huniq⟩ := h I c hc
    refine ⟨x, ⟨hxc, hxS⟩, fun y hy => huniq y ⟨hy.1, hy.2, ?_⟩⟩
    obtain ⟨t, ht, rfl⟩ := hy.1
    exact hc.1.mem ht
  · intro h I c hc
    obtain ⟨x, ⟨hxc, hxS⟩, huniq⟩ := h I c hc
    refine ⟨x, ⟨hxc, hxS, ?_⟩, fun y hy => huniq y ⟨hy.1, hy.2.1⟩⟩
    obtain ⟨t, ht, rfl⟩ := hxc
    exact hc.1.mem ht

variable (C)

/-- **The transport of Cauchy surfaces to the opens of a restriction** (N22 § 2), every Causality
`C`, every open `W` of `U`, every `T` (not assumed inside `W`): `T` is a Cauchy surface of `W` for
`(C.restrict U).toSubtype` iff its image is one of the image of `W` for `C`. -/
theorem isCauchySurfaceOn_restrict_toSubtype_iff (W : TopologicalSpace.Opens U) (T : Set U) :
    (C.restrict U).toSubtype.IsCauchySurfaceOn W T ↔
      C.IsCauchySurfaceOn (Causal.imageOpens W) (Subtype.val '' T) := by
  have hφ := isEMorphism_restrict_toSubtype_val C U
  have key := Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff hφ
    Subtype.val_injective.injOn (V := W) le_top (U := Causal.imageOpens W) rfl
    (S := T ∩ W) inter_subset_right
  rw [isCauchySurfaceOn_inter_iff, image_inter Subtype.val_injective] at key
  rw [key]
  exact isCauchySurfaceOn_inter_iff

/-- **The transport at `W = ⊤`**: `T` is a Cauchy surface of `(C.restrict U).toSubtype` iff its
image is a Cauchy surface of `U` for `C`. -/
theorem isCauchySurface_restrict_toSubtype_iff (T : Set U) :
    (C.restrict U).toSubtype.IsCauchySurface T ↔ C.IsCauchySurfaceOn U (Subtype.val '' T) := by
  rw [Causal.Causality.IsCauchySurface, isCauchySurfaceOn_restrict_toSubtype_iff,
    Causal.imageOpens_top]

end Transport

/-! ## 2. Every κ: the Cauchy surface of record of an open restriction -/

namespace SingularChartStructure

section Kappa

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}
  {U : TopologicalSpace.Opens M} {C : Causal.Causality M}

/-- **The Cauchy surface of record of an open restriction** (N22 § 2, every κ): a space-like
surface `S ⊆ U`, acausal inside `U`, which is a Cauchy surface of `U` for a Causality `C` of
record, is (read in `U`) a Cauchy surface of record of `A.restrictOpens U` for
`(C.restrict U).toSubtype`, provided `U` has no singular point and `KLe κ`, `KLt κ` are
transitive near the diagonal. -/
theorem isCauchySurfaceFor_restrictOpens [hne : Nonempty U] (hsing : A.sing ∩ U = ∅)
    (hle : IsLocTrans κ (KLe κ)) (hlt : IsLocTrans κ (KLt κ))
    (hC : C.toPrecausality = A.precausality) {S : Set M} (hSU : S ⊆ U)
    (hsp : A.IsSpacelikeSurface S) (hac : A.IsAcausalIn U S) (hcs : C.IsCauchySurfaceOn U S) :
    (A.restrictOpens U).IsCauchySurfaceFor ((C.restrict U).toSubtype) (Subtype.val ⁻¹' S) := by
  set ψ := U.openPartialHomeomorphSubtypeCoe hne
  have hψ : A.IsIso (A.restrictOpens U) ψ.symm := (A.isIso_restrictOpens_incl U hne).symm
  have htgt : ψ.symm.source = (U : Set M) := U.openPartialHomeomorphSubtypeCoe_target hne
  have himg : ∀ T : Set M, T ⊆ U → ψ.symm '' T = Subtype.val ⁻¹' T := by
    intro T hT
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      show (ψ (ψ.symm p) : M) ∈ T
      have hpt : p ∈ ψ.symm.source := by rw [htgt]; exact hT hp
      rw [ψ.right_inv hpt]; exact hp
    · intro hz
      refine ⟨z, hz, ?_⟩
      show ψ.symm (ψ z) = z
      exact ψ.left_inv (by rw [U.openPartialHomeomorphSubtypeCoe_source]; trivial)
  have hTs : S ⊆ ψ.symm.source := by rw [htgt]; exact hSU
  have hS : ψ.symm '' S = Subtype.val ⁻¹' S := himg _ hSU
  have hU : ψ.symm '' (U : Set M) = univ := by
    rw [himg _ subset_rfl, Subtype.coe_preimage_self]
  have hsing' : (A.restrictOpens U).sing = ∅ := by
    rw [restrictOpens_sing, eq_empty_iff_forall_notMem]
    intro z hz
    have : (z : M) ∈ A.sing ∩ U := ⟨hz, z.2⟩
    rw [hsing] at this
    exact this
  have hCr := toPrecausality_restrict_toSubtype (A := A) (U := U) hC
  -- the space-like surface
  have hsp' : (A.restrictOpens U).IsSpacelikeSurface (Subtype.val ⁻¹' S) := by
    have := hψ.isSpacelikeSurface_image hTs hsp
      (by rw [hS]; exact hsp.1.preimage continuous_subtype_val)
    rwa [hS] at this
  -- FutPast's acausality
  have hac' : (A.restrictOpens U).IsAcausal (Subtype.val ⁻¹' S) := by
    have := hψ.isAchronalFor_image (isKInvariant_kle κ) (U := (U : Set M))
      (by rw [htgt]) hTs hac
    rw [hS, hU] at this
    exact this
  -- the relational clauses
  have hrel := hac'.isAcausal_precausality hsing' hle
  have hrel' := hac'.isAchronal_precausality hsing' hlt
  -- the Cauchy property, through the transport
  have hcs' : ((C.restrict U).toSubtype).IsCauchySurface (Subtype.val ⁻¹' S) := by
    rw [isCauchySurface_restrict_toSubtype_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.2 hSU]
    exact hcs
  refine ⟨hCr, hsp', hac', fun x hx y hy h => hrel x hx y hy ?_,
    fun x hx y hy h => hrel' x hx y hy ?_, hcs'⟩
  · rw [← hCr]; exact h
  · rw [← hCr]; exact h

/-- **The form of the target** (`T-bbs-s6-restrict-cauchy`): `A.sing = ∅` and `S` acausal in `M`. -/
theorem isCauchySurfaceFor_restrictOpens_of_sing_eq_empty [Nonempty U] (hsing : A.sing = ∅)
    (hle : IsLocTrans κ (KLe κ)) (hlt : IsLocTrans κ (KLt κ))
    (hC : C.toPrecausality = A.precausality) {S : Set M} (hSU : S ⊆ U)
    (hsp : A.IsSpacelikeSurface S) (hac : A.IsAcausal S) (hcs : C.IsCauchySurfaceOn U S) :
    (A.restrictOpens U).IsCauchySurfaceFor ((C.restrict U).toSubtype) (Subtype.val ⁻¹' S) :=
  isCauchySurfaceFor_restrictOpens (by rw [hsing, empty_inter]) hle hlt hC hSU hsp
    (hac.mono_open (subset_univ _)) hcs

end Kappa

end SingularChartStructure

/-! ## 3. Instances: the slab re-derived; the transport at the sub-slab `|t| < 1/2` -/

section Slab

open SingularChartStructure

theorem slice_subset_slabOpens : {p : 𝕄 | p.1 = 0} ⊆ (slabOpens : Set 𝕄) := by
  intro p hp
  have hp0 : p.1 = 0 := hp
  show -1 < p.1 ∧ p.1 < 1
  rw [hp0]; constructor <;> norm_num

/-- **The slab, re-derived from the main lemma**: the statement of
`GX.slabStructure_isCauchySurfaceFor_slice`, at κ = 0, `U = {|t| < 1}`. -/
theorem slabStructure_isCauchySurfaceFor_slice_of_restrict :
    slabStructure.IsCauchySurfaceFor slabCausality slabSlice := by
  have hts := Causal.Flat.isCauchySurfaceOn_timeSlab (d := 2) (a := -1) (b := 1) (c := 0)
    (by norm_num) (by norm_num)
  rw [← sheetCausality_eq_minkowski] at hts
  exact isCauchySurfaceFor_restrictOpens_of_sing_eq_empty (A := sheetStructure) rfl
    isLocTrans_kle_zero isLocTrans_klt_zero sheetCausality_toPrecausality slice_subset_slabOpens
    sheetStructure_isSpacelikeSurface_slice sheetStructure_isAcausal_slice hts

/-- The sub-slab `{−1/2 < t < 1/2}`, as an open set of the slab. -/
def subSlabOpens : TopologicalSpace.Opens slabOpens :=
  ⟨Subtype.val ⁻¹' (Causal.Flat.timeSlab 2 (-1 / 2) (1 / 2) : Set 𝕄),
    (Causal.Flat.timeSlab 2 (-1 / 2) (1 / 2)).isOpen.preimage continuous_subtype_val⟩

theorem imageOpens_subSlabOpens :
    Causal.imageOpens subSlabOpens = Causal.Flat.timeSlab 2 (-1 / 2) (1 / 2) := by
  apply SetLike.coe_injective
  show Subtype.val '' (Subtype.val ⁻¹' (Causal.Flat.timeSlab 2 (-1 / 2) (1 / 2) : Set 𝕄)) = _
  rw [image_preimage_eq_inter_range, Subtype.range_coe]
  refine inter_eq_left.2 fun p hp => ?_
  obtain ⟨h1, h2⟩ := hp
  exact ⟨by linarith, by linarith⟩

/-- **The sub-slab is a proper open subset of the slab**: `(3/4, 0)` is in the slab, not in it. -/
theorem subSlabOpens_ne_top : subSlabOpens ≠ ⊤ := by
  intro h
  have hmem : (⟨((3 / 4 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))), by
      constructor <;> norm_num⟩ : slabOpens) ∈ (⊤ : TopologicalSpace.Opens slabOpens) := trivial
  rw [← h] at hmem
  have h2 : (3 / 4 : ℝ) < 1 / 2 := hmem.2
  norm_num at h2

/-- **The transport at an open `W ≠ ⊤`**: the slice `t = 0` of the slab is a Cauchy surface of the
sub-slab `|t| < 1/2` for the slab's Causality, through
`isCauchySurfaceOn_restrict_toSubtype_iff` and `Causal.Flat.isCauchySurfaceOn_timeSlab` at
`(−1/2, 1/2)`. -/
theorem slabCausality_isCauchySurfaceOn_subSlab :
    slabCausality.IsCauchySurfaceOn subSlabOpens slabSlice ∧ subSlabOpens ≠ ⊤ := by
  refine ⟨?_, subSlabOpens_ne_top⟩
  rw [slabCausality, isCauchySurfaceOn_restrict_toSubtype_iff, imageOpens_subSlabOpens,
    image_slabSlice, sheetCausality_eq_minkowski]
  exact Causal.Flat.isCauchySurfaceOn_timeSlab (by norm_num) (by norm_num)

end Slab

end GX
