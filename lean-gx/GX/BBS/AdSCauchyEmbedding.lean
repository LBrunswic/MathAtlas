import GX.BBS.AdSCauchyRecord
import GX.BBS.CauchyConvex
import GX.BBS.CauchyImageClosed
import GX.Lorentz.AdSStaticDomains

/-!
# The first κ = −1 Cauchy embedding not onto: a nested pair of domains of `ũAdS₃`

Target `T-bbs-ads-cauchy-embedding` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214,
DEC-269, DEC-273, DEC-274, DEC-276, DEC-277, DEC-278; route `papers/bbs/NOTES-3+1.md` N22 § 3,
N23 §§ 2–3, N24 § 1). No ledger label: research, nothing is marked. Source of the notions:
`papers/bbs/legacy/labeled/colI_v1.tex` l.2582–2583 (`bbsdef:isometric_embedding_cauchy_embedding`),
through the strict `GX.BBS.CauchyEmbedding`. Imports strict `GX` modules only; no `Causal.*`
import (DEC-33). 0 `sorry`, standard axioms only.

> An isometric embedding $i: (M, S) \to (M', S')$ is a Cauchy embedding if $S'=i(S)$ is a Cauchy
> surface of $M'$. (l.2582–2583)

## Main declarations

* **The nested pair, every pair of opens** (generalisation, DEC-214): for opens `V ≤ U` of
  `ũAdS₃` and `c` with `adsSlice c ⊆ V` and the slice Cauchy (`adsCoverCausality.IsCauchySurfaceOn`)
  in both `U` and `V`, with `A_U := adsCoverStructure.restrictOpens U`,
  `C_U := (adsCoverCausality.restrict U).toSubtype` and `W := GX.adsNestedOpens U V`
  (`Subtype.val ⁻¹' V`, an open of `U`):
  `GX.adsNested_isCauchyEmbeddingFor`: the inclusion `Subtype.val : W → U` is a Cauchy embedding
  (`IsCauchyEmbeddingFor`) of `A_U.restrictOpens W`, marked by `val ⁻¹' (val ⁻¹' adsSlice c)`, for
  `(C_U.restrict W).toSubtype`, into `A_U` for `C_U`; its range is `val ⁻¹' V`
  (`GX.adsNested_range_val`), so it is onto iff `U ≤ V` (`GX.adsNested_surjective_iff`).
* **Instance** (`U = adsStaticDomain`, `V = adsStaticSubdomain`, `c = 0`):
  `GX.adsSlice_zero_subset_adsStaticSubdomain` (the lemma N24 § 1 found missing),
  **`GX.adsStatic_isCauchyEmbeddingFor`** and **`GX.adsStatic_not_surjective`** (witness
  `mk (5/4) 0`, `GX.mk_five_fourths_mem_sdiff`): the first κ = −1 Cauchy embedding of record that
  is not onto.
* **The four κ = −1 instances**, each in the general nested form and at the static pair:
  - `bbsrem:cauchy_embedding_image_cauchy` (`isCauchySurfaceFor_image_of_isParticleStructure`):
    `GX.adsNested_isCauchySurfaceFor_image`, `GX.adsStatic_isCauchySurfaceFor_image`;
  - `bbscor:bordgh` (`bordgh_of_sing_eq_empty`): `GX.adsNested_bordgh`, `GX.adsStatic_bordgh`;
  - `bbslem:causalconvex` (`causallyConvexIn_range`): `GX.adsNested_causallyConvexIn_range`,
    `GX.adsStatic_causallyConvexIn_range`;
  - `bbslem:coincide` (`IsCauchyEmbeddingFor.eq_of_eqOn`): `GX.adsNested_eq_val_of_eqOn`,
    `GX.adsStatic_eq_val_of_eqOn`.

## Hypothesis checklist

| roadmap / N24 § 1 | here |
|---|---|
| `V ≤ U` opens of `ũAdS₃`, `adsSlice c ⊆ V` | ✓ |
| the slice Cauchy in `U` and in `V` (`IsCauchySurfaceOn`) | ✓ carried (lean-causal's form) |
| instance `U = adsStaticDomain`, `V = adsStaticSubdomain`, `c = 0` | ✓ |
| not onto: `mk (5/4) 0 ∈ U \ V` | ✓ |
| `T2Space`, `SecondCountableTopology` of the subtypes | ✓ by `inferInstance` |
| `hB` particle structure, `D` causal | ✓ `IsParticleStructure.restrictOpens`, `adsCoverCausality_restrict_isCausal` |

## Instances

Every hypothesis of the general statements is inhabited by the static pair
(`adsCoverCausality_isCauchySurfaceOn_adsStaticDomain`,
`adsCoverCausality_isCauchySurfaceOn_adsStaticSubdomain`, `adsStaticSubdomain_le`,
`adsSlice_zero_subset_adsStaticSubdomain`); the coincide corollary is inhabited by `Subtype.val`
itself (`GX.adsStatic_isCauchyEmbeddingFor`).

## SCOPE (disclosed)

* **(a)** The general statements carry `IsCauchySurfaceOn` in `U` and in `V` as hypotheses; the
  only nested pair for which both are proved in the strict library is the static pair at `c = 0`.
* **(b)** The image clause `GX.adsNested_isCauchySurfaceFor_image` is stated for every Cauchy
  surface of record `S₂` of the source; its instance at the static pair applies it to the marking
  slice, the only Cauchy surface of record of `adsStaticSubdomain` proved here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
noncomputable section

open Set

namespace GX

open AdSCover SingularChartStructure

/-! ## 1. The nested pair -/

/-- **The open `W = val ⁻¹' V` of `U`**: the domain `V` read inside the domain `U`. -/
def adsNestedOpens (U V : TopologicalSpace.Opens (AdSCover 2)) : TopologicalSpace.Opens U :=
  ⟨Subtype.val ⁻¹' (V : Set (AdSCover 2)), V.isOpen.preimage continuous_subtype_val⟩

theorem mem_adsNestedOpens {U V : TopologicalSpace.Opens (AdSCover 2)} {z : U} :
    z ∈ adsNestedOpens U V ↔ (z : AdSCover 2) ∈ V := Iff.rfl

/-- The image of `W` in `ũAdS₃` is `V`, for `V ≤ U`. -/
theorem imageOpens_adsNestedOpens {U V : TopologicalSpace.Opens (AdSCover 2)} (hVU : V ≤ U) :
    Causal.imageOpens (adsNestedOpens U V) = V := by
  rw [Causal.imageOpens_eq_inf (U := V) rfl]
  exact inf_eq_left.2 hVU

/-- `W` is non-empty when `V` contains a slice. -/
theorem adsNestedOpens_nonempty {U V : TopologicalSpace.Opens (AdSCover 2)} (hVU : V ≤ U) {c : ℝ}
    (hSV : adsSlice c ⊆ V) : Nonempty (adsNestedOpens U V) := by
  obtain ⟨z, hz⟩ := adsSlice_nonempty c
  exact ⟨⟨⟨z, hVU (hSV hz)⟩, hSV hz⟩⟩

/-- **The nested pair is a Cauchy embedding** (generalisation, DEC-214): for opens `V ≤ U` of
`ũAdS₃` and a slice `θ = c` inside `V`, Cauchy in `U` and in `V`, the inclusion of
`W = val ⁻¹' V` into `U` is a Cauchy embedding of the restricted structures, marked by the slice. -/
theorem adsNested_isCauchyEmbeddingFor {U V : TopologicalSpace.Opens (AdSCover 2)} (hVU : V ≤ U)
    {c : ℝ} (hSV : adsSlice c ⊆ V) (hcsU : adsCoverCausality.IsCauchySurfaceOn U (adsSlice c))
    (hcsV : adsCoverCausality.IsCauchySurfaceOn V (adsSlice c)) :
    ((adsCoverStructure.restrictOpens U).restrictOpens (adsNestedOpens U V)).IsCauchyEmbeddingFor
      (adsCoverStructure.restrictOpens U)
      (((adsCoverCausality.restrict U).toSubtype.restrict (adsNestedOpens U V)).toSubtype)
      ((adsCoverCausality.restrict U).toSubtype)
      (Subtype.val : adsNestedOpens U V → U)
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' adsSlice c)) := by
  have hSU : adsSlice c ⊆ U := hSV.trans hVU
  haveI := adsNestedOpens_nonempty hVU hSV
  have hrec := adsCoverStructure_isCauchySurfaceFor_restrictOpens_adsSlice U hSU hcsU
  have hSW : (Subtype.val ⁻¹' adsSlice c : Set U) ⊆ adsNestedOpens U V := fun z hz => hSV hz
  have himg : Subtype.val '' (Subtype.val ⁻¹' adsSlice c : Set U) = adsSlice c := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hSU]
  refine ⟨isIsometricEmbedding_restrictOpens _ _, ?_, ?_⟩
  · refine isCauchySurfaceFor_restrictOpens_of_sing_eq_empty (A := adsCoverStructure.restrictOpens U)
      (C := (adsCoverCausality.restrict U).toSubtype) ?_ (isLocTrans_kle_neg (by norm_num))
      (isLocTrans_klt_neg (by norm_num)) hrec.1 hSW hrec.2.1 hrec.2.2.1 ?_
    · rw [restrictOpens_sing]
      rfl
    · rw [isCauchySurfaceOn_restrict_toSubtype_iff, imageOpens_adsNestedOpens hVU, himg]
      exact hcsV
  · rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hSW]
    exact hrec

/-- The range of the inclusion is `val ⁻¹' V`. -/
theorem adsNested_range_val (U V : TopologicalSpace.Opens (AdSCover 2)) :
    range (Subtype.val : adsNestedOpens U V → U) = Subtype.val ⁻¹' (V : Set (AdSCover 2)) :=
  Subtype.range_coe

/-- **The inclusion is onto iff `U ≤ V`.** -/
theorem adsNested_surjective_iff (U V : TopologicalSpace.Opens (AdSCover 2)) :
    Function.Surjective (Subtype.val : adsNestedOpens U V → U) ↔ U ≤ V := by
  rw [← range_eq_univ, adsNested_range_val]
  constructor
  · intro h z hz
    have : (⟨z, hz⟩ : U) ∈ Subtype.val ⁻¹' (V : Set (AdSCover 2)) := by rw [h]; trivial
    exact this
  · intro h
    exact eq_univ_of_forall fun z => h z.2

/-! ## 2. The instance: the static domain and its sub-domain -/

/-- **The slice `θ = 0` lies in the sub-domain `V = {|θ| < min 1 (π/2 − d(Y, Y₀))}`** (N24 § 1). -/
theorem adsSlice_zero_subset_adsStaticSubdomain :
    adsSlice 0 ⊆ (adsStaticSubdomain : Set (AdSCover 2)) := by
  intro z hz
  have hz0 : z.angle = 0 := hz
  show |z.angle| < adsCapPole (AdSHemi.of z.space)
  rw [hz0, abs_zero, adsCapPole, lt_min_iff]
  refine ⟨one_pos, ?_⟩
  have h := adsSphDist_adsCentre_lt 0 z
  rw [adsSphDist_adsCentre_zero_eq_dist] at h
  linarith

/-- **Instance: the static pair is a Cauchy embedding**: the inclusion of
`adsStaticSubdomain`, read inside `adsStaticDomain`, marked by the slice `θ = 0`. -/
theorem adsStatic_isCauchyEmbeddingFor :
    ((adsCoverStructure.restrictOpens adsStaticDomain).restrictOpens
        (adsNestedOpens adsStaticDomain adsStaticSubdomain)).IsCauchyEmbeddingFor
      (adsCoverStructure.restrictOpens adsStaticDomain)
      (((adsCoverCausality.restrict adsStaticDomain).toSubtype.restrict
        (adsNestedOpens adsStaticDomain adsStaticSubdomain)).toSubtype)
      ((adsCoverCausality.restrict adsStaticDomain).toSubtype)
      (Subtype.val : adsNestedOpens adsStaticDomain adsStaticSubdomain → adsStaticDomain)
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' adsSlice 0)) :=
  adsNested_isCauchyEmbeddingFor adsStaticSubdomain_le adsSlice_zero_subset_adsStaticSubdomain
    adsCoverCausality_isCauchySurfaceOn_adsStaticDomain
    adsCoverCausality_isCauchySurfaceOn_adsStaticSubdomain

/-- **Instance: the static Cauchy embedding is not onto** (`mk (5/4) 0` lies in `adsStaticDomain`
and not in `adsStaticSubdomain`). -/
theorem adsStatic_not_surjective :
    ¬ Function.Surjective
      (Subtype.val : adsNestedOpens adsStaticDomain adsStaticSubdomain → adsStaticDomain) := by
  rw [adsNested_surjective_iff]
  intro h
  exact mk_five_fourths_mem_sdiff.2 (h mk_five_fourths_mem_sdiff.1)

/-! ## 3. The four κ = −1 instances -/

section Instances

variable {U V : TopologicalSpace.Opens (AdSCover 2)} (hVU : V ≤ U) {c : ℝ}
  (hSV : adsSlice c ⊆ V) (hcsU : adsCoverCausality.IsCauchySurfaceOn U (adsSlice c))
  (hcsV : adsCoverCausality.IsCauchySurfaceOn V (adsSlice c))

include hVU hSV hcsU hcsV

/-- **`bbsrem:cauchy_embedding_image_cauchy` at κ = −1, the nested pair**: the image of every Cauchy
surface of record of `W` is a Cauchy surface of record of `U`. -/
theorem adsNested_isCauchySurfaceFor_image {S₂ : Set (adsNestedOpens U V)}
    (h₂ : ((adsCoverStructure.restrictOpens U).restrictOpens (adsNestedOpens U V)).IsCauchySurfaceFor
      (((adsCoverCausality.restrict U).toSubtype.restrict (adsNestedOpens U V)).toSubtype) S₂) :
    (adsCoverStructure.restrictOpens U).IsCauchySurfaceFor
      ((adsCoverCausality.restrict U).toSubtype) (Subtype.val '' S₂) := by
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  exact (adsNested_isCauchyEmbeddingFor hVU hSV hcsU hcsV).isCauchySurfaceFor_image_of_isParticleStructure
    (IsParticleStructure.restrictOpens adsCoverStructure_isParticleStructure)
    (adsCoverCausality_restrict_isCausal U) h₂

/-- **`bbscor:bordgh` at κ = −1, the nested pair** (no particle in the target): the frontier of
`val ⁻¹' V` in `U` splits into the two achronal edgeless borders, with every clause of
`IsCauchyEmbeddingFor.bordgh_of_sing_eq_empty`. -/
theorem adsNested_bordgh :
    let D := (adsCoverCausality.restrict U).toSubtype
    let R := range (Subtype.val : adsNestedOpens U V → U)
    let B := adsCoverStructure.restrictOpens U
    frontier R = bordPlus D R ∪ bordMinus D R ∧
      Disjoint (bordPlus D R) (bordMinus D R) ∧
      IsClosed (bordPlus D R) ∧ IsClosed (bordMinus D R) ∧
      B.IsAchronal (bordPlus D R) ∧ B.IsAchronal (bordMinus D R) ∧
      D.IsAchronal (bordPlus D R) ∧ D.IsAchronal (bordMinus D R) ∧
      B.IsEdgeless (bordPlus D R) ∧ B.IsEdgeless (bordMinus D R) ∧
      D.Iminus ⊤ (bordPlus D R) ∩ D.Iplus ⊤ (bordMinus D R) ⊆ R ∧
      R ∩ D.Iminus ⊤ Rᶜ ⊆ D.Iminus ⊤ (bordPlus D R) ∧
      R ∩ D.Iplus ⊤ Rᶜ ⊆ D.Iplus ⊤ (bordMinus D R) := by
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  exact (adsNested_isCauchyEmbeddingFor hVU hSV hcsU hcsV).bordgh_of_sing_eq_empty
    (by rw [restrictOpens_sing]; rfl) (adsCoverCausality_restrict_isCausal U)

/-- **`bbslem:causalconvex` at κ = −1, the nested pair**: `val ⁻¹' V` is causally convex in `U`. -/
theorem adsNested_causallyConvexIn_range :
    ((adsCoverCausality.restrict U).toSubtype).CausallyConvexIn
      (range (Subtype.val : adsNestedOpens U V → U)) ⊤ := by
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  exact (adsNested_isCauchyEmbeddingFor hVU hSV hcsU hcsV).causallyConvexIn_range
    (adsCoverCausality_restrict_isCausal U)

/-- **`bbslem:coincide` at κ = −1, the nested pair**: a Cauchy embedding of `W` into `U`, marked by
the slice, agreeing with the inclusion on the slice, is the inclusion. -/
theorem adsNested_eq_val_of_eqOn {D₂ : Causal.Causality U} {i : adsNestedOpens U V → U}
    (hi : ((adsCoverStructure.restrictOpens U).restrictOpens (adsNestedOpens U V)).IsCauchyEmbeddingFor
      (adsCoverStructure.restrictOpens U)
      (((adsCoverCausality.restrict U).toSubtype.restrict (adsNestedOpens U V)).toSubtype) D₂ i
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' adsSlice c)))
    (heq : EqOn i Subtype.val (Subtype.val ⁻¹' (Subtype.val ⁻¹' adsSlice c))) :
    i = Subtype.val := by
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  exact hi.eq_of_eqOn
    (IsParticleStructure.restrictOpens
      (IsParticleStructure.restrictOpens adsCoverStructure_isParticleStructure))
    (adsNested_isCauchyEmbeddingFor hVU hSV hcsU hcsV) heq

end Instances

/-! ## 4. The four instances at the static pair -/

/-- **`bbsrem:cauchy_embedding_image_cauchy`, static pair**: the image of the marking slice is the
slice of `adsStaticDomain`, a Cauchy surface of record. -/
theorem adsStatic_isCauchySurfaceFor_image :
    (adsCoverStructure.restrictOpens adsStaticDomain).IsCauchySurfaceFor
      ((adsCoverCausality.restrict adsStaticDomain).toSubtype)
      (Subtype.val '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' adsSlice 0) :
        Set (adsNestedOpens adsStaticDomain adsStaticSubdomain))) :=
  adsNested_isCauchySurfaceFor_image adsStaticSubdomain_le adsSlice_zero_subset_adsStaticSubdomain
    adsCoverCausality_isCauchySurfaceOn_adsStaticDomain
    adsCoverCausality_isCauchySurfaceOn_adsStaticSubdomain adsStatic_isCauchyEmbeddingFor.2.1

/-- **`bbscor:bordgh`, static pair.** -/
theorem adsStatic_bordgh :
    let D := (adsCoverCausality.restrict adsStaticDomain).toSubtype
    let R := range
      (Subtype.val : adsNestedOpens adsStaticDomain adsStaticSubdomain → adsStaticDomain)
    let B := adsCoverStructure.restrictOpens adsStaticDomain
    frontier R = bordPlus D R ∪ bordMinus D R ∧
      Disjoint (bordPlus D R) (bordMinus D R) ∧
      IsClosed (bordPlus D R) ∧ IsClosed (bordMinus D R) ∧
      B.IsAchronal (bordPlus D R) ∧ B.IsAchronal (bordMinus D R) ∧
      D.IsAchronal (bordPlus D R) ∧ D.IsAchronal (bordMinus D R) ∧
      B.IsEdgeless (bordPlus D R) ∧ B.IsEdgeless (bordMinus D R) ∧
      D.Iminus ⊤ (bordPlus D R) ∩ D.Iplus ⊤ (bordMinus D R) ⊆ R ∧
      R ∩ D.Iminus ⊤ Rᶜ ⊆ D.Iminus ⊤ (bordPlus D R) ∧
      R ∩ D.Iplus ⊤ Rᶜ ⊆ D.Iplus ⊤ (bordMinus D R) :=
  adsNested_bordgh adsStaticSubdomain_le adsSlice_zero_subset_adsStaticSubdomain
    adsCoverCausality_isCauchySurfaceOn_adsStaticDomain
    adsCoverCausality_isCauchySurfaceOn_adsStaticSubdomain

/-- **`bbslem:causalconvex`, static pair**: `val ⁻¹' adsStaticSubdomain` is causally convex in
`adsStaticDomain`. -/
theorem adsStatic_causallyConvexIn_range :
    ((adsCoverCausality.restrict adsStaticDomain).toSubtype).CausallyConvexIn
      (range (Subtype.val : adsNestedOpens adsStaticDomain adsStaticSubdomain → adsStaticDomain))
      ⊤ :=
  adsNested_causallyConvexIn_range adsStaticSubdomain_le adsSlice_zero_subset_adsStaticSubdomain
    adsCoverCausality_isCauchySurfaceOn_adsStaticDomain
    adsCoverCausality_isCauchySurfaceOn_adsStaticSubdomain

/-- **`bbslem:coincide`, static pair**: a Cauchy embedding of the sub-domain into the static
domain agreeing with the inclusion on the slice `θ = 0` is the inclusion. -/
theorem adsStatic_eq_val_of_eqOn {D₂ : Causal.Causality adsStaticDomain}
    {i : adsNestedOpens adsStaticDomain adsStaticSubdomain → adsStaticDomain}
    (hi : ((adsCoverStructure.restrictOpens adsStaticDomain).restrictOpens
        (adsNestedOpens adsStaticDomain adsStaticSubdomain)).IsCauchyEmbeddingFor
      (adsCoverStructure.restrictOpens adsStaticDomain)
      (((adsCoverCausality.restrict adsStaticDomain).toSubtype.restrict
        (adsNestedOpens adsStaticDomain adsStaticSubdomain)).toSubtype) D₂ i
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' adsSlice 0)))
    (heq : EqOn i Subtype.val (Subtype.val ⁻¹' (Subtype.val ⁻¹' adsSlice 0))) :
    i = Subtype.val :=
  adsNested_eq_val_of_eqOn adsStaticSubdomain_le adsSlice_zero_subset_adsStaticSubdomain
    adsCoverCausality_isCauchySurfaceOn_adsStaticDomain
    adsCoverCausality_isCauchySurfaceOn_adsStaticSubdomain hi heq

end GX
