import GX.BBS.RestrictCauchy
import GX.BBS.AdSSlice
import GX.BBS.Coincide
import GX.BBS.PushUpRegular
import GX.BBS.ClosureAchronal
import GX.Lorentz.StaticDomainCauchy

/-!
# The first κ = −1 Cauchy surfaces of record: slices of domains of `ũAdS₃`

Target `T-bbs-ads-cauchy-record` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214,
DEC-269, DEC-277; route `papers/bbs/NOTES-3+1.md` N21 § 2, N22 §§ 2–3, N23 § 1). No ledger label:
research, nothing is marked. Source of the notions: `papers/bbs/legacy/labeled/colI_v1.tex`,
l.2449–2451 (`bbsdef:space_like_surface_cauchy_surface`), l.2464–2466 (`bbsdef:singular_ads_spacetime_globally`)
and l.2598–2602 (`bbslem:coincide`), through the strict `GX.BBS.CauchySurface` and
`GX.BBS.Coincide`. Imports strict `GX` modules only; no `Causal.*` import (DEC-33).
0 `sorry`, standard axioms only.

## Main declarations

* **Every open set containing a slice in which it is Cauchy** (generalisation, DEC-214):
  `GX.adsCoverStructure_isCauchySurfaceFor_restrictOpens_adsSlice`: for every open `U` of `ũAdS₃`
  and every `c` with `adsSlice c ⊆ U` and `adsCoverCausality.IsCauchySurfaceOn U (adsSlice c)`,
  the slice `Subtype.val ⁻¹' adsSlice c` is a Cauchy surface of record (`IsCauchySurfaceFor`) of
  `adsCoverStructure.restrictOpens U` for `(adsCoverCausality.restrict U).toSubtype`. One call of
  `SingularChartStructure.isCauchySurfaceFor_restrictOpens_of_sing_eq_empty` at κ = −1:
  `adsCoverStructure.sing = ∅` and `adsCoverCausality.toPrecausality = adsCoverStructure.precausality`
  by `rfl`; `isLocTrans_kle_neg`, `isLocTrans_klt_neg`; the slice space-like and acausal
  (`GX.BBS.AdSSlice`).
* `GX.adsCoverStructure_restrictOpens_isGloballyHyperbolic`: such a restriction is globally
  hyperbolic, for its own Causality (`IsGloballyHyperbolicFor`) and in the printed form
  (`IsGloballyHyperbolic`).
* **Instance** (`U = adsStaticDomain`, `c = 0`): `GX.adsSlice_zero_subset_adsStaticDomain`,
  **`GX.adsStaticDomain_isCauchySurfaceFor_adsSlice`**,
  **`GX.adsStaticDomain_isGloballyHyperbolic`**: the static domain
  `{|θ| + d(Y₀, ·) < π/2}` of `ũAdS₃` is the first globally hyperbolic κ = −1 structure of record.
* **`bbslem:coincide` at work on it** — `GX.adsStaticDomain_eq_val_of_eqOn_slice`: an isometric
  embedding of `adsCoverStructure.restrictOpens adsStaticDomain` into `ũAdS₃` agreeing with
  `Subtype.val` on the slice `θ = 0` is `Subtype.val`
  (`IsIsometricEmbedding.eq_of_eqOn_isCauchySurfaceFor` at `i₂ = Subtype.val`), and its general
  form `GX.adsCover_restrictOpens_eq_val_of_eqOn_slice` for every `U` as above.

## Hypothesis checklist

| roadmap / N23 § 1 | here |
|---|---|
| `U` open in `ũAdS₃`, `adsSlice c ⊆ U` | ✓ |
| `adsCoverCausality.IsCauchySurfaceOn U (adsSlice c)` | ✓ carried (lean-causal's form) |
| instance `U = adsStaticDomain`, `c = 0` | ✓ `adsCoverCausality_isCauchySurfaceOn_adsStaticDomain` |
| coincide: target `ũAdS₃`, `i₂ = Subtype.val` | ✓ any isometric embedding `i` into `adsCoverStructure` |

## SCOPE (disclosed)

* **(a)** Not here: a Cauchy *embedding* (`IsCauchyEmbeddingFor`) of the static domain. Its target
  must be globally hyperbolic and `ũAdS₃` is not (`GX.BBS.PushUpRegular`, SCOPE (c)); that is
  T-bbs-ads-cauchy-embedding (a nested pair of domains).
* **(b)** The general lemma carries `IsCauchySurfaceOn U (adsSlice c)` as a hypothesis; the only
  `U` for which it is proved in the strict library is `adsStaticDomain` at `c = 0`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
noncomputable section

open Set

namespace GX

open AdSCover SingularChartStructure

/-- **The slice `θ = c` of a domain of `ũAdS₃` is a Cauchy surface of record** (every open `U`
containing the slice in which it is Cauchy for `adsCoverCausality`; generalisation, DEC-214). -/
theorem adsCoverStructure_isCauchySurfaceFor_restrictOpens_adsSlice
    (U : TopologicalSpace.Opens (AdSCover 2)) {c : ℝ} (hSU : adsSlice c ⊆ U)
    (hcs : adsCoverCausality.IsCauchySurfaceOn U (adsSlice c)) :
    (adsCoverStructure.restrictOpens U).IsCauchySurfaceFor
      ((adsCoverCausality.restrict U).toSubtype) (Subtype.val ⁻¹' adsSlice c) := by
  obtain ⟨z, hz⟩ := adsSlice_nonempty c
  haveI : Nonempty U := ⟨⟨z, hSU hz⟩⟩
  exact isCauchySurfaceFor_restrictOpens_of_sing_eq_empty (A := adsCoverStructure)
    (C := adsCoverCausality) rfl (isLocTrans_kle_neg (by norm_num))
    (isLocTrans_klt_neg (by norm_num)) rfl hSU
    (adsCoverStructure_isSpacelikeSurface_adsSlice c) (adsCoverStructure_isAcausal_adsSlice c) hcs

/-- **Such a restriction is globally hyperbolic** (`bbsdef:singular_ads_spacetime_globally`,
l.2464–2466), for its own Causality and in the form of record. -/
theorem adsCoverStructure_restrictOpens_isGloballyHyperbolic
    (U : TopologicalSpace.Opens (AdSCover 2)) {c : ℝ} (hSU : adsSlice c ⊆ U)
    (hcs : adsCoverCausality.IsCauchySurfaceOn U (adsSlice c)) :
    (adsCoverStructure.restrictOpens U).IsGloballyHyperbolicFor
        ((adsCoverCausality.restrict U).toSubtype) ∧
      (adsCoverStructure.restrictOpens U).IsGloballyHyperbolic :=
  ⟨⟨_, adsCoverStructure_isCauchySurfaceFor_restrictOpens_adsSlice U hSU hcs⟩,
    ⟨_, _, adsCoverStructure_isCauchySurfaceFor_restrictOpens_adsSlice U hSU hcs⟩⟩

/-- **The slice `θ = 0` lies in the static domain**: `|0| = 0` and `d(Y₀, ·) < π/2`. -/
theorem adsSlice_zero_subset_adsStaticDomain : adsSlice 0 ⊆ (adsStaticDomain : Set (AdSCover 2)) := by
  intro z hz
  have hz0 : z.angle = 0 := hz
  show |z.angle| + adsSphDist (adsCentre 0) z < Real.pi / 2
  rw [hz0, abs_zero, zero_add]
  exact adsSphDist_adsCentre_lt 0 z

/-- **Instance: the static domain of `ũAdS₃`, marked by `θ = 0`**, is a Cauchy surface of record. -/
theorem adsStaticDomain_isCauchySurfaceFor_adsSlice :
    (adsCoverStructure.restrictOpens adsStaticDomain).IsCauchySurfaceFor
      ((adsCoverCausality.restrict adsStaticDomain).toSubtype)
      (Subtype.val ⁻¹' adsSlice 0) :=
  adsCoverStructure_isCauchySurfaceFor_restrictOpens_adsSlice adsStaticDomain
    adsSlice_zero_subset_adsStaticDomain adsCoverCausality_isCauchySurfaceOn_adsStaticDomain

/-- **Instance: the static domain of `ũAdS₃` is globally hyperbolic** (the first κ = −1 structure
of record). -/
theorem adsStaticDomain_isGloballyHyperbolic :
    (adsCoverStructure.restrictOpens adsStaticDomain).IsGloballyHyperbolic :=
  ⟨_, _, adsStaticDomain_isCauchySurfaceFor_adsSlice⟩

/-- **`bbslem:coincide` at work on every such domain** (DEC-277): an isometric embedding of
`adsCoverStructure.restrictOpens U` into `ũAdS₃` agreeing with the inclusion on the slice is the
inclusion. -/
theorem adsCover_restrictOpens_eq_val_of_eqOn_slice
    (U : TopologicalSpace.Opens (AdSCover 2)) {c : ℝ} (hSU : adsSlice c ⊆ U)
    (hcs : adsCoverCausality.IsCauchySurfaceOn U (adsSlice c)) {i : U → AdSCover 2}
    (hi : (adsCoverStructure.restrictOpens U).IsIsometricEmbedding adsCoverStructure i)
    (heq : EqOn i Subtype.val (Subtype.val ⁻¹' adsSlice c)) : i = Subtype.val := by
  obtain ⟨z, hz⟩ := adsSlice_nonempty c
  haveI : Nonempty U := ⟨⟨z, hSU hz⟩⟩
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  exact hi.eq_of_eqOn_isCauchySurfaceFor
    (IsParticleStructure.restrictOpens adsCoverStructure_isParticleStructure)
    (isIsometricEmbedding_restrictOpens adsCoverStructure U)
    (adsCoverStructure_isCauchySurfaceFor_restrictOpens_adsSlice U hSU hcs) heq

/-- **`bbslem:coincide` at work on the static domain**: an isometric embedding of
`adsCoverStructure.restrictOpens adsStaticDomain` into `ũAdS₃` agreeing with `Subtype.val` on the
slice `θ = 0` is `Subtype.val`. -/
theorem adsStaticDomain_eq_val_of_eqOn_slice {i : adsStaticDomain → AdSCover 2}
    (hi : (adsCoverStructure.restrictOpens adsStaticDomain).IsIsometricEmbedding
      adsCoverStructure i)
    (heq : EqOn i Subtype.val (Subtype.val ⁻¹' adsSlice 0)) : i = Subtype.val :=
  adsCover_restrictOpens_eq_val_of_eqOn_slice adsStaticDomain
    adsSlice_zero_subset_adsStaticDomain adsCoverCausality_isCauchySurfaceOn_adsStaticDomain hi heq

/-- **Instance of the hypotheses of the coincide corollary**: `Subtype.val` itself is an isometric
embedding agreeing with itself on the slice, so the corollary is not vacuous. -/
theorem adsStaticDomain_coincide_instance :
    (adsCoverStructure.restrictOpens adsStaticDomain).IsIsometricEmbedding adsCoverStructure
        (Subtype.val : adsStaticDomain → AdSCover 2) ∧
      EqOn (Subtype.val : adsStaticDomain → AdSCover 2) Subtype.val
        (Subtype.val ⁻¹' adsSlice 0) := by
  haveI : Nonempty adsStaticDomain :=
    ⟨⟨mk 0 0, adsSlice_zero_subset_adsStaticDomain (mk_mem_adsSlice 0 0)⟩⟩
  exact ⟨isIsometricEmbedding_restrictOpens adsCoverStructure adsStaticDomain, fun _ _ => rfl⟩

end GX
