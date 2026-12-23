import GX.BBS.HSLabelPair
import GX.BBS.HSThierryCases
import GX.Topology.LineFoliation

/-!
# `dS²` with its future isotropic leaves is a product: the instance of `GX.LineFoliation`

Target `T-bbs-line-foliation` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N64 § 3), its
instance `dS²`. **No label is marked.** A model case for `bbscor:de_sitter_region_homeomorphic`,
`papers/bbs/legacy/labeled/colI_v1.tex`:

> Future oriented isotropic directions defines two oriented line fields on the regular part of $T$,
> defining two oriented foliations. (l.2026–2027)

## Main declarations (all proved, 0 `sorry`)

Names in `GX.LineFoliation.DS`; `ε ^ 2 = 1`, `dS² = HS.piece 2 .deSitter`.
* `leafEnd`: `isoField ε` as a map `dS² → ∂ℍ²₊` (`coe_leafEnd`). `leafOrd ε σ τ`: `σ ≠ τ` and
  `IsoFutLeafRel ε σ τ`, for the HS-structure of `HS²` without singular point.
* `leafOrd_iff`: `leafOrd ε σ τ` if and only if `leafEnd σ = leafEnd τ` and the time coordinate of `σ` is
  smaller than that of `τ`.
* `chart`: the homeomorphism `dS² ≃ₜ ∂ℍ²₊ × ℝ`, `σ ↦ (leafEnd σ, t)`, `t` the time coordinate in `]−1, 1[`
  rescaled to `ℝ`.
* `hypotheses`: `q = leafEnd` and `R = leafOrd ε` satisfy the hypotheses of
  `GX.LineFoliation.exists_homeomorph` on `q`, `R`, the fibres and the boxes, these indexed by `ℕ`. The
  remaining one, `∂ℍ²₊` pseudo-metrizable, follows from `GX.HS.bdPlusHomeomorph`, inside the proof.
* `annulus`: `GX.IsOpenAnnulus dS²`, from `GX.LineFoliation.isOpen_and_nonempty_annulus`.

## Hypothesis checklist

| roadmap | here |
|---|---|
| « `q` the end of the future `ε`-leaf (`isoField ε`, on `∂ℍ²₊`) » | ✓ `leafEnd` |
| « `R` the strict order of the leaf » | ✓ `leafOrd` |
| « `dS²` » | ✓ both `ε` in `hypotheses`; `annulus` uses `ε = 1` |

## SCOPE (disclosed)

* **(a)** The hypotheses are deduced from the global homeomorphism `chart` by
  `GX.LineFoliation.exists_homeomorph_iff`: this shows that they hold together, not how to verify them on a region.
* **(b)** That `dS²` is an open annulus was known (`GX.HS.deSitterHomeomorphAnnulus`).
* **(c)** That the future `ε`-half-leaf of `σ` converges to `isoField ε σ`, which is `leafEnd σ`, is
  `GX.LeafEndsRegular.tendsto_isoCurve_atTop`; it is not restated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `GX.iotaChart`,
`GX.dsLabel` (`GX.BBS.HSLabelPair`), `GX.IsOpenAnnulus` (`GX.BBS.HSThierryCases`).
-/

noncomputable section
open Set Filter Topology
namespace GX.LineFoliation.DS
local notation "𝕄" => Causal.Minkowski 2
variable {ε : ℝ}

/-- The end of the future `ε`-leaf: `isoField ε` as a map to `∂ℍ²₊`. -/
def leafEnd (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) : HS.piece 2 .bdPlus :=
  dsLabel (-ε) (neg_sq_eq_one hε) σ

theorem coe_leafEnd (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    (leafEnd hε σ : HS 2) = isoField ε σ :=
  (coe_isoField_eq_iota hε ⟨σ, mem_closedDS_of_mem_deSitter σ.2⟩).symm

/-- The strict order of the future `ε`-leaves of `dS²`. -/
def leafOrd (ε : ℝ) (σ τ : HS.piece 2 .deSitter) : Prop :=
  (SingularHSStructure.ofHSSurface (HS 2)).IsoFutLeafRel ε σ τ ∧ σ ≠ τ

theorem leafOrd_iff (hε : ε ^ 2 = 1) (σ τ : HS.piece 2 .deSitter) :
    leafOrd ε σ τ ↔ leafEnd hε σ = leafEnd hε τ ∧ ((σ : HS 2) : 𝕄).1 < ((τ : HS 2) : 𝕄).1 := by
  have key : ∀ s, leafOrd ε σ (isoCurvePt hε σ s) ↔ 0 < s := fun s => by
    have h0 : isoCurvePt hε σ 0 = σ := Subtype.ext (isoCurve_zero ε σ)
    have h1 := dsLe_isoCurve_iff hε σ.2 (s := 0) (s' := s)
    rw [isoCurve_zero] at h1
    unfold leafOrd
    rw [SingularHSStructure.isoFutLeafRel_ofHSSurface_hs2_iff hε]
    constructor
    · rintro ⟨⟨-, -, h⟩, hne⟩
      exact (h1.1 h).lt_of_ne fun e => hne (by rw [← e, h0])
    · intro h
      refine ⟨⟨σ.2, isoCurve_mem_isoLeaf ε σ s, h1.2 h.le⟩, fun e => h.ne ?_⟩
      refine isoCurve_injective hε σ.2 ?_
      rw [isoCurve_zero]; exact congrArg Subtype.val e
  have ht : ∀ s, ((σ : HS 2) : 𝕄).1 < ((isoCurvePt hε σ s : HS 2) : 𝕄).1 ↔ 0 < s := fun s => by
    have := (strictMono_isoCurveTime hε σ).lt_iff_lt (a := 0) (b := s)
    rw [isoCurveTime, isoCurve_zero] at this
    exact this
  by_cases hm : (τ : HS 2) ∈ isoLeaf ε σ
  · obtain ⟨s, hs⟩ := hm
    obtain rfl : isoCurvePt hε σ s = τ := Subtype.ext hs
    rw [key, ht]
    exact (and_iff_right (dsLabel_neg_isoCurvePt hε σ s).symm).symm
  · refine ⟨fun h => absurd
      ((SingularHSStructure.isoFutLeafRel_ofHSSurface_hs2_iff hε).1 h.1).2.1 hm,
      fun h => absurd ((mem_isoLeaf_iff_dsLabel hε σ τ).2 h.1.symm) hm⟩

/-- `dS² ≃ₜ ∂ℍ²₊ × ℝ`: the end of the leaf and the time `t ∈ ]−1, 1[`, rescaled. -/
def chart (hε : ε ^ 2 = 1) : HS.piece 2 .deSitter ≃ₜ HS.piece 2 .bdPlus × ℝ where
  toFun σ := (leafEnd hε σ, (orderIsoIooNegOneOne ℝ).symm
    ⟨((σ : HS 2) : 𝕄).1, abs_lt.1 (HS.mem_deSitter_iff.1 σ.2).1⟩)
  invFun p := ⟨(leafPtHS (-ε) (neg_sq_eq_one hε) p.1
    ⟨orderIsoIooNegOneOne ℝ p.2, Ioo_subset_Icc_self (Subtype.prop _)⟩ : HS.closedDS), by
      refine HS.mem_deSitter_iff.2 ⟨?_, norm_snd_of_mem_closedDS (Subtype.prop _)⟩
      exact abs_lt.2 (orderIsoIooNegOneOne ℝ p.2).2⟩
  left_inv σ := by
    refine Subtype.ext ?_
    have h := (iotaChart (-ε) (neg_sq_eq_one hε)).symm_apply_apply
      ⟨σ, mem_closedDS_of_mem_deSitter σ.2⟩
    refine Eq.trans ?_ (congrArg (Subtype.val : HS.closedDS → HS 2) h)
    simp only [OrderIso.apply_symm_apply]
    rfl
  right_inv p := by
    refine Prod.ext (iota_leafPtHS (neg_sq_eq_one hε) p.1 _) ?_
    exact (orderIsoIooNegOneOne ℝ).symm_apply_apply p.2
  continuous_toFun := (continuous_dsLabel (neg_sq_eq_one hε)).prodMk
    ((orderIsoIooNegOneOne ℝ).symm.continuous.comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp
      ((iotaChart (-ε) (neg_sq_eq_one hε)).symm.continuous.comp
        (continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp
          ((orderIsoIooNegOneOne ℝ).continuous.comp continuous_snd)) _)))) _

theorem hypotheses (hε : ε ^ 2 = 1) :
    IsFibreOrder (leafEnd hε) (leafOrd ε) ∧ IsOpenOrder (leafEnd hε) (leafOrd ε) ∧
    Continuous (leafEnd hε) ∧ Function.Surjective (leafEnd hε) ∧
    (∀ b, IsPreconnected (leafEnd hε ⁻¹' {b})) ∧
    ∃ β : ℕ → LineBox (leafEnd hε) (leafOrd ε), ∀ x, ∃ j, x ∈ (β j).chart.source := by
  haveI : TopologicalSpace.PseudoMetrizableSpace (HS.piece 2 .bdPlus) :=
    HS.bdPlusHomeomorph.isInducing.pseudoMetrizableSpace
  refine exists_homeomorph_iff.1 ⟨chart hε, fun _ => rfl, fun σ τ => ?_⟩
  rw [leafOrd_iff hε]
  exact and_congr_right fun _ => ((orderIsoIooNegOneOne ℝ).symm.lt_iff_lt (x := ⟨_, _⟩) (y := ⟨_, _⟩)).symm

theorem annulus : IsOpenAnnulus (HS.piece 2 .deSitter) := by
  obtain ⟨h1, h2, h3, h4, h5, β, h6⟩ := hypotheses (ε := 1) (one_pow 2)
  exact isOpen_and_nonempty_annulus (HS.isOpen_deSitter)
    (HS.bdPlusHomeomorph.trans circleToPenrose.symm) h1 h2 h3 h4 h5 β h6

end GX.LineFoliation.DS
