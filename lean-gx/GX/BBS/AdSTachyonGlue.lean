import GX.BBS.AdSBTZOtherComponent
import GX.BBS.KStructureGlue
import GX.BBS.KStructureFamilyGlue
import GX.BBS.AdSBTZQuotient

/-!
# The regular part of the tachyon spacetime (BBS § 3.7): the component `D` glued to a rapidity strip around `P₁` along the identity below `P₁` and `γ₀` above it, a regular Hausdorff singular κ-structure at `κ = −1` whose picture is « the closure of `D`, `P₁` glued to `P₂` by `γ₀` »; the same construction for `W` gives the regular part of `ℬ`

Target `T-bbs-ads-tachyon-regular` (`roadmap/roadmap.toml`, kind `research`, no ledger label of
its own; route `papers/bbs/NOTES-3+1.md` N29 § 2; DEC-213, DEC-214, DEC-275 (b), DEC-280 (a)).
Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1218–1227. No label is marked (the sentence is
part of the construction of the tachyon of § 3.7; the lines `c`, `c₊` are not built here: the space that
contains them is `GX.AdSTachyonSpace`, `GX.BBS.AdSTachyonSpace`).

> Let $D$ be the other component, containing the future of $c_+$ and the past of $c$. Consider
> the closure of $D$, and glue $P_1$ to $P_2$ by a hyperbolic isometry of $\uAdS_3$ fixing every
> point in $c$ and $c_+$. The resulting spacetime [...] contains two space-like singular lines,
> still denoted by $c$, $c_+$, and is locally modeled on $\AdS_3$ on the complement of these
> lines. (l.1218–1227)

## Main declarations

* **One construction** (DEC-214), `GX.AdSTachyonData`: an open set `Z` of `ũAdS₃`, a level `φ₁`,
  a half-width `δ`, two shifts `a`, `b` of the rapidity; `strip = E ∩ {φ₁ − δ < φ < φ₁ + δ}`,
  `overlap = strip ∖ P(φ₁)`, `j₂` the inclusion and `j₁ = γ^a` below `P(φ₁)`, `γ^b` above it
  (`GX.AdSTachyonData.shift`, `γ^c = adsBTZMap c`). **(i)** `j₁` and `j₂` are embeddings of the
  restrictions of `adsCoverStructure` (**`isIsoEmbedding_j₁`**, `isIsoEmbedding_j₂`), through the
  general `GX.adsCover_isIsoEmbedding_restrictOpens` (an open embedding reading locally as an
  element of `G₋₁`). **(ii)** `glued = SingularChartStructure.glue` on `Space = Gluing j₁ j₂`,
  regular (**`glued_sing`**), `ι₁`, `ι₂` isometric embeddings, `range ι₁ ∪ range ι₂ = univ`
  (**`glued_printed`**). **(iii)** Hausdorff (**`t2Space`**). **(iv)** the picture
  `GX.AdSTachyonData.picture : Z ∪ P(φ₁ + a) ∪ P(φ₁ + b) → Space` (`ι₁` on `Z`, `ι₂ ∘ γ^{-a}`,
  `ι₂ ∘ γ^{-b}` on the faces): continuous (`continuous_picture`), surjective
  (`surjective_picture`), a **quotient map** (**`isQuotientMap_picture`**), identifying exactly
  `p ∈ P(φ₁ + a)` with `γ^{b−a} p` (**`picture_eq_iff`**). The hypotheses of the data are
  instantiated twice, by `GX.adsTachyonD` and `GX.adsTachyonW`.
* **The tachyon, `Z = D`** (`GX.adsTachyonD`, `a = 0`, `b = ζ`, every `δ > 0`): `j₁` is the
  identity below `P₁` and `γ₀` above (`GX.adsTachyonD_j₁_lo`, `_hi`); the domain of the picture is
  `D ∪ P₁ ∪ P₂` (`GX.adsTachyonD_closed`), it is `ι₂` on `P₁` and `ι₂ ∘ γ₀⁻¹` on `P₂`
  (`GX.adsTachyonD_picture_P₁`, `_P₂`, `γ₀⁻¹ = adsBTZMap (−ζ)` on `E`), and it identifies exactly
  `p ∈ P₁` with `γ₀ p ∈ P₂` (`GX.adsTachyonD_picture_eq_iff`). All of it:
  **`GX.adsTachyon_printed`**.
* **`Z = W`** (`GX.adsTachyonW`, `a = ζ`, `b = 0`, `2δ ≤ ζ`): `γ₀` below `P₁`, the identity
  above; the same clauses, **`GX.adsTachyonW_printed`** (the regular part of `ℬ`; its comparison
  with `adsBTZ` is `GX.BBS.AdSBTZRegularPart`).
* **The bound `2δ ≤ ζ` for `W` is needed**: for `ζ < 2δ` the shift collides
  (`GX.adsTachyonShiftW_collide`), so `j₁` is not injective (N29 § 2 takes `0 < δ ≤ ζ`).
* **Instance** (`GX.adsTachyon_instance`, `φ₁ = 0`, `ζ = 1`, `δ = 1`): the point `p` of
  coordinates `((0, 0), 0)` lies on `P₁`, `γ₀ p ≠ p` lies on `P₂`, and the picture identifies them;
  the glued space is Hausdorff and regular. For `W`: `GX.adsTachyonW_instance` (`δ = 1/2`).

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| « the closure of `D` », `P₁ ~ P₂` (l.1222–1223) | ✓ DEC-280 (a): the pair gluing of `D` with a strip around `P₁`; the printed picture `D ∪ P₁ ∪ P₂ → T` is a quotient map identifying exactly `p ~ γ₀ p` |
| « a hyperbolic isometry fixing every point in `c` and `c₊` » | ✓ DEC-280 (a): the lift `adsBTZMap ζ` of `γ₀ = adsBTZGamma ζ` (N29 § 2) |
| `0 < δ ≤ ζ` (roadmap, D) | ⚠ weakened: every `δ > 0` |
| `0 < δ ≤ ζ` (roadmap, W) | ⚠ strengthened: `2δ ≤ ζ`, needed (`adsTachyonShiftW_collide`) |
| « locally modeled on `AdS₃` on the complement of these lines » | ✓ off the lines: `glued`, an `(G₋₁, X₋₁)`-structure, `sing = ∅` |
| `ζ` | ⚠ `ζ > 0`, as in `GX.BBS.AdSBTZOtherComponent` |

## SCOPE (disclosed)

* **(a) Not here**: the lines `c`, `c₊` (the space `GX.AdSTachyonSpace` of `GX.BBS.AdSTachyonSpace` contains them,
  and the complement of the lines in it is homeomorphic to `(GX.adsTachyonD φ₁ hζ hδ).Space`,
  `GX.adsTachyonSpaceRegularHomeo`; the cone charts along the lines are `GX.adsTachyon_lineChart`,
  `GX.BBS.AdSTachyonLine`, and the glued structure is carried to that space in `GX.BBS.AdSTachyonSingular`); a
  `Causality` on the glued space.
* **(b)** The faces of the picture are `P(φ₁ + a)`, `P(φ₁ + b)`; for `D` they are `P₁`, `P₂`
  (`adsTachyonD_closed`); the lines `c̃`, `c̃₊ ⊆ D̄` are not in the domain of the picture.
* **(c)** Everything is at the geodesic of record `c̃ = adsInstLift` (DEC-275 (b)). The data `c`, `c₊`, `P₁`, `P₂`, `W`,
  `D` of every space-like geodesic are carried to those of record by an isometry (`GX.adsGeneralData_printed`,
  `GX.BBS.AdSGeneralGeodesic`); the glued `W` is mapped to the space `ℬ` of the general data in
  `GX.AdSBTZData.regular_printed` (`GX.BBS.AdSGeneralBTZ`); the glued `D` with its lines, for the general data, is
  `GX.GeneralLine.Tachyon.Space` (`GX.BBS.AdSGeneralLine`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`IsOpenEmbedding.of_continuous_injective_isOpenMap`, `isQuotientMap_iff`, `t2_separation`; lean-causal's
`Causal.Gluing` through the strict `GX.BBS.KStructureGlue`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

open AdSCover

/-! ## 1. The lifts `γ^c` on `E` -/

/-- `γ^{-c} γ^c = id` on `E`. -/
theorem adsBTZMap_neg_cancel (c : ℝ) {w : AdSCover 2} (hw : w ∈ adsGeodDomain) :
    adsBTZMap (-c) (adsBTZMap c w) = w := by
  rw [adsBTZMap_add _ _ hw, neg_add_cancel, adsBTZMap_zero hw]

/-- `γ^c γ^{-c} = id` on `E`. -/
theorem adsBTZMap_cancel_neg (c : ℝ) {w : AdSCover 2} (hw : w ∈ adsGeodDomain) :
    adsBTZMap c (adsBTZMap (-c) w) = w := by
  rw [adsBTZMap_add _ _ hw, add_neg_cancel, adsBTZMap_zero hw]

/-- `γ^c` is injective on `E`. -/
theorem injOn_adsBTZMap (c : ℝ) : InjOn (adsBTZMap c) adsGeodDomain := fun v hv w hw h => by
  rw [← adsBTZMap_neg_cancel c hv, h, adsBTZMap_neg_cancel c hw]

/-- The image by `γ^c` of a subset of `E`. -/
theorem adsBTZMap_image_eq (c : ℝ) {V : Set (AdSCover 2)} (hV : V ⊆ adsGeodDomain) :
    adsBTZMap c '' V = adsGeodDomain ∩ adsBTZMap (-c) ⁻¹' V := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨adsBTZMap_mem c (hV hv), by rw [mem_preimage, adsBTZMap_neg_cancel c (hV hv)]; exact hv⟩
  · rintro ⟨hw, hv⟩
    exact ⟨_, hv, adsBTZMap_cancel_neg c hw⟩

/-- `γ^c` maps open subsets of `E` to open sets. -/
theorem isOpen_adsBTZMap_image (c : ℝ) {V : Set (AdSCover 2)} (hV : V ⊆ adsGeodDomain)
    (hVo : IsOpen V) : IsOpen (adsBTZMap c '' V) := by
  rw [adsBTZMap_image_eq c hV]
  exact isOpen_adsGeodDomain.inter (hVo.preimage (continuous_adsBTZMap _))

/-! ## 2. Rapidity bands -/

/-- **The band** `E ∩ {lo < φ < hi}` (`W = adsTachyonBand φ₁ (φ₁ + ζ)`). -/
def adsTachyonBand (lo hi : ℝ) : Set (AdSCover 2) :=
  {w | w ∈ adsGeodDomain ∧ adsRapidity w ∈ Ioo lo hi}

theorem isOpen_adsTachyonBand (lo hi : ℝ) : IsOpen (adsTachyonBand lo hi) :=
  continuousOn_adsRapidity.isOpen_inter_preimage isOpen_adsGeodDomain isOpen_Ioo

theorem adsTachyonBand_subset (lo hi : ℝ) : adsTachyonBand lo hi ⊆ adsGeodDomain := fun _ h => h.1

/-- `γ^c` shifts a band by `c`. -/
theorem adsBTZMap_mem_band (c : ℝ) {lo hi : ℝ} {w : AdSCover 2} (hw : w ∈ adsTachyonBand lo hi) :
    adsBTZMap c w ∈ adsTachyonBand (lo + c) (hi + c) := by
  refine ⟨adsBTZMap_mem c hw.1, ?_⟩
  rw [adsRapidity_adsBTZMap c hw.1]
  exact ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩

/-- A band of positive width is non-empty. -/
theorem adsTachyonBand_nonempty {lo hi : ℝ} (h : lo < hi) : (adsTachyonBand lo hi).Nonempty := by
  obtain ⟨hE, hr⟩ := adsBTZLift_mem_halfPlane ((lo + hi) / 2)
  exact ⟨_, hE, by rw [hr]; constructor <;> linarith⟩

/-! ## 3. Embeddings of restrictions of `ũAdS₃` -/

/-- **An open embedding between open sets of `ũAdS₃` which reads, near every point, as an element
of `G₋₁` is an embedding of the restricted structures.** -/
theorem adsCover_isIsoEmbedding_restrictOpens {U V : Opens (AdSCover 2)} [Nonempty U]
    {f : U → V} (hf : IsOpenEmbedding f)
    (hloc : ∀ u : U, ∃ g : kGroup (-1) 2, ∀ᶠ u' in 𝓝 u,
      adsCover (f u' : AdSCover 2) = g • adsCover (u' : AdSCover 2)) :
    (adsCoverStructure.restrictOpens U).IsIsoEmbedding (adsCoverStructure.restrictOpens V) f := by
  refine SingularChartStructure.isIsoEmbedding_of_forall hf (fun w => ?_) ?_
  · simp only [SingularChartStructure.restrictOpens_sing, adsCoverStructure_sing, preimage_empty,
      mem_empty_iff_false]
  rintro w - _ ⟨fb, hfb, hn, rfl⟩ hwb _ ⟨fe, hfe, hn', rfl⟩ hwe
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hwb hwe
  change (w : AdSCover 2) ∈ fb.source at hwb
  change (f w : AdSCover 2) ∈ fe.source at hwe
  have hf1 : fb ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact hfb
  have hf2 : fe ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact hfe
  obtain ⟨g₁, hg₁⟩ := hf1 _ hwb
  obtain ⟨g₂, hg₂⟩ := hf2 _ hwe
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] at hg₁ hg₂
  obtain ⟨g, hg⟩ := hloc w
  have e₁ : ∀ᶠ y : U in 𝓝 w, adsCover (y : AdSCover 2) = g₁ • fb y :=
    continuous_subtype_val.continuousAt.eventually hg₁
  have e₂ : ∀ᶠ y : U in 𝓝 w, adsCover (f y : AdSCover 2) = g₂ • fe (f y) :=
    (continuous_subtype_val.comp hf.continuous).continuousAt.eventually hg₂
  refine ⟨g₂⁻¹ * g * g₁, (e₁.and (e₂.and hg)).mono fun y ⟨h1, h2, h3⟩ => ?_⟩
  rw [OpenPartialHomeomorph.subtypeRestr_coe, OpenPartialHomeomorph.subtypeRestr_coe]
  change fe (f y : AdSCover 2) = (g₂⁻¹ * g * g₁) • fb (y : AdSCover 2)
  rw [mul_smul, mul_smul, ← h1, ← h3, h2, inv_smul_smul]

/-! ## 4. The data of the construction -/

/-- **The data of a tachyon-type gluing** (DEC-214, one construction for `D` and `W`): an open set
`Z` of `ũAdS₃`, the level `φ₁` of `P₁`, a half-width `δ`, a margin `ε`, the shifts `a` (below
`P₁`) and `b` (above it). `lo_mem`, `hi_mem`: the shifted half-strips lie in `Z`; `hab`: their
images are disjoint; `near_a`, `near_b`: near the face `P(φ₁ + a)` the set `Z` lies below it,
near `P(φ₁ + b)` above it. Instances: `GX.adsTachyonD`, `GX.adsTachyonW`. -/
structure AdSTachyonData where
  /-- the level of `P₁` -/
  φ₁ : ℝ
  /-- the half-width of the strip -/
  δ : ℝ
  /-- the margin around the faces -/
  ε : ℝ
  /-- the shift below `P₁` -/
  a : ℝ
  /-- the shift above `P₁` -/
  b : ℝ
  /-- the component -/
  Z : Opens (AdSCover 2)
  hε : 0 < ε
  hεδ : ε ≤ δ
  hεab : ε ≤ |b - a|
  hab : a ≤ b ∨ b + 2 * δ ≤ a
  lo_mem : ∀ w ∈ adsTachyonBand (φ₁ - δ) φ₁, adsBTZMap a w ∈ Z
  hi_mem : ∀ w ∈ adsTachyonBand φ₁ (φ₁ + δ), adsBTZMap b w ∈ Z
  near_a : ∀ w ∈ Z, w ∈ adsTachyonBand (φ₁ + a - ε) (φ₁ + a + ε) → adsRapidity w < φ₁ + a
  near_b : ∀ w ∈ Z, w ∈ adsTachyonBand (φ₁ + b - ε) (φ₁ + b + ε) → φ₁ + b < adsRapidity w

namespace AdSTachyonData

variable (d : AdSTachyonData)

theorem hδ : 0 < d.δ := d.hε.trans_le d.hεδ

/-- **The strip** `E ∩ {φ₁ − δ < φ < φ₁ + δ}`. -/
def strip : Opens (AdSCover 2) :=
  ⟨adsTachyonBand (d.φ₁ - d.δ) (d.φ₁ + d.δ), isOpen_adsTachyonBand _ _⟩

/-- **The overlap** `strip ∖ P₁ = Y⁻ ⊔ Y⁺`. -/
def overlap : Opens (AdSCover 2) :=
  ⟨adsTachyonBand (d.φ₁ - d.δ) d.φ₁ ∪ adsTachyonBand d.φ₁ (d.φ₁ + d.δ),
    (isOpen_adsTachyonBand _ _).union (isOpen_adsTachyonBand _ _)⟩

theorem overlap_le_strip : d.overlap ≤ d.strip := by
  rintro w (⟨hw, h1, h2⟩ | ⟨hw, h1, h2⟩)
  · exact ⟨hw, h1, by linarith [d.hδ]⟩
  · exact ⟨hw, by linarith [d.hδ], h2⟩

instance nonempty_overlap : Nonempty d.overlap :=
  let h := adsTachyonBand_nonempty (show d.φ₁ - d.δ < d.φ₁ by linarith [d.hδ])
  ⟨⟨h.some, Or.inl h.some_mem⟩⟩

instance nonempty_strip : Nonempty d.strip :=
  ⟨Set.inclusion d.overlap_le_strip (Classical.arbitrary d.overlap)⟩

/-- **The shift**: `γ^a` below `P₁`, `γ^b` above it. -/
def shift (w : AdSCover 2) : AdSCover 2 :=
  if adsRapidity w < d.φ₁ then adsBTZMap d.a w else adsBTZMap d.b w

theorem shift_lo {w : AdSCover 2} (hw : adsRapidity w < d.φ₁) : d.shift w = adsBTZMap d.a w :=
  if_pos hw

theorem shift_hi {w : AdSCover 2} (hw : d.φ₁ < adsRapidity w) : d.shift w = adsBTZMap d.b w :=
  if_neg (not_lt.2 hw.le)

theorem mem_overlap {w : AdSCover 2} : w ∈ d.overlap ↔
    w ∈ adsTachyonBand (d.φ₁ - d.δ) d.φ₁ ∨ w ∈ adsTachyonBand d.φ₁ (d.φ₁ + d.δ) := Iff.rfl

theorem shift_mem (w : d.overlap) : d.shift w ∈ d.Z := by
  rcases d.mem_overlap.1 w.2 with hw | hw
  · rw [d.shift_lo hw.2.2]; exact d.lo_mem _ hw
  · rw [d.shift_hi hw.2.1]; exact d.hi_mem _ hw

theorem continuousAt_shift {w : AdSCover 2} (hw : w ∈ d.overlap) : ContinuousAt d.shift w := by
  rcases d.mem_overlap.1 hw with hw | hw
  · exact (continuous_adsBTZMap d.a).continuousAt.congr (eventually_of_mem
      ((isOpen_adsTachyonBand _ _).mem_nhds hw) fun v hv => (d.shift_lo hv.2.2).symm)
  · exact (continuous_adsBTZMap d.b).continuousAt.congr (eventually_of_mem
      ((isOpen_adsTachyonBand _ _).mem_nhds hw) fun v hv => (d.shift_hi hv.2.1).symm)

instance nonempty_Z : Nonempty d.Z := ⟨⟨_, d.shift_mem (Classical.arbitrary d.overlap)⟩⟩

/-- **`j₁ : Y → Z`**, the shift. -/
def j₁ (w : d.overlap) : d.Z := ⟨d.shift w, d.shift_mem w⟩

/-- **`j₂ : Y → X`**, the inclusion. -/
def j₂ : d.overlap → d.strip := opensIncl d.overlap_le_strip

@[simp] theorem coe_j₁ (w : d.overlap) : (d.j₁ w : AdSCover 2) = d.shift w := rfl

@[simp] theorem coe_j₂ (w : d.overlap) : (d.j₂ w : AdSCover 2) = w := rfl

theorem continuous_j₁ : Continuous d.j₁ :=
  (continuous_iff_continuousAt.2 fun w =>
    (d.continuousAt_shift w.2).comp continuous_subtype_val.continuousAt).subtype_mk _

theorem injective_j₁ : Function.Injective d.j₁ := by
  intro v w h
  have h' : d.shift v = d.shift w := congrArg Subtype.val h
  apply Subtype.ext
  rcases d.mem_overlap.1 v.2 with hv | hv <;> rcases d.mem_overlap.1 w.2 with hw | hw
  · rw [d.shift_lo hv.2.2, d.shift_lo hw.2.2] at h'
    exact injOn_adsBTZMap _ hv.1 hw.1 h'
  · rw [d.shift_lo hv.2.2, d.shift_hi hw.2.1] at h'
    have := congrArg adsRapidity h'
    rw [adsRapidity_adsBTZMap _ hv.1, adsRapidity_adsBTZMap _ hw.1] at this
    exfalso
    rcases d.hab with hab | hab <;> linarith [hv.2.1, hv.2.2, hw.2.1, hw.2.2]
  · rw [d.shift_hi hv.2.1, d.shift_lo hw.2.2] at h'
    have := congrArg adsRapidity h'
    rw [adsRapidity_adsBTZMap _ hv.1, adsRapidity_adsBTZMap _ hw.1] at this
    exfalso
    rcases d.hab with hab | hab <;> linarith [hv.2.1, hv.2.2, hw.2.1, hw.2.2]
  · rw [d.shift_hi hv.2.1, d.shift_hi hw.2.1] at h'
    exact injOn_adsBTZMap _ hv.1 hw.1 h'

theorem isOpenMap_j₁ : IsOpenMap d.j₁ := by
  intro U hU
  have hU' : IsOpen ((↑) '' U : Set (AdSCover 2)) := d.overlap.isOpen.isOpenMap_subtype_val U hU
  set S : Set (AdSCover 2) :=
    adsBTZMap d.a '' ((↑) '' U ∩ adsTachyonBand (d.φ₁ - d.δ) d.φ₁) ∪
      adsBTZMap d.b '' ((↑) '' U ∩ adsTachyonBand d.φ₁ (d.φ₁ + d.δ)) with hS_def
  have hS : IsOpen S :=
    (isOpen_adsBTZMap_image _ (inter_subset_right.trans (adsTachyonBand_subset _ _))
      (hU'.inter (isOpen_adsTachyonBand _ _))).union
    (isOpen_adsBTZMap_image _ (inter_subset_right.trans (adsTachyonBand_subset _ _))
      (hU'.inter (isOpen_adsTachyonBand _ _)))
  have hEq : d.j₁ '' U = (↑) ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases d.mem_overlap.1 w.2 with h | h
      · exact Or.inl ⟨w, ⟨⟨w, hw, rfl⟩, h⟩, (d.shift_lo h.2.2).symm⟩
      · exact Or.inr ⟨w, ⟨⟨w, hw, rfl⟩, h⟩, (d.shift_hi h.2.1).symm⟩
    · rintro (⟨_, ⟨⟨w, hw, rfl⟩, h⟩, hz⟩ | ⟨_, ⟨⟨w, hw, rfl⟩, h⟩, hz⟩)
      · exact ⟨w, hw, Subtype.ext ((d.shift_lo h.2.2).trans hz)⟩
      · exact ⟨w, hw, Subtype.ext ((d.shift_hi h.2.1).trans hz)⟩
  rw [hEq]
  exact hS.preimage continuous_subtype_val

theorem isOpenEmbedding_j₁ : IsOpenEmbedding d.j₁ :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap d.continuous_j₁ d.injective_j₁ d.isOpenMap_j₁

/-- **(i) `j₁` is an embedding of the restricted structures.** -/
theorem isIsoEmbedding_j₁ :
    (adsCoverStructure.restrictOpens d.overlap).IsIsoEmbedding
      (adsCoverStructure.restrictOpens d.Z) d.j₁ := by
  refine adsCover_isIsoEmbedding_restrictOpens d.isOpenEmbedding_j₁ fun u => ?_
  rcases d.mem_overlap.1 u.2 with h | h
  · refine ⟨adsBTZGamma d.a, ?_⟩
    have hn : ∀ᶠ u' : d.overlap in 𝓝 u, (u' : AdSCover 2) ∈ adsTachyonBand (d.φ₁ - d.δ) d.φ₁ :=
      continuous_subtype_val.continuousAt.eventually ((isOpen_adsTachyonBand _ _).mem_nhds h)
    filter_upwards [hn] with u' hu'
    rw [coe_j₁, d.shift_lo hu'.2.2, (adsBTZMap_spec _ hu'.1).1]
  · refine ⟨adsBTZGamma d.b, ?_⟩
    have hn : ∀ᶠ u' : d.overlap in 𝓝 u, (u' : AdSCover 2) ∈ adsTachyonBand d.φ₁ (d.φ₁ + d.δ) :=
      continuous_subtype_val.continuousAt.eventually ((isOpen_adsTachyonBand _ _).mem_nhds h)
    filter_upwards [hn] with u' hu'
    rw [coe_j₁, d.shift_hi hu'.2.1, (adsBTZMap_spec _ hu'.1).1]

/-- **(i) `j₂` is an embedding of the restricted structures.** -/
theorem isIsoEmbedding_j₂ :
    (adsCoverStructure.restrictOpens d.overlap).IsIsoEmbedding
      (adsCoverStructure.restrictOpens d.strip) d.j₂ :=
  adsCoverStructure.isIsoEmbedding_opensIncl d.overlap_le_strip

/-- **The glued space** `Z ∪_Y X`. -/
abbrev Space : Type := Causal.Gluing d.j₁ d.j₂

/-- **(ii) The glued structure.** -/
def glued : SingularKStructure (-1) d.Space :=
  SingularChartStructure.glue d.isIsoEmbedding_j₁ d.isIsoEmbedding_j₂

/-- **(ii) The glued structure is regular.** -/
theorem glued_sing : d.glued.sing = ∅ := by
  simp [glued, SingularChartStructure.glue_sing]

/-- **(ii) `ι₁`, `ι₂` are isometric embeddings, the square commutes, and they cover.** -/
theorem glued_printed :
    d.glued.sing = ∅ ∧
    (adsCoverStructure.restrictOpens d.Z).IsIsometricEmbedding d.glued
        (Causal.Gluing.ι₁ d.j₁ d.j₂) ∧
      (adsCoverStructure.restrictOpens d.strip).IsIsometricEmbedding d.glued
        (Causal.Gluing.ι₂ d.j₁ d.j₂) ∧
      Causal.Gluing.ι₁ d.j₁ d.j₂ ∘ d.j₁ = Causal.Gluing.ι₂ d.j₁ d.j₂ ∘ d.j₂ ∧
      range (Causal.Gluing.ι₁ d.j₁ d.j₂) ∪ range (Causal.Gluing.ι₂ d.j₁ d.j₂) = univ := by
  obtain ⟨h1, h2, h3⟩ := SingularChartStructure.isIsometricEmbedding_glue d.isIsoEmbedding_j₁
    d.isIsoEmbedding_j₂
  exact ⟨d.glued_sing, h1, h2, h3, Causal.Gluing.range_ι₁_union_range_ι₂⟩

/-- **(iii) The glued space is Hausdorff.** -/
theorem t2Space : T2Space d.Space := by
  refine (SingularChartStructure.t2Space_glue_iff d.isIsoEmbedding_j₁ d.isIsoEmbedding_j₂).2
    ⟨inferInstance, inferInstance, ?_⟩
  rintro x y ⟨-, hy, hn⟩
  rw [d.isIsoEmbedding_j₂.isOpenEmbedding.isOpen_range.frontier_eq] at hy
  obtain ⟨hyE, hy1, hy2⟩ := y.2
  have hφ : adsRapidity (y : AdSCover 2) = d.φ₁ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hy.2 ⟨⟨y, Or.inl ⟨hyE, hy1, h⟩⟩, Subtype.ext rfl⟩
    · exact hy.2 ⟨⟨y, Or.inr ⟨hyE, h, hy2⟩⟩, Subtype.ext rfl⟩
  have hna : adsBTZMap d.a y ∉ d.Z := fun h => by
    have := d.near_a _ h ⟨adsBTZMap_mem _ hyE, by
      rw [adsRapidity_adsBTZMap _ hyE, hφ]; constructor <;> linarith [d.hε]⟩
    rw [adsRapidity_adsBTZMap _ hyE, hφ] at this
    linarith
  have hnb : adsBTZMap d.b y ∉ d.Z := fun h => by
    have := d.near_b _ h ⟨adsBTZMap_mem _ hyE, by
      rw [adsRapidity_adsBTZMap _ hyE, hφ]; constructor <;> linarith [d.hε]⟩
    rw [adsRapidity_adsBTZMap _ hyE, hφ] at this
    linarith
  obtain ⟨O₁, O₂, hO₁, hO₂, hx₁, hy₂, hd₁⟩ :=
    t2_separation (show (x : AdSCover 2) ≠ adsBTZMap d.a y from fun h => hna (by rw [← h]; exact x.2))
  obtain ⟨O₃, O₄, hO₃, hO₄, hx₃, hy₄, hd₂⟩ :=
    t2_separation (show (x : AdSCover 2) ≠ adsBTZMap d.b y from fun h => hnb (by rw [← h]; exact x.2))
  have hV : (Subtype.val : d.Z → AdSCover 2) ⁻¹' (O₁ ∩ O₃) ∈ 𝓝 x :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds ((hO₁.inter hO₃).mem_nhds ⟨hx₁, hx₃⟩)
  have hV' : (Subtype.val : d.strip → AdSCover 2) ⁻¹'
      (adsBTZMap d.a ⁻¹' O₂ ∩ adsBTZMap d.b ⁻¹' O₄) ∈ 𝓝 y :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (((hO₂.preimage (continuous_adsBTZMap _)).inter
        (hO₄.preimage (continuous_adsBTZMap _))).mem_nhds ⟨hy₂, hy₄⟩)
  obtain ⟨w, h1, h2⟩ := hn _ hV _ hV'
  have h1' : d.shift w ∈ O₁ ∩ O₃ := h1
  have h2' : (w : AdSCover 2) ∈ adsBTZMap d.a ⁻¹' O₂ ∩ adsBTZMap d.b ⁻¹' O₄ := h2
  rcases d.mem_overlap.1 w.2 with hw | hw
  · rw [d.shift_lo hw.2.2] at h1'
    exact Set.disjoint_left.1 hd₁ h1'.1 h2'.1
  · rw [d.shift_hi hw.2.1] at h1'
    exact Set.disjoint_left.1 hd₂ h1'.2 h2'.2

/-! ## 5. The printed picture -/

/-- The two faces `P(φ₁ + a) ∪ P(φ₁ + b)`. -/
def faces : Set (AdSCover 2) := adsBTZHalfPlane (d.φ₁ + d.a) ∪ adsBTZHalfPlane (d.φ₁ + d.b)

/-- **The domain of the picture** `Z ∪ P(φ₁ + a) ∪ P(φ₁ + b)` (for `D`: `D ∪ P₁ ∪ P₂`). -/
def closed : Set (AdSCover 2) := (d.Z : Set (AdSCover 2)) ∪ d.faces

theorem faces_subset : d.faces ⊆ adsGeodDomain := by
  rintro p (hp | hp) <;> exact hp.1

/-- A point of `E` moved to the level `φ₁` of `P₁`, as a point of the strip. -/
def toStrip {p : AdSCover 2} (hp : p ∈ adsGeodDomain) : d.strip :=
  ⟨adsBTZMap (d.φ₁ - adsRapidity p) p, by
    refine ⟨adsBTZMap_mem _ hp, ?_⟩
    rw [adsRapidity_adsBTZMap _ hp]
    constructor <;> linarith [d.hδ]⟩

open Classical in
/-- **The picture** `Φ : Z ∪ P(φ₁ + a) ∪ P(φ₁ + b) → Space`: `ι₁` on `Z`, `ι₂ ∘ γ^{φ₁ − φ}` on
the faces (`ι₂ ∘ γ^{−a}` on `P(φ₁ + a)`, `ι₂ ∘ γ^{−b}` on `P(φ₁ + b)`). -/
def picture (p : d.closed) : d.Space :=
  if h : (p : AdSCover 2) ∈ d.Z then Causal.Gluing.ι₁ d.j₁ d.j₂ ⟨p, h⟩
  else Causal.Gluing.ι₂ d.j₁ d.j₂ (d.toStrip (d.faces_subset (p.2.resolve_left h)))

theorem picture_Z (p : d.closed) (h : (p : AdSCover 2) ∈ d.Z) :
    d.picture p = Causal.Gluing.ι₁ d.j₁ d.j₂ ⟨p, h⟩ := dif_pos h

theorem picture_face (p : d.closed) (h : (p : AdSCover 2) ∉ d.Z) :
    d.picture p = Causal.Gluing.ι₂ d.j₁ d.j₂ (d.toStrip (d.faces_subset (p.2.resolve_left h))) :=
  dif_neg h

@[simp] theorem coe_toStrip {p : AdSCover 2} (hp : p ∈ adsGeodDomain) :
    (d.toStrip hp : AdSCover 2) = adsBTZMap (d.φ₁ - adsRapidity p) p := rfl

/-- The face `P(φ₁ + a)` misses `Z`. -/
theorem face_a_notMem {p : AdSCover 2} (hp : p ∈ adsBTZHalfPlane (d.φ₁ + d.a)) : p ∉ d.Z :=
  fun h => by
    have := d.near_a p h ⟨hp.1, by rw [hp.2]; constructor <;> linarith [d.hε]⟩
    rw [hp.2] at this
    exact lt_irrefl _ this

/-- The face `P(φ₁ + b)` misses `Z`. -/
theorem face_b_notMem {p : AdSCover 2} (hp : p ∈ adsBTZHalfPlane (d.φ₁ + d.b)) : p ∉ d.Z :=
  fun h => by
    have := d.near_b p h ⟨hp.1, by rw [hp.2]; constructor <;> linarith [d.hε]⟩
    rw [hp.2] at this
    exact lt_irrefl _ this

/-- The square read below `P₁`: `ι₁ (γ^a w) = ι₂ w`. -/
theorem ι₁_lo {w : AdSCover 2} (hw : w ∈ adsTachyonBand (d.φ₁ - d.δ) d.φ₁) :
    Causal.Gluing.ι₁ d.j₁ d.j₂ ⟨adsBTZMap d.a w, d.lo_mem w hw⟩ =
      Causal.Gluing.ι₂ d.j₁ d.j₂ ⟨w, d.overlap_le_strip (Or.inl hw)⟩ := by
  have := Causal.Gluing.ι₁_j₁ (j₁ := d.j₁) (j₂ := d.j₂) ⟨w, Or.inl hw⟩
  convert this using 2
  all_goals first | rfl | exact Subtype.ext (d.shift_lo hw.2.2).symm

/-- The square read above `P₁`: `ι₁ (γ^b w) = ι₂ w`. -/
theorem ι₁_hi {w : AdSCover 2} (hw : w ∈ adsTachyonBand d.φ₁ (d.φ₁ + d.δ)) :
    Causal.Gluing.ι₁ d.j₁ d.j₂ ⟨adsBTZMap d.b w, d.hi_mem w hw⟩ =
      Causal.Gluing.ι₂ d.j₁ d.j₂ ⟨w, d.overlap_le_strip (Or.inr hw)⟩ := by
  have := Causal.Gluing.ι₁_j₁ (j₁ := d.j₁) (j₂ := d.j₂) ⟨w, Or.inr hw⟩
  convert this using 2
  all_goals first | rfl | exact Subtype.ext (d.shift_hi hw.2.1).symm

/-- A point of the strip at or below `P₁` is the picture of its image by `γ^a`. -/
theorem ι₂_eq_picture_lo (t : d.strip) (ht : adsRapidity t ≤ d.φ₁) :
    ∃ h : adsBTZMap d.a t ∈ d.closed, Causal.Gluing.ι₂ d.j₁ d.j₂ t = d.picture ⟨_, h⟩ := by
  obtain ⟨htE, ht1, ht2⟩ := t.2
  rcases ht.lt_or_eq with ht | ht
  · have hw : (t : AdSCover 2) ∈ adsTachyonBand (d.φ₁ - d.δ) d.φ₁ := ⟨htE, ht1, ht⟩
    refine ⟨Or.inl (d.lo_mem _ hw), ?_⟩
    rw [d.picture_Z _ (d.lo_mem _ hw), d.ι₁_lo hw]
  · have hF : adsBTZMap d.a t ∈ adsBTZHalfPlane (d.φ₁ + d.a) :=
      ⟨adsBTZMap_mem _ htE, by rw [adsRapidity_adsBTZMap _ htE, ht]⟩
    refine ⟨Or.inr (Or.inl hF), ?_⟩
    rw [d.picture_face _ (d.face_a_notMem hF)]
    congr 1
    apply Subtype.ext
    rw [coe_toStrip, hF.2, show d.φ₁ - (d.φ₁ + d.a) = -d.a by ring, adsBTZMap_neg_cancel _ htE]

/-- A point of the strip at or above `P₁` is the picture of its image by `γ^b`. -/
theorem ι₂_eq_picture_hi (t : d.strip) (ht : d.φ₁ ≤ adsRapidity t) :
    ∃ h : adsBTZMap d.b t ∈ d.closed, Causal.Gluing.ι₂ d.j₁ d.j₂ t = d.picture ⟨_, h⟩ := by
  obtain ⟨htE, ht1, ht2⟩ := t.2
  rcases ht.lt_or_eq with ht | ht
  · have hw : (t : AdSCover 2) ∈ adsTachyonBand d.φ₁ (d.φ₁ + d.δ) := ⟨htE, ht, ht2⟩
    refine ⟨Or.inl (d.hi_mem _ hw), ?_⟩
    rw [d.picture_Z _ (d.hi_mem _ hw), d.ι₁_hi hw]
  · have hF : adsBTZMap d.b t ∈ adsBTZHalfPlane (d.φ₁ + d.b) :=
      ⟨adsBTZMap_mem _ htE, by rw [adsRapidity_adsBTZMap _ htE, ← ht]⟩
    refine ⟨Or.inr (Or.inr hF), ?_⟩
    rw [d.picture_face _ (d.face_b_notMem hF)]
    congr 1
    apply Subtype.ext
    rw [coe_toStrip, hF.2, show d.φ₁ - (d.φ₁ + d.b) = -d.b by ring, adsBTZMap_neg_cancel _ htE]

/-- Near the face `P(φ₁ + a)`, `γ^{−a}` lands in the strip. -/
theorem mem_strip_near_a {q : AdSCover 2}
    (hq : q ∈ adsTachyonBand (d.φ₁ + d.a - d.ε) (d.φ₁ + d.a + d.ε)) :
    adsBTZMap (-d.a) q ∈ d.strip := by
  have := adsBTZMap_mem_band (-d.a) hq
  exact ⟨this.1, by linarith [this.2.1, d.hεδ], by linarith [this.2.2, d.hεδ]⟩

/-- Near the face `P(φ₁ + b)`, `γ^{−b}` lands in the strip. -/
theorem mem_strip_near_b {q : AdSCover 2}
    (hq : q ∈ adsTachyonBand (d.φ₁ + d.b - d.ε) (d.φ₁ + d.b + d.ε)) :
    adsBTZMap (-d.b) q ∈ d.strip := by
  have := adsBTZMap_mem_band (-d.b) hq
  exact ⟨this.1, by linarith [this.2.1, d.hεδ], by linarith [this.2.2, d.hεδ]⟩

/-- **Near the face `P(φ₁ + a)` the picture is `ι₂ ∘ γ^{−a}`.** -/
theorem picture_near_a (q : d.closed)
    (hq : (q : AdSCover 2) ∈ adsTachyonBand (d.φ₁ + d.a - d.ε) (d.φ₁ + d.a + d.ε)) :
    d.picture q = Causal.Gluing.ι₂ d.j₁ d.j₂ ⟨_, d.mem_strip_near_a hq⟩ := by
  by_cases hZ : (q : AdSCover 2) ∈ d.Z
  · have hlt := d.near_a _ hZ hq
    have hv : adsBTZMap (-d.a) q ∈ adsTachyonBand (d.φ₁ - d.δ) d.φ₁ := by
      refine ⟨adsBTZMap_mem _ hq.1, ?_⟩
      rw [adsRapidity_adsBTZMap _ hq.1]
      constructor <;> linarith [hq.2.1, d.hεδ]
    rw [d.picture_Z _ hZ]
    have e : (⟨q, hZ⟩ : d.Z) = ⟨adsBTZMap d.a (adsBTZMap (-d.a) q), d.lo_mem _ hv⟩ :=
      Subtype.ext (adsBTZMap_cancel_neg _ hq.1).symm
    rw [e, d.ι₁_lo hv]
  · have hF : (q : AdSCover 2) ∈ adsBTZHalfPlane (d.φ₁ + d.a) := by
      rcases q.2.resolve_left hZ with hF | hF
      · exact hF
      · exfalso
        have h1 := hq.2.1
        have h2 := hq.2.2
        rw [hF.2] at h1 h2
        have : |d.b - d.a| < d.ε := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith [d.hεab]
    rw [d.picture_face _ hZ]
    congr 1
    apply Subtype.ext
    rw [coe_toStrip, hF.2, show d.φ₁ - (d.φ₁ + d.a) = -d.a by ring]

/-- **Near the face `P(φ₁ + b)` the picture is `ι₂ ∘ γ^{−b}`.** -/
theorem picture_near_b (q : d.closed)
    (hq : (q : AdSCover 2) ∈ adsTachyonBand (d.φ₁ + d.b - d.ε) (d.φ₁ + d.b + d.ε)) :
    d.picture q = Causal.Gluing.ι₂ d.j₁ d.j₂ ⟨_, d.mem_strip_near_b hq⟩ := by
  by_cases hZ : (q : AdSCover 2) ∈ d.Z
  · have hlt := d.near_b _ hZ hq
    have hv : adsBTZMap (-d.b) q ∈ adsTachyonBand d.φ₁ (d.φ₁ + d.δ) := by
      refine ⟨adsBTZMap_mem _ hq.1, ?_⟩
      rw [adsRapidity_adsBTZMap _ hq.1]
      constructor <;> linarith [hq.2.2, d.hεδ]
    rw [d.picture_Z _ hZ]
    have e : (⟨q, hZ⟩ : d.Z) = ⟨adsBTZMap d.b (adsBTZMap (-d.b) q), d.hi_mem _ hv⟩ :=
      Subtype.ext (adsBTZMap_cancel_neg _ hq.1).symm
    rw [e, d.ι₁_hi hv]
  · have hF : (q : AdSCover 2) ∈ adsBTZHalfPlane (d.φ₁ + d.b) := by
      rcases q.2.resolve_left hZ with hF | hF
      · exfalso
        have h1 := hq.2.1
        have h2 := hq.2.2
        rw [hF.2] at h1 h2
        have : |d.b - d.a| < d.ε := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith [d.hεab]
      · exact hF
    rw [d.picture_face _ hZ]
    congr 1
    apply Subtype.ext
    rw [coe_toStrip, hF.2, show d.φ₁ - (d.φ₁ + d.b) = -d.b by ring]

/-- Restriction to a neighbourhood: continuity at a point. -/
theorem continuousAt_of_restrict {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s : Set α} {x : α} (hs : s ∈ 𝓝 x) (h : Continuous (s.restrict f)) :
    ContinuousAt f x :=
  (continuousOn_iff_continuous_restrict.2 h).continuousAt hs

/-! ### The picture -/

/-- **(iv) The picture is continuous.** -/
theorem continuous_picture : Continuous d.picture := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hZ : (p : AdSCover 2) ∈ d.Z
  · refine continuousAt_of_restrict (s := (Subtype.val : d.closed → AdSCover 2) ⁻¹' d.Z)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (d.Z.isOpen.mem_nhds hZ)) ?_
    have : ((Subtype.val : d.closed → AdSCover 2) ⁻¹' d.Z).restrict d.picture =
        fun q => Causal.Gluing.ι₁ d.j₁ d.j₂ ⟨q.1.1, q.2⟩ :=
      funext fun q => d.picture_Z q.1 q.2
    rw [this]
    exact Causal.Gluing.continuous_ι₁.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  · rcases p.2.resolve_left hZ with hF | hF
    · have hpN : (p : AdSCover 2) ∈ adsTachyonBand (d.φ₁ + d.a - d.ε) (d.φ₁ + d.a + d.ε) :=
        ⟨hF.1, by rw [hF.2]; constructor <;> linarith [d.hε]⟩
      refine continuousAt_of_restrict (s := (Subtype.val : d.closed → AdSCover 2) ⁻¹'
          adsTachyonBand (d.φ₁ + d.a - d.ε) (d.φ₁ + d.a + d.ε))
        (continuous_subtype_val.continuousAt.preimage_mem_nhds
          ((isOpen_adsTachyonBand _ _).mem_nhds hpN)) ?_
      have : ((Subtype.val : d.closed → AdSCover 2) ⁻¹'
          adsTachyonBand (d.φ₁ + d.a - d.ε) (d.φ₁ + d.a + d.ε)).restrict d.picture =
          fun q => Causal.Gluing.ι₂ d.j₁ d.j₂ ⟨_, d.mem_strip_near_a q.2⟩ :=
        funext fun q => d.picture_near_a q.1 q.2
      rw [this]
      exact Causal.Gluing.continuous_ι₂.comp (((continuous_adsBTZMap _).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
    · have hpN : (p : AdSCover 2) ∈ adsTachyonBand (d.φ₁ + d.b - d.ε) (d.φ₁ + d.b + d.ε) :=
        ⟨hF.1, by rw [hF.2]; constructor <;> linarith [d.hε]⟩
      refine continuousAt_of_restrict (s := (Subtype.val : d.closed → AdSCover 2) ⁻¹'
          adsTachyonBand (d.φ₁ + d.b - d.ε) (d.φ₁ + d.b + d.ε))
        (continuous_subtype_val.continuousAt.preimage_mem_nhds
          ((isOpen_adsTachyonBand _ _).mem_nhds hpN)) ?_
      have : ((Subtype.val : d.closed → AdSCover 2) ⁻¹'
          adsTachyonBand (d.φ₁ + d.b - d.ε) (d.φ₁ + d.b + d.ε)).restrict d.picture =
          fun q => Causal.Gluing.ι₂ d.j₁ d.j₂ ⟨_, d.mem_strip_near_b q.2⟩ :=
        funext fun q => d.picture_near_b q.1 q.2
      rw [this]
      exact Causal.Gluing.continuous_ι₂.comp (((continuous_adsBTZMap _).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)

/-- **(iv) The picture is surjective.** -/
theorem surjective_picture : Function.Surjective d.picture := by
  intro z
  rcases Causal.Gluing.exists_ι z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨⟨x, Or.inl x.2⟩, d.picture_Z _ x.2⟩
  · rcases le_total (adsRapidity y) d.φ₁ with h | h
    · obtain ⟨hm, he⟩ := d.ι₂_eq_picture_lo y h
      exact ⟨_, he.symm⟩
    · obtain ⟨hm, he⟩ := d.ι₂_eq_picture_hi y h
      exact ⟨_, he.symm⟩

/-- **(iv) The picture identifies exactly `p ∈ P(φ₁ + a)` with `γ^{b−a} p ∈ P(φ₁ + b)`.** -/
theorem picture_eq_iff (x y : d.closed) :
    d.picture x = d.picture y ↔ x = y ∨ ∃ p ∈ adsBTZHalfPlane (d.φ₁ + d.a),
      ((x : AdSCover 2) = p ∧ (y : AdSCover 2) = adsBTZMap (d.b - d.a) p) ∨
      ((x : AdSCover 2) = adsBTZMap (d.b - d.a) p ∧ (y : AdSCover 2) = p) := by
  have i₁ := d.injective_j₁
  have i₂ : Function.Injective d.j₂ := d.isIsoEmbedding_j₂.isOpenEmbedding.injective
  have hoff : ∀ (p : d.closed) (h : (p : AdSCover 2) ∉ d.Z) (w : d.overlap),
      d.j₂ w ≠ d.toStrip (d.faces_subset (p.2.resolve_left h)) := by
    intro p h w hw
    have hE := d.faces_subset (p.2.resolve_left h)
    have := congrArg (fun z : d.strip => adsRapidity (z : AdSCover 2)) hw
    simp only [coe_j₂, coe_toStrip] at this
    rw [adsRapidity_adsBTZMap _ hE] at this
    rcases d.mem_overlap.1 w.2 with hw' | hw'
    · linarith [hw'.2.2]
    · linarith [hw'.2.1]
  constructor
  · intro h
    by_cases hx : (x : AdSCover 2) ∈ d.Z <;> by_cases hy : (y : AdSCover 2) ∈ d.Z
    · rw [d.picture_Z _ hx, d.picture_Z _ hy] at h
      have := congrArg Subtype.val (Causal.Gluing.injective_ι₁ i₁ i₂ h)
      exact Or.inl (Subtype.ext this)
    · rw [d.picture_Z _ hx, d.picture_face _ hy] at h
      obtain ⟨w, -, hw⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂).1 h
      exact absurd hw (hoff y hy w)
    · rw [d.picture_face _ hx, d.picture_Z _ hy] at h
      obtain ⟨w, -, hw⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂).1 h.symm
      exact absurd hw (hoff x hx w)
    · rw [d.picture_face _ hx, d.picture_face _ hy] at h
      have h' := congrArg Subtype.val (Causal.Gluing.injective_ι₂ i₁ i₂ h)
      simp only [coe_toStrip] at h'
      have hxE := d.faces_subset (x.2.resolve_left hx)
      have hyE := d.faces_subset (y.2.resolve_left hy)
      have hyx : (y : AdSCover 2) = adsBTZMap (adsRapidity y - adsRapidity x) x := by
        have := congrArg (adsBTZMap (-(d.φ₁ - adsRapidity y))) h'
        rw [adsBTZMap_neg_cancel _ hyE, adsBTZMap_add _ _ hxE] at this
        exact this.symm.trans (by congr 1; ring)
      rcases x.2.resolve_left hx with hxF | hxF <;> rcases y.2.resolve_left hy with hyF | hyF
      · left
        apply Subtype.ext
        rw [hyx, hxF.2, hyF.2, sub_self, adsBTZMap_zero hxE]
      · right
        refine ⟨x, hxF, Or.inl ⟨rfl, ?_⟩⟩
        rw [hyx, hxF.2, hyF.2]
        congr 1
        ring
      · right
        refine ⟨y, hyF, Or.inr ⟨?_, rfl⟩⟩
        rw [hyx, hxF.2, hyF.2, adsBTZMap_add _ _ hxE,
          show d.b - d.a + (d.φ₁ + d.a - (d.φ₁ + d.b)) = 0 by ring, adsBTZMap_zero hxE]
      · left
        apply Subtype.ext
        rw [hyx, hxF.2, hyF.2, sub_self, adsBTZMap_zero hxE]
  · have hcase : ∀ x y : d.closed, ∀ p ∈ adsBTZHalfPlane (d.φ₁ + d.a),
        (x : AdSCover 2) = p → (y : AdSCover 2) = adsBTZMap (d.b - d.a) p →
          d.picture x = d.picture y := by
      intro x y p hp hxp hyp
      have hpE := hp.1
      have hq : adsBTZMap (d.b - d.a) p ∈ adsBTZHalfPlane (d.φ₁ + d.b) :=
        ⟨adsBTZMap_mem _ hpE, by rw [adsRapidity_adsBTZMap _ hpE, hp.2]; ring⟩
      have hx : (x : AdSCover 2) ∉ d.Z := by rw [hxp]; exact d.face_a_notMem hp
      have hy : (y : AdSCover 2) ∉ d.Z := by rw [hyp]; exact d.face_b_notMem hq
      rw [d.picture_face _ hx, d.picture_face _ hy]
      congr 1
      apply Subtype.ext
      simp only [coe_toStrip]
      rw [hxp, hyp, adsRapidity_adsBTZMap _ hpE, adsBTZMap_add _ _ hpE]
      congr 1
      ring
    rintro (rfl | ⟨p, hp, ⟨hxp, hyp⟩ | ⟨hxp, hyp⟩⟩)
    · rfl
    · exact hcase x y p hp hxp hyp
    · exact (hcase y x p hp hyp hxp).symm

/-- **(iv) The picture is a quotient map.** -/
theorem isQuotientMap_picture : IsQuotientMap d.picture := by
  refine (isQuotientMap_iff _).2 ⟨isCoinducing_iff.2 fun U =>
    ⟨fun h => ?_, fun h => h.preimage d.continuous_picture⟩, d.surjective_picture⟩
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 h
  have key : ∀ (q : AdSCover 2) (hq : q ∈ d.closed), q ∈ O ↔ d.picture ⟨q, hq⟩ ∈ U := by
    intro q hq
    have := Set.ext_iff.1 hOU ⟨q, hq⟩
    exact this
  rw [Causal.Gluing.isOpen_iff]
  constructor
  · have hc : Continuous fun z : d.Z => (⟨z, Or.inl z.2⟩ : d.closed) :=
      continuous_subtype_val.subtype_mk _
    have : Causal.Gluing.ι₁ d.j₁ d.j₂ ⁻¹' U =
        (fun z : d.Z => (⟨z, Or.inl z.2⟩ : d.closed)) ⁻¹' (d.picture ⁻¹' U) := by
      ext z
      simp only [mem_preimage]
      rw [d.picture_Z ⟨z, Or.inl z.2⟩ z.2]
    rw [this]
    exact h.preimage hc
  · set A : Set (AdSCover 2) :=
      (adsBTZMap d.a ⁻¹' O ∪ adsTachyonBand d.φ₁ (d.φ₁ + d.δ)) ∩
        (adsBTZMap d.b ⁻¹' O ∪ adsTachyonBand (d.φ₁ - d.δ) d.φ₁) with hA
    have hAo : IsOpen A :=
      ((hO.preimage (continuous_adsBTZMap _)).union (isOpen_adsTachyonBand _ _)).inter
        ((hO.preimage (continuous_adsBTZMap _)).union (isOpen_adsTachyonBand _ _))
    have : Causal.Gluing.ι₂ d.j₁ d.j₂ ⁻¹' U = (Subtype.val : d.strip → AdSCover 2) ⁻¹' A := by
      ext t
      obtain ⟨htE, ht1, ht2⟩ := t.2
      simp only [mem_preimage]
      constructor
      · intro ht
        refine ⟨?_, ?_⟩
        · rcases le_or_gt (adsRapidity t) d.φ₁ with h | h
          · obtain ⟨hm, he⟩ := d.ι₂_eq_picture_lo t h
            exact Or.inl ((key _ hm).2 (he ▸ ht))
          · exact Or.inr ⟨htE, h, ht2⟩
        · rcases le_or_gt d.φ₁ (adsRapidity t) with h | h
          · obtain ⟨hm, he⟩ := d.ι₂_eq_picture_hi t h
            exact Or.inl ((key _ hm).2 (he ▸ ht))
          · exact Or.inr ⟨htE, ht1, h⟩
      · rintro ⟨h1, h2⟩
        rcases le_total (adsRapidity t) d.φ₁ with h | h
        · obtain ⟨hm, he⟩ := d.ι₂_eq_picture_lo t h
          rw [he]
          refine (key _ hm).1 (h1.resolve_right fun h' => ?_)
          linarith [h'.2.1]
        · obtain ⟨hm, he⟩ := d.ι₂_eq_picture_hi t h
          rw [he]
          refine (key _ hm).1 (h2.resolve_right fun h' => ?_)
          linarith [h'.2.2]
    rw [this]
    exact hAo.preimage continuous_subtype_val

end AdSTachyonData

/-! ## 6. The tachyon: `Z = D` -/

/-- **The tachyon data** (`Z = D = adsBTZOther φ₁ ζ`, identity below `P₁`, `γ₀` above, every
`δ > 0`, margin `min δ ζ`). -/
def adsTachyonD (φ₁ : ℝ) {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ) : AdSTachyonData where
  φ₁ := φ₁
  δ := δ
  ε := min δ ζ
  a := 0
  b := ζ
  Z := ⟨adsBTZOther φ₁ ζ, isOpen_adsBTZOther φ₁ hζ⟩
  hε := lt_min hδ hζ
  hεδ := min_le_left _ _
  hεab := by rw [sub_zero, abs_of_pos hζ]; exact min_le_right _ _
  hab := Or.inl hζ.le
  lo_mem := fun w hw => by
    show adsBTZMap 0 w ∈ adsBTZOther φ₁ ζ
    rw [adsBTZMap_zero hw.1]
    exact ((adsBTZOther_inter_domain φ₁ hζ).symm.subset ⟨hw.1, Or.inl hw.2.2⟩).1
  hi_mem := fun w hw =>
    ((adsBTZOther_inter_domain φ₁ hζ).symm.subset ⟨adsBTZMap_mem _ hw.1,
      Or.inr (by rw [adsRapidity_adsBTZMap _ hw.1]; linarith [hw.2.1])⟩).1
  near_a := fun w hw hb => by
    rcases ((adsBTZOther_inter_domain φ₁ hζ).subset ⟨hw, hb.1⟩).2 with h | h
    · linarith
    · linarith [hb.2.2, min_le_right δ ζ]
  near_b := fun w hw hb => by
    rcases ((adsBTZOther_inter_domain φ₁ hζ).subset ⟨hw, hb.1⟩).2 with h | h
    · linarith [hb.2.1, min_le_right δ ζ]
    · exact h

section D

variable (φ₁ : ℝ) {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ)

/-- **(i) `j₁` is the identity below `P₁`.** -/
theorem adsTachyonD_j₁_lo (w : (adsTachyonD φ₁ hζ hδ).overlap) (hw : adsRapidity w < φ₁) :
    ((adsTachyonD φ₁ hζ hδ).j₁ w : AdSCover 2) = w :=
  ((adsTachyonD φ₁ hζ hδ).shift_lo hw).trans
    (adsBTZMap_zero ((adsTachyonD φ₁ hζ hδ).overlap_le_strip w.2).1)

/-- **(i) `j₁` is `γ₀` above `P₁`.** -/
theorem adsTachyonD_j₁_hi (w : (adsTachyonD φ₁ hζ hδ).overlap) (hw : φ₁ < adsRapidity w) :
    ((adsTachyonD φ₁ hζ hδ).j₁ w : AdSCover 2) = adsBTZMap ζ w :=
  (adsTachyonD φ₁ hζ hδ).shift_hi hw

/-- **(iv) The domain of the picture is `D ∪ P₁ ∪ P₂`.** -/
theorem adsTachyonD_closed :
    (adsTachyonD φ₁ hζ hδ).closed =
      adsBTZOther φ₁ ζ ∪ adsBTZHalfPlane φ₁ ∪ adsBTZHalfPlane (φ₁ + ζ) := by
  show adsBTZOther φ₁ ζ ∪ (adsBTZHalfPlane (φ₁ + 0) ∪ adsBTZHalfPlane (φ₁ + ζ)) = _
  rw [add_zero, union_assoc]

/-- **(iv) The picture is `ι₂` on `P₁`.** -/
theorem adsTachyonD_picture_P₁ (p : (adsTachyonD φ₁ hζ hδ).closed)
    (hp : (p : AdSCover 2) ∈ adsBTZHalfPlane φ₁) :
    ∃ h, (adsTachyonD φ₁ hζ hδ).picture p = Causal.Gluing.ι₂ _ _ ⟨(p : AdSCover 2), h⟩ := by
  have e1 : (adsTachyonD φ₁ hζ hδ).φ₁ = φ₁ := rfl
  have e2 : (adsTachyonD φ₁ hζ hδ).a = 0 := rfl
  have hN : (p : AdSCover 2) ∈ adsTachyonBand ((adsTachyonD φ₁ hζ hδ).φ₁ + (adsTachyonD φ₁ hζ hδ).a - (adsTachyonD φ₁ hζ hδ).ε) ((adsTachyonD φ₁ hζ hδ).φ₁ + (adsTachyonD φ₁ hζ hδ).a + (adsTachyonD φ₁ hζ hδ).ε) :=
    ⟨hp.1, by rw [hp.2, e1, e2]; constructor <;> linarith [(adsTachyonD φ₁ hζ hδ).hε]⟩
  have hx : adsBTZMap (-(adsTachyonD φ₁ hζ hδ).a) p = p := by rw [e2, neg_zero]; exact adsBTZMap_zero hp.1
  have hm := (adsTachyonD φ₁ hζ hδ).mem_strip_near_a hN
  rw [hx] at hm
  refine ⟨hm, ?_⟩
  rw [(adsTachyonD φ₁ hζ hδ).picture_near_a p hN]
  congr 1
  exact Subtype.ext hx

/-- **(iv) The picture is `ι₂ ∘ γ₀⁻¹` on `P₂`.** -/
theorem adsTachyonD_picture_P₂ (p : (adsTachyonD φ₁ hζ hδ).closed)
    (hp : (p : AdSCover 2) ∈ adsBTZHalfPlane (φ₁ + ζ)) :
    ∃ h, (adsTachyonD φ₁ hζ hδ).picture p =
      Causal.Gluing.ι₂ _ _ ⟨adsBTZMap (-ζ) (p : AdSCover 2), h⟩ := by
  have e1 : (adsTachyonD φ₁ hζ hδ).φ₁ = φ₁ := rfl
  have e2 : (adsTachyonD φ₁ hζ hδ).b = ζ := rfl
  have hN : (p : AdSCover 2) ∈ adsTachyonBand ((adsTachyonD φ₁ hζ hδ).φ₁ + (adsTachyonD φ₁ hζ hδ).b - (adsTachyonD φ₁ hζ hδ).ε) ((adsTachyonD φ₁ hζ hδ).φ₁ + (adsTachyonD φ₁ hζ hδ).b + (adsTachyonD φ₁ hζ hδ).ε) :=
    ⟨hp.1, by rw [hp.2, e1, e2]; constructor <;> linarith [(adsTachyonD φ₁ hζ hδ).hε]⟩
  exact ⟨(adsTachyonD φ₁ hζ hδ).mem_strip_near_b hN, (adsTachyonD φ₁ hζ hδ).picture_near_b p hN⟩

/-- **(iv) The picture identifies exactly `p ∈ P₁` with `γ₀ p ∈ P₂`.** -/
theorem adsTachyonD_picture_eq_iff (x y : (adsTachyonD φ₁ hζ hδ).closed) :
    (adsTachyonD φ₁ hζ hδ).picture x = (adsTachyonD φ₁ hζ hδ).picture y ↔ x = y ∨
      ∃ p ∈ adsBTZHalfPlane φ₁,
        ((x : AdSCover 2) = p ∧ (y : AdSCover 2) = adsBTZMap ζ p) ∨
        ((x : AdSCover 2) = adsBTZMap ζ p ∧ (y : AdSCover 2) = p) := by
  have e1 : (adsTachyonD φ₁ hζ hδ).φ₁ = φ₁ := rfl
  have e2 : (adsTachyonD φ₁ hζ hδ).a = 0 := rfl
  have e3 : (adsTachyonD φ₁ hζ hδ).b = ζ := rfl
  have := (adsTachyonD φ₁ hζ hδ).picture_eq_iff x y
  rw [e1, e2, e3, add_zero, sub_zero] at this
  exact this

end D

/-- **BBS § 3.7, l.1218–1227, the regular part of the tachyon spacetime** (DEC-280 (a)), at the
geodesic of record, `ζ > 0`, every `δ > 0`: `j₁` (identity below `P₁`, `γ₀` above) and `j₂`
(inclusion) are embeddings of the restrictions of `ũAdS₃`; the glued structure on
`T = Gluing j₁ j₂` is regular, `ι₁`, `ι₂` are isometric embeddings covering `T`; `T` is
Hausdorff; the picture `D ∪ P₁ ∪ P₂ → T` (`ι₁` on `D`, `ι₂` on `P₁`, `ι₂ ∘ γ₀⁻¹` on `P₂`) is a
continuous surjective quotient map identifying exactly `p ∈ P₁` with `γ₀ p`. -/
theorem adsTachyon_printed (φ₁ : ℝ) {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ) :
    let d := adsTachyonD φ₁ hζ hδ
    (∀ w : d.overlap, adsRapidity w < φ₁ → (d.j₁ w : AdSCover 2) = w) ∧
    (∀ w : d.overlap, φ₁ < adsRapidity w → (d.j₁ w : AdSCover 2) = adsBTZMap ζ w) ∧
    (adsCoverStructure.restrictOpens d.overlap).IsIsoEmbedding
      (adsCoverStructure.restrictOpens d.Z) d.j₁ ∧
    (adsCoverStructure.restrictOpens d.overlap).IsIsoEmbedding
      (adsCoverStructure.restrictOpens d.strip) d.j₂ ∧
    d.glued.sing = ∅ ∧
    (adsCoverStructure.restrictOpens d.Z).IsIsometricEmbedding d.glued
        (Causal.Gluing.ι₁ d.j₁ d.j₂) ∧
    (adsCoverStructure.restrictOpens d.strip).IsIsometricEmbedding d.glued
        (Causal.Gluing.ι₂ d.j₁ d.j₂) ∧
    range (Causal.Gluing.ι₁ d.j₁ d.j₂) ∪ range (Causal.Gluing.ι₂ d.j₁ d.j₂) = univ ∧
    T2Space d.Space ∧
    d.closed = adsBTZOther φ₁ ζ ∪ adsBTZHalfPlane φ₁ ∪ adsBTZHalfPlane (φ₁ + ζ) ∧
    Continuous d.picture ∧ Function.Surjective d.picture ∧ IsQuotientMap d.picture ∧
    (∀ x y : d.closed, d.picture x = d.picture y ↔ x = y ∨
      ∃ p ∈ adsBTZHalfPlane φ₁,
        ((x : AdSCover 2) = p ∧ (y : AdSCover 2) = adsBTZMap ζ p) ∨
        ((x : AdSCover 2) = adsBTZMap ζ p ∧ (y : AdSCover 2) = p)) := by
  intro d
  obtain ⟨hs, h1, h2, -, hr⟩ := d.glued_printed
  exact ⟨adsTachyonD_j₁_lo φ₁ hζ hδ, adsTachyonD_j₁_hi φ₁ hζ hδ, d.isIsoEmbedding_j₁,
    d.isIsoEmbedding_j₂, hs, h1, h2, hr, d.t2Space, adsTachyonD_closed φ₁ hζ hδ,
    d.continuous_picture, d.surjective_picture, d.isQuotientMap_picture,
    adsTachyonD_picture_eq_iff φ₁ hζ hδ⟩

/-! ## 7. The same construction for `W`: the regular part of `ℬ` -/

/-- **The `W` data** (`Z = W = adsBTZW φ₁ ζ`, `γ₀` below `P₁`, identity above, `2δ ≤ ζ`, margin
`δ`). -/
def adsTachyonW (φ₁ : ℝ) {ζ δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ ζ) : AdSTachyonData where
  φ₁ := φ₁
  δ := δ
  ε := δ
  a := ζ
  b := 0
  Z := ⟨adsBTZW φ₁ ζ, isOpen_adsBTZW φ₁ ζ⟩
  hε := hδ
  hεδ := le_rfl
  hεab := by rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith
  hab := Or.inr (by linarith)
  lo_mem := fun w hw => ⟨adsBTZMap_mem _ hw.1, by
    rw [adsRapidity_adsBTZMap _ hw.1]; constructor <;> linarith [hw.2.1, hw.2.2]⟩
  hi_mem := fun w hw => by
    show adsBTZMap 0 w ∈ adsBTZW φ₁ ζ
    rw [adsBTZMap_zero hw.1]
    exact ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩
  near_a := fun _ hw _ => hw.2.2
  near_b := fun _ hw _ => by linarith [hw.2.1]

/-- Two ways of writing the pairs `{p, γ₀ p}`: through `P(φ + ζ)` and `γ^{−ζ}`, or through
`P(φ)` and `γ^ζ`. -/
theorem exists_halfPlane_shift_iff (φ ζ : ℝ) (x y : AdSCover 2) :
    (∃ p ∈ adsBTZHalfPlane (φ + ζ), (x = p ∧ y = adsBTZMap (-ζ) p) ∨
        (x = adsBTZMap (-ζ) p ∧ y = p)) ↔
      ∃ q ∈ adsBTZHalfPlane φ, (x = q ∧ y = adsBTZMap ζ q) ∨ (x = adsBTZMap ζ q ∧ y = q) := by
  constructor
  · rintro ⟨p, hp, h⟩
    have hq : adsBTZMap (-ζ) p ∈ adsBTZHalfPlane φ :=
      ⟨adsBTZMap_mem _ hp.1, by rw [adsRapidity_adsBTZMap _ hp.1, hp.2]; ring⟩
    have e : adsBTZMap ζ (adsBTZMap (-ζ) p) = p := adsBTZMap_cancel_neg _ hp.1
    refine ⟨_, hq, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨e.symm, rfl⟩
    · exact Or.inl ⟨rfl, e.symm⟩
  · rintro ⟨q, hq, h⟩
    have hp : adsBTZMap ζ q ∈ adsBTZHalfPlane (φ + ζ) :=
      ⟨adsBTZMap_mem _ hq.1, by rw [adsRapidity_adsBTZMap _ hq.1, hq.2]⟩
    have e : adsBTZMap (-ζ) (adsBTZMap ζ q) = q := adsBTZMap_neg_cancel _ hq.1
    refine ⟨_, hp, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨e.symm, rfl⟩
    · exact Or.inl ⟨rfl, e.symm⟩

section W

variable (φ₁ : ℝ) {ζ δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ ζ)

/-- **`j₁` is `γ₀` below `P₁`.** -/
theorem adsTachyonW_j₁_lo (w : (adsTachyonW φ₁ hδ h2δ).overlap) (hw : adsRapidity w < φ₁) :
    ((adsTachyonW φ₁ hδ h2δ).j₁ w : AdSCover 2) = adsBTZMap ζ w :=
  (adsTachyonW φ₁ hδ h2δ).shift_lo hw

/-- **`j₁` is the identity above `P₁`.** -/
theorem adsTachyonW_j₁_hi (w : (adsTachyonW φ₁ hδ h2δ).overlap) (hw : φ₁ < adsRapidity w) :
    ((adsTachyonW φ₁ hδ h2δ).j₁ w : AdSCover 2) = w :=
  ((adsTachyonW φ₁ hδ h2δ).shift_hi hw).trans
    (adsBTZMap_zero ((adsTachyonW φ₁ hδ h2δ).overlap_le_strip w.2).1)

/-- The domain of the picture is `W ∪ P₂ ∪ P₁`. -/
theorem adsTachyonW_closed :
    (adsTachyonW φ₁ hδ h2δ).closed =
      adsBTZW φ₁ ζ ∪ adsBTZHalfPlane (φ₁ + ζ) ∪ adsBTZHalfPlane φ₁ := by
  show adsBTZW φ₁ ζ ∪ (adsBTZHalfPlane (φ₁ + ζ) ∪ adsBTZHalfPlane (φ₁ + 0)) = _
  rw [add_zero, union_assoc]

/-- The picture identifies exactly `p ∈ P₁` with `γ₀ p ∈ P₂`. -/
theorem adsTachyonW_picture_eq_iff (x y : (adsTachyonW φ₁ hδ h2δ).closed) :
    (adsTachyonW φ₁ hδ h2δ).picture x = (adsTachyonW φ₁ hδ h2δ).picture y ↔ x = y ∨
      ∃ p ∈ adsBTZHalfPlane φ₁,
        ((x : AdSCover 2) = p ∧ (y : AdSCover 2) = adsBTZMap ζ p) ∨
        ((x : AdSCover 2) = adsBTZMap ζ p ∧ (y : AdSCover 2) = p) := by
  have e1 : (adsTachyonW φ₁ hδ h2δ).φ₁ = φ₁ := rfl
  have e2 : (adsTachyonW φ₁ hδ h2δ).a = ζ := rfl
  have e3 : (adsTachyonW φ₁ hδ h2δ).b = 0 := rfl
  have := (adsTachyonW φ₁ hδ h2δ).picture_eq_iff x y
  rw [e1, e2, e3, zero_sub, exists_halfPlane_shift_iff] at this
  exact this

end W

/-- **The construction for `W`** (`γ₀` below `P₁`, identity above, `2δ ≤ ζ`): the same clauses;
the picture `W ∪ P₂ ∪ P₁ → T` identifies exactly `p ∈ P₁` with `γ₀ p ∈ P₂`. -/
theorem adsTachyonW_printed (φ₁ : ℝ) {ζ δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ ζ) :
    let d := adsTachyonW φ₁ hδ h2δ
    (∀ w : d.overlap, adsRapidity w < φ₁ → (d.j₁ w : AdSCover 2) = adsBTZMap ζ w) ∧
    (∀ w : d.overlap, φ₁ < adsRapidity w → (d.j₁ w : AdSCover 2) = w) ∧
    (adsCoverStructure.restrictOpens d.overlap).IsIsoEmbedding
      (adsCoverStructure.restrictOpens d.Z) d.j₁ ∧
    (adsCoverStructure.restrictOpens d.overlap).IsIsoEmbedding
      (adsCoverStructure.restrictOpens d.strip) d.j₂ ∧
    d.glued.sing = ∅ ∧
    (adsCoverStructure.restrictOpens d.Z).IsIsometricEmbedding d.glued
        (Causal.Gluing.ι₁ d.j₁ d.j₂) ∧
    (adsCoverStructure.restrictOpens d.strip).IsIsometricEmbedding d.glued
        (Causal.Gluing.ι₂ d.j₁ d.j₂) ∧
    range (Causal.Gluing.ι₁ d.j₁ d.j₂) ∪ range (Causal.Gluing.ι₂ d.j₁ d.j₂) = univ ∧
    T2Space d.Space ∧
    d.closed = adsBTZW φ₁ ζ ∪ adsBTZHalfPlane (φ₁ + ζ) ∪ adsBTZHalfPlane φ₁ ∧
    Continuous d.picture ∧ Function.Surjective d.picture ∧ IsQuotientMap d.picture ∧
    (∀ x y : d.closed, d.picture x = d.picture y ↔ x = y ∨
      ∃ p ∈ adsBTZHalfPlane φ₁,
        ((x : AdSCover 2) = p ∧ (y : AdSCover 2) = adsBTZMap ζ p) ∨
        ((x : AdSCover 2) = adsBTZMap ζ p ∧ (y : AdSCover 2) = p)) := by
  intro d
  obtain ⟨hs, h1, h2, -, hr⟩ := d.glued_printed
  exact ⟨adsTachyonW_j₁_lo φ₁ hδ h2δ, adsTachyonW_j₁_hi φ₁ hδ h2δ, d.isIsoEmbedding_j₁,
    d.isIsoEmbedding_j₂, hs, h1, h2, hr, d.t2Space, adsTachyonW_closed φ₁ hδ h2δ,
    d.continuous_picture, d.surjective_picture, d.isQuotientMap_picture,
    adsTachyonW_picture_eq_iff φ₁ hδ h2δ⟩

/-- The point of coordinates `((0, 0), φ)` has `x₀ = 0` and `y₁ = 0`. -/
theorem adsBTZLift_zero_coord (φ : ℝ) :
    (adsCoverMap (adsBTZLift ((0, 0), φ))).1 = 0 ∧ (adsBTZLift ((0, 0), φ)).space 0 = 0 := by
  have h := (adsBTZLift_spec (p := ((0, 0), φ)) (by simp [adsBTZStrip])).2
  exact ⟨congrArg (fun q => q.1.1) h, congrArg (fun q => q.1.2) h⟩

/-- **For `W` the bound `2δ ≤ ζ` is needed**: for `ζ < 2δ` the point of rapidity `φ₁ + ζ/2 − ζ`
below `P₁` and the point of rapidity `φ₁ + ζ/2` above it (same `x₀`, `y₁`) have the same image
under « `γ₀` below `P₁`, the identity above », so that map is not injective on the overlap. -/
theorem adsTachyonShiftW_collide (φ₁ : ℝ) {ζ δ : ℝ} (hζ : 0 < ζ) (h : ζ < 2 * δ) :
    ∃ w ∈ adsTachyonBand (φ₁ - δ) φ₁, ∃ w' ∈ adsTachyonBand φ₁ (φ₁ + δ),
      w ≠ w' ∧ adsBTZMap ζ w = w' := by
  obtain ⟨hE₁, hr₁⟩ := adsBTZLift_mem_halfPlane (φ₁ + ζ / 2 - ζ)
  obtain ⟨hE₂, hr₂⟩ := adsBTZLift_mem_halfPlane (φ₁ + ζ / 2)
  refine ⟨_, ⟨hE₁, by rw [hr₁]; constructor <;> linarith⟩, _,
    ⟨hE₂, by rw [hr₂]; constructor <;> linarith⟩, fun h => ?_, ?_⟩
  · have := congrArg adsRapidity h
    rw [hr₁, hr₂] at this
    linarith
  · obtain ⟨a₁, b₁⟩ := adsBTZLift_zero_coord (φ₁ + ζ / 2 - ζ)
    obtain ⟨a₂, b₂⟩ := adsBTZLift_zero_coord (φ₁ + ζ / 2)
    refine eq_of_mem_adsGeodDomain (adsBTZMap_mem _ hE₁) hE₂ ?_ ?_ ?_
    · rw [adsCoverMap_fst_adsBTZMap _ hE₁, a₁, a₂]
    · rw [space_zero_adsBTZMap, b₁, b₂]
    · rw [adsRapidity_adsBTZMap _ hE₁, hr₁, hr₂]
      ring

/-! ## 8. Instance -/

/-- **Instance** (`φ₁ = 0`, `ζ = 1`, `δ = 1`): the glued space is Hausdorff and regular; the point
`p = ((0, 0), 0)` lies on `P₁`, `γ₀ p ≠ p` lies on `P₂`, and the picture identifies them. -/
theorem adsTachyon_instance :
    let d := adsTachyonD 0 one_pos one_pos
    T2Space d.Space ∧ d.glued.sing = ∅ ∧
    ∃ (x y : d.closed), (x : AdSCover 2) = adsBTZLift ((0, 0), 0) ∧
      (x : AdSCover 2) ∈ adsBTZHalfPlane 0 ∧ (y : AdSCover 2) = adsBTZMap 1 x ∧
      (y : AdSCover 2) ∈ adsBTZHalfPlane 1 ∧ x ≠ y ∧ d.picture x = d.picture y := by
  intro d
  obtain ⟨hE, hr⟩ := adsBTZLift_mem_halfPlane 0
  have hx : adsBTZLift ((0, 0), 0) ∈ adsBTZHalfPlane 0 := ⟨hE, hr⟩
  have hy : adsBTZMap 1 (adsBTZLift ((0, 0), 0)) ∈ adsBTZHalfPlane 1 :=
    ⟨adsBTZMap_mem _ hE, by rw [adsRapidity_adsBTZMap _ hE, hr]; ring⟩
  have hxc : adsBTZLift ((0, 0), 0) ∈ d.closed := by
    rw [adsTachyonD_closed]; exact Or.inl (Or.inr hx)
  have hyc : adsBTZMap 1 (adsBTZLift ((0, 0), 0)) ∈ d.closed := by
    rw [adsTachyonD_closed, zero_add]; exact Or.inr hy
  refine ⟨d.t2Space, d.glued_sing, ⟨_, hxc⟩, ⟨_, hyc⟩, rfl, hx, rfl, hy, fun h => ?_,
    (adsTachyonD_picture_eq_iff 0 one_pos one_pos _ _).2
      (Or.inr ⟨_, hx, Or.inl ⟨rfl, rfl⟩⟩)⟩
  have := congrArg (fun z : d.closed => adsRapidity (z : AdSCover 2)) h
  simp only at this
  rw [hx.2, hy.2] at this
  norm_num at this

/-- **Instance for `W`** (`φ₁ = 0`, `ζ = 1`, `δ = 1/2`): the data `adsTachyonW` exists, the glued
space is Hausdorff and regular, and the picture is a quotient map. -/
theorem adsTachyonW_instance :
    let d := adsTachyonW 0 (ζ := 1) (δ := 1 / 2) (by norm_num) (by norm_num)
    T2Space d.Space ∧ d.glued.sing = ∅ ∧ IsQuotientMap d.picture := by
  intro d
  exact ⟨d.t2Space, d.glued_sing, d.isQuotientMap_picture⟩

end GX
