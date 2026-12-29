import GX.BBS.AdSTachyonLine
import GX.BBS.AdSBTZSingular

/-!
# The singular AdS structure of the tachyon spacetime `𝒯` (BBS § 3.7): a singular AdS spacetime with exactly the two singular lines `c` and `c₊`, both of the class of a space-like circle of degree 2, no interaction

Target `T-bbs-ads-tachyon-singular` (`roadmap/roadmap.toml`, kind `research`, no ledger label; route
`papers/bbs/NOTES-3+1.md` N63 § 3, N64 §§ 5–6, N65 § 7; DEC-214, DEC-254, DEC-275 (b), DEC-280 (a), DEC-320
(a)). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1220–1237. No label is marked. 0 `sorry`, standard
axioms only.

> Consider the closure of $D$, and glue $P_1$ to $P_2$ by a hyperbolic isometry of $\uAdS_3$ fixing every point
> in $c$ and $c_+$. The resulting spacetime […] contains two space-like singular lines, still denoted by $c$,
> $c_+$, and is locally modeled on $\AdS_3$ on the complement of these lines. (l.1220–1226)
>
> Clearly, these singular lines are space-like singularities, isometric to the singularities associated to
> a space-like $(\Gamma_p, \ell(p))$-circle $L$ of degree two. (l.1228–1229)

## Main declarations

Every `φ₁` and `ζ > 0`; `𝒯 = GX.AdSTachyonSpace φ₁ ζ`, `c = pastLine` (`η = 1`), `c₊ = futureLine`
(`η = −1`).

* **The structure of record** (DEC-320 (a)): **`GX.adsTachyonSpaceStructure φ₁ hζ`**, a
  `SingularKStructure (−1) 𝒯`: the charts of the glued `D` (`GX.adsTachyonD`) carried by the inverse of
  `GX.adsTachyonSpaceRegularHomeo` (`GX.adsTachyonSpaceGluedIncl`, through `GX.SingularChartStructure.carry`).
  The width `δ > 0` of the strip is a parameter of `GX.adsTachyonSpaceStructureOf`; the record takes `δ = ζ`.
  The singular set is **exactly `c ∪ c₊`** (`GX.adsTachyonSpaceStructureOf_sing`).
* **« Locally modeled on `AdS₃` on the complement »**: `D → 𝒯`, `w ↦ [w]`, is an embedding of structures
  (**`GX.isIsoEmbedding_adsTachyonSpace_mk`**); across the glued face, so is a map of the strip around `P₁` which
  is `w ↦ [w]` below `P₁` and `w ↦ [γ₀ w]` above (**`GX.exists_isIsoEmbedding_adsTachyonStrip`**). They are the
  pieces `ι₁` and `ι₂` (`GX.isIsoEmbedding_adsTachyonSpace_ι₁`, `…_ι₂`).
* **Independence of `δ` and of `φ₁`**: the identity of `𝒯` is an isomorphism between the structures for two
  widths (**`GX.isIso_adsTachyonSpaceStructureOf`**); it is the case `φ₁′ = φ₁` of the isomorphism
  `𝒯(φ₁) → 𝒯(φ₁′)` (**`GX.isIso_adsTachyonSpaceChange`**, `GX.adsTachyonSpaceChange_self`), which carries
  `c` to `c` and `c₊` to `c₊` (`GX.adsTachyonSpaceChange_mem_line_iff`).
* **The line charts**: for every circle `L` with data `Δ.IsTachyonLine φ₁ ζ η`, `lineHomeo` is an isomorphism
  from the whole of `e(𝔢(L))` onto the open set `GX.adsTachyonNhd φ₁ ζ η`, which contains the line
  (**`GX.GammaLinkCircle.DevData.IsTachyonLine.isIso_lineChart`**, `…lineChart_target`). Near a point off the
  line it factors through an embedding of structures in `𝒯` of `D` or of the strip around `P₁`
  (`…lineChart_reads_kConeChart`; the proof takes `ι₁` and `ι₂`).
* **`𝒯` is a singular AdS spacetime** (`bbsdef:singular_ads_spacetime_manifold`): a 3-manifold
  (`GX.isTopologicalManifold_adsTachyonSpace`), in the centred form
  (`GX.isSingularKSpacetimeCentred_adsTachyonSpace`) and in the literal one, a neighbourhood isomorphic to the
  whole of `e(Σ)` (**`GX.isSingularKSpacetimeLiteral_adsTachyonSpace`**); both imply the notion of record
  `GX.IsSingularAdSSpacetime`.
* **Two singular lines, no interaction**: `GX.isSingularLine_adsTachyonLine`,
  `GX.isSingularLine_subset_adsTachyonSpace` (every singular line lies in `c` or in `c₊`),
  **`GX.adsTachyonSpace_no_interaction`**.
* **The class and the signs**: every point of `c` and of `c₊` has the class (DEC-254) of the space-like circles
  of type `.spacelike false 2` (**`GX.hasLineClass_adsTachyonLine`**), which is `{.spacelike false 2}`
  (`GX.antiClass_spacelike`). **Every** link of such a point, in any local model, has this type
  (`GX.linkType_eq_adsTachyonLine`), is `IsPositiveGlue` and is not `IsPositive`
  (**`GX.signs_adsTachyonLine`**).
* **The statement in one theorem**: **`GX.adsTachyonSpace_singular`**. **Instance**
  (`GX.adsTachyonSpace_singular_instance`): `φ₁ = 0`, `ζ = 1`, with a point on each line, a point of the glued
  face and a point of `D`.

## The two signs

The flag `false` of `.spacelike false 2` is the sign in the literal convention (`g x ≤ x` on `I⁺`, `g` the
factor of the holonomy of the developing map); in the convention of record (DEC-232, `IsPositiveGlue`: the
gluing map, `g⁻¹`) the same circles are positive. The two lines have the same signs, in each convention.
Which convention the paper means is OQ-179, and which of its two paragraphs on the signs (l.1229–1233,
l.1235–1237) is to be corrected is OQ-187. Nothing here decides either.

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| « the resulting spacetime » (l.1223) | ✓ `GX.AdSTachyonSpace φ₁ ζ` with the structure of DEC-320 (a) |
| `c`, `c₊`, `P₁`, `P₂`, `D` | ⚠ strengthened: at the geodesic of record (DEC-275 (b)), `P₁ = P(φ₁)`, `P₂ = P(φ₁ + ζ)`: SCOPE (a) |
| « a hyperbolic isometry of `ũAdS₃` fixing every point in `c` and `c₊` » | ⚠ strengthened: rapidity `ζ > 0`: SCOPE (b) |
| « a singular AdS spacetime » (l.957–961) | ✓ `IsSingularAdSSpacetime`, and its literal form |
| « singular line », « interaction » (l.969–975) | ✓ `IsSingularLine`, `IsInteraction` (germ reading, DEC-253 (b)) |
| « isometric to the singularities associated to a space-like circle of degree two » (l.1228–1229) | ✓ `isIso_lineChart`, an isomorphism of singular AdS structures from the whole of `e(𝔢(L))` |
| degree two | ✓ the `2` of `.spacelike false 2`, for every link |
| « positive », « negative » (l.1229–1237) | ✓ both conventions side by side, for every link |
| `δ > 0` | ✓ every one, a parameter of the gluing, not in the paper; absent from `adsTachyonSpaceStructure` |

## SCOPE (disclosed)

* **(a) Normalisation.** Everything is at the geodesic of record. For every space-like geodesic `c` and every two
  distinct time-like planes through it: `GX.GeneralLine.Tachyon.singular` (`GX.BBS.AdSGeneralLine`).
* **(b)** `ζ < 0` is not stated. The independence of `φ₁` and `δ` is at a fixed `ζ`.
* **(c) Not here**: a causality on `𝒯`, its global causal properties, its homeomorphism type.
* **(d)** « Two singular lines »: every connected non-empty subset of a singular line is one in the sense of
  l.971–973, so « two » is read as: `c` and `c₊` are singular lines and every singular line lies in one of them.
* **(e)** The readings of « 3-manifold », « AdS-isomorphic », `e(Σ)` are those of `GX.BBS.SingularAdS` and
  `GX.BBS.SingularLines`; a 3-manifold is a Hausdorff space with charts to `ℝ³` (`GX.IsTopologicalManifold`), and
  that `𝒯` is second countable is not stated.
* **(f)** What is proved of every link of a point of the lines is its type and its two signs. That two links of
  one point are isomorphic circles is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`isPreconnected_iff_subset_of_disjoint_closed`, `OpenPartialHomeomorph`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX

open AdSCover AdSBTZDomain

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The singular AdS structure of record on `𝒯` -/

section Structure

variable (φ₁ : ℝ) {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ)

/-- The complement of `c ∪ c₊` in `𝒯`, as an open set. -/
def adsTachyonSpaceRegOpens : Opens (AdSTachyonSpace φ₁ ζ) :=
  ⟨(AdSTachyonSpace.pastLine φ₁ ζ ∪ AdSTachyonSpace.futureLine φ₁ ζ)ᶜ,
    ((AdSTachyonSpace.isClosed_lines φ₁ hζ).1.union
      (AdSTachyonSpace.isClosed_lines φ₁ hζ).2).isOpen_compl⟩

theorem nonempty_adsTachyonSpaceRegOpens : Nonempty (adsTachyonSpaceRegOpens φ₁ hζ) :=
  ⟨(adsTachyonSpaceRegularHomeo φ₁ hζ hζ).symm
    (Causal.Gluing.ι₁ _ _ (Classical.arbitrary (adsTachyonD φ₁ hζ hζ).Z))⟩

/-- **The inverse of `GX.adsTachyonSpaceRegularHomeo` as an open embedding of the glued `D` in `𝒯`**, with
image the complement of `c ∪ c₊`. -/
def adsTachyonSpaceGluedIncl :
    OpenPartialHomeomorph (adsTachyonD φ₁ hζ hδ).Space (AdSTachyonSpace φ₁ ζ) :=
  (adsTachyonSpaceRegularHomeo φ₁ hζ hδ).symm.toOpenPartialHomeomorph.trans
    ((adsTachyonSpaceRegOpens φ₁ hζ).openPartialHomeomorphSubtypeCoe
      (nonempty_adsTachyonSpaceRegOpens φ₁ hζ))

theorem adsTachyonSpaceGluedIncl_source : (adsTachyonSpaceGluedIncl φ₁ hζ hδ).source = univ := by
  rw [adsTachyonSpaceGluedIncl, OpenPartialHomeomorph.trans_source]
  simp only [Homeomorph.toOpenPartialHomeomorph_source,
    Opens.openPartialHomeomorphSubtypeCoe_source]
  exact univ_inter _

theorem adsTachyonSpaceGluedIncl_apply (s : (adsTachyonD φ₁ hζ hδ).Space) :
    adsTachyonSpaceGluedIncl φ₁ hζ hδ s =
      ((adsTachyonSpaceRegularHomeo φ₁ hζ hδ).symm s).1 := rfl

/-- `gluedIncl s = x` as soon as `x` is off the lines and goes to `s`. -/
theorem adsTachyonSpaceGluedIncl_eq {s : (adsTachyonD φ₁ hζ hδ).Space}
    (x : ((AdSTachyonSpace.pastLine φ₁ ζ ∪ AdSTachyonSpace.futureLine φ₁ ζ)ᶜ :
      Set (AdSTachyonSpace φ₁ ζ))) (h : adsTachyonSpaceRegularHomeo φ₁ hζ hδ x = s) :
    adsTachyonSpaceGluedIncl φ₁ hζ hδ s = x := by
  rw [adsTachyonSpaceGluedIncl_apply, ← h, Homeomorph.symm_apply_apply]

/-- **On `D ∪ P₁ ∪ P₂` the picture goes to the class.** -/
theorem adsTachyonSpaceGluedIncl_picture (p : (adsTachyonD φ₁ hζ hδ).closed) :
    ∃ h : (p : AdSCover 2) ∈ closure (adsBTZOther φ₁ ζ),
      adsTachyonSpaceGluedIncl φ₁ hζ hδ ((adsTachyonD φ₁ hζ hδ).picture p) =
        AdSTachyonSpace.mk φ₁ ζ ⟨p, h⟩ := by
  have hp := (adsTachyonD_closed_eq_diff φ₁ hζ hδ).subset p.2
  exact ⟨hp.1, adsTachyonSpaceGluedIncl_eq φ₁ hζ hδ
    ⟨_, (AdSTachyonSpace.mk_mem_compl_lines_iff φ₁ hζ ⟨p, hp.1⟩).2 hp.2⟩
    (adsTachyonSpaceRegularHomeo_mk φ₁ hζ hδ p _ _)⟩

/-- **The structure with the parameter `δ` of the gluing strip** (`0 < δ`): the charts of the glued `D`
(`GX.adsTachyonD`) carried by `GX.adsTachyonSpaceRegularHomeo` (DEC-320 (a)). -/
def adsTachyonSpaceStructureOf : SingularKStructure (-1) (AdSTachyonSpace φ₁ ζ) :=
  (adsTachyonD φ₁ hζ hδ).glued.carry (adsTachyonSpaceGluedIncl φ₁ hζ hδ)

/-- **The singular AdS structure of record on `𝒯`** (DEC-320 (a)), at `δ = ζ`; the choice of `δ` does not
matter (`GX.isIso_adsTachyonSpaceStructureOf`). -/
def adsTachyonSpaceStructure : SingularKStructure (-1) (AdSTachyonSpace φ₁ ζ) :=
  adsTachyonSpaceStructureOf φ₁ hζ hζ

/-- **The singular set is exactly `c ∪ c₊`.** -/
theorem adsTachyonSpaceStructureOf_sing : (adsTachyonSpaceStructureOf φ₁ hζ hδ).sing =
    AdSTachyonSpace.pastLine φ₁ ζ ∪ AdSTachyonSpace.futureLine φ₁ ζ := by
  rw [adsTachyonSpaceStructureOf, SingularChartStructure.carry_sing, AdSTachyonData.glued_sing,
    compl_empty, inter_univ, adsTachyonSpaceGluedIncl_source, compl_eq_comm]
  ext x
  constructor
  · intro hx
    exact ⟨adsTachyonSpaceRegularHomeo φ₁ hζ hδ ⟨x, hx⟩, trivial,
      adsTachyonSpaceGluedIncl_eq φ₁ hζ hδ ⟨x, hx⟩ rfl⟩
  · rintro ⟨s, -, rfl⟩
    exact ((adsTachyonSpaceRegularHomeo φ₁ hζ hδ).symm s).2

theorem adsTachyonSpaceGluedIncl_target : (adsTachyonSpaceGluedIncl φ₁ hζ hδ).target =
    (AdSTachyonSpace.pastLine φ₁ ζ ∪ AdSTachyonSpace.futureLine φ₁ ζ)ᶜ := by
  rw [← adsTachyonSpaceStructureOf_sing φ₁ hζ hδ, adsTachyonSpaceStructureOf,
    SingularChartStructure.carry_sing, compl_compl, AdSTachyonData.glued_sing, compl_empty,
    inter_univ, OpenPartialHomeomorph.image_source_eq_target]

/-- The glued `D` embeds in `𝒯` as the regular part, by an isomorphism of structures. -/
theorem isIso_adsTachyonSpaceGluedIncl : (adsTachyonD φ₁ hζ hδ).glued.IsIso
    (adsTachyonSpaceStructureOf φ₁ hζ hδ) (adsTachyonSpaceGluedIncl φ₁ hζ hδ) :=
  SingularChartStructure.isIso_carry _ _

theorem isIsoEmbedding_adsTachyonSpaceGluedIncl :
    (adsTachyonD φ₁ hζ hδ).glued.IsIsoEmbedding (adsTachyonSpaceStructureOf φ₁ hζ hδ)
      (adsTachyonSpaceGluedIncl φ₁ hζ hδ) :=
  ⟨_, adsTachyonSpaceGluedIncl_source φ₁ hζ hδ, rfl, isIso_adsTachyonSpaceGluedIncl φ₁ hζ hδ⟩

/-- The piece `ι₁ : D → 𝒯`, an embedding of structures. -/
theorem isIsoEmbedding_adsTachyonSpace_ι₁ :
    (adsCoverStructure.restrictOpens (adsTachyonD φ₁ hζ hδ).Z).IsIsoEmbedding
      (adsTachyonSpaceStructureOf φ₁ hζ hδ)
      (adsTachyonSpaceGluedIncl φ₁ hζ hδ ∘ Causal.Gluing.ι₁ _ _) :=
  (SingularChartStructure.isIsoEmbedding_glue_ι₁ (adsTachyonD φ₁ hζ hδ).isIsoEmbedding_j₁
    (adsTachyonD φ₁ hζ hδ).isIsoEmbedding_j₂).comp (isIsoEmbedding_adsTachyonSpaceGluedIncl φ₁ hζ hδ)

/-- The piece `ι₂ : strip → 𝒯`, an embedding of structures. -/
theorem isIsoEmbedding_adsTachyonSpace_ι₂ :
    (adsCoverStructure.restrictOpens (adsTachyonD φ₁ hζ hδ).strip).IsIsoEmbedding
      (adsTachyonSpaceStructureOf φ₁ hζ hδ)
      (adsTachyonSpaceGluedIncl φ₁ hζ hδ ∘ Causal.Gluing.ι₂ _ _) :=
  (SingularChartStructure.isIsoEmbedding_glue_ι₂ (adsTachyonD φ₁ hζ hδ).isIsoEmbedding_j₁
    (adsTachyonD φ₁ hζ hδ).isIsoEmbedding_j₂).comp (isIsoEmbedding_adsTachyonSpaceGluedIncl φ₁ hζ hδ)

/-- **`D → 𝒯`, `w ↦ [w]`, is an embedding of structures**, `D` with the structure of `ũAdS₃`. -/
theorem isIsoEmbedding_adsTachyonSpace_mk :
    (adsCoverStructure.restrictOpens ⟨adsBTZOther φ₁ ζ, isOpen_adsBTZOther φ₁ hζ⟩).IsIsoEmbedding
      (adsTachyonSpaceStructureOf φ₁ hζ hδ)
      fun w => AdSTachyonSpace.mk φ₁ ζ ⟨w, subset_closure w.2⟩ := by
  refine Eq.mp ?_ (isIsoEmbedding_adsTachyonSpace_ι₁ φ₁ hζ hδ)
  refine congrArg (SingularChartStructure.IsIsoEmbedding (adsCoverStructure.restrictOpens
    ⟨adsBTZOther φ₁ ζ, isOpen_adsBTZOther φ₁ hζ⟩) (adsTachyonSpaceStructureOf φ₁ hζ hδ))
      (funext fun w => ?_)
  obtain ⟨h1, h2⟩ := adsTachyonSpaceGluedIncl_picture φ₁ hζ hδ ⟨w, Or.inl w.2⟩
  rw [AdSTachyonData.picture_Z _ _ w.2] at h2
  exact h2

/-- **Across the glued face**: on the strip `|φ − φ₁| < δ` of `E` around `P₁` there is an embedding of
structures in `𝒯` which sends `w` to `[w]` when `w` is at or below `P₁` and to `[γ₀ w]` when `w` is at or
above `P₁`. -/
theorem exists_isIsoEmbedding_adsTachyonStrip :
    ∃ k : (adsTachyonD φ₁ hζ hδ).strip → AdSTachyonSpace φ₁ ζ,
      (adsCoverStructure.restrictOpens (adsTachyonD φ₁ hζ hδ).strip).IsIsoEmbedding
        (adsTachyonSpaceStructureOf φ₁ hζ hδ) k ∧
      (∀ w : (adsTachyonD φ₁ hζ hδ).strip, adsRapidity (w : AdSCover 2) ≤ φ₁ →
        ∃ h : (w : AdSCover 2) ∈ closure (adsBTZOther φ₁ ζ), k w = AdSTachyonSpace.mk φ₁ ζ ⟨w, h⟩) ∧
      ∀ w : (adsTachyonD φ₁ hζ hδ).strip, φ₁ ≤ adsRapidity (w : AdSCover 2) →
        ∃ h : adsBTZMap ζ w ∈ closure (adsBTZOther φ₁ ζ),
          k w = AdSTachyonSpace.mk φ₁ ζ ⟨adsBTZMap ζ w, h⟩ := by
  refine ⟨_, isIsoEmbedding_adsTachyonSpace_ι₂ φ₁ hζ hδ, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨h1, e1⟩ := (adsTachyonD φ₁ hζ hδ).ι₂_eq_picture_lo w hw
    obtain ⟨h2, e2⟩ := adsTachyonSpaceGluedIncl_picture φ₁ hζ hδ ⟨_, h1⟩
    have e : adsBTZMap (adsTachyonD φ₁ hζ hδ).a w = w := adsBTZMap_zero w.2.1
    refine ⟨e ▸ h2, ?_⟩
    rw [Function.comp_apply, e1, e2]
    exact congrArg _ (Subtype.ext e)
  · obtain ⟨h1, e1⟩ := (adsTachyonD φ₁ hζ hδ).ι₂_eq_picture_hi w hw
    obtain ⟨h2, e2⟩ := adsTachyonSpaceGluedIncl_picture φ₁ hζ hδ ⟨_, h1⟩
    exact ⟨h2, by rw [Function.comp_apply, e1, e2]; rfl⟩

end Structure

/-! ## 2. Independence of `δ` and of `φ₁` -/

section Change

variable (φ₁ φ₁' : ℝ) {ζ δ δ' : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ) (hδ' : 0 < δ')

/-- The change of `φ₁` carries `c` to `c` and `c₊` to `c₊`, and only them. -/
theorem adsTachyonSpaceChange_mem_line_iff (x : AdSTachyonSpace φ₁ ζ) :
    (adsTachyonSpaceChange φ₁ φ₁' hζ x ∈ AdSTachyonSpace.pastLine φ₁' ζ ↔
      x ∈ AdSTachyonSpace.pastLine φ₁ ζ) ∧
    (adsTachyonSpaceChange φ₁ φ₁' hζ x ∈ AdSTachyonSpace.futureLine φ₁' ζ ↔
      x ∈ AdSTachyonSpace.futureLine φ₁ ζ) := by
  have h := adsTachyonSpaceChange_line φ₁ φ₁' hζ
  have hi := (adsTachyonSpaceChange φ₁ φ₁' hζ).injective
  rw [← AdSTachyonSpace.range_pastPt φ₁ hζ, ← AdSTachyonSpace.range_pastPt φ₁' hζ,
    ← AdSTachyonSpace.range_futurePt φ₁ hζ, ← AdSTachyonSpace.range_futurePt φ₁' hζ]
  exact ⟨⟨fun ⟨b, hb⟩ => ⟨b, hi ((h b).1.trans hb)⟩, fun ⟨b, hb⟩ => ⟨b, by rw [← hb, (h b).1]⟩⟩,
    ⟨fun ⟨b, hb⟩ => ⟨b, hi ((h b).2.trans hb)⟩, fun ⟨b, hb⟩ => ⟨b, by rw [← hb, (h b).2]⟩⟩⟩

/-- **The structure does not depend on `φ₁` nor on `δ`**: the homeomorphism `𝒯(φ₁) ≃ₜ 𝒯(φ₁′)` of
`GX.adsTachyonSpaceChange` is an isomorphism of singular AdS structures. -/
theorem isIso_adsTachyonSpaceChange :
    (adsTachyonSpaceStructureOf φ₁ hζ hδ).IsIso (adsTachyonSpaceStructureOf φ₁' hζ hδ')
      (adsTachyonSpaceChange φ₁ φ₁' hζ).toOpenPartialHomeomorph := by
  refine SingularChartStructure.isIso_of_eventually_eq_reg (fun x _ => ?_) fun x _ hx => ?_
  · rw [adsTachyonSpaceStructureOf_sing, adsTachyonSpaceStructureOf_sing]
    obtain ⟨h1, h2⟩ := adsTachyonSpaceChange_mem_line_iff φ₁ φ₁' hζ x
    exact or_congr h1 h2
  · rw [adsTachyonSpaceStructureOf_sing, ← mem_compl_iff,
      ← adsTachyonSpaceGluedIncl_target φ₁ hζ hδ] at hx
    set ι := adsTachyonSpaceGluedIncl φ₁ hζ hδ with hι
    set ι' := adsTachyonSpaceGluedIncl φ₁' hζ hδ' with hι'
    have key : ∀ y ∈ ι.target, adsTachyonSpaceChange φ₁ φ₁' hζ y =
        ι' (adsTachyonRegularChange φ₁ φ₁' hζ hδ hδ' (ι.symm y)) := by
      intro y hy
      have hy' := hy
      rw [hι, adsTachyonSpaceGluedIncl_target] at hy'
      obtain ⟨h1, h2⟩ := adsTachyonSpaceRegularHomeo_change φ₁ φ₁' hζ hδ hδ' ⟨y, hy'⟩
      have h3 : ι.symm y = adsTachyonSpaceRegularHomeo φ₁ hζ hδ ⟨y, hy'⟩ := by
        have h4 : ι (adsTachyonSpaceRegularHomeo φ₁ hζ hδ ⟨y, hy'⟩) = y :=
          adsTachyonSpaceGluedIncl_eq φ₁ hζ hδ ⟨y, hy'⟩ rfl
        conv_lhs => rw [← h4]
        exact ι.left_inv (by rw [hι, adsTachyonSpaceGluedIncl_source]; trivial)
      rw [h3]
      exact (adsTachyonSpaceGluedIncl_eq φ₁' hζ hδ' ⟨_, h1⟩ h2).symm
    refine ⟨(ι.symm.trans (adsTachyonRegularChange φ₁ φ₁' hζ hδ hδ').toOpenPartialHomeomorph).trans ι',
      ?_, ?_, ((isIso_adsTachyonSpaceGluedIncl φ₁ hζ hδ).symm.trans
        (isIso_adsTachyonRegularChange φ₁ φ₁' hζ hδ hδ')).trans
          (isIso_adsTachyonSpaceGluedIncl φ₁' hζ hδ')⟩
    · simp only [OpenPartialHomeomorph.trans_source, hι', adsTachyonSpaceGluedIncl_source,
        Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
      exact hx
    · filter_upwards [ι.open_target.mem_nhds hx] with y hy
      exact key y hy

/-- `adsTachyonSpaceChange` at `φ₁′ = φ₁` is the identity of `𝒯`. -/
theorem adsTachyonSpaceChange_self (x : AdSTachyonSpace φ₁ ζ) :
    adsTachyonSpaceChange φ₁ φ₁ hζ x = x := by
  obtain ⟨p, rfl⟩ := (AdSTachyonSpace.isQuotientMap_mk φ₁ ζ).surjective x
  obtain ⟨h, e⟩ := adsTachyonSpaceChange_mk φ₁ φ₁ hζ p
  rw [e]
  refine congrArg _ (Subtype.ext ?_)
  show adsBoost (φ₁ - φ₁) p = p
  rw [sub_self, adsBoost_zero]; rfl

/-- **Independence of `δ`**: at a fixed `φ₁` the identity of `𝒯` is an isomorphism between the structures
for two widths `δ`, `δ′` of the strip. -/
theorem isIso_adsTachyonSpaceStructureOf :
    (adsTachyonSpaceStructureOf φ₁ hζ hδ).IsIso (adsTachyonSpaceStructureOf φ₁ hζ hδ')
      (OpenPartialHomeomorph.refl _) :=
  (SingularChartStructure.isIso_congr (by simp)
    (funext fun x => by simpa using adsTachyonSpaceChange_self φ₁ hζ x)).1
    (isIso_adsTachyonSpaceChange φ₁ φ₁ hζ hδ hδ')

end Change

/-! ## 3. The line charts are isomorphisms -/

section LineIso

/-- A chart of the restriction of `ũAdS₃` to an open set is `π` followed by an element of `G₋₁`, near
every point. -/
theorem adsCover_restrictOpens_chart {U : Opens (AdSCover 2)}
    {b : OpenPartialHomeomorph U (kModel (-1) 2)}
    (hb : b ∈ (adsCoverStructure.restrictOpens U).atlas) {u : U} (hu : u ∈ b.source) :
    ∃ g : kGroup (-1) 2, ∀ᶠ v in 𝓝 u, b v = g • adsCover (v : AdSCover 2) := by
  obtain ⟨fb, hfb, hn, rfl⟩ := hb
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hu
  have hf1 : fb ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact hfb
  obtain ⟨g₁, hg₁⟩ := hf1 _ hu
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] at hg₁
  have e₁ : ∀ᶠ y : U in 𝓝 u, adsCover (y : AdSCover 2) = g₁ • fb y :=
    continuous_subtype_val.continuousAt.eventually hg₁
  refine ⟨g₁⁻¹, e₁.mono fun y h1 => ?_⟩
  rw [h1, inv_smul_smul]; rfl

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {φ₁ ζ η δ : ℝ}

namespace GammaLinkCircle.DevData.IsTachyonLine

/-- **The line chart as an open partial homeomorphism** `e(𝔢(L)) ⇀ 𝒯`, everywhere defined, with image
`GX.adsTachyonNhd φ₁ ζ η`. -/
def lineChart (h : Δ.IsTachyonLine φ₁ ζ η) (hζ : 0 < ζ) :
    OpenPartialHomeomorph (Susp (BiSusp L)) (AdSTachyonSpace φ₁ ζ) :=
  haveI : Nonempty L := C.nonempty
  haveI : Nonempty (Susp (BiSusp L)) := ⟨singLine L 0⟩
  ((isOpen_adsTachyonNhd h.sign φ₁ hζ).isOpenEmbedding_subtypeVal.comp
    (h.lineHomeo hζ).isOpenEmbedding).toOpenPartialHomeomorph _

variable (h : Δ.IsTachyonLine φ₁ ζ η) (hζ : 0 < ζ) (hδ : 0 < δ)

theorem lineChart_apply (z : Susp (BiSusp L)) :
    h.lineChart hζ z = (h.lineHomeo hζ z : AdSTachyonSpace φ₁ ζ) := rfl

theorem lineChart_source : (h.lineChart hζ).source = univ := rfl

theorem lineChart_target : (h.lineChart hζ).target = adsTachyonNhd φ₁ ζ η := by
  rw [← (h.lineChart hζ).image_source_eq_target, lineChart_source, image_univ]
  ext z
  constructor
  · rintro ⟨x, rfl⟩; exact (h.lineHomeo hζ x).2
  · intro hz
    exact ⟨(h.lineHomeo hζ).symm ⟨z, hz⟩, by rw [lineChart_apply]; simp⟩

/-- **The reading in the charts of `e(𝔢(L))`, in both pieces**: near every point `z₀` of the source of a
κ-cone chart `χ` of `e(𝔢(L))` (`κ = −1`) the line chart is `k ∘ f`, where `k` is an embedding of structures
in `𝒯` of an open set `U` of `ũAdS₃` (`U = D`, or `U` the strip around `P₁`), `f` is
continuous at `z₀`, and `f z` lies over `g χ(z)` for one `g ∈ G₋₁`. -/
theorem lineChart_reads_kConeChart {χ : LiftedChart (BiSusp L)} (hχ : χ ∈ Δ.liftedSusp.atlas)
    {z₀ : Susp (BiSusp L)} (hz₀ : z₀ ∈ (χ.kConeChart (-1)).source) :
    ∃ (U : Opens (AdSCover 2)) (k : U → AdSTachyonSpace φ₁ ζ) (g : kGroup (-1) 2)
      (f : Susp (BiSusp L) → U),
      (U = (adsTachyonD φ₁ hζ hδ).Z ∨ U = (adsTachyonD φ₁ hζ hδ).strip) ∧
      (adsCoverStructure.restrictOpens U).IsIsoEmbedding (adsTachyonSpaceStructureOf φ₁ hζ hδ) k ∧
      ContinuousAt f z₀ ∧
      ∀ᶠ z in 𝓝 z₀, h.lineChart hζ z = k (f z) ∧
        adsCover (f z : AdSCover 2) = g • χ.kConeChart (-1) z := by
  classical
  obtain ⟨c, W, hW, hl, rfl⟩ := hχ
  rw [LiftedChart.kConeChart_source] at hz₀
  obtain ⟨⟨x₀, r₀⟩, ⟨⟨⟨σ₀, t₀⟩, ⟨hσ, ht⟩, rfl⟩, hr₀⟩, rfl⟩ := hz₀
  obtain ⟨s₁, rfl, A₁, hA₁⟩ := hl σ₀ hσ
  have hr₀ : 0 < r₀ := hr₀
  have hη := h.sign
  -- a parameter in the period, interior or at the end of rapidity `φ₁`
  obtain ⟨s₀, hs₀, hE, hcase⟩ := h.exists_param s₁
  obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ hE.symm
  obtain ⟨A, hA⟩ : ∃ A : GammaP C.pt, ∀ᶠ s in 𝓝 s₀, W (Δ.E s) =
      ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s) := by
    refine ⟨A₁ * Δ.hol ^ (-n), ?_⟩
    have ht : Tendsto (fun s => s + ((-n : ℤ) : ℝ)) (𝓝 s₀) (𝓝 s₁) := by
      have : s₁ = s₀ + ((-n : ℤ) : ℝ) := by rw [hn]; push_cast; ring
      rw [this]
      exact (continuous_add_const _).tendsto s₀
    filter_upwards [ht.eventually hA₁] with s hs
    rw [Δ.periodic.add_int, Δ.vlift_add_int] at hs
    rw [hs, gammaP_coe_mul_apply]
  rw [← hE] at hσ ⊢
  -- the lift of the sign
  obtain ⟨j, hj⟩ : ∃ j : kGroup (-1) 2, ∀ v, (j : KAmb 2 ≃ₗ[ℝ] KAmb 2) v = η • v := by
    rcases hη with rfl | rfl
    · exact ⟨1, fun v => (one_smul ℝ v).symm⟩
    · exact ⟨kNegOne (by decide), fun v => (neg_one_smul ℝ v).symm⟩
  set χ := liftedConeChart c W hW with hχd
  set B : 𝕄 ≃ₗ[ℝ] 𝕄 := (((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) with hBd
  set F : Susp (BiSusp L) → AdSCover 2 := fun z => adsConeLift η (B (χ.radial z)) with hF
  -- the chart in the coordinates `((s, t), r)`
  have hrad : ∀ᶠ q in 𝓝 (((s₀, t₀), r₀) : (ℝ × Icc (0 : ℝ) π) × ℝ≥0),
      F (Δ.suspPt q) = adsConeLift η (Δ.suspDev q) := by
    have h1 : ∀ᶠ q in 𝓝 (((s₀, t₀), r₀) : (ℝ × Icc (0 : ℝ) π) × ℝ≥0), W (Δ.E q.1.1) =
        ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift q.1.1) :=
      (continuous_fst.fst.tendsto (((s₀, t₀), r₀) : (ℝ × Icc (0 : ℝ) π) × ℝ≥0)).eventually hA
    filter_upwards [h1] with q hq
    have hBp : B (C.pt : 𝕄) = C.pt := (A⁻¹).2
    refine congrArg (adsConeLift η) ?_
    show B ((q.2 : ℝ) • arcVec C.pt (W (Δ.E q.1.1)) q.1.2) = _
    rw [hq, map_smul, arcVec, map_add, map_smul, map_smul, hBp, hBd, gammaP_coe_inv_apply]
    rfl
  have hr1 : 0 < (r₀ : ℝ) * Real.sin t₀ :=
    mul_pos (NNReal.coe_pos.2 hr₀) (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  -- the piece
  obtain ⟨U, k, hUs, hk, hUk⟩ : ∃ (U : Opens (AdSCover 2)) (k : U → AdSTachyonSpace φ₁ ζ),
      (U = (adsTachyonD φ₁ hζ hδ).Z ∨ U = (adsTachyonD φ₁ hζ hδ).strip) ∧
      (adsCoverStructure.restrictOpens U).IsIsoEmbedding (adsTachyonSpaceStructureOf φ₁ hζ hδ) k ∧
      ∀ᶠ q in 𝓝 (((s₀, t₀), r₀) : (ℝ × Icc (0 : ℝ) π) × ℝ≥0),
        ∃ hU : adsConeLift η (Δ.suspDev q) ∈ U, h.lineChart hζ (Δ.suspPt q) = k ⟨_, hU⟩ := by
    rcases hcase with hc | hc
    · refine ⟨_, _, Or.inl rfl, isIsoEmbedding_adsTachyonSpace_ι₁ φ₁ hζ hδ, ?_⟩
      have hsc : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => q.1.1 := continuous_fst.fst
      have hrc : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => (q.2 : ℝ) * Real.sin q.1.2 :=
        (NNReal.continuous_coe.comp continuous_snd).mul
          (Real.continuous_sin.comp (continuous_subtype_val.comp continuous_fst.snd))
      filter_upwards [hsc.continuousAt.eventually (isOpen_Ioo.mem_nhds hc),
        hrc.continuousAt.eventually (lt_mem_nhds hr1)] with q h1 h2
      obtain ⟨hZ, e⟩ := h.lineHomeo_reads_ι₁ hζ hδ h1 h2
      exact ⟨hZ, (adsTachyonSpaceGluedIncl_eq φ₁ hζ hδ _ e).symm⟩
    · refine ⟨_, _, Or.inr rfl, isIsoEmbedding_adsTachyonSpace_ι₂ φ₁ hζ hδ, ?_⟩
      filter_upwards [h.lineHomeo_reads_ι₂ hζ hδ (q₀ := ((s₀, t₀), r₀)) hs₀ hc hr1]
        with q ⟨h2, hS, e⟩
      exact ⟨hS, (adsTachyonSpaceGluedIncl_eq φ₁ hζ hδ _ e).symm⟩
  have hz₀ : Susp.mk (BiSusp.mk' (Δ.E s₀, t₀), r₀) = Δ.suspPt ((s₀, t₀), r₀) := rfl
  have hnh := Δ.nhds_suspPt (q := ((s₀, t₀), r₀)) hr₀ ht.1 ht.2
  have hFU : ∀ᶠ z in 𝓝 (Δ.suspPt ((s₀, t₀), r₀)), F z ∈ U := by
    rw [hnh, eventually_map]
    filter_upwards [hrad, hUk] with q h1 ⟨h2, _⟩
    rw [h1]; exact h2
  have hFc : ContinuousAt F (Δ.suspPt ((s₀, t₀), r₀)) := by
    have h1 : ContinuousAt χ.radial (Δ.suspPt ((s₀, t₀), r₀)) :=
      χ.radialChart.continuousAt
        ⟨(BiSusp.mk' (Δ.E s₀, t₀), r₀), ⟨⟨(Δ.E s₀, t₀), ⟨hσ, ht⟩, rfl⟩, mem_Ioi.2 hr₀⟩, rfl⟩
    have h2 : Continuous fun u : 𝕄 => adsConeLift η (B u) :=
      (continuous_adsConeLift η).comp
        (LinearMap.continuous_of_finiteDimensional (B : 𝕄 →ₗ[ℝ] 𝕄))
    exact h2.continuousAt.comp h1
  set f : Susp (BiSusp L) → U := fun z =>
    if hz : F z ∈ U then ⟨F z, hz⟩ else ⟨_, hFU.self_of_nhds⟩ with hf
  have hfF : ∀ z, F z ∈ U → (f z : AdSCover 2) = F z := fun z hz => by
    rw [hf]; simp only [dif_pos hz]
  refine ⟨U, k, j * kLinGroup (-1) 2 (A⁻¹ : GammaP C.pt), f, hUs, hk, ?_, ?_⟩
  · rw [hz₀, IsInducing.subtypeVal.continuousAt_iff]
    refine hFc.congr ?_
    filter_upwards [hFU] with z hz
    exact (hfF z hz).symm
  · rw [hz₀, hnh, eventually_map]
    filter_upwards [hrad, hUk] with q h1 ⟨h2, h3⟩
    have h5 := hfF _ (h1 ▸ h2 : F (Δ.suspPt q) ∈ U)
    refine ⟨h3.trans (congrArg k (Subtype.ext (h1.symm.trans h5.symm))), Subtype.ext ?_⟩
    show adsCoverMap (f (Δ.suspPt q) : AdSCover 2) = (j : KAmb 2 ≃ₗ[ℝ] KAmb 2)
        (kLin B (kStraight (-1) (χ.radial (Δ.suspPt q))))
    rw [h5, hj, ← kStraight_lorentz (-1) ((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2).2]
    exact adsCoverMap_adsConeLift hη _

/-- **`lineHomeo` is an isomorphism of singular AdS structures** from the whole of `e(𝔢(L))` onto the open
set `GX.adsTachyonNhd φ₁ ζ η` of `𝒯`, at the points of the line and around them, for every `δ > 0`. -/
theorem isIso_lineChart :
    (Δ.liftedSusp.kSuspStructure (-1)).IsIso (adsTachyonSpaceStructureOf φ₁ hζ hδ)
      (h.lineChart hζ) := by
  haveI : Nonempty L := C.nonempty
  have hs : ∀ z, h.lineChart hζ z ∈ (adsTachyonSpaceStructureOf φ₁ hζ hδ).sing ↔
      z ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun z => by
    rw [adsTachyonSpaceStructureOf_sing, Δ.kSuspStructure_sing_eq, ← h.lineHomeo_mem_line_iff hζ z,
      lineChart_apply]
    have hd := fun hz => Set.disjoint_left.1 (disjoint_adsTachyonLine_neg h.sign φ₁ hζ) hz
      (h.lineHomeo hζ z).2
    rcases h.sign with rfl | rfl
    · rw [adsTachyonLine, if_neg (by norm_num)] at hd
      rw [adsTachyonLine, if_pos rfl]
      exact or_iff_left hd
    · rw [adsTachyonLine, if_pos (by norm_num)] at hd
      rw [adsTachyonLine, if_neg (by norm_num)]
      exact or_iff_right hd
  refine ⟨fun z _ => hs z, ?_⟩
  rintro z - hz _ ⟨χ, hχ, rfl⟩ hzχ e' he' hze'
  obtain ⟨U, k, g, f, -, hk, hf, hev⟩ := h.lineChart_reads_kConeChart hζ hδ hχ hzχ
  have hfs : f z ∉ (adsCoverStructure.restrictOpens U).sing := by simp
  obtain ⟨b, hb, hwb⟩ := (adsCoverStructure.restrictOpens U).exists_chart hfs
  obtain ⟨g₂, hg₂⟩ := adsCover_restrictOpens_chart hb hwb
  rw [hev.self_of_nhds.1] at hze'
  obtain ⟨g₁, hg₁⟩ := hk.exists_smul_eq hfs hb hwb he' hze'
  refine ⟨g₁ * g₂ * g, ?_⟩
  filter_upwards [hev, hf.eventually hg₁, hf.eventually hg₂] with y h1 h3 h4
  rw [h1.1, h3, h4, h1.2, mul_smul, mul_smul]

end GammaLinkCircle.DevData.IsTachyonLine

end LineIso

/-! ## 4. `𝒯` is a singular AdS spacetime, with two singular lines and no interaction -/

section Spacetime

variable (φ₁ : ℝ) {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ)

theorem mem_adsTachyonSpaceStructureOf_sing_iff (x : AdSTachyonSpace φ₁ ζ) :
    x ∈ (adsTachyonSpaceStructureOf φ₁ hζ hδ).sing ↔
      ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ x ∈ adsTachyonLine φ₁ ζ η := by
  rw [adsTachyonSpaceStructureOf_sing]
  constructor
  · rintro (h | h)
    · exact ⟨1, Or.inl rfl, by rwa [adsTachyonLine, if_pos rfl]⟩
    · exact ⟨-1, Or.inr rfl, by rwa [adsTachyonLine, if_neg (by norm_num)]⟩
  · rintro ⟨η, rfl | rfl, h⟩
    · rw [adsTachyonLine, if_pos rfl] at h; exact Or.inl h
    · rw [adsTachyonLine, if_neg (by norm_num)] at h; exact Or.inr h

omit φ₁ in
/-- An embedding of an open set of `ũAdS₃` gives charts to `ℝ³` at the points of its image. -/
theorem exists_chart_of_isIsoEmbedding {M : Type*} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} {U : Opens (AdSCover 2)} {k : U → M}
    (hk : (adsCoverStructure.restrictOpens U).IsIsoEmbedding A k) (u : U) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), k u ∈ e.source := by
  obtain ⟨ψ, hψ, rfl, -⟩ := hk
  obtain ⟨e, he⟩ := (adsCover_isTopologicalManifold.restrictOpens U).exists_chart u
  have hu : u ∈ ψ.source := hψ ▸ mem_univ u
  refine ⟨ψ.symm.trans e, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨ψ.map_source hu, by rw [mem_preimage, ψ.left_inv hu]; exact he⟩

include hζ in
/-- **`𝒯` is a topological 3-manifold**, at the points of `c` and `c₊` too. -/
theorem isTopologicalManifold_adsTachyonSpace :
    IsTopologicalManifold 3 (AdSTachyonSpace φ₁ ζ) := by
  refine ⟨AdSTachyonSpace.t2Space φ₁ hζ, fun x => ?_⟩
  by_cases hx : x ∈ (adsTachyonSpaceStructureOf φ₁ hζ hζ).sing
  · obtain ⟨η, hη, hx⟩ := (mem_adsTachyonSpaceStructureOf_sing_iff φ₁ hζ hζ x).1 hx
    obtain ⟨L, _, C, Δ, h⟩ := exists_isTachyonLine φ₁ hη hζ
    refine ⟨(h.lineChart hζ).symm.trans (suspHomeoR3 (BiSusp.homeomorphSph2
      (Classical.choice C.isCircle))).toOpenPartialHomeomorph, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, h.lineChart_target]
    exact ⟨adsTachyonLine_subset hη φ₁ hζ hx, trivial⟩
  · rw [adsTachyonSpaceStructureOf_sing] at hx
    have hx' := adsTachyonSpaceGluedIncl_eq φ₁ hζ hζ ⟨x, hx⟩ rfl
    rcases Causal.Gluing.exists_ι (adsTachyonSpaceRegularHomeo φ₁ hζ hζ ⟨x, hx⟩) with
      ⟨u, hu⟩ | ⟨u, hu⟩
    · obtain ⟨e, he⟩ :=
        exists_chart_of_isIsoEmbedding (isIsoEmbedding_adsTachyonSpace_ι₁ φ₁ hζ hζ) u
      rw [Function.comp_apply, hu, hx'] at he
      exact ⟨e, he⟩
    · obtain ⟨e, he⟩ :=
        exists_chart_of_isIsoEmbedding (isIsoEmbedding_adsTachyonSpace_ι₂ φ₁ hζ hζ) u
      rw [Function.comp_apply, hu, hx'] at he
      exact ⟨e, he⟩

/-- **`𝒯` is a singular AdS spacetime, in the printed words of l.959–960**: every point of `c ∪ c₊` has a
neighbourhood isomorphic to the whole of `e(𝔢(L))`. -/
theorem isSingularKSpacetimeLiteral_adsTachyonSpace :
    IsSingularKSpacetimeLiteral (-1) (AdSTachyonSpace φ₁ ζ)
      (adsTachyonSpaceStructureOf φ₁ hζ hδ) := by
  refine ⟨isTopologicalManifold_adsTachyonSpace φ₁ hζ, fun x hx => ?_⟩
  obtain ⟨η, hη, hx⟩ := (mem_adsTachyonSpaceStructureOf_sing_iff φ₁ hζ hδ x).1 hx
  obtain ⟨L, _, C, Δ, h⟩ := exists_isTachyonLine φ₁ hη hζ
  refine ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface,
    (h.lineChart hζ).symm, ?_, rfl, (h.isIso_lineChart hζ hδ).symm⟩
  rw [OpenPartialHomeomorph.symm_source, h.lineChart_target]
  exact adsTachyonLine_subset hη φ₁ hζ hx

variable {φ₁} in
/-- **Every point of the line of `η` is a singular-line point with link `𝔢(L)`**, for every circle `L` of
`GX.GammaLinkCircle.DevData.IsTachyonLine`. -/
theorem GammaLinkCircle.DevData.IsTachyonLine.isSingLinePointVia {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData} {η : ℝ} (h : Δ.IsTachyonLine φ₁ ζ η)
    {x : AdSTachyonSpace φ₁ ζ} (hx : x ∈ adsTachyonLine φ₁ ζ η) :
    (adsTachyonSpaceStructureOf φ₁ hζ hδ).IsSingLinePointVia x Δ := by
  refine (h.isIso_lineChart hζ hδ).symm.isSingLinePointVia ?_
    ((mem_adsTachyonSpaceStructureOf_sing_iff φ₁ hζ hδ x).2 ⟨η, h.sign, hx⟩)
  rw [OpenPartialHomeomorph.symm_source, h.lineChart_target]
  exact adsTachyonLine_subset h.sign φ₁ hζ hx

/-- The centred form: every singular point goes to the vertex of `e(𝔢(L))`. -/
theorem isSingularKSpacetimeCentred_adsTachyonSpace :
    IsSingularKSpacetimeCentred (-1) (AdSTachyonSpace φ₁ ζ)
      (adsTachyonSpaceStructureOf φ₁ hζ hδ) := by
  refine ⟨isTopologicalManifold_adsTachyonSpace φ₁ hζ, fun x hx => ?_⟩
  obtain ⟨η, hη, hx⟩ := (mem_adsTachyonSpaceStructureOf_sing_iff φ₁ hζ hδ x).1 hx
  obtain ⟨L, _, C, Δ, h⟩ := exists_isTachyonLine φ₁ hη hζ
  obtain ⟨φ, h1, h2, h3⟩ := h.isSingLinePointVia hζ hδ hx
  exact ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, φ, h1, h2, h3⟩

theorem isSingLinePoint_adsTachyonSpace {x : AdSTachyonSpace φ₁ ζ}
    (hx : x ∈ (adsTachyonSpaceStructureOf φ₁ hζ hδ).sing) :
    (adsTachyonSpaceStructureOf φ₁ hζ hδ).IsSingLinePoint x := by
  obtain ⟨η, hη, hx'⟩ := (mem_adsTachyonSpaceStructureOf_sing_iff φ₁ hζ hδ x).1 hx
  obtain ⟨L, _, C, Δ, h⟩ := exists_isTachyonLine φ₁ hη hζ
  exact ⟨hx, L, inferInstance, C, Δ, h.isSingLinePointVia hζ hδ hx'⟩

/-- **`𝒯` has no interaction.** -/
theorem adsTachyonSpace_no_interaction (x : AdSTachyonSpace φ₁ ζ) :
    ¬ (adsTachyonSpaceStructureOf φ₁ hζ hδ).IsInteraction x := by
  rw [SingularChartStructure.isInteraction_iff]
  exact fun ⟨hx, h⟩ => h (isSingLinePoint_adsTachyonSpace φ₁ hζ hδ hx)

include hζ in
theorem isConnected_adsTachyonLine {η : ℝ} (hη : η = 1 ∨ η = -1) :
    IsConnected (adsTachyonLine φ₁ ζ η) := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isTachyonLine φ₁ hη hζ
  haveI : Nonempty L := C.nonempty
  rw [← h.lineHomeo_image_singLine hζ]
  exact (isConnected_range (continuous_singLine L)).image _
    (continuous_subtype_val.comp (h.lineHomeo hζ).continuous).continuousOn

/-- **`c` and `c₊` are singular lines of `𝒯`.** -/
theorem isSingularLine_adsTachyonLine {η : ℝ} (hη : η = 1 ∨ η = -1) :
    (adsTachyonSpaceStructureOf φ₁ hζ hδ).IsSingularLine (adsTachyonLine φ₁ ζ η) := by
  have hs : adsTachyonLine φ₁ ζ η ⊆ (adsTachyonSpaceStructureOf φ₁ hζ hδ).sing := fun x hx =>
    (mem_adsTachyonSpaceStructureOf_sing_iff φ₁ hζ hδ x).2 ⟨η, hη, hx⟩
  exact ⟨isConnected_adsTachyonLine φ₁ hζ hη, hs,
    fun x hx => isSingLinePoint_adsTachyonSpace φ₁ hζ hδ (hs hx)⟩

/-- **They are the only two maximal ones**: every singular line of `𝒯` lies in `c` or in `c₊`. -/
theorem isSingularLine_subset_adsTachyonSpace {ℓ : Set (AdSTachyonSpace φ₁ ζ)}
    (hℓ : (adsTachyonSpaceStructureOf φ₁ hζ hδ).IsSingularLine ℓ) :
    ℓ ⊆ AdSTachyonSpace.pastLine φ₁ ζ ∨ ℓ ⊆ AdSTachyonSpace.futureLine φ₁ ζ := by
  have hs := hℓ.2.1
  rw [adsTachyonSpaceStructureOf_sing] at hs
  exact isPreconnected_iff_subset_of_disjoint_closed.1 hℓ.1.isPreconnected _ _
    (AdSTachyonSpace.isClosed_lines φ₁ hζ).1 (AdSTachyonSpace.isClosed_lines φ₁ hζ).2 hs
    (by rw [(AdSTachyonSpace.disjoint_lines φ₁ hζ).inter_eq, inter_empty])

end Spacetime

/-! ## 5. The class and the signs of the points of the lines -/

section Signs

variable (φ₁ : ℝ) {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ)

/-- The type of a space-like circle of degree `≥ 1` is the type at both its apices. -/
theorem antiClass_spacelike (s : Bool) (k : ℤ) :
    (LinkType.spacelike s k).antiClass = {.spacelike s k} := by
  simp [LinkType.antiClass, LinkType.antipode]

/-- **The class of the points of the lines** (DEC-254): every point of `c` and of `c₊` has the class of
the space-like circles of type `.spacelike false 2`. -/
theorem hasLineClass_adsTachyonLine {η : ℝ} (hη : η = 1 ∨ η = -1) {x : AdSTachyonSpace φ₁ ζ}
    (hx : x ∈ adsTachyonLine φ₁ ζ η) :
    (adsTachyonSpaceStructureOf φ₁ hζ hδ).HasLineClass x
      (LinkType.spacelike false 2).antiClass := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isTachyonLine φ₁ hη hζ
  exact ⟨L, inferInstance, C, Δ, h.isSingLinePointVia hζ hδ hx, congrArg _ (h.linkType_eq hζ)⟩

/-- **The type of every link**: whatever the circle `L′` and the local model used at a point of `c` or of
`c₊`, `L′` has type `.spacelike false 2`. -/
theorem linkType_eq_adsTachyonLine {η : ℝ} (hη : η = 1 ∨ η = -1) {x : AdSTachyonSpace φ₁ ζ}
    (hx : x ∈ adsTachyonLine φ₁ ζ η) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    {Δ : C.DevData} (h : (adsTachyonSpaceStructureOf φ₁ hζ hδ).IsSingLinePointVia x Δ) :
    C.linkType = .spacelike false 2 := by
  have h1 := (hasLineClass_adsTachyonLine φ₁ hζ hδ hη hx).unique ⟨L, inferInstance, C, Δ, h, rfl⟩
  have h2 := C.linkType.mem_antiClass_self
  rwa [← h1, antiClass_spacelike] at h2

/-- **The signs of every link, in both conventions**: at a point of `c` or of `c₊`, whatever the circle `L′`
and the local model used, `L′` is positive in the convention of record
(`GX.GammaLinkCircle.IsPositiveGlue`, DEC-232) and is not positive in the literal one
(`GX.GammaLinkCircle.IsPositive`). -/
theorem signs_adsTachyonLine {η : ℝ} (hη : η = 1 ∨ η = -1) {x : AdSTachyonSpace φ₁ ζ}
    (hx : x ∈ adsTachyonLine φ₁ ζ η) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    {Δ : C.DevData} (h : (adsTachyonSpaceStructureOf φ₁ hζ hδ).IsSingLinePointVia x Δ) :
    C.HasType (.spacelike false 2) ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive := by
  have h1 : C.HasType (.spacelike false 2) :=
    GammaLinkCircle.hasType_iff.2 (linkType_eq_adsTachyonLine φ₁ hζ hδ hη hx h)
  exact ⟨h1, h1.spacelike_false_isPositiveGlue, h1.isSpacelikeNegative.not_isPositive⟩

end Signs

/-! ## 6. The statement in one theorem, and the instance -/

/-- **BBS § 3.7, l.1223–1229: the singular AdS structure of the tachyon spacetime** (DEC-320 (a)), at the
geodesic of record, for every `φ₁` and `ζ > 0`. On the space `𝒯 = GX.AdSTachyonSpace φ₁ ζ` the structure of
record `A = GX.adsTachyonSpaceStructure φ₁ hζ` satisfies:

* its singular set is `c ∪ c₊`, a disjoint union;
* for every `δ > 0` the glued `D` of `GX.adsTachyonD φ₁ hζ hδ` is isomorphic to `𝒯 ∖ (c ∪ c₊)` by the inverse
  of `GX.adsTachyonSpaceRegularHomeo`;
* `D → 𝒯`, `w ↦ [w]`, is an embedding of structures, `D ⊂ ũAdS₃`; for every `δ > 0` so is a map of the strip
  `|φ − φ₁| < δ` of `E` which is `w ↦ [w]` for `φ ≤ φ₁` and `w ↦ [γ₀ w]` for `φ ≥ φ₁`;
* `(𝒯, A)` is a singular AdS spacetime (`GX.IsSingularAdSSpacetime`), also in the centred form and in the
  literal one (a neighbourhood isomorphic to the whole of `e(Σ)`);
* for `η = 1` and `η = −1` and every circle `L` with data `IsTachyonLine φ₁ ζ η`, `lineHomeo` is an isomorphism
  from `e(𝔢(L))`, everywhere defined, onto the open set `GX.adsTachyonNhd φ₁ ζ η`; this set contains the line of
  `η`, and such circles exist;
* `c` and `c₊` are singular lines, every singular line lies in one of them, and no point is an interaction;
* every point of `c` and of `c₊` has the class of a space-like circle of type `.spacelike false 2`, a class with
  one element; every link of such a point, in any local model, has this type, is positive in the convention of
  record (`IsPositiveGlue`) and is not positive in the literal one (`IsPositive`);
* for two widths `δ`, `δ′` the identity of `𝒯` is an isomorphism; for every `φ₁′` the homeomorphism
  `𝒯(φ₁) ≃ₜ 𝒯(φ₁′)` of `GX.adsTachyonSpaceChange` is one, carrying `c` to `c` and `c₊` to `c₊`. -/
theorem adsTachyonSpace_singular (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    let A := adsTachyonSpaceStructure φ₁ hζ
    let c := AdSTachyonSpace.pastLine φ₁ ζ
    let cf := AdSTachyonSpace.futureLine φ₁ ζ
    (A.sing = c ∪ cf ∧ Disjoint c cf) ∧
    (∀ (δ : ℝ) (hδ : 0 < δ),
      (adsTachyonD φ₁ hζ hδ).glued.IsIso A (adsTachyonSpaceGluedIncl φ₁ hζ hδ) ∧
      (adsTachyonSpaceGluedIncl φ₁ hζ hδ).source = univ ∧
      (adsTachyonSpaceGluedIncl φ₁ hζ hδ).target = (c ∪ cf)ᶜ ∧
      ∀ s, adsTachyonSpaceGluedIncl φ₁ hζ hδ s =
        ((adsTachyonSpaceRegularHomeo φ₁ hζ hδ).symm s).1) ∧
    (adsCoverStructure.restrictOpens ⟨adsBTZOther φ₁ ζ, isOpen_adsBTZOther φ₁ hζ⟩).IsIsoEmbedding A
      (fun w => AdSTachyonSpace.mk φ₁ ζ ⟨w, subset_closure w.2⟩) ∧
    (∀ (δ : ℝ) (hδ : 0 < δ), ∃ k : (adsTachyonD φ₁ hζ hδ).strip → AdSTachyonSpace φ₁ ζ,
      (adsCoverStructure.restrictOpens (adsTachyonD φ₁ hζ hδ).strip).IsIsoEmbedding A k ∧
      (∀ w : (adsTachyonD φ₁ hζ hδ).strip, adsRapidity (w : AdSCover 2) ≤ φ₁ →
        ∃ h : (w : AdSCover 2) ∈ closure (adsBTZOther φ₁ ζ), k w = AdSTachyonSpace.mk φ₁ ζ ⟨w, h⟩) ∧
      ∀ w : (adsTachyonD φ₁ hζ hδ).strip, φ₁ ≤ adsRapidity (w : AdSCover 2) →
        ∃ h : adsBTZMap ζ w ∈ closure (adsBTZOther φ₁ ζ),
          k w = AdSTachyonSpace.mk φ₁ ζ ⟨adsBTZMap ζ w, h⟩) ∧
    (IsSingularAdSSpacetime (AdSTachyonSpace φ₁ ζ) A ∧
      IsSingularKSpacetimeCentred (-1) (AdSTachyonSpace φ₁ ζ) A ∧
      IsSingularKSpacetimeLiteral (-1) (AdSTachyonSpace φ₁ ζ) A) ∧
    ((∀ (η : ℝ) (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
        (h : Δ.IsTachyonLine φ₁ ζ η),
        (Δ.liftedSusp.kSuspStructure (-1)).IsIso A (h.lineChart hζ) ∧
        (h.lineChart hζ).source = univ ∧
        (h.lineChart hζ).target = adsTachyonNhd φ₁ ζ η ∧
        ∀ z, h.lineChart hζ z = (h.lineHomeo hζ z : AdSTachyonSpace φ₁ ζ)) ∧
      ∀ η : ℝ, (η = 1 ∨ η = -1) → adsTachyonLine φ₁ ζ η ⊆ adsTachyonNhd φ₁ ζ η ∧
        ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
          Δ.IsTachyonLine φ₁ ζ η) ∧
    (A.IsSingularLine c ∧ A.IsSingularLine cf ∧ ∀ ℓ, A.IsSingularLine ℓ → ℓ ⊆ c ∨ ℓ ⊆ cf) ∧
    (∀ x, ¬ A.IsInteraction x) ∧
    (∀ x ∈ c ∪ cf, A.HasLineClass x (LinkType.spacelike false 2).antiClass ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
        A.IsSingLinePointVia x Δ →
          C.HasType (.spacelike false 2) ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive) ∧
    (LinkType.spacelike false 2).antiClass = {.spacelike false 2} ∧
    (∀ (δ δ' : ℝ) (hδ : 0 < δ) (hδ' : 0 < δ'),
      (adsTachyonSpaceStructureOf φ₁ hζ hδ).IsIso (adsTachyonSpaceStructureOf φ₁ hζ hδ')
        (OpenPartialHomeomorph.refl _)) ∧
    ∀ φ₁' : ℝ, A.IsIso (adsTachyonSpaceStructure φ₁' hζ)
        (adsTachyonSpaceChange φ₁ φ₁' hζ).toOpenPartialHomeomorph ∧
      ∀ x, (adsTachyonSpaceChange φ₁ φ₁' hζ x ∈ AdSTachyonSpace.pastLine φ₁' ζ ↔ x ∈ c) ∧
        (adsTachyonSpaceChange φ₁ φ₁' hζ x ∈ AdSTachyonSpace.futureLine φ₁' ζ ↔ x ∈ cf) := by
  intro A c cf
  have e1 : adsTachyonLine φ₁ ζ 1 = c := by rw [adsTachyonLine, if_pos rfl]
  have e2 : adsTachyonLine φ₁ ζ (-1) = cf := by rw [adsTachyonLine, if_neg (by norm_num)]
  have hC := isSingularKSpacetimeCentred_adsTachyonSpace φ₁ hζ hζ
  refine ⟨⟨adsTachyonSpaceStructureOf_sing φ₁ hζ hζ, AdSTachyonSpace.disjoint_lines φ₁ hζ⟩,
    fun δ hδ => ⟨?_, adsTachyonSpaceGluedIncl_source φ₁ hζ hδ,
      adsTachyonSpaceGluedIncl_target φ₁ hζ hδ, fun _ => rfl⟩,
    isIsoEmbedding_adsTachyonSpace_mk φ₁ hζ hζ, fun δ hδ => ?_,
    ⟨hC.isSingularKSpacetime, hC, isSingularKSpacetimeLiteral_adsTachyonSpace φ₁ hζ hζ⟩,
    ⟨fun η L _ C Δ h => ⟨h.isIso_lineChart hζ hζ, rfl, h.lineChart_target hζ, fun _ => rfl⟩,
      fun η hη => ⟨adsTachyonLine_subset hη φ₁ hζ, exists_isTachyonLine φ₁ hη hζ⟩⟩,
    ⟨e1 ▸ isSingularLine_adsTachyonLine φ₁ hζ hζ (Or.inl rfl),
      e2 ▸ isSingularLine_adsTachyonLine φ₁ hζ hζ (Or.inr rfl),
      fun ℓ hℓ => isSingularLine_subset_adsTachyonSpace φ₁ hζ hζ hℓ⟩,
    adsTachyonSpace_no_interaction φ₁ hζ hζ, fun x hx => ?_, antiClass_spacelike false 2,
    fun δ δ' hδ hδ' => isIso_adsTachyonSpaceStructureOf φ₁ hζ hδ hδ',
    fun φ₁' => ⟨isIso_adsTachyonSpaceChange φ₁ φ₁' hζ hζ hζ,
      adsTachyonSpaceChange_mem_line_iff φ₁ φ₁' hζ⟩⟩
  · refine (SingularChartStructure.isIso_congr (by simp) ?_).1
      ((isIso_adsTachyonSpaceGluedIncl φ₁ hζ hδ).trans
        (isIso_adsTachyonSpaceStructureOf φ₁ hζ hδ hζ))
    funext x
    simp
  · obtain ⟨k, hk, h1, h2⟩ := exists_isIsoEmbedding_adsTachyonStrip φ₁ hζ hδ
    exact ⟨k, hk.comp (k := id) ⟨_, rfl, rfl, isIso_adsTachyonSpaceStructureOf φ₁ hζ hδ hζ⟩, h1, h2⟩
  · obtain ⟨η, hη, hx⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ x ∈ adsTachyonLine φ₁ ζ η := by
      rcases hx with hx | hx
      · exact ⟨1, Or.inl rfl, e1 ▸ hx⟩
      · exact ⟨-1, Or.inr rfl, e2 ▸ hx⟩
    exact ⟨hasLineClass_adsTachyonLine φ₁ hζ hζ hη hx,
      fun L _ C Δ h => signs_adsTachyonLine φ₁ hζ hζ hη hx h⟩

/-- **Instance** (`φ₁ = 0`, `ζ = 1`). `𝒯(0, 1)` with its structure of record `A` is a singular AdS spacetime.
The classes of `(0, 2e₁)`, on `c̃`, and of `(π, 2e₁)`, on `c̃₊`, are distinct singular points of class
`{.spacelike false 2}`, each with a link that is `IsPositiveGlue` and not `IsPositive`. The base point
`u = (π/2, 0)` is on `P₁`, `v = γ₀ u ≠ u` has the same class, and this class is a regular point, in the source of
a chart; so is the class of the point `(4, 0)` of `D`. The identity of `𝒯(0, 1)` is an isomorphism between
the structures at `δ = 1` and `δ = 1/2`. -/
theorem adsTachyonSpace_singular_instance :
    let A := adsTachyonSpaceStructure 0 one_pos
    IsSingularAdSSpacetime (AdSTachyonSpace 0 1) A ∧
    (∃ a b : closure (adsBTZOther 0 1), (a : AdSCover 2) = mk 0 ((2 : ℝ) • eSp 0) ∧
      (b : AdSCover 2) = mk π ((2 : ℝ) • eSp 0) ∧
      AdSTachyonSpace.mk 0 1 a ≠ AdSTachyonSpace.mk 0 1 b ∧
      ∀ x, (x = AdSTachyonSpace.mk 0 1 a ∨ x = AdSTachyonSpace.mk 0 1 b) →
        x ∈ A.sing ∧ A.HasLineClass x {.spacelike false 2} ∧
        ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
          A.IsSingLinePointVia x Δ ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive) ∧
    (∃ u v w : closure (adsBTZOther 0 1), (u : AdSCover 2) = mk (π / 2) 0 ∧
      (u : AdSCover 2) ∈ adsBTZHalfPlane 0 ∧ (v : AdSCover 2) = adsBTZMap 1 u ∧ u ≠ v ∧
      AdSTachyonSpace.mk 0 1 u = AdSTachyonSpace.mk 0 1 v ∧
      (w : AdSCover 2) = mk 4 0 ∧ (w : AdSCover 2) ∈ adsBTZOther 0 1 ∧
      ∀ z, (z = AdSTachyonSpace.mk 0 1 u ∨ z = AdSTachyonSpace.mk 0 1 w) →
        z ∉ A.sing ∧ ∃ e ∈ A.atlas, z ∈ e.source) ∧
    (adsTachyonSpaceStructureOf 0 (ζ := 1) (δ := 1) one_pos one_pos).IsIso
      (adsTachyonSpaceStructureOf 0 (ζ := 1) (δ := 1 / 2) one_pos one_half_pos)
      (OpenPartialHomeomorph.refl _) := by
  intro A
  obtain ⟨⟨hs, -⟩, -, -, -, ⟨hA, -, -⟩, -, -, -, hc, ha, hδ, -⟩ :=
    adsTachyonSpace_singular 0 one_pos
  obtain ⟨⟨a, b, ea, eb, ha1, hb1, hab⟩, ⟨u, v, eu, hu, ev, -, huv, huv', -, -, hu', -⟩,
    ⟨w, ew, hw, -, hw', -⟩⟩ := adsTachyonSpace_instance
  refine ⟨hA, ⟨a, b, ea, eb, hab, ?_⟩, ⟨u, v, w, eu, hu, ev, huv, huv', ew, hw, ?_⟩,
    hδ _ _ _ _⟩
  · intro x hx
    have hx' : x ∈ AdSTachyonSpace.pastLine 0 1 ∪ AdSTachyonSpace.futureLine 0 1 := by
      rcases hx with rfl | rfl
      · exact Or.inl ha1
      · exact Or.inr hb1
    obtain ⟨h1, h2⟩ := hc x hx'
    have h3 : x ∈ A.sing := hs.symm.subset hx'
    obtain ⟨-, L, _, C, Δ, h4⟩ := isSingLinePoint_adsTachyonSpace 0 one_pos one_pos h3
    exact ⟨h3, ha ▸ h1, L, inferInstance, C, Δ, h4, (h2 L _ C Δ h4).2⟩
  · intro z hz
    have hz' : z ∉ A.sing := by
      rw [hs]
      rcases hz with rfl | rfl
      · exact hu'
      · exact hw'
    exact ⟨hz', A.exists_chart hz'⟩

end GX
