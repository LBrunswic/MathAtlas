import GX.BBS.AdSBTZLineChart
import GX.BBS.AdSLocTrans
import GX.BBS.ClassisingAssembly
import GX.BBS.SingularLinesTypeOpen

/-!
# The singular AdS spacetime `ℬ` (BBS § 3.7): `E/⟨γ₀⟩` with its two singular lines adjoined, `c` BTZ-like past and `c₊` BTZ-like future, no interaction

Target `T-bbs-ads-btz-singular` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N62 § 3; DEC-254, DEC-275 (b), DEC-280 (a), DEC-315, DEC-317). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.1370–1377 and `bbsrem:open_domain_intersection_future`
(l.1379–1391). No label is marked: a general geodesic `c`, the metric of [BTZ] (l.1383–1384) and
`ζ < 0` are not here (SCOPE (a), (b), (c); the first and the third are in `GX.BBS.AdSGeneralBTZ`, the second in
`GX.BBS.AdSBTZMetric`, where the remark is marked). 0 `sorry`, standard axioms only.

> The resulting space is a manifold $\mathcal{B}$ containing two singular lines, that we abusively
> still denote $c$ and $c_+$, and is locally $\AdS_3$ outside $c$, $c_+$. (l.1373–1374)
>
> Observe that every point of $\mathcal{B}$ lies in the past of the singular line corresponding to
> $c_+$ and in the future of the singular line corresponding to $c$. It follows easily that $c$ is a
> BTZ-like past singularity, and that $c_+$ is a BTZ-like future singularity. (l.1375–1377)
>
> The singular spacetime $\mathcal{B}$ is obtained by adjoining to this BTZ black-hole two singular
> lines […] in which $c_+$ and $c$ can be naturally considered respectively as the future singularity
> and the past singularity. (l.1386–1388)

## Main declarations

Every `φ₁` and `ζ > 0`; `ℬ = GX.AdSBTZSpace φ₁ ζ`, `c = pastLine`, `c₊ = futureLine`.

* **The structure of record** (DEC-317): **`GX.adsBTZSpaceStructure φ₁ hζ`**, a
  `SingularKStructure (−1) ℬ`. Its charts are the charts of the glued `W` (`GX.adsTachyonW`, DEC-280
  (a)) carried by the inverse of `GX.adsBTZSpaceRegularHomeo` (`GX.adsBTZSpaceGluedIncl`, through the
  general `GX.SingularChartStructure.carry`), its singular set is **exactly `c ∪ c₊`**
  (`GX.adsBTZSpaceStructureOf_sing`). The width `δ` of the gluing strip is a parameter of
  `GX.adsBTZSpaceStructureOf`; the record takes `δ = ζ/2`, and the identity of `ℬ` is an isomorphism
  between two `δ` (`GX.isIso_adsBTZSpaceStructureOf`).
* **« Locally `AdS₃` outside `c`, `c₊` »**: the class map `E → ℬ`, `E ⊂ ũAdS₃`, is near every point an
  isomorphism of structures (`GX.exists_isIso_adsBTZClassOf`).
* **The line charts**: for every circle `L` with developing data `Δ` of the line of `η = ±1`
  (`IsBTZLine`), `lineHomeo` is an isomorphism of `e(𝔢(L))` onto the open set `{η x₀ > −1}` of `ℬ`
  (**`GX.GammaLinkCircle.DevData.IsBTZLine.isIso_lineChart`**, `…lineChart_target`).
* **`ℬ` is a singular AdS spacetime** (`bbsdef:singular_ads_spacetime_manifold`): a 3-manifold
  (`GX.isTopologicalManifold_adsBTZSpace`), in the centred form
  (`GX.isSingularKSpacetimeCentred_adsBTZSpace`) and in the printed one, a neighbourhood isomorphic to
  the whole of `e(Σ)` (**`GX.isSingularKSpacetimeLiteral_adsBTZSpace`**); both imply
  `GX.IsSingularAdSSpacetime`.
* **Two singular lines, no interaction**: `c` and `c₊` are singular lines
  (`GX.isSingularLine_adsBTZLine`), every singular line lies in one of them
  (`GX.isSingularLine_subset_adsBTZSpace`), no point is an interaction
  (`GX.not_isInteraction_adsBTZSpace`).
* **The types** (l.1376–1377): every point of `c` is of class `LinkType.btzPast.antiClass = {btzPast}`,
  every point of `c₊` of class `{btzFuture}` (**`GX.hasLineClass_adsBTZLine`**); every link of such a
  point, in any local model, has that type (`GX.linkType_eq_adsBTZLine`).
* **Past and future in `ℬ`**: near a point of `c` there is no local past, near a point of `c₊` no local
  future (`GX.adsBTZLine_local_futures`); and l.1375–1376 in `ℬ` itself (**`GX.adsBTZSpace_futures`**):
  `J⁻(c₊) = ℬ = J⁺(c)`, `I⁺(c) = ℬ ∖ c`, `I⁻(c₊) = ℬ ∖ c₊`, `I⁻(c) = I⁺(c₊) = ∅`.
  These are the relations of record, chains of curves. In `ℬ` a chain of time-like curves is one
  time-like curve (**`GX.adsBTZSpace_lt_iff_chronFuture`**), so the same holds for the printed `I^±`,
  `J^±` of l.1035–1037, the extremities of one curve (**`GX.adsBTZSpace_futures_printed`**).
* **Independence of `φ₁`**: `GX.adsBTZSpaceChange` is an isomorphism `ℬ(φ₁) → ℬ(φ₁′)`
  (`GX.isIso_adsBTZSpaceChange`) carrying `c` to `c` and `c₊` to `c₊`.
* **The statement in one theorem**: **`GX.adsBTZSpace_singular`**. **Instance**
  (`GX.adsBTZSpace_singular_instance`): `φ₁ = 0`, `ζ = 1`, with a point on each line and a regular one.

## In which sense « past » and « future »

A homeomorphism of `ℬ` exchanges `c` and `c₊` (`h ↦ −h` in `GX.adsBTZSpaceHomeo`; [r], not
formalized), so the topology alone does not tell them apart. The
structure does: its charts change in `G₋₁ = kGroup (−1) 2`, whose elements preserve the time
orientation of `X₋₁` (and `−id ∈ G₋₁`, by which the chart along `c₊` is read), and the class map
`E → ℬ` is a local isomorphism, so the time orientation of `ℬ` is that of `ũAdS₃`. On the links,
`btzPast` says that the developed image of `L` is `i⁺(ℓ(p))` (l.873–874), `btzFuture` that it is
`i⁻(ℓ(p))` (l.875–876). The flip `L ↦ L⁻` of a link fixes both types, and the class of a point is unique
(`HasLineClass.unique`), so no point of `c` is of class `{btzFuture}` and none of `c₊` of class
`{btzPast}`. In the causal relations of the structure (`GX.SingularChartStructure.precausality`, chains
of the curves of record), `I⁻(c) = ∅` and `I⁺(c₊) = ∅`.

« It follows easily » (l.1376): the paper goes from the futures to the types; here the types are proved
on the links, and the futures are proved from them and from `E = I⁺(c̃) ∩ I⁻(c̃₊)`.

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| `ℬ` (l.1372–1374) | ✓ `GX.AdSBTZSpace φ₁ ζ` (DEC-315), with the structure of DEC-317 |
| `c`, `c₊`, `P₁`, `P₂`, `W` (l.1370) | ⚠ strengthened: at the space-like geodesic of record `c̃ = adsInstLift` (DEC-275 (b)), `P₁ = P(φ₁)`, `P₂ = γ₀ P₁ = P(φ₁ + ζ)`: SCOPE (a) |
| « a hyperbolic element `γ₀` fixing every point in `c` » (l.1372) | ⚠ strengthened: `γ₀ = diag(1, B_ζ)`, `ζ > 0`, `W` on the side of increasing rapidity: SCOPE (c) |
| `φ₁` | ✓ every `φ₁` |
| « a singular AdS spacetime » (l.957–961) | ✓ `IsSingularAdSSpacetime`, and its literal form |
| « singular line », « interaction » (l.969–975) | ✓ `IsSingularLine`, `IsInteraction` (germ reading, DEC-253 (b)) |
| « BTZ-like past / future singularity » (l.873–876) | ✓ `LinkType.btzPast`, `.btzFuture` of the link, through the class of record (DEC-254) |
| « lies in the past / future of » (l.1375–1376) | ⚠ reading: the causal `J^±` for « every point »; for the chronological `I^±` it holds off the line itself, and only there. Proved for the relations of record (chains) and for the one-curve `I^±`, `J^±` of l.1035–1037 |
| `0 < δ`, `2δ ≤ ζ` | ✓ a parameter of the gluing, not in the paper; absent from `adsBTZSpaceStructure` |

## SCOPE (disclosed)

* **(a) Normalisation.** Everything is at the space-like geodesic of record `c̃ = adsInstLift`
  (DEC-275 (b)). The space `ℬ` of a general space-like geodesic `c` is homeomorphic to that of record, the lines
  going to the lines (`GX.adsGeneralData_printed`, `GX.BBS.AdSGeneralGeodesic`); the singular structure of this file
  is transported in `GX.BBS.AdSGeneralBTZ` (`GX.adsGeneralBTZ_structure`, `GX.AdSBTZData.space_singular`).
* **(b) Not here**: that `E/⟨γ₀⟩` is « precisely a static BTZ black-hole as first introduced by »
  [BTZ] (l.1383–1384), a comparison with the metric of that paper: for `ζ > 0`, `GX.adsBTZMetric_printed`
  (`GX.BBS.AdSBTZMetric`), in the reading of DEC-324.
* **(c)** `ζ < 0` is not stated here; it is `GX.AdSBTZData.ofRecord_neg_printed` (`GX.BBS.AdSGeneralBTZ`).
* **(d)** The causal relations of `ℬ` are a `Causal.Precausality`; that they form a
  `Causal.Causality` (open `I^±_U`) is not proved.
* **(e)** The readings of « 3-manifold », « AdS-isomorphic », `e(Σ)` are those of
  `GX.BBS.SingularAdS` and `GX.BBS.SingularLines`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`isPreconnected_iff_subset_of_disjoint_closed`, `OpenPartialHomeomorph`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX

open AdSCover AdSBTZDomain

/-! ## 1. Pushing a structure along an open partial homeomorphism -/

namespace SingularChartStructure

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **The structure carried by `ψ : N ⇀ M`**: the charts are the charts of `A` read through `ψ`,
the singular set is everything they do not cover (the points of `A.sing`'s image, and the points
outside `ψ.target`). -/
def carry (A : SingularChartStructure G X N) (ψ : OpenPartialHomeomorph N M) :
    SingularChartStructure G X M where
  sing := (ψ '' (ψ.source ∩ A.singᶜ))ᶜ
  atlas := (fun a => ψ.symm.trans a) '' A.atlas
  compatible := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine symm_trans_mem_gxGroupoid fun x hx => ?_
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
      mem_preimage] at hx
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible a ha b hb) hx.1.2 hx.2.2
    exact ⟨g, (ψ.continuousAt_symm hx.1.1).eventually hg⟩
  support_eq := by
    rw [compl_compl, ← A.support_eq]
    ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨a, ha, rfl⟩, hx⟩ := mem_support.1 hx
      obtain ⟨hx, hxa⟩ : x ∈ ψ.target ∧ ψ.symm x ∈ a.source := by
        rwa [OpenPartialHomeomorph.trans_source] at hx
      exact ⟨ψ.symm x, ⟨ψ.map_target hx, mem_support.2 ⟨a, ha, hxa⟩⟩, ψ.right_inv hx⟩
    · rintro ⟨y, ⟨hy, hya⟩, rfl⟩
      obtain ⟨a, ha, hya⟩ := mem_support.1 hya
      refine mem_support.2 ⟨_, ⟨a, ha, rfl⟩, ?_⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨ψ.map_source hy, by rw [mem_preimage, ψ.left_inv hy]; exact hya⟩

theorem carry_sing (A : SingularChartStructure G X N) (ψ : OpenPartialHomeomorph N M) :
    (A.carry ψ).sing = (ψ '' (ψ.source ∩ A.singᶜ))ᶜ := rfl

/-- **`ψ` is an isomorphism of `A` onto the carried structure.** -/
theorem isIso_carry (A : SingularChartStructure G X N) (ψ : OpenPartialHomeomorph N M) :
    A.IsIso (A.carry ψ) ψ := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [carry_sing, mem_compl_iff, not_iff_comm]
    constructor
    · exact fun h => ⟨x, ⟨hx, h⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hys⟩, h⟩
      rwa [ψ.injOn hy hx h] at hys
  · rintro x hx - e he hxe _ ⟨a, ha, rfl⟩ hxa
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
      mem_preimage, ψ.left_inv hx] at hxa
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he a ha) hxe hxa.2
    refine ⟨g, ?_⟩
    filter_upwards [hg, ψ.open_source.mem_nhds hx] with y hy hys
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ψ.left_inv hys, hy]

/-- **Off the singular set, being an isomorphism is local**: a map matching the singular sets is an
isomorphism as soon as, near every regular point of its source, it agrees with one. -/
theorem isIso_of_eventually_eq_reg {A : SingularChartStructure G X M}
    {B : SingularChartStructure G X N} {φ : OpenPartialHomeomorph M N}
    (hs : ∀ x ∈ φ.source, φ x ∈ B.sing ↔ x ∈ A.sing)
    (h : ∀ x ∈ φ.source, x ∉ A.sing → ∃ ψ : OpenPartialHomeomorph M N, x ∈ ψ.source ∧
      (∀ᶠ y in 𝓝 x, φ y = ψ y) ∧ A.IsIso B ψ) : A.IsIso B φ := by
  refine ⟨hs, fun x hx hxs e he hxe e' he' hxe' => ?_⟩
  obtain ⟨ψ, hxψ, hev, hψ⟩ := h x hx hxs
  rw [hev.self_of_nhds] at hxe'
  obtain ⟨g, hg⟩ := hψ.2 x hxψ hxs e he hxe e' he' hxe'
  exact ⟨g, (hev.and hg).mono fun y ⟨h1, h2⟩ => by rw [h1, h2]⟩

end SingularChartStructure

/-! ## 2. The singular AdS structure of record on `ℬ` -/

section Structure

variable (φ₁ : ℝ) {ζ δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ ζ)

/-- `c ∪ c₊` is closed in `ℬ`; this is its complement, as an open set. -/
def adsBTZSpaceRegOpens (hζ : 0 < ζ) : Opens (AdSBTZSpace φ₁ ζ) :=
  ⟨(AdSBTZSpace.pastLine φ₁ ζ ∪ AdSBTZSpace.futureLine φ₁ ζ)ᶜ,
    ((AdSBTZSpace.isClosed_lines φ₁ hζ).1.union (AdSBTZSpace.isClosed_lines φ₁ hζ).2).isOpen_compl⟩

theorem nonempty_adsBTZSpaceRegOpens (hζ : 0 < ζ) : Nonempty (adsBTZSpaceRegOpens φ₁ hζ) :=
  ⟨(adsBTZSpaceOrbitsHomeo φ₁ (half_pos hζ) (by linarith : 2 * (ζ / 2) ≤ ζ)).symm
    (orbitMk (Multiplicative ℤ) (adsBTZBase ζ))⟩

/-- **The inverse of `GX.adsBTZSpaceRegularHomeo` as an open embedding of the glued `W` in `ℬ`**, with
image the complement of `c ∪ c₊`. -/
def adsBTZSpaceGluedIncl :
    OpenPartialHomeomorph (adsTachyonW φ₁ hδ h2δ).Space (AdSBTZSpace φ₁ ζ) :=
  (adsBTZSpaceRegularHomeo φ₁ hδ h2δ).symm.toOpenPartialHomeomorph.trans
    ((adsBTZSpaceRegOpens φ₁ (show 0 < ζ by linarith)).openPartialHomeomorphSubtypeCoe
      (nonempty_adsBTZSpaceRegOpens φ₁ _))

theorem adsBTZSpaceGluedIncl_source : (adsBTZSpaceGluedIncl φ₁ hδ h2δ).source = univ := by
  rw [adsBTZSpaceGluedIncl, OpenPartialHomeomorph.trans_source]
  simp only [Homeomorph.toOpenPartialHomeomorph_source,
    Opens.openPartialHomeomorphSubtypeCoe_source]
  exact univ_inter _

theorem adsBTZSpaceGluedIncl_apply (s : (adsTachyonW φ₁ hδ h2δ).Space) :
    adsBTZSpaceGluedIncl φ₁ hδ h2δ s = ((adsBTZSpaceRegularHomeo φ₁ hδ h2δ).symm s).1 := rfl

/-- **The structure with the parameter `δ` of the gluing** (`0 < δ`, `2δ ≤ ζ`): the charts of the
glued `W` carried by `GX.adsBTZSpaceRegularHomeo`. -/
def adsBTZSpaceStructureOf : SingularKStructure (-1) (AdSBTZSpace φ₁ ζ) :=
  (adsTachyonW φ₁ hδ h2δ).glued.carry (adsBTZSpaceGluedIncl φ₁ hδ h2δ)

/-- **The singular AdS structure of record on `ℬ`** (DEC-317), at `δ = ζ/2`; the choice of `δ` does
not matter (`GX.isIso_adsBTZSpaceStructureOf`). -/
def adsBTZSpaceStructure (hζ : 0 < ζ) : SingularKStructure (-1) (AdSBTZSpace φ₁ ζ) :=
  adsBTZSpaceStructureOf φ₁ (half_pos hζ) (by linarith : 2 * (ζ / 2) ≤ ζ)

/-- **The singular set is exactly `c ∪ c₊`.** -/
theorem adsBTZSpaceStructureOf_sing : (adsBTZSpaceStructureOf φ₁ hδ h2δ).sing =
    AdSBTZSpace.pastLine φ₁ ζ ∪ AdSBTZSpace.futureLine φ₁ ζ := by
  rw [adsBTZSpaceStructureOf, SingularChartStructure.carry_sing, AdSTachyonData.glued_sing,
    compl_empty, inter_univ, adsBTZSpaceGluedIncl_source, compl_eq_comm]
  ext x
  constructor
  · intro hx
    exact ⟨adsBTZSpaceRegularHomeo φ₁ hδ h2δ ⟨x, hx⟩, trivial, by
      rw [adsBTZSpaceGluedIncl_apply, Homeomorph.symm_apply_apply]⟩
  · rintro ⟨s, -, rfl⟩
    exact ((adsBTZSpaceRegularHomeo φ₁ hδ h2δ).symm s).2

theorem adsBTZSpaceGluedIncl_target : (adsBTZSpaceGluedIncl φ₁ hδ h2δ).target =
    (AdSBTZSpace.pastLine φ₁ ζ ∪ AdSBTZSpace.futureLine φ₁ ζ)ᶜ := by
  rw [← adsBTZSpaceStructureOf_sing φ₁ hδ h2δ, adsBTZSpaceStructureOf,
    SingularChartStructure.carry_sing, compl_compl, AdSTachyonData.glued_sing, compl_empty,
    inter_univ, OpenPartialHomeomorph.image_source_eq_target]

/-- The glued `W` embeds in `ℬ` as the regular part, by an isomorphism of structures. -/
theorem isIso_adsBTZSpaceGluedIncl : (adsTachyonW φ₁ hδ h2δ).glued.IsIso
    (adsBTZSpaceStructureOf φ₁ hδ h2δ) (adsBTZSpaceGluedIncl φ₁ hδ h2δ) :=
  SingularChartStructure.isIso_carry _ _

/-- The class in `ℬ` of a point of `E`, through `E/⟨γ₀⟩` and the glued `W`. -/
theorem adsBTZClass_eq_gluedIncl (hζ : 0 < ζ) (w : AdSBTZDomain ζ) :
    adsBTZClass φ₁ hζ w.pt = adsBTZSpaceGluedIncl φ₁ hδ h2δ
      ((adsBTZRegularHomeo φ₁ hδ h2δ).symm (orbitMk (Multiplicative ℤ) w)) := by
  obtain ⟨q, hq⟩ := AdSBTZSpace.mk_surjective φ₁ ζ (adsBTZClass φ₁ hζ w.pt)
  obtain ⟨n, hn⟩ := (adsBTZClass_eq_mk_iff φ₁ hζ (Or.inl w.pt_mem) q).1 hq.symm
  have hqE : (q : AdSCover 2) ∈ adsGeodDomain := hn ▸ adsBTZMap_mem _ w.pt_mem
  have hq' := (AdSBTZSpace.mk_mem_compl_lines_iff φ₁ hζ q).2 hqE
  have h1 := adsBTZSpaceOrbitsHomeo_mk φ₁ hδ h2δ q hqE hq'
  have h2 : orbitMk (Multiplicative ℤ) w =
      orbitMk (Multiplicative ℤ) (AdSBTZDomain.mk (q : AdSCover 2) hqE) :=
    (orbitMk_mk_eq_iff w.pt_mem hqE).2 ⟨n, hn⟩
  rw [h2, ← h1, adsBTZSpaceOrbitsHomeo, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
    adsBTZSpaceGluedIncl_apply, Homeomorph.symm_apply_apply]
  exact hq.symm

/-- **The class map `E → ℬ` is a local isomorphism at every point** (l.1374, « locally `AdS₃` outside
`c`, `c₊` »): `E` with the structure of `ũAdS₃`. -/
theorem exists_isIso_adsBTZClassOf (hζ : 0 < ζ) (w : AdSBTZDomain ζ) :
    ∃ ψ : OpenPartialHomeomorph (AdSBTZDomain ζ) (AdSBTZSpace φ₁ ζ),
      w ∈ ψ.source ∧ (∀ v, ψ v = adsBTZClass φ₁ hζ v.pt) ∧
      (adsBTZStructure ζ).IsIso (adsBTZSpaceStructureOf φ₁ hδ h2δ) ψ := by
  obtain ⟨ψ, hw, hψ, hI⟩ := exists_isIso_adsBTZ hζ.ne' w
  refine ⟨(ψ.trans (adsBTZRegularHomeo φ₁ hδ h2δ).symm.toOpenPartialHomeomorph).trans
    (adsBTZSpaceGluedIncl φ₁ hδ h2δ), ?_, fun v => ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, adsBTZSpaceGluedIncl_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    exact hw
  · rw [adsBTZClass_eq_gluedIncl φ₁ hδ h2δ hζ, OpenPartialHomeomorph.coe_trans,
      Function.comp_apply, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hψ]
    rfl
  · exact (hI.trans (isIso_adsBTZRegularHomeo φ₁ hδ h2δ hζ.ne').symm).trans
      (isIso_adsBTZSpaceGluedIncl φ₁ hδ h2δ)

/-- Every regular point of `ℬ` is the class of a point of `E`. -/
theorem exists_adsBTZClass_eq (hζ : 0 < ζ) {x : AdSBTZSpace φ₁ ζ}
    (hx : x ∉ AdSBTZSpace.pastLine φ₁ ζ ∪ AdSBTZSpace.futureLine φ₁ ζ) :
    ∃ w : AdSBTZDomain ζ, adsBTZClass φ₁ hζ w.pt = x := by
  obtain ⟨q, rfl⟩ := AdSBTZSpace.mk_surjective φ₁ ζ x
  exact ⟨AdSBTZDomain.mk q ((AdSBTZSpace.mk_mem_compl_lines_iff φ₁ hζ q).1 hx),
    adsBTZClass_coe φ₁ hζ q⟩

end Structure

/-! ## 3. Independence of `φ₁` and of `δ` -/

section Change

variable (φ₁ : ℝ) {ζ δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ ζ)
  (φ₁' : ℝ) {δ' : ℝ} (hδ' : 0 < δ') (h2δ' : 2 * δ' ≤ ζ) (hζ : 0 < ζ)

/-- The change of `φ₁` keeps the class of every point. -/
theorem adsBTZSpaceChange_class (w : AdSCover 2) :
    adsBTZSpaceChange φ₁ hζ φ₁' (adsBTZClass φ₁ hζ w) = adsBTZClass φ₁' hζ w := by
  simp [adsBTZSpaceChange, adsBTZClass]

/-- The change of `φ₁` carries `c` to `c` and `c₊` to `c₊`. -/
theorem adsBTZSpaceChange_mem_line_iff (x : AdSBTZSpace φ₁ ζ) :
    (adsBTZSpaceChange φ₁ hζ φ₁' x ∈ AdSBTZSpace.pastLine φ₁' ζ ↔
      x ∈ AdSBTZSpace.pastLine φ₁ ζ) ∧
    (adsBTZSpaceChange φ₁ hζ φ₁' x ∈ AdSBTZSpace.futureLine φ₁' ζ ↔
      x ∈ AdSBTZSpace.futureLine φ₁ ζ) := by
  have key : ∀ (φ : ℝ) (y : AdSBTZSpace φ ζ),
      (y ∈ AdSBTZSpace.pastLine φ ζ ↔ (adsBTZSpaceHomeo φ hζ y).1 = southPole) ∧
      (y ∈ AdSBTZSpace.futureLine φ ζ ↔ (adsBTZSpaceHomeo φ hζ y).1 = northPole) := fun φ y => by
    rw [← (adsBTZSpaceHomeo φ hζ).injective.mem_set_image, adsBTZSpaceHomeo_image_pastLine,
      ← (adsBTZSpaceHomeo φ hζ).injective.mem_set_image (s := AdSBTZSpace.futureLine φ ζ),
      adsBTZSpaceHomeo_image_futureLine]
    simp [mem_prod]
  have h : adsBTZSpaceHomeo φ₁' hζ (adsBTZSpaceChange φ₁ hζ φ₁' x) = adsBTZSpaceHomeo φ₁ hζ x := by
    simp [adsBTZSpaceChange]
  rw [(key φ₁' _).1, (key φ₁' _).2, h, (key φ₁ x).1, (key φ₁ x).2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **The structure does not depend on `φ₁` nor on `δ`**: the homeomorphism `ℬ(φ₁) ≃ₜ ℬ(φ₁′)` of
`GX.adsBTZSpaceChange` is an isomorphism of singular AdS structures. -/
theorem isIso_adsBTZSpaceChange :
    (adsBTZSpaceStructureOf φ₁ hδ h2δ).IsIso (adsBTZSpaceStructureOf φ₁' hδ' h2δ')
      (adsBTZSpaceChange φ₁ hζ φ₁').toOpenPartialHomeomorph := by
  refine SingularChartStructure.isIso_of_eventually_eq_reg (fun x _ => ?_) fun x _ hx => ?_
  · rw [adsBTZSpaceStructureOf_sing, adsBTZSpaceStructureOf_sing]
    obtain ⟨h1, h2⟩ := adsBTZSpaceChange_mem_line_iff φ₁ φ₁' hζ x
    exact or_congr h1 h2
  · rw [adsBTZSpaceStructureOf_sing] at hx
    obtain ⟨w, rfl⟩ := exists_adsBTZClass_eq φ₁ hζ hx
    obtain ⟨ψ, hw, hψ, hI⟩ := exists_isIso_adsBTZClassOf φ₁ hδ h2δ hζ w
    obtain ⟨ψ', hw', hψ', hI'⟩ := exists_isIso_adsBTZClassOf φ₁' hδ' h2δ' hζ w
    have hx' : adsBTZClass φ₁ hζ w.pt ∈ ψ.target := hψ w ▸ ψ.map_source hw
    have hx2 : ψ.symm (adsBTZClass φ₁ hζ w.pt) = w := by rw [← hψ w, ψ.left_inv hw]
    refine ⟨ψ.symm.trans ψ', ?_, ?_, hI.symm.trans hI'⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hx', by rw [mem_preimage, hx2]; exact hw'⟩
    · filter_upwards [ψ.open_target.mem_nhds hx'] with y hy
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hψ' _]
      conv_lhs => rw [← ψ.right_inv hy, hψ]
      exact adsBTZSpaceChange_class φ₁ φ₁' hζ _

/-- At a fixed `φ₁`, the identity of `ℬ` is an isomorphism between the structures for two `δ`. -/
theorem isIso_adsBTZSpaceStructureOf :
    (adsBTZSpaceStructureOf φ₁ hδ h2δ).IsIso (adsBTZSpaceStructureOf φ₁ hδ' h2δ')
      (OpenPartialHomeomorph.refl _) := by
  have hζ : 0 < ζ := by linarith
  refine (SingularChartStructure.isIso_congr (by simp) ?_).1
    (isIso_adsBTZSpaceChange φ₁ hδ h2δ φ₁ hδ' h2δ' hζ)
  funext x
  simp [adsBTZSpaceChange]

end Change

/-! ## 4. The line charts are isomorphisms -/

section LineIso

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {η ζ δ : ℝ}
  (φ₁ : ℝ)

/-- A chart of `E` is `π` followed by an element of `G₋₁`, near every point. -/
theorem adsBTZStructure_chart {b : OpenPartialHomeomorph (AdSBTZDomain ζ) (kModel (-1) 2)}
    (hb : b ∈ (adsBTZStructure ζ).atlas) {w : AdSBTZDomain ζ} (hw : w ∈ b.source) :
    ∃ g : kGroup (-1) 2, ∀ᶠ v in 𝓝 w, b v = g • adsCover v.pt := by
  obtain ⟨fb, hfb, hn, rfl⟩ := hb
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hw
  have hf1 : fb ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact hfb
  obtain ⟨g₁, hg₁⟩ := hf1 _ hw
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] at hg₁
  have e₁ : ∀ᶠ y : AdSBTZDomain ζ in 𝓝 w, adsCover y.pt = g₁ • fb y.pt :=
    AdSBTZDomain.continuous_pt.continuousAt.eventually hg₁
  refine ⟨g₁⁻¹, e₁.mono fun y h1 => ?_⟩
  rw [h1, inv_smul_smul]; rfl

namespace GammaLinkCircle.DevData.IsBTZLine

/-- **The line chart as an open partial homeomorphism** `e(𝔢(L)) ⇀ ℬ`, everywhere defined, with
image `{η x₀ > −1}`. -/
def lineChart (hζ : 0 < ζ) (h : Δ.IsBTZLine η ζ) :
    OpenPartialHomeomorph (Susp (BiSusp L)) (AdSBTZSpace φ₁ ζ) :=
  haveI : Nonempty L := C.nonempty
  haveI : Nonempty (Susp (BiSusp L)) := ⟨singLine L 0⟩
  ((isOpen_lt continuous_const (continuous_const.mul
    (AdSBTZSpace.continuous_x₀ φ₁ ζ))).isOpenEmbedding_subtypeVal.comp
      (h.lineHomeo φ₁ hζ).isOpenEmbedding).toOpenPartialHomeomorph _

variable (hζ : 0 < ζ) (h : Δ.IsBTZLine η ζ)

theorem lineChart_apply (z : Susp (BiSusp L)) :
    h.lineChart φ₁ hζ z = (h.lineHomeo φ₁ hζ z : AdSBTZSpace φ₁ ζ) := rfl

theorem lineChart_source : (h.lineChart φ₁ hζ).source = univ := rfl

theorem lineChart_target : (h.lineChart φ₁ hζ).target =
    {z | -1 < η * AdSBTZSpace.x₀ φ₁ ζ z} := by
  rw [← (h.lineChart φ₁ hζ).image_source_eq_target, lineChart_source, image_univ]
  ext z
  constructor
  · rintro ⟨x, rfl⟩; exact (h.lineHomeo φ₁ hζ x).2
  · intro hz
    exact ⟨(h.lineHomeo φ₁ hζ).symm ⟨z, hz⟩, by rw [lineChart_apply]; simp⟩

/-- **`lineHomeo` is an isomorphism of singular AdS structures** from `e(𝔢(L))` onto the open set
`{η x₀ > −1}` of `ℬ`. -/
theorem isIso_lineChart (hδ : 0 < δ) (h2δ : 2 * δ ≤ ζ) :
    (Δ.liftedSusp.kSuspStructure (-1)).IsIso (adsBTZSpaceStructureOf φ₁ hδ h2δ)
      (h.lineChart φ₁ hζ) := by
  haveI : Nonempty L := C.nonempty
  have hs : ∀ z, h.lineChart φ₁ hζ z ∈ (adsBTZSpaceStructureOf φ₁ hδ h2δ).sing ↔
      z ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun z => by
    rw [adsBTZSpaceStructureOf_sing, Δ.kSuspStructure_sing_eq, ← h.lineHomeo_mem_line_iff φ₁ hζ z,
      lineChart_apply]
    have hd := fun hz => Set.disjoint_left.1 (disjoint_adsBTZLine_neg φ₁ hζ h.sign) hz
      (h.lineHomeo φ₁ hζ z).2
    rcases h.sign with rfl | rfl
    · rw [adsBTZLine, if_neg (by norm_num)] at hd
      rw [adsBTZLine, if_pos rfl]
      exact or_iff_left hd
    · rw [adsBTZLine, if_pos (by norm_num)] at hd
      rw [adsBTZLine, if_neg (by norm_num)]
      exact or_iff_right hd
  refine ⟨fun z _ => hs z, ?_⟩
  rintro z - hz _ ⟨χ, hχ, rfl⟩ hzχ e' he' hze'
  obtain ⟨g, f, hf, hev⟩ := h.lineHomeo_reads_kConeChart φ₁ hζ hδ h2δ hχ hzχ
  -- `lineHomeo z = [f z]`
  have hcl : ∀ᶠ y in 𝓝 z, h.lineChart φ₁ hζ y = adsBTZClass φ₁ hζ (f y).pt := by
    filter_upwards [hev] with y hy0
    obtain ⟨⟨hy, hy2⟩, -⟩ := hy0
    rw [adsBTZClass_eq_gluedIncl φ₁ hδ h2δ hζ, ← hy2, adsBTZSpaceOrbitsHomeo,
      Homeomorph.trans_apply, Homeomorph.symm_apply_apply, adsBTZSpaceGluedIncl_apply,
      Homeomorph.symm_apply_apply]
    rfl
  obtain ⟨ψ, hw, hψ, hI⟩ := exists_isIso_adsBTZClassOf φ₁ hδ h2δ hζ (f z)
  obtain ⟨b, hb, hwb⟩ := (adsBTZStructure ζ).exists_chart (x := f z) (by simp)
  obtain ⟨g₂, hg₂⟩ := adsBTZStructure_chart hb hwb
  rw [hcl.self_of_nhds, ← hψ] at hze'
  obtain ⟨g₁, hg₁⟩ := hI.2 (f z) hw (by simp) b hb hwb e' he' hze'
  refine ⟨g₁ * g₂ * g, ?_⟩
  filter_upwards [hev, hcl, hf.eventually hg₁, hf.eventually hg₂] with y h1 h2 h3 h4
  rw [h2, ← hψ, h3, h4, h1.2, mul_smul, mul_smul]

end GammaLinkCircle.DevData.IsBTZLine

end LineIso

/-! ## 5. `ℬ` is a singular AdS spacetime, with two singular lines and no interaction -/

section Spacetime

variable (φ₁ : ℝ) {ζ δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ ζ) (hζ : 0 < ζ)

include hζ in
/-- **`ℬ` is a topological 3-manifold** (l.1373, « the resulting space is a manifold »), at the
points of `c` and `c₊` too: `{x₀ > −1}` and `{x₀ < 1}` cover it and are `≃ₜ ℝ³`. -/
theorem isTopologicalManifold_adsBTZSpace : IsTopologicalManifold 3 (AdSBTZSpace φ₁ ζ) := by
  refine ⟨t2Space_adsBTZSpace φ₁ hζ, fun x => ?_⟩
  obtain ⟨η, hη, hx⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ -1 < η * AdSBTZSpace.x₀ φ₁ ζ x := by
    rcases lt_or_ge (AdSBTZSpace.x₀ φ₁ ζ x) 1 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨L, _, C, Δ, h⟩ := exists_isBTZLine hη hζ
  refine ⟨(h.lineChart φ₁ hζ).symm.trans (suspHomeoR3 (BiSusp.homeomorphSph2
    (Classical.choice C.isCircle))).toOpenPartialHomeomorph, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, h.lineChart_target]
  exact ⟨hx, trivial⟩

theorem mem_adsBTZSpaceStructureOf_sing_iff (x : AdSBTZSpace φ₁ ζ) :
    x ∈ (adsBTZSpaceStructureOf φ₁ hδ h2δ).sing ↔
      ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ x ∈ adsBTZLine φ₁ ζ η := by
  rw [adsBTZSpaceStructureOf_sing]
  constructor
  · rintro (h | h)
    · exact ⟨1, Or.inl rfl, by rwa [adsBTZLine, if_pos rfl]⟩
    · exact ⟨-1, Or.inr rfl, by rwa [adsBTZLine, if_neg (by norm_num)]⟩
  · rintro ⟨η, rfl | rfl, h⟩
    · rw [adsBTZLine, if_pos rfl] at h; exact Or.inl h
    · rw [adsBTZLine, if_neg (by norm_num)] at h; exact Or.inr h

/-- **`ℬ` is a singular AdS spacetime, in the printed words of l.959–960**: every point of `c ∪ c₊`
has a neighbourhood isomorphic to the whole of `e(𝔢(L))`. -/
theorem isSingularKSpacetimeLiteral_adsBTZSpace :
    IsSingularKSpacetimeLiteral (-1) (AdSBTZSpace φ₁ ζ) (adsBTZSpaceStructureOf φ₁ hδ h2δ) := by
  have hζ : 0 < ζ := by linarith
  refine ⟨isTopologicalManifold_adsBTZSpace φ₁ hζ, fun x hx => ?_⟩
  obtain ⟨η, hη, hx⟩ := (mem_adsBTZSpaceStructureOf_sing_iff φ₁ hδ h2δ x).1 hx
  obtain ⟨L, _, C, Δ, h⟩ := exists_isBTZLine hη hζ
  refine ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface,
    (h.lineChart φ₁ hζ).symm, ?_, rfl, (h.isIso_lineChart φ₁ hζ hδ h2δ).symm⟩
  rw [OpenPartialHomeomorph.symm_source, h.lineChart_target]
  exact adsBTZLine_subset φ₁ hζ hη hx

/-- **Every point of the line of `η` is a singular-line point with link `𝔢(L)`**, for every circle `L`
of `GX.GammaLinkCircle.DevData.IsBTZLine`. -/
theorem GammaLinkCircle.DevData.IsBTZLine.isSingLinePointVia {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData} {η : ℝ} (h : Δ.IsBTZLine η ζ) {x : AdSBTZSpace φ₁ ζ}
    (hx : x ∈ adsBTZLine φ₁ ζ η) : (adsBTZSpaceStructureOf φ₁ hδ h2δ).IsSingLinePointVia x Δ := by
  have hζ : 0 < ζ := by linarith
  refine (h.isIso_lineChart φ₁ hζ hδ h2δ).symm.isSingLinePointVia ?_
    ((mem_adsBTZSpaceStructureOf_sing_iff φ₁ hδ h2δ x).2 ⟨η, h.sign, hx⟩)
  rw [OpenPartialHomeomorph.symm_source, h.lineChart_target]
  exact adsBTZLine_subset φ₁ hζ h.sign hx

/-- The centred form: every singular point goes to the vertex of `e(𝔢(L))`. -/
theorem isSingularKSpacetimeCentred_adsBTZSpace :
    IsSingularKSpacetimeCentred (-1) (AdSBTZSpace φ₁ ζ) (adsBTZSpaceStructureOf φ₁ hδ h2δ) := by
  have hζ : 0 < ζ := by linarith
  refine ⟨isTopologicalManifold_adsBTZSpace φ₁ hζ, fun x hx => ?_⟩
  obtain ⟨η, hη, hx⟩ := (mem_adsBTZSpaceStructureOf_sing_iff φ₁ hδ h2δ x).1 hx
  obtain ⟨L, _, C, Δ, h⟩ := exists_isBTZLine hη hζ
  obtain ⟨φ, h1, h2, h3⟩ := h.isSingLinePointVia φ₁ hδ h2δ hx
  exact ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, φ, h1, h2, h3⟩

theorem isSingLinePoint_adsBTZSpace {x : AdSBTZSpace φ₁ ζ}
    (hx : x ∈ (adsBTZSpaceStructureOf φ₁ hδ h2δ).sing) :
    (adsBTZSpaceStructureOf φ₁ hδ h2δ).IsSingLinePoint x := by
  obtain ⟨η, hη, hx'⟩ := (mem_adsBTZSpaceStructureOf_sing_iff φ₁ hδ h2δ x).1 hx
  obtain ⟨L, _, C, Δ, h⟩ := exists_isBTZLine hη (show 0 < ζ by linarith)
  exact ⟨hx, L, inferInstance, C, Δ, h.isSingLinePointVia φ₁ hδ h2δ hx'⟩

/-- **`ℬ` has no interaction.** -/
theorem not_isInteraction_adsBTZSpace (x : AdSBTZSpace φ₁ ζ) :
    ¬ (adsBTZSpaceStructureOf φ₁ hδ h2δ).IsInteraction x := by
  rw [SingularChartStructure.isInteraction_iff]
  exact fun ⟨hx, h⟩ => h (isSingLinePoint_adsBTZSpace φ₁ hδ h2δ hx)

include hζ in
theorem isConnected_adsBTZLine {η : ℝ} (hη : η = 1 ∨ η = -1) :
    IsConnected (adsBTZLine φ₁ ζ η) := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isBTZLine hη hζ
  haveI : Nonempty L := C.nonempty
  rw [← h.lineHomeo_image_singLine φ₁ hζ]
  exact (isConnected_range (continuous_singLine L)).image _
    (continuous_subtype_val.comp (h.lineHomeo φ₁ hζ).continuous).continuousOn

/-- **`c` and `c₊` are singular lines of `ℬ`.** -/
theorem isSingularLine_adsBTZLine {η : ℝ} (hη : η = 1 ∨ η = -1) :
    (adsBTZSpaceStructureOf φ₁ hδ h2δ).IsSingularLine (adsBTZLine φ₁ ζ η) := by
  have hs : adsBTZLine φ₁ ζ η ⊆ (adsBTZSpaceStructureOf φ₁ hδ h2δ).sing := fun x hx =>
    (mem_adsBTZSpaceStructureOf_sing_iff φ₁ hδ h2δ x).2 ⟨η, hη, hx⟩
  exact ⟨isConnected_adsBTZLine φ₁ (by linarith) hη, hs,
    fun x hx => isSingLinePoint_adsBTZSpace φ₁ hδ h2δ (hs hx)⟩

include hζ in
theorem disjoint_pastLine_futureLine :
    Disjoint (AdSBTZSpace.pastLine φ₁ ζ) (AdSBTZSpace.futureLine φ₁ ζ) := by
  have h := disjoint_adsBTZLine_neg φ₁ hζ (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  have h2 := adsBTZLine_subset φ₁ hζ (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  rw [adsBTZLine, if_pos (by norm_num)] at h
  rw [adsBTZLine, if_neg (by norm_num)] at h2
  exact h.mono_right h2

/-- **They are the only two maximal ones**: every singular line of `ℬ` lies in `c` or in `c₊`. -/
theorem isSingularLine_subset_adsBTZSpace {ℓ : Set (AdSBTZSpace φ₁ ζ)}
    (hℓ : (adsBTZSpaceStructureOf φ₁ hδ h2δ).IsSingularLine ℓ) :
    ℓ ⊆ AdSBTZSpace.pastLine φ₁ ζ ∨ ℓ ⊆ AdSBTZSpace.futureLine φ₁ ζ := by
  have hζ : 0 < ζ := by linarith
  have hs := hℓ.2.1
  rw [adsBTZSpaceStructureOf_sing] at hs
  exact isPreconnected_iff_subset_of_disjoint_closed.1 hℓ.1.isPreconnected _ _
    (AdSBTZSpace.isClosed_lines φ₁ hζ).1 (AdSBTZSpace.isClosed_lines φ₁ hζ).2 hs
    (by rw [(disjoint_pastLine_futureLine φ₁ hζ).inter_eq, inter_empty])

theorem antiClass_adsBTZLineType (η : ℝ) :
    (adsBTZLineType η).antiClass = {adsBTZLineType η} := by
  unfold adsBTZLineType LinkType.antiClass
  split_ifs <;> simp [LinkType.antipode]

/-- **The class of the points of the lines** (l.1376–1377; DEC-254): every point of the line of `η` is
of class `{btzPast}` for `η = 1` (the line `c`), `{btzFuture}` for `η = −1` (the line `c₊`). -/
theorem hasLineClass_adsBTZLine {η : ℝ} (hη : η = 1 ∨ η = -1) {x : AdSBTZSpace φ₁ ζ}
    (hx : x ∈ adsBTZLine φ₁ ζ η) :
    (adsBTZSpaceStructureOf φ₁ hδ h2δ).HasLineClass x (adsBTZLineType η).antiClass := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isBTZLine hη (show 0 < ζ by linarith)
  exact ⟨L, inferInstance, C, Δ, h.isSingLinePointVia φ₁ hδ h2δ hx,
    congrArg _ (GammaLinkCircle.hasType_iff.1 h.type)⟩

/-- **The type of every link**: whatever the circle `L′` and the local model used at a point of the line
of `η`, `L′` is of type `btzPast` for `η = 1`, `btzFuture` for `η = −1`. -/
theorem linkType_eq_adsBTZLine {η : ℝ} (hη : η = 1 ∨ η = -1) {x : AdSBTZSpace φ₁ ζ}
    (hx : x ∈ adsBTZLine φ₁ ζ η) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    {Δ : C.DevData} (h : (adsBTZSpaceStructureOf φ₁ hδ h2δ).IsSingLinePointVia x Δ) :
    C.linkType = adsBTZLineType η := by
  have h1 := (hasLineClass_adsBTZLine φ₁ hδ h2δ hη hx).unique ⟨L, inferInstance, C, Δ, h, rfl⟩
  have h2 := C.linkType.mem_antiClass_self
  rw [← h1, antiClass_adsBTZLineType] at h2
  exact h2

end Spacetime

/-! ## 6. Past and future in `ℬ` -/

section Causal

variable (φ₁ : ℝ) {ζ δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ ζ) (hζ : 0 < ζ)

/-- **Near a point of `c` there is no past, near a point of `c₊` no future**: every neighbourhood `N` of
a point `x` of the line of `η` contains an open `U ∋ x` in which, for the time-like curves of `ℬ` of
record, `I⁻_U(x) = ∅` and `I⁺_U(x)` is non-empty and connected (`η = 1`), the reverse for
`η = −1`. -/
theorem adsBTZLine_local_futures {η : ℝ} {x : AdSBTZSpace φ₁ ζ} (hη : η = 1 ∨ η = -1)
    (hx : x ∈ adsBTZLine φ₁ ζ η) {N : Set (AdSBTZSpace φ₁ ζ)} (hN : N ∈ 𝓝 x) :
    ∃ U ⊆ N, IsOpen U ∧ x ∈ U ∧
      (η = 1 → (adsBTZSpaceStructureOf φ₁ hδ h2δ).PastIn (KLt (-1)) U x = ∅ ∧
        IsConnected ((adsBTZSpaceStructureOf φ₁ hδ h2δ).FutIn (KLt (-1)) U x)) ∧
      (η = -1 → (adsBTZSpaceStructureOf φ₁ hδ h2δ).FutIn (KLt (-1)) U x = ∅ ∧
        IsConnected ((adsBTZSpaceStructureOf φ₁ hδ h2δ).PastIn (KLt (-1)) U x)) := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isBTZLine hη (show 0 < ζ by linarith)
  obtain ⟨φ, hxφ, hO, hφ⟩ := h.isSingLinePointVia φ₁ hδ h2δ hx
  obtain ⟨ε₀, -, -, hb, hall⟩ := SingularChartStructure.bbsprop_classising_ball hxφ hO hφ h.type
  obtain ⟨ε, hε, hεε, hsub⟩ := hb N hN
  obtain ⟨hU, hxU, -, -, -, -, hF, hP, -⟩ := hall ε hε hεε
  refine ⟨_, hsub, hU, hxU, ?_, ?_⟩
  · rintro rfl
    exact hP (Or.inl (by rw [adsBTZLineType, if_pos rfl]; rfl))
  · rintro rfl
    exact hF (Or.inl (by rw [adsBTZLineType, if_neg (by norm_num)]; rfl))

/-- **No point of `ℬ` is in the chronological past of a point of `c`.** -/
theorem not_lt_of_mem_pastLine {x : AdSBTZSpace φ₁ ζ} (hx : x ∈ AdSBTZSpace.pastLine φ₁ ζ)
    (z : AdSBTZSpace φ₁ ζ) : ¬ (adsBTZSpaceStructureOf φ₁ hδ h2δ).precausality.lt ⊤ z x := by
  intro h
  rw [SingularChartStructure.precausality_lt_iff] at h
  obtain ⟨y, -, γ, hγ, -, -, h1⟩ := Relation.TransGen.tail'_iff.1 h
  obtain ⟨U, -, hU, hxU, hP, -⟩ := adsBTZLine_local_futures φ₁ hδ h2δ (η := 1) (Or.inl rfl)
    (by rwa [adsBTZLine, if_pos rfl]) univ_mem
  obtain ⟨ε, hε, hεU⟩ := exists_parWin_mapsTo hγ.1 (s := 1) ⟨zero_le_one, le_rfl⟩
    (h1 ▸ hU.mem_nhds hxU)
  have ha0 : 0 ≤ max 0 (1 - ε / 2) := le_max_left _ _
  have ha1 : max 0 (1 - ε / 2) < 1 := max_lt one_pos (by linarith)
  have ha2 : 1 - ε / 2 ≤ max 0 (1 - ε / 2) := le_max_right _ _
  set a := max 0 (1 - ε / 2)
  refine (eq_empty_iff_forall_notMem.1 (hP rfl).1 (γ a)) ⟨_, hγ.comp_affine ha0 ha1 le_rfl,
    fun s hs => hεU _ ⟨⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, affine_mem_Icc ha0 ha1 le_rfl hs⟩,
    by simp, by simpa using h1⟩

/-- **No point of `ℬ` is in the chronological future of a point of `c₊`.** -/
theorem not_lt_of_mem_futureLine {x : AdSBTZSpace φ₁ ζ} (hx : x ∈ AdSBTZSpace.futureLine φ₁ ζ)
    (z : AdSBTZSpace φ₁ ζ) : ¬ (adsBTZSpaceStructureOf φ₁ hδ h2δ).precausality.lt ⊤ x z := by
  intro h
  rw [SingularChartStructure.precausality_lt_iff] at h
  obtain ⟨y, ⟨γ, hγ, -, h0, -⟩, -⟩ := Relation.TransGen.head'_iff.1 h
  obtain ⟨U, -, hU, hxU, -, hP⟩ := adsBTZLine_local_futures φ₁ hδ h2δ (η := -1) (Or.inr rfl)
    (by rwa [adsBTZLine, if_neg (by norm_num)]) univ_mem
  obtain ⟨ε, hε, hεU⟩ := exists_parWin_mapsTo hγ.1 (s := 0) ⟨le_rfl, zero_le_one⟩
    (h0 ▸ hU.mem_nhds hxU)
  have hb0 : 0 < min 1 (ε / 2) := lt_min one_pos (by linarith)
  have hb1 : min 1 (ε / 2) ≤ 1 := min_le_left _ _
  have hb2 : min 1 (ε / 2) ≤ ε / 2 := min_le_right _ _
  set b := min 1 (ε / 2)
  refine (eq_empty_iff_forall_notMem.1 (hP rfl).1 (γ b)) ⟨_, hγ.comp_affine le_rfl hb0 hb1,
    fun s hs => hεU _ ⟨⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, affine_mem_Icc le_rfl hb0 hb1 hs⟩,
    by simpa using h0, by simp⟩

/-- **The time-like curves of `E` go to time-like curves of `ℬ`.** -/
theorem isCurve_adsBTZClass {γ : ℝ → AdSCover 2} (hγ : adsCoverStructure.IsCurve (KLt (-1)) γ)
    (hE : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ adsGeodDomain) :
    (adsBTZSpaceStructureOf φ₁ hδ h2δ).IsCurve (KLt (-1)) fun s => adsBTZClass φ₁ hζ (γ s) := by
  classical
  -- the curve in `E`, total
  set γ' : ℝ → AdSBTZDomain ζ := fun s =>
    if h : γ s ∈ adsGeodDomain then AdSBTZDomain.mk (γ s) h else adsBTZBase ζ with hγ'
  have e : ∀ s ∈ Icc (0 : ℝ) 1, (γ' s).pt = γ s := fun s hs => by
    rw [hγ']; simp only [dif_pos (hE s hs)]; rfl
  have reg : ∀ s ∈ Icc (0 : ℝ) 1, (adsBTZStructure ζ).RegClause (KLt (-1)) γ' s := by
    have h1 : adsCoverStructure.IsCurve (KLt (-1)) (AdSBTZDomain.pt ∘ γ') := by
      refine ⟨hγ.1.congr e, fun s hs hs' => ?_, fun s _ hl => absurd hl.1 (notMem_empty _)⟩
      obtain ⟨c, hc, ε, hε, hw⟩ := hγ.2.1 s hs (notMem_empty _)
      refine ⟨c, hc, ε, hε, fun s₁ h₁ => ⟨?_, fun s₂ h₂ h12 => ?_⟩⟩
      · rw [Function.comp_apply, e s₁ h₁.2]; exact (hw s₁ h₁).1
      · rw [Function.comp_apply, Function.comp_apply, e s₁ h₁.2, e s₂ h₂.2]
        exact (hw s₁ h₁).2 s₂ h₂ h12
    have h2 : (adsBTZStructure ζ).IsCurve (KLt (-1)) γ' :=
      (SingularChartStructure.isCurve_restrictOpens_iff (A := adsCoverStructure)
        (U := adsGeodOpens) (isKInvariant_klt (-1)) (γ := γ')).2 h1
    exact fun s hs => h2.2.1 s hs (notMem_empty _)
  have hc : ContinuousOn γ' (Icc 0 1) := by
    have hind : IsInducing (AdSBTZDomain.pt : AdSBTZDomain ζ → AdSCover 2) :=
      IsInducing.subtypeVal
    exact hind.continuousOn_iff.2 (hγ.1.congr e)
  have hreg : ∀ s ∈ Icc (0 : ℝ) 1,
      adsBTZClass φ₁ hζ (γ s) ∉ (adsBTZSpaceStructureOf φ₁ hδ h2δ).sing := fun s hs h => by
    obtain ⟨ψ, hw, hψ, hI⟩ := exists_isIso_adsBTZClassOf φ₁ hδ h2δ hζ (γ' s)
    rw [← e s hs, ← hψ] at h
    exact notMem_empty _ ((hI.1 _ hw).1 h)
  refine ⟨(continuousOn_adsBTZClass φ₁ hζ).comp hγ.1 fun s hs => Or.inl (hE s hs),
    fun s hs _ => ?_, fun s hs hl => absurd hl.1 (hreg s hs)⟩
  obtain ⟨ψ, hw, hψ, hI⟩ := exists_isIso_adsBTZClassOf φ₁ hδ h2δ hζ (γ' s)
  obtain ⟨c, hc', ε, hε, hwin⟩ := hI.regClause (isKInvariant_klt (-1)) hc hs hw
    (notMem_empty _) (reg s hs)
  have e' : ∀ s ∈ Icc (0 : ℝ) 1, (ψ ∘ γ') s = adsBTZClass φ₁ hζ (γ s) := fun s hs => by
    rw [Function.comp_apply, hψ, e s hs]
  refine ⟨c, hc', ε, hε, fun s₁ h₁ => ⟨?_, fun s₂ h₂ h12 => ?_⟩⟩
  · have := (hwin s₁ h₁).1
    rwa [e' s₁ h₁.2] at this
  · have := (hwin s₁ h₁).2 s₂ h₂ h12
    rwa [e' s₁ h₁.2, e' s₂ h₂.2] at this

/-- **The class map `E → ℬ` respects `≪`**, `E` with the chronological relation of `ũAdS₃` (a chain
of time-like curves of `ũAdS₃` between two points of `E` stays in `E = I⁺(c̃) ∩ I⁻(c̃₊)`). -/
theorem adsBTZClass_lt {a b : AdSCover 2} (ha : a ∈ adsGeodDomain) (hb : b ∈ adsGeodDomain)
    (h : adsCoverCausality.lt ⊤ a b) : (adsBTZSpaceStructureOf φ₁ hδ h2δ).precausality.lt ⊤
      (adsBTZClass φ₁ hζ a) (adsBTZClass φ₁ hζ b) := by
  -- one curve
  have step : ∀ {a b : AdSCover 2}, a ∈ adsCoverCausality.Iplus ⊤ adsInstLift →
      b ∈ adsCoverCausality.Iminus ⊤ (adsConjGeod adsInstLift) →
      CurveJoin (adsCoverStructure.IsCurve (KLt (-1))) (⊤ : Opens (AdSCover 2)) a b →
      (adsBTZSpaceStructureOf φ₁ hδ h2δ).precausality.lt ⊤
        (adsBTZClass φ₁ hζ a) (adsBTZClass φ₁ hζ b) := by
    rintro a b ⟨p, hp, hpa⟩ ⟨q, hq, hbq⟩ ⟨γ, hγ, -, rfl, rfl⟩
    refine Relation.TransGen.single ⟨_, isCurve_adsBTZClass φ₁ hδ h2δ hζ hγ fun s hs => ⟨?_, ?_⟩,
      fun _ _ => trivial, rfl, rfl⟩
    · rcases hs.1.eq_or_lt with h0 | h0
      · exact ⟨p, hp, h0 ▸ hpa⟩
      · exact ⟨p, hp, adsCoverCausality.lt_trans hpa (Relation.TransGen.single
          ⟨_, hγ.comp_affine le_rfl h0 hs.2, fun _ _ => trivial, by simp, by simp⟩)⟩
    · rcases hs.2.eq_or_lt with h1 | h1
      · exact ⟨q, hq, h1 ▸ hbq⟩
      · exact ⟨q, hq, adsCoverCausality.lt_trans (Relation.TransGen.single
          ⟨_, hγ.comp_affine hs.1 h1 le_rfl, fun _ _ => trivial, by simp, by simp⟩) hbq⟩
  obtain ⟨p, hp, hpa⟩ := ha.1
  obtain ⟨q, hq, hbq⟩ := hb.2
  have key : ∀ {b : AdSCover 2}, Relation.TransGen
      (CurveJoin (adsCoverStructure.IsCurve (KLt (-1))) (⊤ : Opens (AdSCover 2))) a b →
      adsCoverCausality.lt ⊤ b q → (adsBTZSpaceStructureOf φ₁ hδ h2δ).precausality.lt ⊤
        (adsBTZClass φ₁ hζ a) (adsBTZClass φ₁ hζ b) := by
    intro b h
    induction h with
    | single h => exact fun hbq => step ⟨p, hp, hpa⟩ ⟨q, hq, hbq⟩ h
    | tail h1 h2 ih =>
      exact fun hcq => (ih (adsCoverCausality.lt_trans (Relation.TransGen.single h2) hcq)).trans
        (step ⟨p, hp, adsCoverCausality.lt_trans hpa h1⟩ ⟨q, hq, hcq⟩ h2)
  exact key h hbq

include hζ in
/-- The class map `W̄ → ℬ` is closed. -/
theorem isClosedMap_adsBTZSpace_mk : IsClosedMap (AdSBTZSpace.mk φ₁ ζ) := by
  have h : AdSBTZSpace.mk φ₁ ζ = (adsBTZSpaceHomeo φ₁ hζ).symm ∘ adsBTZSphereMap φ₁ hζ := by
    funext p
    rw [Function.comp_apply, ← adsBTZSpaceHomeo_mk, Homeomorph.symm_apply_apply]
  rw [h]
  exact (adsBTZSpaceHomeo φ₁ hζ).symm.isClosedMap.comp (isProperMap_adsBTZSphereMap φ₁ hζ).isClosedMap

include hζ in
/-- Near a point `[p]` of the lines, the classes are those of points near `p`. -/
theorem eventually_mk_mem_of_mem_line {p : closure (adsBTZW φ₁ ζ)}
    (hp : (p : AdSCover 2) ∈ adsInstLift ∪ adsConjGeod adsInstLift) {N : Set (AdSCover 2)}
    (hN : IsOpen N) (hpN : (p : AdSCover 2) ∈ N) :
    ∀ᶠ z in 𝓝 (AdSBTZSpace.mk φ₁ ζ p),
      ∀ q : closure (adsBTZW φ₁ ζ), AdSBTZSpace.mk φ₁ ζ q = z → (q : AdSCover 2) ∈ N := by
  have hK := isClosedMap_adsBTZSpace_mk φ₁ hζ (Subtype.val ⁻¹' Nᶜ)
    (hN.isClosed_compl.preimage continuous_subtype_val)
  filter_upwards [hK.isOpen_compl.mem_nhds (x := AdSBTZSpace.mk φ₁ ζ p) (by
    rintro ⟨q, hq, h⟩
    rw [← (AdSBTZSpace.mk_eq_mk_iff_of_mem_line φ₁ hζ hp q).1 h.symm] at hq
    exact hq hpN)] with z hz q hq
  by_contra hqN
  exact hz ⟨q, hqN, hq⟩

include hζ in
/-- Every class of a point of `E` is in the future of a point of `c` and in the past of a point of
`c₊`. -/
theorem exists_lt_adsBTZClass {w : AdSCover 2} (hw : w ∈ adsGeodDomain) :
    (∃ x ∈ AdSBTZSpace.pastLine φ₁ ζ,
      (adsBTZSpaceStructureOf φ₁ hδ h2δ).precausality.lt ⊤ x (adsBTZClass φ₁ hζ w)) ∧
    ∃ x ∈ AdSBTZSpace.futureLine φ₁ ζ,
      (adsBTZSpaceStructureOf φ₁ hδ h2δ).precausality.lt ⊤ (adsBTZClass φ₁ hζ w) x := by
  have hdis := disjoint_pastLine_futureLine φ₁ hζ
  have hreg : ∀ q : closure (adsBTZW φ₁ ζ), AdSBTZSpace.mk φ₁ ζ q ∉ AdSBTZSpace.pastLine φ₁ ζ →
      AdSBTZSpace.mk φ₁ ζ q ∉ AdSBTZSpace.futureLine φ₁ ζ → (q : AdSCover 2) ∈ adsGeodDomain :=
    fun q h1 h2 => (AdSBTZSpace.mk_mem_compl_lines_iff φ₁ hζ q).1 (by
      rintro (h | h); exacts [h1 h, h2 h])
  constructor
  · obtain ⟨p, hp, hlt⟩ := hw.1
    have hpc : p ∈ closure (adsBTZW φ₁ ζ) := by
      obtain ⟨b, rfl⟩ := adsInstLift_eq_range ▸ hp
      exact adsGeodPt_mem_closure_adsBTZW φ₁ hζ b
    have hx : AdSBTZSpace.mk φ₁ ζ ⟨p, hpc⟩ ∈ AdSBTZSpace.pastLine φ₁ ζ := ⟨_, hp, rfl⟩
    refine ⟨_, hx, ?_⟩
    have hN := eventually_mk_mem_of_mem_line φ₁ hζ (p := ⟨p, hpc⟩) (Or.inl hp)
      (adsCoverCausality.isOpen_Iminus (U := ⊤) (A := {w})) ⟨w, rfl, hlt⟩
    have hN' := (AdSBTZSpace.isClosed_lines φ₁ hζ).2.isOpen_compl.mem_nhds
      (Set.disjoint_left.1 hdis hx)
    obtain ⟨U, hUN, -, -, hU, -⟩ := adsBTZLine_local_futures φ₁ hδ h2δ (η := 1) (Or.inl rfl)
      (by rwa [adsBTZLine, if_pos rfl]) (inter_mem hN hN')
    obtain ⟨y, γ, hγ, hγU, h0, rfl⟩ := (hU rfl).2.nonempty
    have hxy : (adsBTZSpaceStructureOf φ₁ hδ h2δ).precausality.lt ⊤
        (AdSBTZSpace.mk φ₁ ζ ⟨p, hpc⟩) (γ 1) :=
      Relation.TransGen.single ⟨γ, hγ, fun _ _ => trivial, h0, rfl⟩
    obtain ⟨hy1, hy2⟩ := hUN (hγU 1 ⟨zero_le_one, le_rfl⟩)
    obtain ⟨q, hq⟩ := AdSBTZSpace.mk_surjective φ₁ ζ (γ 1)
    obtain ⟨w', rfl, hqw⟩ := hy1 q hq
    have hqE := hreg q (fun h => not_lt_of_mem_pastLine φ₁ hδ h2δ (hq ▸ h) _ hxy) (hq ▸ hy2)
    refine hxy.trans ?_
    rw [← hq, ← adsBTZClass_coe φ₁ hζ q]
    exact adsBTZClass_lt φ₁ hδ h2δ hζ hqE hw hqw
  · obtain ⟨p, hp, hlt⟩ := hw.2
    have hpc : p ∈ closure (adsBTZW φ₁ ζ) := by
      obtain ⟨b, rfl⟩ := adsConjGeod_adsInstLift_eq_range ▸ hp
      exact adsConjPt_mem_closure_adsBTZW φ₁ hζ b
    have hx : AdSBTZSpace.mk φ₁ ζ ⟨p, hpc⟩ ∈ AdSBTZSpace.futureLine φ₁ ζ := ⟨_, hp, rfl⟩
    refine ⟨_, hx, ?_⟩
    have hN := eventually_mk_mem_of_mem_line φ₁ hζ (p := ⟨p, hpc⟩) (Or.inr hp)
      (adsCoverCausality.isOpen_Iplus (U := ⊤) (A := {w})) ⟨w, rfl, hlt⟩
    have hN' := (AdSBTZSpace.isClosed_lines φ₁ hζ).1.isOpen_compl.mem_nhds
      (Set.disjoint_right.1 hdis hx)
    obtain ⟨U, hUN, -, -, -, hU⟩ := adsBTZLine_local_futures φ₁ hδ h2δ (η := -1) (Or.inr rfl)
      (by rwa [adsBTZLine, if_neg (by norm_num)]) (inter_mem hN hN')
    obtain ⟨y, γ, hγ, hγU, rfl, h1⟩ := (hU rfl).2.nonempty
    have hxy : (adsBTZSpaceStructureOf φ₁ hδ h2δ).precausality.lt ⊤
        (γ 0) (AdSBTZSpace.mk φ₁ ζ ⟨p, hpc⟩) :=
      Relation.TransGen.single ⟨γ, hγ, fun _ _ => trivial, rfl, h1⟩
    obtain ⟨hy1, hy2⟩ := hUN (hγU 0 ⟨le_rfl, zero_le_one⟩)
    obtain ⟨q, hq⟩ := AdSBTZSpace.mk_surjective φ₁ ζ (γ 0)
    obtain ⟨w', rfl, hqw⟩ := hy1 q hq
    have hqE := hreg q (hq ▸ hy2) fun h => not_lt_of_mem_futureLine φ₁ hδ h2δ (hq ▸ h) _ hxy
    refine Relation.TransGen.trans ?_ hxy
    rw [← hq, ← adsBTZClass_coe φ₁ hζ q]
    exact adsBTZClass_lt φ₁ hδ h2δ hζ hw hqE hqw

/-- **« Every point of `ℬ` lies in the past of the singular line corresponding to `c₊` and in the
future of the singular line corresponding to `c` »** (l.1375–1376), in `ℬ` itself, for the relations
of record `J^±`, `I^±` of a singular κ-structure (`GX.SingularChartStructure.precausality`):
`J⁻(c₊) = ℬ = J⁺(c)`; chronologically `I⁺(c) = ℬ ∖ c`, `I⁻(c₊) = ℬ ∖ c₊`, and
`I⁻(c) = ∅`, `I⁺(c₊) = ∅`. -/
theorem adsBTZSpace_futures :
    let P := (adsBTZSpaceStructureOf φ₁ hδ h2δ).precausality
    P.Jminus ⊤ (AdSBTZSpace.futureLine φ₁ ζ) = univ ∧ P.Jplus ⊤ (AdSBTZSpace.pastLine φ₁ ζ) = univ ∧
    P.Iplus ⊤ (AdSBTZSpace.pastLine φ₁ ζ) = (AdSBTZSpace.pastLine φ₁ ζ)ᶜ ∧
    P.Iminus ⊤ (AdSBTZSpace.futureLine φ₁ ζ) = (AdSBTZSpace.futureLine φ₁ ζ)ᶜ ∧
    P.Iminus ⊤ (AdSBTZSpace.pastLine φ₁ ζ) = ∅ ∧ P.Iplus ⊤ (AdSBTZSpace.futureLine φ₁ ζ) = ∅ := by
  intro P
  have hζ : 0 < ζ := by linarith
  have hdis := disjoint_pastLine_futureLine φ₁ hζ
  have hreg : ∀ y, y ∉ AdSBTZSpace.pastLine φ₁ ζ → y ∉ AdSBTZSpace.futureLine φ₁ ζ →
      ∃ w ∈ adsGeodDomain, adsBTZClass φ₁ hζ w = y := fun y h1 h2 => by
    obtain ⟨w, hw⟩ := exists_adsBTZClass_eq φ₁ hζ (x := y) (by rintro (h | h); exacts [h1 h, h2 h])
    exact ⟨w.pt, w.pt_mem, hw⟩
  have h1 : P.Iplus ⊤ (AdSBTZSpace.pastLine φ₁ ζ) = (AdSBTZSpace.pastLine φ₁ ζ)ᶜ := by
    ext z
    refine ⟨fun ⟨x, _, h⟩ hz => not_lt_of_mem_pastLine φ₁ hδ h2δ hz x h, fun hz => ?_⟩
    by_cases hz' : z ∈ AdSBTZSpace.futureLine φ₁ ζ
    · obtain ⟨U, hUN, -, -, -, hU⟩ := adsBTZLine_local_futures φ₁ hδ h2δ (η := -1) (Or.inr rfl)
        (by rwa [adsBTZLine, if_neg (by norm_num)])
        ((AdSBTZSpace.isClosed_lines φ₁ hζ).1.isOpen_compl.mem_nhds hz)
      obtain ⟨y, γ, hγ, hγU, rfl, rfl⟩ := (hU rfl).2.nonempty
      have hxy : P.lt ⊤ (γ 0) (γ 1) :=
        Relation.TransGen.single ⟨γ, hγ, fun _ _ => trivial, rfl, rfl⟩
      obtain ⟨w, hw, hwy⟩ := hreg (γ 0) (hUN (hγU 0 ⟨le_rfl, zero_le_one⟩))
        fun h => not_lt_of_mem_futureLine φ₁ hδ h2δ h _ hxy
      obtain ⟨x, hx, hxw⟩ := (exists_lt_adsBTZClass φ₁ hδ h2δ hζ hw).1
      exact ⟨x, hx, P.lt_trans (hwy ▸ hxw) hxy⟩
    · obtain ⟨w, hw, rfl⟩ := hreg z hz hz'
      exact (exists_lt_adsBTZClass φ₁ hδ h2δ hζ hw).1
  have h2 : P.Iminus ⊤ (AdSBTZSpace.futureLine φ₁ ζ) = (AdSBTZSpace.futureLine φ₁ ζ)ᶜ := by
    ext z
    refine ⟨fun ⟨x, _, h⟩ hz => not_lt_of_mem_futureLine φ₁ hδ h2δ hz x h, fun hz => ?_⟩
    by_cases hz' : z ∈ AdSBTZSpace.pastLine φ₁ ζ
    · obtain ⟨U, hUN, -, -, hU, -⟩ := adsBTZLine_local_futures φ₁ hδ h2δ (η := 1) (Or.inl rfl)
        (by rwa [adsBTZLine, if_pos rfl])
        ((AdSBTZSpace.isClosed_lines φ₁ hζ).2.isOpen_compl.mem_nhds hz)
      obtain ⟨y, γ, hγ, hγU, rfl, rfl⟩ := (hU rfl).2.nonempty
      have hxy : P.lt ⊤ (γ 0) (γ 1) :=
        Relation.TransGen.single ⟨γ, hγ, fun _ _ => trivial, rfl, rfl⟩
      obtain ⟨w, hw, hwy⟩ := hreg (γ 1) (fun h => not_lt_of_mem_pastLine φ₁ hδ h2δ h _ hxy)
        (hUN (hγU 1 ⟨zero_le_one, le_rfl⟩))
      obtain ⟨x, hx, hxw⟩ := (exists_lt_adsBTZClass φ₁ hδ h2δ hζ hw).2
      exact ⟨x, hx, P.lt_trans hxy (hwy ▸ hxw)⟩
    · obtain ⟨w, hw, rfl⟩ := hreg z hz' hz
      exact (exists_lt_adsBTZClass φ₁ hδ h2δ hζ hw).2
  refine ⟨eq_univ_of_forall fun z => ?_, eq_univ_of_forall fun z => ?_, h1, h2,
    eq_empty_of_forall_notMem fun z ⟨x, hx, h⟩ => not_lt_of_mem_pastLine φ₁ hδ h2δ hx z h,
    eq_empty_of_forall_notMem fun z ⟨x, hx, h⟩ => not_lt_of_mem_futureLine φ₁ hδ h2δ hx z h⟩
  · by_cases hz : z ∈ AdSBTZSpace.futureLine φ₁ ζ
    · exact ⟨z, hz, P.le_refl trivial⟩
    · obtain ⟨x, hx, h⟩ : z ∈ P.Iminus ⊤ (AdSBTZSpace.futureLine φ₁ ζ) := h2 ▸ hz
      exact ⟨x, hx, SingularChartStructure.precausality_le_of_lt _ h⟩
  · by_cases hz : z ∈ AdSBTZSpace.pastLine φ₁ ζ
    · exact ⟨z, hz, P.le_refl trivial⟩
    · obtain ⟨x, hx, h⟩ : z ∈ P.Iplus ⊤ (AdSBTZSpace.pastLine φ₁ ζ) := h1 ▸ hz
      exact ⟨x, hx, SingularChartStructure.precausality_le_of_lt _ h⟩

/-- **In `ℬ` a chain of time-like curves is one time-like curve**: `a ≪ b` for the relation of record
iff `b ∈ I⁺(a)` in the printed sense (l.1035–1037), `b` the final extremity of a future time-like curve
from `a`. The junctions of a chain are off `c` and `c₊`, where the curves concatenate. -/
theorem adsBTZSpace_lt_iff_chronFuture (a b : AdSBTZSpace φ₁ ζ) :
    (adsBTZSpaceStructureOf φ₁ hδ h2δ).precausality.lt ⊤ a b ↔
      b ∈ (adsBTZSpaceStructureOf φ₁ hδ h2δ).chronFuture a := by
  refine ⟨fun h => ?_, fun ⟨γ, hγ, h0, h1⟩ =>
    Relation.TransGen.single ⟨γ, hγ, fun _ _ => trivial, h0, h1⟩⟩
  rw [SingularChartStructure.precausality_lt_iff] at h
  induction h with
  | single h => obtain ⟨γ, hγ, -, h0, h1⟩ := h; exact ⟨γ, hγ, h0, h1⟩
  | @tail y z h1 h2 ih =>
    obtain ⟨γ₁, hγ₁, h10, h11⟩ := ih
    have h2' := h2
    obtain ⟨γ₂, hγ₂, -, h20, h21⟩ := h2
    have hj : ¬ (adsBTZSpaceStructureOf φ₁ hδ h2δ).IsSingLinePoint (γ₁ 1) := by
      rintro ⟨hs, -⟩
      rw [h11, adsBTZSpaceStructureOf_sing] at hs
      rcases hs with hs | hs
      · exact not_lt_of_mem_pastLine φ₁ hδ h2δ hs a h1
      · exact not_lt_of_mem_futureLine φ₁ hδ h2δ hs z (Relation.TransGen.single h2')
    refine ⟨_, hγ₁.concat_klt_of_neg (by norm_num) hγ₂ (h11.trans h20.symm) hj, ?_, ?_⟩
    · rw [concatPath, if_pos (by norm_num), mul_zero, h10]
    · rw [concatPath, if_neg (by norm_num)]; norm_num; exact h21

/-- **`GX.adsBTZSpace_futures` for the printed `I^±`, `J^±`** (l.1035–1037, the extremities of one
curve): `⋃_{y ∈ c₊} J⁻(y) = ℬ = ⋃_{x ∈ c} J⁺(x)`, `⋃_{x ∈ c} I⁺(x) = ℬ ∖ c`,
`⋃_{y ∈ c₊} I⁻(y) = ℬ ∖ c₊`, `I⁻(x) = ∅` for `x ∈ c` and `I⁺(y) = ∅` for `y ∈ c₊`. -/
theorem adsBTZSpace_futures_printed :
    let A := adsBTZSpaceStructureOf φ₁ hδ h2δ
    (⋃ y ∈ AdSBTZSpace.futureLine φ₁ ζ, A.causalPast y) = univ ∧
    (⋃ x ∈ AdSBTZSpace.pastLine φ₁ ζ, A.causalFuture x) = univ ∧
    (⋃ x ∈ AdSBTZSpace.pastLine φ₁ ζ, A.chronFuture x) = (AdSBTZSpace.pastLine φ₁ ζ)ᶜ ∧
    (⋃ y ∈ AdSBTZSpace.futureLine φ₁ ζ, A.chronPast y) = (AdSBTZSpace.futureLine φ₁ ζ)ᶜ ∧
    (∀ x ∈ AdSBTZSpace.pastLine φ₁ ζ, A.chronPast x = ∅) ∧
    ∀ y ∈ AdSBTZSpace.futureLine φ₁ ζ, A.chronFuture y = ∅ := by
  intro A
  obtain ⟨-, -, h1, h2, -, -⟩ := adsBTZSpace_futures φ₁ hδ h2δ
  have hlt := adsBTZSpace_lt_iff_chronFuture φ₁ hδ h2δ
  have e1 : (⋃ x ∈ AdSBTZSpace.pastLine φ₁ ζ, A.chronFuture x) =
      (AdSBTZSpace.pastLine φ₁ ζ)ᶜ := by
    rw [← h1]; ext z
    simp only [mem_iUnion, exists_prop]
    exact exists_congr fun x => and_congr_right fun _ => (hlt x z).symm
  have e2 : (⋃ y ∈ AdSBTZSpace.futureLine φ₁ ζ, A.chronPast y) =
      (AdSBTZSpace.futureLine φ₁ ζ)ᶜ := by
    rw [← h2]; ext z
    simp only [mem_iUnion, exists_prop]
    exact exists_congr fun x => and_congr_right fun _ => (hlt z x).symm
  refine ⟨eq_univ_of_forall fun z => ?_, eq_univ_of_forall fun z => ?_, e1, e2,
    fun x hx => eq_empty_of_forall_notMem fun z hz =>
      not_lt_of_mem_pastLine φ₁ hδ h2δ hx z ((hlt z x).2 hz),
    fun y hy => eq_empty_of_forall_notMem fun z hz =>
      not_lt_of_mem_futureLine φ₁ hδ h2δ hy z ((hlt y z).2 hz)⟩
  · simp only [mem_iUnion, exists_prop]
    by_cases hz : z ∈ AdSBTZSpace.futureLine φ₁ ζ
    · exact ⟨z, hz, _, A.isCurve_const z, rfl, rfl⟩
    · obtain ⟨y, hy, γ, hγ, h⟩ := mem_iUnion₂.1 (e2.symm.subset hz)
      exact ⟨y, hy, γ, hγ.mono fun _ _ => KLt.kle, h⟩
  · simp only [mem_iUnion, exists_prop]
    by_cases hz : z ∈ AdSBTZSpace.pastLine φ₁ ζ
    · exact ⟨z, hz, _, A.isCurve_const z, rfl, rfl⟩
    · obtain ⟨y, hy, γ, hγ, h⟩ := mem_iUnion₂.1 (e1.symm.subset hz)
      exact ⟨y, hy, γ, hγ.mono fun _ _ => KLt.kle, h⟩

end Causal

/-! ## 7. The statement in one piece, and the instance -/

/-- **BBS § 3.7, the singular spacetime `ℬ`** (l.1373–1377, l.1386–1388; DEC-317), at the geodesic of
record, for every `φ₁` and `ζ > 0`. With `A = adsBTZSpaceStructure φ₁ hζ` the singular AdS structure
of record on `ℬ = AdSBTZSpace φ₁ ζ`:
1. its singular set is `c ∪ c₊`, a disjoint union;
2. for every `δ` the glued `W` embeds onto `ℬ ∖ (c ∪ c₊)` by the inverse of
   `adsBTZSpaceRegularHomeo`, an isomorphism of structures; the class map `E → ℬ` is, near every
   point of `E`, an isomorphism of structures (`E ⊂ ũAdS₃`);
3. it is a singular AdS spacetime, also in the centred and in the literal form;
4. for every circle `L` with developing data `Δ` of the line of `η` (`IsBTZLine`, inhabited for
   both signs) the chart `lineHomeo` is an isomorphism of `e(𝔢(L))` onto the open set
   `{η x₀ > −1}`;
5. `c` and `c₊` are singular lines, and every singular line lies in one of them;
6. every point of `c` is of class `{btzPast}` and all its links are of type `btzPast`; every point of
   `c₊` is of class `{btzFuture}` and all its links are of type `btzFuture`;
7. there is no interaction;
8. in the causal relations of `A`: `J⁻(c₊) = ℬ = J⁺(c)`, `I⁺(c) = ℬ ∖ c`, `I⁻(c₊) = ℬ ∖ c₊`,
   `I⁻(c) = ∅ = I⁺(c₊)`;
9. for every other `φ₁′`, `adsBTZSpaceChange` is an isomorphism `ℬ(φ₁) → ℬ(φ₁′)` of the structures of
   record, carrying `c` to `c` and `c₊` to `c₊`. -/
theorem adsBTZSpace_singular (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    let A := adsBTZSpaceStructure φ₁ hζ
    let c := AdSBTZSpace.pastLine φ₁ ζ
    let cf := AdSBTZSpace.futureLine φ₁ ζ
    (A.sing = c ∪ cf ∧ Disjoint c cf) ∧
    ((∀ (δ : ℝ) (hδ : 0 < δ) (h2δ : 2 * δ ≤ ζ),
        (adsTachyonW φ₁ hδ h2δ).glued.IsIso A (adsBTZSpaceGluedIncl φ₁ hδ h2δ) ∧
        (adsBTZSpaceGluedIncl φ₁ hδ h2δ).source = univ ∧
        (adsBTZSpaceGluedIncl φ₁ hδ h2δ).target = (c ∪ cf)ᶜ ∧
        ∀ s, adsBTZSpaceGluedIncl φ₁ hδ h2δ s = ((adsBTZSpaceRegularHomeo φ₁ hδ h2δ).symm s).1) ∧
      ∀ w : AdSBTZDomain ζ, ∃ ψ : OpenPartialHomeomorph (AdSBTZDomain ζ) (AdSBTZSpace φ₁ ζ),
        w ∈ ψ.source ∧ (∀ v, ψ v = adsBTZClass φ₁ hζ v.pt) ∧ (adsBTZStructure ζ).IsIso A ψ) ∧
    (IsSingularAdSSpacetime (AdSBTZSpace φ₁ ζ) A ∧
      IsSingularKSpacetimeCentred (-1) (AdSBTZSpace φ₁ ζ) A ∧
      IsSingularKSpacetimeLiteral (-1) (AdSBTZSpace φ₁ ζ) A) ∧
    ((∀ (η : ℝ) (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
        (h : Δ.IsBTZLine η ζ),
        (Δ.liftedSusp.kSuspStructure (-1)).IsIso A (h.lineChart φ₁ hζ) ∧
        (h.lineChart φ₁ hζ).source = univ ∧
        (h.lineChart φ₁ hζ).target = {z | -1 < η * AdSBTZSpace.x₀ φ₁ ζ z} ∧
        ∀ z, h.lineChart φ₁ hζ z = (h.lineHomeo φ₁ hζ z : AdSBTZSpace φ₁ ζ)) ∧
      ∀ η : ℝ, (η = 1 ∨ η = -1) → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L)
        (Δ : C.DevData), Δ.IsBTZLine η ζ) ∧
    (A.IsSingularLine c ∧ A.IsSingularLine cf ∧ ∀ ℓ, A.IsSingularLine ℓ → ℓ ⊆ c ∨ ℓ ⊆ cf) ∧
    ((∀ x ∈ c, A.HasLineClass x LinkType.btzPast.antiClass ∧
        ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
          A.IsSingLinePointVia x Δ → C.linkType = .btzPast) ∧
      (∀ x ∈ cf, A.HasLineClass x LinkType.btzFuture.antiClass ∧
        ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
          A.IsSingLinePointVia x Δ → C.linkType = .btzFuture) ∧
      LinkType.btzPast.antiClass = {.btzPast} ∧ LinkType.btzFuture.antiClass = {.btzFuture}) ∧
    (∀ x, ¬ A.IsInteraction x) ∧
    (A.precausality.Jminus ⊤ cf = univ ∧ A.precausality.Jplus ⊤ c = univ ∧
      A.precausality.Iplus ⊤ c = cᶜ ∧ A.precausality.Iminus ⊤ cf = cfᶜ ∧
      A.precausality.Iminus ⊤ c = ∅ ∧ A.precausality.Iplus ⊤ cf = ∅) ∧
    ∀ φ₁' : ℝ, A.IsIso (adsBTZSpaceStructure φ₁' hζ)
        (adsBTZSpaceChange φ₁ hζ φ₁').toOpenPartialHomeomorph ∧
      ∀ x, (adsBTZSpaceChange φ₁ hζ φ₁' x ∈ AdSBTZSpace.pastLine φ₁' ζ ↔ x ∈ c) ∧
        (adsBTZSpaceChange φ₁ hζ φ₁' x ∈ AdSBTZSpace.futureLine φ₁' ζ ↔ x ∈ cf) := by
  intro A c cf
  have h0 : 0 < ζ / 2 := half_pos hζ
  have h2 : 2 * (ζ / 2) ≤ ζ := by linarith
  have e1 : adsBTZLine φ₁ ζ 1 = c := by rw [adsBTZLine, if_pos rfl]
  have e2 : adsBTZLine φ₁ ζ (-1) = cf := by rw [adsBTZLine, if_neg (by norm_num)]
  have t1 : adsBTZLineType 1 = .btzPast := by rw [adsBTZLineType, if_pos rfl]
  have t2 : adsBTZLineType (-1) = .btzFuture := by rw [adsBTZLineType, if_neg (by norm_num)]
  have hC := isSingularKSpacetimeCentred_adsBTZSpace φ₁ h0 h2
  refine ⟨⟨adsBTZSpaceStructureOf_sing φ₁ h0 h2, disjoint_pastLine_futureLine φ₁ hζ⟩,
    ⟨fun δ hδ h2δ => ⟨?_, adsBTZSpaceGluedIncl_source φ₁ hδ h2δ,
      adsBTZSpaceGluedIncl_target φ₁ hδ h2δ, fun _ => rfl⟩,
      exists_isIso_adsBTZClassOf φ₁ h0 h2 hζ⟩,
    ⟨hC.isSingularKSpacetime, hC, isSingularKSpacetimeLiteral_adsBTZSpace φ₁ h0 h2⟩,
    ⟨fun η L _ C Δ h => ⟨h.isIso_lineChart φ₁ hζ h0 h2, rfl, h.lineChart_target φ₁ hζ,
      fun _ => rfl⟩, fun η hη => exists_isBTZLine hη hζ⟩,
    ⟨e1 ▸ isSingularLine_adsBTZLine φ₁ h0 h2 (Or.inl rfl),
      e2 ▸ isSingularLine_adsBTZLine φ₁ h0 h2 (Or.inr rfl),
      fun ℓ hℓ => isSingularLine_subset_adsBTZSpace φ₁ h0 h2 hℓ⟩,
    ⟨fun x hx => ⟨t1 ▸ hasLineClass_adsBTZLine φ₁ h0 h2 (Or.inl rfl) (e1 ▸ hx),
        fun L _ C Δ h => (linkType_eq_adsBTZLine φ₁ h0 h2 (Or.inl rfl) (e1 ▸ hx) h).trans t1⟩,
      fun x hx => ⟨t2 ▸ hasLineClass_adsBTZLine φ₁ h0 h2 (Or.inr rfl) (e2 ▸ hx),
        fun L _ C Δ h => (linkType_eq_adsBTZLine φ₁ h0 h2 (Or.inr rfl) (e2 ▸ hx) h).trans t2⟩,
      t1 ▸ antiClass_adsBTZLineType 1, t2 ▸ antiClass_adsBTZLineType (-1)⟩,
    not_isInteraction_adsBTZSpace φ₁ h0 h2, adsBTZSpace_futures φ₁ h0 h2,
    fun φ₁' => ⟨isIso_adsBTZSpaceChange φ₁ h0 h2 φ₁' h0 h2 hζ,
      adsBTZSpaceChange_mem_line_iff φ₁ φ₁' hζ⟩⟩
  refine (SingularChartStructure.isIso_congr (by simp) ?_).1
    ((isIso_adsBTZSpaceGluedIncl φ₁ hδ h2δ).trans
      (isIso_adsBTZSpaceStructureOf φ₁ hδ h2δ h0 h2))
  funext x
  simp

/-- **Instance** (`φ₁ = 0`, `ζ = 1`). `ℬ(0, 1)` with its structure of record `A` is a singular AdS
spacetime; the class `x` of `(0, 2e₁) ∈ c̃` is a point of class `{btzPast}`, not of class
`{btzFuture}`; the class `y` of `(π, 2e₁) ∈ c̃₊` is of class `{btzFuture}`, not `{btzPast}`; the class
`z` of the base point `(π/2, 0)` of `E`, a point of `P₁`, is a regular point, in the chronological
future of some point of `c` and in the chronological past of some point of `c₊`; no point of
`ℬ` precedes `x`, none follows `y`; and `ℬ(0, 1)` is isomorphic to `ℬ(3, 1)`. -/
theorem adsBTZSpace_singular_instance :
    let A := adsBTZSpaceStructure 0 one_pos
    IsSingularAdSSpacetime (AdSBTZSpace 0 1) A ∧
    (∃ h : adsGeodPt 2 ∈ closure (adsBTZW 0 1),
      let x := AdSBTZSpace.mk 0 1 ⟨_, h⟩
      x ∈ A.sing ∧ A.HasLineClass x {.btzPast} ∧ ¬ A.HasLineClass x {.btzFuture} ∧
      ∀ z, ¬ A.precausality.lt ⊤ z x) ∧
    (∃ h : (mk π ((2 : ℝ) • eSp 0) : AdSCover 2) ∈ closure (adsBTZW 0 1),
      let y := AdSBTZSpace.mk 0 1 ⟨_, h⟩
      y ∈ A.sing ∧ A.HasLineClass y {.btzFuture} ∧ ¬ A.HasLineClass y {.btzPast} ∧
      ∀ z, ¬ A.precausality.lt ⊤ y z) ∧
    (∃ h : (adsBTZBase 1).pt ∈ closure (adsBTZW 0 1), (adsBTZBase 1).pt ∈ adsBTZHalfPlane 0 ∧
      let z := AdSBTZSpace.mk 0 1 ⟨_, h⟩
      z ∉ A.sing ∧ (∃ e ∈ A.atlas, z ∈ e.source) ∧
      (∃ x ∈ AdSBTZSpace.pastLine 0 1, A.precausality.lt ⊤ x z) ∧
      ∃ y ∈ AdSBTZSpace.futureLine 0 1, A.precausality.lt ⊤ z y) ∧
    A.IsIso (adsBTZSpaceStructure 3 one_pos)
      (adsBTZSpaceChange 0 one_pos 3).toOpenPartialHomeomorph := by
  intro A
  obtain ⟨⟨hs, -⟩, -, ⟨hA, -, -⟩, -, -, ⟨hc, hc', a1, a2⟩, -, ⟨-, -, -, -, p1, p2⟩, hch⟩ :=
    adsBTZSpace_singular 0 one_pos
  have hne : ({.btzPast} : Set LinkType) ≠ {.btzFuture} := by simp
  obtain ⟨-, hP₁, -⟩ := adsBTZFundamental_instance
  have hx : AdSBTZSpace.mk 0 1 ⟨_, adsGeodPt_mem_closure_adsBTZW 0 one_pos 2⟩ ∈
      AdSBTZSpace.pastLine 0 1 := ⟨_, by rw [mem_setOf_eq, adsInstLift_eq_range]; exact ⟨2, rfl⟩, rfl⟩
  have hy : AdSBTZSpace.mk 0 1 ⟨_, adsConjPt_mem_closure_adsBTZW 0 one_pos 2⟩ ∈
      AdSBTZSpace.futureLine 0 1 :=
    ⟨_, by rw [mem_setOf_eq, adsConjGeod_adsInstLift_eq_range]; exact ⟨2, rfl⟩, rfl⟩
  have cx := a1 ▸ (hc _ hx).1
  have cy := a2 ▸ (hc' _ hy).1
  have hz := adsBTZCut_subset_closure 0 one_pos (Or.inl (Or.inr hP₁))
  have hzs : AdSBTZSpace.mk 0 1 ⟨_, hz⟩ ∉ A.sing := by
    rw [hs]; exact (AdSBTZSpace.mk_mem_compl_lines_iff 0 one_pos ⟨_, hz⟩).2 hP₁.1
  have hf := exists_lt_adsBTZClass 0 (half_pos one_pos) (by norm_num : 2 * ((1 : ℝ) / 2) ≤ 1)
    one_pos hP₁.1
  rw [adsBTZClass_coe 0 one_pos ⟨_, hz⟩] at hf
  exact ⟨hA, ⟨_, hs ▸ Or.inl hx, cx, fun h => hne (cx.unique h),
      fun z h => notMem_empty z (p1 ▸ ⟨_, hx, h⟩)⟩,
    ⟨_, hs ▸ Or.inr hy, cy, fun h => hne (h.unique cy),
      fun z h => notMem_empty z (p2 ▸ ⟨_, hy, h⟩)⟩,
    ⟨hz, hP₁, hzs, A.exists_chart hzs, hf.1, hf.2⟩, (hch 3).1⟩

end GX
