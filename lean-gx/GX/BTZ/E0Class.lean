import GX.BTZ.EGeZeroCausality
import GX.BTZ.HeadlineBridge
import GX.BTZ.CauchyEasy
import GX.BTZ.MixedDiamond
import Causal.ChainsCurves

/-!
# btz l.261–273: the `𝔼₀`-manifolds of the paper and the charted ones of `GX/BTZ` are the same

Target `T-btz-e0-class` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`, N77). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, no
hypothesis stands for a theorem. No row is marked: this is the dictionary with which the theorems of `GX/BTZ` on `𝔼₀` are read in the printed class.
Rows it is for: `btzcor:abs_max` (l.1083), `btzprop:holonomy_globally_hyperbolic_cauchy_compact` (l.1153), `btzlem:tube` (l.635).

> a singular $\mass{}$-manifold, is a second countable Hausdorff topological space $M$ endowed with an almost everywhere
> $(\isom_0(\mass{}),\mass{})$-structure. (l.261)
>
> we define a $\mass{A}$-manifolds as a singular $\mass{}$-manifold $M$ such that for every $p\in \sing(M)$ has type in $A$ (l.273)

Two classes. The printed one: `GX.SingularGXStructure`, with `GX.BTZType.IsEManifold M {0}` and the causality `C` of
`GX.EGeZeroBridge.IsSpacetime C`. The charted one of `GX/BTZ` (`AbsMax`, `Spear`, `Surgery`, `MixedDiamond`, `Uniformization`, …): `ChartedSpace E0Y M`
with `HasGroupoid M e0Groupoid`, `Y = 𝕄 ⊔ 𝔼₀`, and `GX.E0CBG.CE M`.

## The dictionary

* **When they agree.** `e0YStr`: `Y` is a singular `𝕄`-manifold, `reg_e0Y`; `mem_e0Groupoid_iff_isAEChart`: `e0Groupoid` is the set of the a.e.
  isomorphisms between open sets of `Y`. `IsSame M`: each chart of the atlas is an a.e. isomorphism chart (`EGeZeroBridge.IsIsoChart`). It gives
  `IsSame.hasGroupoid`, `IsSame.isEManifold`, `IsSame.sing_eq` (`sing(M)` is `S0 M`), `IsSame.reg_eq`, and `IsSame.maximalAtlas_iff`: the maximal
  atlas is the set of all such charts.
* **There and back.** From charts, `GX.E0Bridge.e0SingularGXStructure M` (`isSame_e0SingularGXStructure`); from the singular structure,
  `e0ChartedSpace hM` (`isSame_e0ChartedSpace`). The first after the second is the identity (`e0SingularGXStructure_e0ChartedSpace`), the second
  after the first has the same maximal atlas (`exists_maximalAtlas_e0ChartedSpace`); `IsSame.str_unique`, `IsSame.maximalAtlas_unique`,
  `isEManifold_zero_iff`.
* **Morphisms.** `isE0Mor_iff`: `IsE0Mor f univ` iff `f` is an a.e. `𝕄`-morphism and a local homeomorphism; `isE0Mor_and_injective_iff`: injective iff
  an open embedding; `isE0Mor_injOn_iff`, on an open set. `IsSame.isSpearNbhd_iff`: the spears of
  `GX/BTZ/Spear.lean`, which are those of l.611 given by a chart around the whole spear.
* **Causality.** `IsSame.eq_CE`, `IsSame.isSpacetime_iff`: the natural causality is `CE M`.
* **Cauchy.** `IsCauchyEmb`, `IsCauchyMaximal C A` (l.233–234), in the printed class; `isCauchyEmb_iff`, `IsSame.isCauchyMaximal_iff`: it is
  `IsE0CauchyMaximal M`, for each `A ∋ 0`, since a Cauchy embedding creates no type (`IsCauchyEmb.isEManifold`) and keeps connectedness
  (`IsCauchyEmb.connectedSpace`). `IsSame.e0CauchyCompact_iff`; `IsSame.isC1SpacelikeCauchy_iff`: `E0Surgery.IsE0C1SpacelikeCauchy` does not depend
  on the atlas.
* **The flat structure.** `regFlat M`: `reg(M)` as a `Causal.Flat.FlatSpacetime`, from the singular structure. `IsSame.regMap` is an isometry of
  `GX.e0RegMFlat M` onto it, so `IsSame.gh_iff`, `mgh_iff`, `isCauchyComplete_iff`, `absMax_iff`, `isSpacelikeLipschitz_iff`;
  `IsSame.isDevelopingPair_iff`: the same developing pairs.
* **Use.** `abs_max_of_isEManifold`: `GX.E0MixedDiamond.cor_abs_max_C1_spear` with no chart in `Y` in its statement. The l.1083
  row needs more, see SCOPE.
* **Instance.** `exists_instance`: `{τ < 0} → 𝔼₀`, connected, with BTZ points, is a Cauchy embedding that is not onto; `{τ < 0}` is Cauchy-maximal in
  neither sense. It is no instance of `abs_max_of_isEManifold`, which asks a compact Cauchy surface: for one with six BTZ lines see
  `GX.LevelFour.exists_level_four_maximal`, with `GX.CuspCauchy.IsSmoothCauchySurface.isC1SpacelikeCauchy`.

## Hypothesis checklist

| paper | here |
|---|---|
| singular `𝕄`-manifold, Hausdorff, second countable (l.261) | ✓ in `IsSpacetime`; the comparison of the structures does not use it |
| type `0` (l.271–273) | ✓ `BTZType.IsEManifold M {0}`; « embeds » is « as an open subset », ⚠ reading (DEC-350) |
| `M` connected | ⚠ not in l.261; asked for the maximality and for `regFlat M`, where the charted class has it too |
| « isometric embedding » (l.233–234) | ⚠ reading: an a.e. `𝕄`-morphism that is an open embedding; « injective » is the same (`GX.EGeZeroExtensions.isEmbedding_iff_injective`); the target is not asked connected |
| « sends Cauchy-surfaces to Cauchy-surfaces » | ✓ one surface is asked, and then each one is sent to one (`IsCauchyEmb.image`) |
| globally hyperbolic (l.224) | ⚠ reading: causal with compact diamonds (DEC-358) |
| Cauchy-compact: a smooth space-like Cauchy surface, compact (l.227) | ⚠ other words: `IsC1SpacelikeCauchy`, the reading of DEC-107; `IsSame.e0CauchyCompact_iff` is for any compact acausal one |
| Cauchy-complete (l.227), in the conclusion of `abs_max_of_isEManifold` | ⚠ weaker: the complete surface of `reg(M)` is space-like Lipschitz (`Causal.Flat.IsCauchyComplete`), not smooth |

## SCOPE (disclosed)

* No row is closed here. L.1083 and l.1153 suppose a smooth compact Cauchy surface (l.227): `IsC1SpacelikeCauchy` has the content of
  `E0Surgery.IsE0C1SpacelikeCauchy`. That it follows from l.227 is
  `GX.CuspCauchy.IsSmoothCauchySurface.isC1SpacelikeCauchy`, in a later file. L.1083 concludes with a smooth complete surface; here it is Lipschitz, and
  smooth in `GX.CuspCauchy.isCauchyComplete_reg_e0`.
* The marking of l.1153 is not touched, nor `GX.BTZAdm.IsBTZLoop`, the loops around a BTZ line, whose definition names the chart `chartAt` at the
  BTZ point: it is not shown to be the same for two atlases.
* The carriers are in `Type`, as in the charted class, the extensions of `IsCauchyMaximal` included. By hand, nothing is lost: a second countable
  Hausdorff space has at most `2^ℵ₀` points, so it has a copy in `Type`.
* That an injective a.e. morphism between `𝔼_{≥0}`-manifolds is an open embedding is not proved here, but in `GX/BTZ/EGeZeroExtensions.lean`.
* `𝔼_{≥0}`-manifolds with massive points have no chart in `Y`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `51cbb004`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real Pointwise

namespace E0Class

open EGeZeroBridge IsomFamily SingSubmanifold E0CBG E0Spear

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

attribute [local instance] btzE0Structure causalStr

universe u

/-! ## 1. `Y = 𝕄 ⊔ 𝔼₀` as a singular `𝕄`-manifold, and its groupoid -/

section Model

/-- The regular charts of `Y = 𝕄 ⊔ 𝔼₀` are an a.e. atlas. -/
theorem isAEAtlas_e0Atlas : IsAEAtlas 𝐆 e0Atlas := by
  refine ⟨isGXAtlas_of_eventually fun e he e' he' x hx => e0Atlas_eventually_smul_eq he he' hx.1 hx.2, ?_⟩
  exact ⟨isOpen_e0Reg, dense_e0Reg, fun W hW hWc => isPreconnected_inter_e0Reg hW hWc⟩

/-- **`Y = 𝕄 ⊔ 𝔼₀` is a singular `𝕄`-manifold**: its a.e. atlas is the maximal one of the regular charts of `GX/BTZ/Rigid.lean`. -/
@[reducible] noncomputable def e0YStr : SingularGXStructure 𝐆 𝐗 E0Y := ⟨_, isAEAtlas_e0Atlas.isMaximalAEAtlas_maximalAEAtlas⟩

attribute [local instance] e0YStr

/-- The regular charts of `Y` are in its maximal atlas. -/
theorem e0Atlas_subset : e0Atlas ⊆ aeAtlas 𝐆 𝐗 E0Y := isAEAtlas_e0Atlas.subset_maximalAEAtlas

/-- The inclusion of `𝔼₀` in `Y` is an a.e. morphism. -/
theorem isAEMorphism_inrY : IsAEMorphism 𝐆 𝐗 (Sum.inr : BTZE0 → E0Y) := by
  refine isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 BTZE0).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 E0Y).1 continuous_inr
    (isPortly_reg 𝐆 𝐗 BTZE0) fun x hx => ?_
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
  exact ⟨c, hc, _, e0Atlas_subset (e0InrChart_mem_e0Atlas hc), hxc, mem_e0InrChart_source.2 ⟨x, hxc, rfl⟩, 1,
    Eventually.of_forall fun y => by rw [one_smul, e0InrChart_inr]⟩

/-- **The regular part of `Y`** is `e0Reg`: `𝕄` and the points of `𝔼₀` off the axis. -/
theorem reg_e0Y : Reg 𝐆 𝐗 E0Y = e0Reg := by
  refine Subset.antisymm ?_ (support_mono e0Atlas_subset)
  rintro (m | x) hx
  · exact inl_mem_e0Reg m
  · exact inr_mem_e0Reg_iff.2 ((Set.ext_iff.1 (isAEMorphism_inrY.preimage_reg_sing IsOpenEmbedding.inr.isLocalHomeomorph).1 x).1 hx)

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type*} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]

/-- An open partial homeomorphism which, at each point that is regular or has a regular image, reads in charts as an element of `𝐆`, is an a.e.
isomorphism chart. -/
theorem isAEChart_of_charts {e : OpenPartialHomeomorph M N}
    (h : ∀ x ∈ e.source, x ∈ Reg 𝐆 𝐗 M ∨ e x ∈ Reg 𝐆 𝐗 N → ∃ c ∈ aeAtlas 𝐆 𝐗 M, ∃ c' ∈ aeAtlas 𝐆 𝐗 N, x ∈ c.source ∧ e x ∈ c'.source ∧
      ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, c' (e y) = g • c y) : Causal.IsAEChart 𝐆 𝐗 e := by
  have hM := isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M
  have hN := isMaximalAEAtlas_aeAtlas 𝐆 𝐗 N
  refine isIsoChart_iff.1 ⟨?_, ?_⟩
  · refine IsRegularOn.of_exists hM.1.1 hN.1.1 (e.open_source.inter (isOpen_reg 𝐆 𝐗 M)) inter_subset_right (fun x hx => ?_)
      (e.continuousOn.mono inter_subset_left) fun x hx => h x hx.1 (Or.inl hx.2)
    obtain ⟨-, -, c', hc', -, h1, -⟩ := h x hx.1 (Or.inl hx.2)
    exact mem_support.2 ⟨c', hc', h1⟩
  · have key : ∀ y ∈ e.target ∩ Reg 𝐆 𝐗 N, ∃ c ∈ aeAtlas 𝐆 𝐗 M, ∃ c' ∈ aeAtlas 𝐆 𝐗 N, e.symm y ∈ c.source ∧ y ∈ c'.source ∧
        ∃ g : 𝐆, ∀ᶠ z in 𝓝 (e.symm y), c' (e z) = g • c z := fun y hy => by
      have h1 := h (e.symm y) (e.map_target hy.1) (Or.inr (by rw [e.right_inv hy.1]; exact hy.2))
      rwa [e.right_inv hy.1] at h1
    refine IsRegularOn.of_exists hN.1.1 hM.1.1 (e.open_target.inter (isOpen_reg 𝐆 𝐗 N)) inter_subset_right (fun y hy => ?_)
      (e.continuousOn_symm.mono inter_subset_left) fun y hy => ?_
    · obtain ⟨c, hc, -, -, h1, -⟩ := key y hy
      exact mem_support.2 ⟨c, hc, h1⟩
    · obtain ⟨c, hc, c', hc', h1, h2, g, hg⟩ := key y hy
      refine ⟨c', hc', c, hc, h2, h1, g⁻¹, ?_⟩
      filter_upwards [(e.continuousAt_symm hy.1).eventually hg, e.open_target.mem_nhds hy.1] with z hz hzt
      rw [e.right_inv hzt] at hz
      rw [hz, inv_smul_smul]

/-- At a regular point, an a.e. isomorphism chart reads in charts as an element of `𝐆`. -/
theorem charts_of_isAEChart {e : OpenPartialHomeomorph M N} (he : Causal.IsAEChart 𝐆 𝐗 e) {x : M} (hx : x ∈ e.source)
    (hr : x ∈ Reg 𝐆 𝐗 M) : ∃ c ∈ aeAtlas 𝐆 𝐗 M, ∃ c' ∈ aeAtlas 𝐆 𝐗 N, x ∈ c.source ∧ e x ∈ c'.source ∧
      ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, c' (e y) = g • c y := by
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hr
  obtain ⟨c', hc', hxc'⟩ := mem_support.1 ((he.mem_reg_iff hx).1 hr)
  exact ⟨c, hc, c', hc', hxc, hxc', he.regularOn.exists_smul_eq x ⟨hx, hr⟩ c hc c' hc' hxc hxc'⟩

/-- To be an a.e. isomorphism chart is a local property. -/
theorem isAEChart_of_locally {e : OpenPartialHomeomorph M N} (h : ∀ x ∈ e.source, ∃ e' : OpenPartialHomeomorph M N,
    Causal.IsAEChart 𝐆 𝐗 e' ∧ x ∈ e'.source ∧ e =ᶠ[𝓝 x] e') : Causal.IsAEChart 𝐆 𝐗 e := by
  refine isAEChart_of_charts fun x hx hr => ?_
  obtain ⟨e', he', hx', hee⟩ := h x hx
  have hr' : x ∈ Reg 𝐆 𝐗 M := hr.elim id fun h1 => (he'.mem_reg_iff hx').2 (by rw [← hee.eq_of_nhds]; exact h1)
  obtain ⟨c, hc, c', hc', h1, h2, g, hg⟩ := charts_of_isAEChart he' hx' hr'
  refine ⟨c, hc, c', hc', h1, by rw [hee.eq_of_nhds]; exact h2, g, ?_⟩
  filter_upwards [hg, hee] with y h3 h4
  rw [h4, h3]

/-- **The groupoid of the charted class** is made of the a.e. isomorphisms between open sets of `Y`. -/
theorem mem_e0Groupoid_iff_isAEChart {e : OpenPartialHomeomorph E0Y E0Y} : e ∈ e0Groupoid ↔ Causal.IsAEChart 𝐆 𝐗 e := by
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := mem_e0Groupoid_iff.1 he
    refine isAEChart_of_charts fun x hx hr => ?_
    have hx' : x ∈ e0Reg := by
      rw [reg_e0Y] at hr
      refine hr.elim id fun h => ?_
      have := ((h2 (e x) (e.map_source hx)).2 h).1
      rwa [e.left_inv hx] at this
    obtain ⟨h3, h4⟩ := (h1 x hx).2 hx'
    obtain ⟨c, hc, hxc⟩ := mem_support.1 hx'
    obtain ⟨c', hc', hxc'⟩ := mem_support.1 h3
    exact ⟨c, e0Atlas_subset hc, c', e0Atlas_subset hc', hxc, hxc', h4 c hc c' hc' hxc hxc'⟩
  · intro he
    have key : ∀ e : OpenPartialHomeomorph E0Y E0Y, Causal.IsAEChart 𝐆 𝐗 e → ∀ x ∈ e.source, E0RegAt e x := fun e he x hx =>
      ⟨e.continuousAt hx, fun hr => ⟨by
        have h1 := (he.mem_reg_iff hx).1 (show x ∈ Reg 𝐆 𝐗 E0Y from reg_e0Y ▸ hr)
        exact reg_e0Y ▸ (show e x ∈ Reg 𝐆 𝐗 E0Y from h1), fun c hc c' hc' h1 h2 =>
        he.regularOn.exists_smul_eq x ⟨hx, show x ∈ Reg 𝐆 𝐗 E0Y from reg_e0Y ▸ hr⟩ c (e0Atlas_subset hc) c' (e0Atlas_subset hc') h1 h2⟩⟩
    exact mem_e0Groupoid_iff.2 ⟨key e he, key e.symm he.symm⟩

/-- `𝔼₀ → Y`, backwards, is a chart. -/
theorem isAEChart_e0Inr : Causal.IsAEChart 𝐆 𝐗 e0Inr := isAEChart_of_isOpenEmbedding isAEMorphism_inrY IsOpenEmbedding.inr rfl

/-- A flat chart of `M`, followed by `𝕄 → Y`, is an a.e. isomorphism chart into `Y`. -/
theorem isAEChart_trans_e0Inl {c : OpenPartialHomeomorph M 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 M) : Causal.IsAEChart 𝐆 𝐗 (c.trans e0Inl) := by
  refine isAEChart_of_charts fun x hx _ => ⟨c, hc, _, e0Atlas_subset e0Inl_symm_mem_e0Atlas, hx.1, ?_, 1, Eventually.of_forall fun y => ?_⟩
  · rw [e0Inl_symm_source]; exact ⟨c x, rfl⟩
  · rw [one_smul]; exact e0Inl_symm_inl _

end Model

attribute [local instance] e0YStr

/-! ## 2. When a charted structure and a singular structure agree -/

section Compat

variable (M : Type) [TopologicalSpace M] [ChartedSpace E0Y M] [SingularGXStructure 𝐆 𝐗 M]

/-- **The charted structure of `M` and its singular structure are the same**: each chart of the atlas, from `M` to `Y = 𝕄 ⊔ 𝔼₀`, induces with its
inverse `𝕄`-morphisms on the regular parts (`EGeZeroBridge.IsIsoChart`). -/
structure IsSame : Prop where
  chart : ∀ e ∈ atlas E0Y M, IsIsoChart e

end Compat

section Dict

variable {M : Type} [TopologicalSpace M] [ChartedSpace E0Y M] [SingularGXStructure 𝐆 𝐗 M]

/-- The chart at a point is an a.e. isomorphism chart. -/
theorem IsSame.isAEChart_chartAt (h : IsSame M) (x : M) : Causal.IsAEChart 𝐆 𝐗 (chartAt E0Y x) := isIsoChart_iff.1 (h.chart _ (chart_mem_atlas E0Y x))

/-- **The transitions are in `e0Groupoid`.** -/
theorem IsSame.hasGroupoid (h : IsSame M) : HasGroupoid M e0Groupoid :=
  ⟨fun he he' => mem_e0Groupoid_iff_isAEChart.2 ((isIsoChart_iff.1 (h.chart _ he)).symm.trans (isIsoChart_iff.1 (h.chart _ he')))⟩

/-- A point is regular when its image in `Y` is. -/
theorem IsSame.mem_reg_iff (h : IsSame M) (x : M) : x ∈ Reg 𝐆 𝐗 M ↔ chartAt E0Y x x ∈ e0Reg := by
  rw [← reg_e0Y]; exact (h.isAEChart_chartAt x).mem_reg_iff (mem_chart_source E0Y x)

/-- **`sing(M)` is `S0 M`.** -/
theorem IsSame.sing_eq (h : IsSame M) : Sing 𝐆 𝐗 M = S0 M := by
  ext x
  show ¬ (x ∈ Reg 𝐆 𝐗 M) ↔ _
  rw [h.mem_reg_iff]
  exact ⟨fun hx => ⟨rfl, hx⟩, fun hx => hx.2⟩

/-- **`reg(M)` is `E0LM.e0RegM M`**, the carrier of `GX.e0RegMFlat M`. -/
theorem IsSame.reg_eq (h : IsSame M) [HasGroupoid M e0Groupoid] : Reg 𝐆 𝐗 M = (E0LM.e0RegM M : Set M) := by
  rw [← compl_compl (Reg 𝐆 𝐗 M)]
  exact congrArg compl h.sing_eq

/-- **Every singular point has type `0`.** -/
theorem IsSame.isEManifold (h : IsSame M) : BTZType.IsEManifold M {0} := by
  intro x hx
  refine ⟨0, rfl, Or.inl ⟨rfl, embedsIn_iff_exists_isAEChart.2 ⟨(chartAt E0Y x).trans e0Inr.symm, (h.isAEChart_chartAt x).trans isAEChart_e0Inr.symm, ?_⟩⟩⟩
  refine ⟨mem_chart_source E0Y x, ?_⟩
  have h1 : chartAt E0Y x x ∉ e0Reg := fun h2 => hx ((h.mem_reg_iff x).2 h2)
  show chartAt E0Y x x ∈ e0Inr.symm.source
  rw [e0Inr_symm_source]
  rcases hk : chartAt E0Y x x with m | s
  · exact absurd (hk ▸ inl_mem_e0Reg m) h1
  · exact ⟨s, rfl⟩

/-- `sing_0(M)`, the points of type `0`, is `S0 M`. -/
theorem IsSame.singType_eq (h : IsSame M) : singType M 0 = S0 M := by
  rw [← h.sing_eq]
  ext x
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
  obtain ⟨α, hα, h1⟩ := h.isEManifold x hx
  obtain rfl : α = 0 := hα
  exact h1

/-- **The maximal atlas for `e0Groupoid` is the set of all a.e. isomorphism charts of `M` in `Y`.** -/
theorem IsSame.maximalAtlas_iff (h : IsSame M) {e : OpenPartialHomeomorph M E0Y} : e ∈ e0Groupoid.maximalAtlas M ↔ IsIsoChart e := by
  haveI := h.hasGroupoid
  rw [mem_maximalAtlas_iff, isIsoChart_iff]
  constructor
  · intro he
    refine isAEChart_of_locally fun x hx => ?_
    set k := chartAt E0Y x
    have h1 := mem_e0Groupoid_iff_isAEChart.1 (he k (chart_mem_atlas E0Y x)).2
    have hk : x ∈ k.source := mem_chart_source E0Y x
    refine ⟨k.trans (k.symm.trans e), (h.isAEChart_chartAt x).trans h1, ⟨hk, k.map_source hk, ?_⟩, ?_⟩
    · show k.symm (k x) ∈ e.source
      rwa [k.left_inv hk]
    · filter_upwards [k.open_source.mem_nhds hk] with y hy
      show e y = e (k.symm (k y))
      rw [k.left_inv hy]
  · intro he e' he'
    have h1 := isIsoChart_iff.1 (h.chart e' he')
    exact ⟨mem_e0Groupoid_iff_isAEChart.2 (he.symm.trans h1), mem_e0Groupoid_iff_isAEChart.2 (h1.symm.trans he)⟩

/-! ### Morphisms -/

variable {N : Type} [TopologicalSpace N] [ChartedSpace E0Y N] [SingularGXStructure 𝐆 𝐗 N]

/-- An a.e. isomorphism chart is an `𝔼₀`-morphism on its source. -/
theorem isE0Mor_of_isIsoChart (hM : IsSame M) (hN : IsSame N) {h : OpenPartialHomeomorph M N} (h1 : IsIsoChart h) {f : M → N} {W : Set M}
    (hW : IsOpen W) (hWh : W ⊆ h.source) (hfh : EqOn f h W) : IsE0Mor f W := by
  haveI := hM.hasGroupoid
  haveI := hN.hasGroupoid
  rw [isIsoChart_iff] at h1
  refine (Causal.CBG.liftPropOn_iff_repOn hW).2 fun x hx => ?_
  set k := chartAt E0Y x
  set k' := chartAt E0Y (f x)
  have hxk : x ∈ k.source := mem_chart_source E0Y x
  refine ⟨(h.trans k').source ∩ k.source ∩ W, ⟨⟨⟨hWh hx, show h x ∈ k'.source by rw [← hfh hx]; exact mem_chart_source E0Y (f x)⟩, hxk⟩, hx⟩,
    inter_subset_right, ((h.trans k').open_source.inter k.open_source).inter hW, fun z hz => hz.1.2, fun z hz => ?_, ?_,
    k.symm.trans (h.trans k'), mem_e0Groupoid_iff_isAEChart.2 ((hM.isAEChart_chartAt x).symm.trans (h1.trans (hN.isAEChart_chartAt (f x)))),
    fun z hz => ?_, fun z hz => ?_⟩
  · rw [hfh hz.2]; exact hz.1.1.2
  · exact ((h.continuousOn.mono hWh).congr hfh).mono inter_subset_right
  · refine ⟨k.map_source hz.1.2, ?_⟩
    show k.symm (k z) ∈ (h.trans k').source
    rw [k.left_inv hz.1.2]; exact hz.1.1
  · show k' (f z) = k' (h (k.symm (k z)))
    rw [k.left_inv hz.1.2, hfh hz.2]

/-- An `𝔼₀`-morphism on an open set is, near each point of it, an a.e. isomorphism chart. -/
theorem exists_isIsoChart_of_isE0Mor (hM : IsSame M) (hN : IsSame N) {f : M → N} {W : Set M} (hW : IsOpen W) (hf : IsE0Mor f W) {x : M}
    (hx : x ∈ W) : ∃ h : OpenPartialHomeomorph M N, IsIsoChart h ∧ x ∈ h.source ∧ h.source ⊆ W ∧ EqOn f h h.source := by
  obtain ⟨O, hxO, hOW, hOo, hOs, hOm, -, e, he, hOe, heq⟩ := (Causal.CBG.liftPropOn_iff_repOn hW).1 hf x hx
  set k := chartAt E0Y x
  set k' := chartAt E0Y (f x)
  have h1 : Causal.IsAEChart 𝐆 𝐗 (k.trans (e.trans k'.symm)) :=
    (hM.isAEChart_chartAt x).trans ((mem_e0Groupoid_iff_isAEChart.1 he).trans (hN.isAEChart_chartAt (f x)).symm)
  have h2 : ∀ z ∈ O, (k.trans (e.trans k'.symm)) z = f z := fun z hz => by
    show k'.symm (e (k z)) = f z
    rw [← heq z hz, k'.left_inv (hOm hz)]
  have h3 : ∀ z ∈ O, z ∈ (k.trans (e.trans k'.symm)).source := fun z hz =>
    ⟨hOs hz, hOe hz, show e (k z) ∈ k'.target by rw [← heq z hz]; exact k'.map_source (hOm hz)⟩
  refine ⟨(k.trans (e.trans k'.symm)).restrOpen O hOo, isIsoChart_iff.2 ?_, ⟨h3 x hxO, hxO⟩, fun z hz => hOW hz.2, fun z hz => (h2 z hz.2).symm⟩
  exact isAEChart_of_locally fun z hz => ⟨_, h1, hz.1, Eventually.of_forall fun y => rfl⟩

/-- **The morphisms are the same**: the `𝔼₀`-morphisms of `GX/BTZ` are the a.e. `𝕄`-morphisms (l.263) that are local homeomorphisms. -/
theorem isE0Mor_iff (hM : IsSame M) (hN : IsSame N) {f : M → N} : IsE0Mor f univ ↔ IsAEMorphism 𝐆 𝐗 f ∧ IsLocalHomeomorph f := by
  constructor
  · intro hf
    refine ⟨isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 N).1
      (E0AbsMax.continuous_of_isE0Mor hf) (isPortly_reg 𝐆 𝐗 M) fun x hx => ?_, IsLocalHomeomorph.mk f fun x => ?_⟩
    · obtain ⟨h, hh, hxh, -, hfh⟩ := exists_isIsoChart_of_isE0Mor hM hN isOpen_univ hf (mem_univ x)
      obtain ⟨c, hc, c', hc', h1, h2, g, hg⟩ := charts_of_isAEChart (isIsoChart_iff.1 hh) hxh hx
      refine ⟨c, hc, c', hc', h1, by rw [hfh hxh]; exact h2, g, ?_⟩
      filter_upwards [hg, h.open_source.mem_nhds hxh] with y h3 h4
      rw [hfh h4, h3]
    · obtain ⟨h, -, hxh, -, hfh⟩ := exists_isIsoChart_of_isE0Mor hM hN isOpen_univ hf (mem_univ x)
      exact ⟨h, hxh, hfh⟩
  · rintro ⟨hf, hl⟩
    refine Causal.CBG.liftPropOn_of_locally isOpen_univ fun x _ => ?_
    obtain ⟨h, hxh, hfh⟩ := hl x
    have h1 := Causal.isAEChart_of_isAEMorphism_of_isLocalHomeomorph (isAEMorphism_iff_causal.1 hf) hl hfh
    exact ⟨h.source, h.open_source, subset_univ _, hxh,
      isE0Mor_of_isIsoChart hM hN (isIsoChart_iff.2 h1) h.open_source subset_rfl fun y _ => by rw [hfh]⟩

/-- **The embeddings are the same**: the injective `𝔼₀`-morphisms are the a.e. `𝕄`-morphisms that are open embeddings. -/
theorem isE0Mor_and_injective_iff (hM : IsSame M) (hN : IsSame N) {f : M → N} :
    IsE0Mor f univ ∧ Injective f ↔ IsAEMorphism 𝐆 𝐗 f ∧ IsOpenEmbedding f := by
  rw [isE0Mor_iff hM hN]
  exact ⟨fun h => ⟨h.1.1, h.1.2.isOpenEmbedding_of_injective h.2⟩, fun h => ⟨⟨h.1, h.2.isLocalHomeomorph⟩, h.2.injective⟩⟩

end Dict

/-! ## 3. From one class to the other, and back -/

section Construct

/-- It is enough to look at the chart at each point. -/
theorem isSame_of_chartAt {M : Type} [TopologicalSpace M] [ChartedSpace E0Y M] [HasGroupoid M e0Groupoid] [SingularGXStructure 𝐆 𝐗 M]
    (h : ∀ x : M, Causal.IsAEChart 𝐆 𝐗 (chartAt E0Y x)) : IsSame M := by
  refine ⟨fun e he => isIsoChart_iff.2 (isAEChart_of_locally fun x hx => ?_)⟩
  set k := chartAt E0Y x
  have hk : x ∈ k.source := mem_chart_source E0Y x
  have h1 := mem_e0Groupoid_iff_isAEChart.1 (HasGroupoid.compatible (G := e0Groupoid) (chart_mem_atlas E0Y x) he)
  refine ⟨k.trans (k.symm.trans e), (h x).trans h1, ⟨hk, k.map_source hk, ?_⟩, ?_⟩
  · show k.symm (k x) ∈ e.source
    rwa [k.left_inv hk]
  · filter_upwards [k.open_source.mem_nhds hk] with y hy
    show e y = e (k.symm (k y))
    rw [k.left_inv hy]

/-- **From charts to the singular structure**: `GX.E0Bridge.e0SingularGXStructure M`, the maximal a.e. atlas of the flat charts. -/
theorem isSame_e0SingularGXStructure (M : Type) [TopologicalSpace M] [ChartedSpace E0Y M] [HasGroupoid M e0Groupoid] :
    letI := E0Bridge.e0SingularGXStructure M
    IsSame M := by
  letI := E0Bridge.e0SingularGXStructure M
  refine isSame_of_chartAt fun x => isAEChart_of_charts fun y hy hr => ?_
  have hy' : chartAt E0Y x y ∈ e0Reg := by
    rcases hr with h | h
    · exact (E0LM.mem_e0RegM_iff hy).1 ((Set.ext_iff.1 (E0Bridge.reg_e0SingularGXStructure (M := M)) y).1 h)
    · rwa [reg_e0Y] at h
  obtain ⟨c, hc, hyc⟩ := mem_support.1 hy'
  exact ⟨_, E0Bridge.flatCharts_subset_aeAtlas (E0Bridge.trans_mem_flatCharts x hc), c, e0Atlas_subset hc, ⟨hy, hyc⟩, hyc, 1,
    Eventually.of_forall fun z => by rw [one_smul]; rfl⟩

variable {M : Type} [TopologicalSpace M]

/-- In an `𝔼₀`-manifold of the paper, there is at each point an a.e. isomorphism chart into `Y`. -/
theorem exists_isIsoChart [SingularGXStructure 𝐆 𝐗 M] (hM : BTZType.IsEManifold M {0}) (x : M) :
    ∃ e : OpenPartialHomeomorph M E0Y, IsIsoChart e ∧ x ∈ e.source := by
  by_cases hx : x ∈ Reg 𝐆 𝐗 M
  · obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
    exact ⟨_, isIsoChart_iff.2 (isAEChart_trans_e0Inl hc), hxc, by show c x ∈ e0Inl.source; rw [e0Inl_source]; trivial⟩
  · obtain ⟨α, hα, h⟩ := hM x hx
    obtain rfl : α = 0 := hα
    obtain ⟨-, h⟩ | ⟨h, -⟩ := h
    · obtain ⟨e, he, hxe⟩ := embedsIn_iff_exists_isAEChart.1 h
      exact ⟨_, isIsoChart_iff.2 (he.trans isAEChart_e0Inr), hxe, by show e x ∈ e0Inr.source; rw [e0Inr_source]; trivial⟩
    · exact absurd h (lt_irrefl 0)

/-- **From the singular structure to charts**: for an `𝔼₀`-manifold in the sense of l.273, the atlas of all the a.e. isomorphism charts in
`Y = 𝕄 ⊔ 𝔼₀`. -/
@[reducible] noncomputable def e0ChartedSpace [SingularGXStructure 𝐆 𝐗 M] (hM : BTZType.IsEManifold M {0}) : ChartedSpace E0Y M where
  atlas := {e | IsIsoChart e}
  chartAt x := (exists_isIsoChart hM x).choose
  mem_chart_source x := (exists_isIsoChart hM x).choose_spec.2
  chart_mem_atlas x := (exists_isIsoChart hM x).choose_spec.1

/-- The two structures agree. -/
theorem isSame_e0ChartedSpace [SingularGXStructure 𝐆 𝐗 M] (hM : BTZType.IsEManifold M {0}) :
    letI := e0ChartedSpace hM
    IsSame M := by
  letI := e0ChartedSpace hM
  exact ⟨fun _ he => he⟩

/-- **A charted structure agrees with one singular structure only.** -/
theorem IsSame.str_unique [cs : ChartedSpace E0Y M] {s₁ s₂ : SingularGXStructure 𝐆 𝐗 M} (h₁ : @IsSame M _ cs s₁) (h₂ : @IsSame M _ cs s₂) :
    s₁ = s₂ := by
  have h : IsAEMorphismOf 𝐆 s₁.aeAtlas s₂.aeAtlas (id : M → M) := by
    have h3 := (@isE0Mor_iff M _ cs s₁ M _ cs s₂ h₁ h₂ id).1
      (haveI := @IsSame.hasGroupoid M _ cs s₁ h₁; Causal.CBG.liftPropOn_id isOpen_univ)
    exact h3.1
  have h4 := IsAEMorphismOf.eq_of_isMaximalAEAtlas s₁.isMaximalAEAtlas_aeAtlas s₂.isMaximalAEAtlas_aeAtlas h
    (isAEMorphismOf_id s₂.isMaximalAEAtlas_aeAtlas.1)
  cases s₁; cases s₂; cases h4; rfl

/-- **A singular structure agrees with one charted structure only**, up to the choice of the atlas: the maximal atlases are equal. -/
theorem IsSame.maximalAtlas_unique [s : SingularGXStructure 𝐆 𝐗 M] {c₁ c₂ : ChartedSpace E0Y M} (h₁ : @IsSame M _ c₁ s) (h₂ : @IsSame M _ c₂ s) :
    @StructureGroupoid.maximalAtlas E0Y M _ _ c₁ e0Groupoid = @StructureGroupoid.maximalAtlas E0Y M _ _ c₂ e0Groupoid := by
  ext e
  exact (@IsSame.maximalAtlas_iff M _ c₁ s h₁ e).trans (@IsSame.maximalAtlas_iff M _ c₂ s h₂ e).symm

/-- **Round trip, singular → charted → singular**: the identity. -/
theorem e0SingularGXStructure_e0ChartedSpace [s : SingularGXStructure 𝐆 𝐗 M] (hM : BTZType.IsEManifold M {0}) :
    (letI := e0ChartedSpace hM; haveI := (isSame_e0ChartedSpace hM).hasGroupoid; E0Bridge.e0SingularGXStructure M) = s := by
  letI := e0ChartedSpace hM
  haveI := (isSame_e0ChartedSpace hM).hasGroupoid
  exact IsSame.str_unique (isSame_e0SingularGXStructure M) (isSame_e0ChartedSpace hM)

/-- **Round trip, charted → singular → charted**: the same maximal atlas; and the hypothesis « each singular point has type `0` » holds. -/
theorem exists_maximalAtlas_e0ChartedSpace [c : ChartedSpace E0Y M] [HasGroupoid M e0Groupoid] :
    letI := E0Bridge.e0SingularGXStructure M
    ∃ hM : BTZType.IsEManifold M {0}, @StructureGroupoid.maximalAtlas E0Y M _ _ (e0ChartedSpace hM) e0Groupoid =
      @StructureGroupoid.maximalAtlas E0Y M _ _ c e0Groupoid := by
  letI s := E0Bridge.e0SingularGXStructure M
  have h := isSame_e0SingularGXStructure M
  exact ⟨h.isEManifold, IsSame.maximalAtlas_unique (isSame_e0ChartedSpace h.isEManifold) h⟩

/-- **A singular `𝕄`-manifold comes from charts in `Y` if and only if each of its singular points has type `0`.** -/
theorem isEManifold_zero_iff [SingularGXStructure 𝐆 𝐗 M] :
    BTZType.IsEManifold M {0} ↔ ∃ c : ChartedSpace E0Y M, @HasGroupoid E0Y _ M _ c e0Groupoid ∧ @IsSame M _ c _ :=
  ⟨fun hM => ⟨e0ChartedSpace hM, @IsSame.hasGroupoid M _ (e0ChartedSpace hM) _ (isSame_e0ChartedSpace hM), isSame_e0ChartedSpace hM⟩,
    fun ⟨c, _, h⟩ => @IsSame.isEManifold M _ c _ h⟩

end Construct

/-! ## 4. The causality -/

section Causality

variable {M : Type} [TopologicalSpace M] [ChartedSpace E0Y M] [SingularGXStructure 𝐆 𝐗 M]

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- `CE M` is absolutely minimal. -/
theorem absolutelyMinimal_CE : (CE M).AbsolutelyMinimal := Causal.CBG.chartedCausality_absolutelyMinimal E0.absolutelyMinimalOn_YBTZ

/-- **`CE M` is natural** (`EGeZeroBridge.IsNatural`): near each point, a chart in `𝕄` or in `𝔼₀` is an isomorphism for the causalities. -/
theorem IsSame.isNatural (h : IsSame M) : IsNatural (CE M) := by
  haveI := h.hasGroupoid
  intro x
  have h1 := Causal.CBG.chartedCausality_chartIso (M := M) E0.chartIso_mem_e0Groupoid E0.absolutelyMinimalOn_YBTZ x
  have hx : x ∈ (chartAt E0Y x).source := mem_chart_source E0Y x
  rcases hk : chartAt E0Y x x with m | s
  · refine Or.inl ⟨(chartAt E0Y x).trans e0Inl.symm, (h.isAEChart_chartAt x).trans_chart_mem_aeAtlas (e0Atlas_subset e0Inl_symm_mem_e0Atlas),
      ⟨hx, ?_⟩, E0.chartIso_trans h1 E0.chartIso_e0Inl_symm⟩
    show chartAt E0Y x x ∈ e0Inl.symm.source
    rw [hk, e0Inl_symm_source]; exact ⟨m, rfl⟩
  · refine Or.inr ⟨none, (chartAt E0Y x).trans e0Inr.symm, isIsoChart_iff.2 ((h.isAEChart_chartAt x).trans isAEChart_e0Inr.symm), ⟨hx, ?_⟩,
      E0.chartIso_trans h1 E0.chartIso_e0Inr_symm⟩
    show chartAt E0Y x x ∈ e0Inr.symm.source
    rw [hk, e0Inr_symm_source]; exact ⟨s, rfl⟩

/-- An `𝔼₀`-manifold is an `𝔼_{≥0}`-manifold. -/
theorem isEManifold_nonneg {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] (h : BTZType.IsEManifold M {0}) :
    IsEGeZeroManifold M := fun x hx => by
  obtain ⟨α, hα, h1⟩ := h x hx
  exact ⟨α, (show α = 0 from hα).ge, h1⟩

/-- **The causality is the same**: the natural causality of `M` is `CE M`. -/
theorem IsSame.eq_CE (h : IsSame M) {C : Causal.Causality M} (hC : C.AbsolutelyMinimal) (hN : IsNatural C) : C = CE M :=
  (existsUnique_isNatural (isEManifold_nonneg h.isEManifold)).unique ⟨hC, hN⟩ ⟨absolutelyMinimal_CE, h.isNatural⟩

/-- **Spacetimes**: `M` with `C` is an `𝔼_{≥0}`-manifold with its causality if and only if it is Hausdorff, second countable and `C = CE M`. -/
theorem IsSame.isSpacetime_iff (h : IsSame M) {C : Causal.Causality M} : IsSpacetime C ↔ T2Space M ∧ SecondCountableTopology M ∧ C = CE M := by
  constructor
  · exact fun hC => ⟨hC.t2, hC.secondCountable, h.eq_CE hC.absolutelyMinimal hC.isNatural⟩
  · rintro ⟨h1, h2, rfl⟩
    exact ⟨h1, h2, isEManifold_nonneg h.isEManifold, absolutelyMinimal_CE, h.isNatural⟩

end Causality

/-! ## 5. Cauchy embeddings, Cauchy-maximality, Cauchy-compactness -/

section Cauchy

section Def

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type*} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]

/-- **A Cauchy embedding of singular `𝕄`-manifolds** (`BTZ_1.tex:233–234`): an embedding `φ : M → N` of globally hyperbolic spacetimes that is an
a.e. `𝕄`-morphism and sends a Cauchy surface of `M` to a Cauchy surface of `N`; it then sends each one to one (`IsCauchyEmb.image`). -/
structure IsCauchyEmb (C : Causal.Causality M) (D : Causal.Causality N) (φ : M → N) : Prop where
  globallyHyperbolic_source : C.GloballyHyperbolic
  globallyHyperbolic_target : D.GloballyHyperbolic
  isAEMorphism : IsAEMorphism 𝐆 𝐗 φ
  isOpenEmbedding : IsOpenEmbedding φ
  exists_cauchy : ∃ S : Set M, C.IsCauchySurface S ∧ D.IsCauchySurface (φ '' S)

variable {C : Causal.Causality M} {D : Causal.Causality N} {φ : M → N}

/-- **A Cauchy embedding creates no new type of singular point**: a singular line of `N` meets the Cauchy surface that comes from `M`. -/
theorem IsCauchyEmb.isEManifold (h : IsCauchyEmb C D φ) (hD : IsSpacetime D) {A : Set ℝ} (hM : BTZType.IsEManifold M A) :
    BTZType.IsEManifold N A := by
  intro x hx
  obtain ⟨α, hα, hxα⟩ := hD.isEManifold x hx
  obtain ⟨S, -, hS⟩ := h.exists_cauchy
  obtain ⟨γ, -, -, hγ, hr⟩ := EGeZeroCausality.exists_line hD hx
  obtain ⟨_, ⟨⟨t, -, rfl⟩, m, -, hm⟩, -⟩ := hS univ γ hγ
  have h1 : γ t ∈ singType N α := by
    refine connectedComponentIn_subset _ x ?_
    rw [← EGeZeroCausality.connectedComponentIn_sing hD.isEManifold ⟨hx, hxα⟩, ← hr]
    exact mem_range_self t
  rw [← hm] at h1
  have h2 : m ∈ Sing 𝐆 𝐗 M := (Set.ext_iff.1 (h.isAEMorphism.preimage_reg_sing h.isOpenEmbedding.isLocalHomeomorph).2 m).1 h1.1
  obtain ⟨β, hβ, h3⟩ := hM m h2
  haveI := hD.isEManifold.locallyConnectedSpace
  have h4 : α = β := h1.2.unique h1.1 (hasType_image h.isAEMorphism h.isOpenEmbedding h3)
  exact ⟨α, h4 ▸ hβ, hxα⟩

/-- **A Cauchy extension of a connected manifold is connected.** -/
theorem IsCauchyEmb.connectedSpace [ConnectedSpace M] (h : IsCauchyEmb C D φ) (hD : IsSpacetime D) : ConnectedSpace N := by
  haveI := hD.t2
  haveI := hD.secondCountable
  obtain ⟨S, -, hS⟩ := h.exists_cauchy
  obtain ⟨m₀⟩ := (inferInstance : Nonempty M)
  have hr : IsPreconnected (range φ) := (isPreconnected_range h.isOpenEmbedding.continuous)
  haveI : PreconnectedSpace N := by
    refine ⟨isPreconnected_of_forall (φ m₀) fun y _ => ?_⟩
    have hc : D.CausalCurveIn ⊤ {0} (fun _ => y) := by
      exact ⟨singleton_nonempty 0, ordConnected_singleton, fun _ _ _ _ => D.causalCurveOn_const trivial⟩
    obtain ⟨-, J, γ, -, hγ, hsub, -⟩ :=
      Causal.Causality.exists_inextensible_of_secondCountable (EGeZeroCausality.singularFlatAxioms hD).tarentin h.globallyHyperbolic_target hc
    obtain ⟨_, ⟨hz, m, -, hm⟩, -⟩ := hS J γ hγ
    have hJ : IsPreconnected (γ '' J) := hγ.1.isConnected_image.isPreconnected
    exact ⟨range φ ∪ γ '' J, subset_univ _, Or.inl ⟨m₀, rfl⟩, Or.inr (hsub ⟨0, rfl, rfl⟩), hr.union _ ⟨m, hm⟩ hz hJ⟩
  exact ⟨⟨φ m₀⟩⟩

variable (C) in
/-- **Cauchy-maximal** (`BTZ_1.tex:233–234`) among the `𝔼_A`-manifolds of l.273: each Cauchy embedding of `M` in an `𝔼_A`-manifold is onto. -/
def IsCauchyMaximal (A : Set ℝ) : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] (D : Causal.Causality N) (φ : M → N),
    IsSpacetime D → BTZType.IsEManifold N A → IsCauchyEmb C D φ → Surjective φ

/-- **The class of the extensions does not matter**, as soon as it contains that of `M`. -/
theorem isCauchyMaximal_iff_of_subset {A B : Set ℝ} (hM : BTZType.IsEManifold M A) (hAB : A ⊆ B) : IsCauchyMaximal C B ↔ IsCauchyMaximal C A := by
  constructor
  · intro h N _ _ D φ hD hN hφ
    exact h N D φ hD (fun x hx => (hN x hx).imp fun α hα => ⟨hAB hα.1, hα.2⟩) hφ
  · intro h N _ _ D φ hD _ hφ
    exact h N D φ hD (hφ.isEManifold hD hM) hφ

end Def

variable {M : Type} [TopologicalSpace M] [ChartedSpace E0Y M] [SingularGXStructure 𝐆 𝐗 M]
  {N : Type} [TopologicalSpace N] [ChartedSpace E0Y N] [SingularGXStructure 𝐆 𝐗 N]

/-- **Cauchy embeddings are the same**: those of l.233–234 are the `𝔼₀`-morphisms that are Cauchy embeddings for `CE M`, `CE N`. -/
theorem isCauchyEmb_iff (hM : IsSame M) (hN : IsSame N) {φ : M → N} :
    IsCauchyEmb (CE M) (CE N) φ ↔ Causal.IsCauchyEmbedding (CE M) (CE N) φ ∧ IsE0Mor φ univ := by
  haveI := hM.hasGroupoid
  haveI := hN.hasGroupoid
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (isE0Mor_and_injective_iff hM hN).2 ⟨h.isAEMorphism, h.isOpenEmbedding⟩
    exact ⟨⟨h.1, h.2, Causal.CBG.isEMorphismOn_of_liftPropOn (W := ⊤) E0.chartIso_mem_e0Groupoid E0.absolutelyMinimalOn_YBTZ h1, h2,
      h.exists_cauchy⟩, h1⟩
  · rintro ⟨h, h1⟩
    obtain ⟨h2, h3⟩ := (isE0Mor_and_injective_iff hM hN).1 ⟨h1, h.injective⟩
    exact ⟨h.1, h.2, h2, h3, h.exists_cauchy⟩

/-- A Cauchy embedding sends each Cauchy surface to a Cauchy surface. -/
theorem IsCauchyEmb.image [T2Space N] (hM : IsSame M) (hN : IsSame N) {φ : M → N} (h : IsCauchyEmb (CE M) (CE N) φ) {S : Set M}
    (hS : (CE M).IsCauchySurface S) : (CE N).IsCauchySurface (φ '' S) :=
  ((isCauchyEmb_iff hM hN).1 h).1.isCauchySurface_image hS

/-- **Cauchy-maximality is the same**: for a connected `M`, Cauchy-maximal among the `𝔼_A`-manifolds, for any `A` that contains `0`, is
`GX.E0Spear.IsE0CauchyMaximal`. -/
theorem IsSame.isCauchyMaximal_iff [ConnectedSpace M] (hM : IsSame M) {C : Causal.Causality M} (hC : IsSpacetime C) {A : Set ℝ}
    (hA : (0 : ℝ) ∈ A) : IsCauchyMaximal C A ↔ IsE0CauchyMaximal M := by
  obtain ⟨-, -, rfl⟩ := hM.isSpacetime_iff.1 hC
  rw [isCauchyMaximal_iff_of_subset hM.isEManifold (singleton_subset_iff.2 hA)]
  constructor
  · intro h N _ _ _ _ _ _ f hf hfm
    letI := E0Bridge.e0SingularGXStructure N
    have hN := isSame_e0SingularGXStructure N
    exact ⟨hf.injective, h N (CE N) f (hN.isSpacetime_iff.2 ⟨inferInstance, inferInstance, rfl⟩) hN.isEManifold
      ((isCauchyEmb_iff hM hN).2 ⟨hf, hfm⟩)⟩
  · intro h N _ _ D φ hD hN0 hφ
    letI := e0ChartedSpace hN0
    have hN := isSame_e0ChartedSpace hN0
    haveI := hN.hasGroupoid
    haveI := hφ.connectedSpace hD
    obtain ⟨_, _, rfl⟩ := hN.isSpacetime_iff.1 hD
    obtain ⟨h1, h2⟩ := (isCauchyEmb_iff hM hN).1 hφ
    exact (h N φ h1 h2).2

/-- **Cauchy-compactness is the same** (l.227 for a topological surface): `GX.E0AbsMax.E0CauchyCompact` is a compact acausal Cauchy surface for
the natural causality. -/
theorem IsSame.e0CauchyCompact_iff (hM : IsSame M) {C : Causal.Causality M} (hC : IsSpacetime C) :
    E0AbsMax.E0CauchyCompact M ↔ ∃ S : Set M, C.IsCauchySurface S ∧ IsCompact S ∧ C.IsAcausal S := by
  obtain ⟨-, -, rfl⟩ := hM.isSpacetime_iff.1 hC
  exact Iff.rfl

end Cauchy

/-! ## 6. The flat structure of `reg(M)` -/

section FlatStructures

open Causal.Flat

/-- « Absolutely maximal » is carried by an isometric embedding. -/
theorem absMax_of_isIsometricEmbedding {d : ℕ} {P : FlatSpacetime.{0} d → Prop} {A B : FlatSpacetime.{0} d} {φ : A → B}
    (hφ : IsIsometricEmbedding d φ) (h : AbsMax P A) : AbsMax P B := fun N hN hP f hf =>
  Surjective.of_comp (h N hN hP (f ∘ φ) (hf.comp hφ))

section Lipschitz

variable {d : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Causal.Minkowski d) X] [TopologicalSpace Y]
  [ChartedSpace (Causal.Minkowski d) Y]

/-- **« Spacelike Lipschitz » is carried by an isometric embedding.** -/
theorem isSpacelikeLipschitz_image {φ : X → Y} (hφ : IsIsometricEmbedding d φ) {S : Set X} (hL : IsSpacelikeLipschitz d S) :
    IsSpacelikeLipschitz d (φ '' S) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨V0, hpV0, -, hL0⟩ := hL p hp
  obtain ⟨g, hg⟩ := (isLocalIsometry_iff_eventually.1 hφ.1).2 p
  set e := chartAt (Causal.Minkowski d) (φ p) with he
  set e0 := chartAt (Causal.Minkowski d) p with he0
  have hsrc : ∀ᶠ y in 𝓝 p, φ y ∈ e.source :=
    hφ.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (mem_chart_source _ _))
  have hsrc0 : ∀ᶠ y in 𝓝 p, y ∈ e0.source := e0.open_source.mem_nhds (mem_chart_source _ _)
  obtain ⟨W, hWsub, hWo, hpW⟩ := mem_nhds_iff.1 (hg.and (hsrc.and hsrc0))
  have hW : ∀ y ∈ W, e (φ y) = g • e0 y ∧ φ y ∈ e.source ∧ y ∈ e0.source := fun y hy => hWsub hy
  have hWo' : IsOpen (e0 '' W) := e0.isOpen_image_of_subset_source hWo fun y hy => (hW y hy).2.2
  set U : Opens (Causal.Minkowski d) := ⟨e0 '' W ∩ V0, hWo'.inter V0.isOpen⟩ with hUdef
  set V : Opens (Causal.Minkowski d) := Causal.Flat.isomImage g U with hVdef
  have hVmem : ∀ z, z ∈ V ↔ ∃ y ∈ W, e0 y ∈ V0 ∧ g • e0 y = z := by
    intro z
    rw [← SetLike.mem_coe, hVdef, Causal.Flat.coe_isomImage]
    constructor
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hyV⟩, rfl⟩; exact ⟨y, hy, hyV, rfl⟩
    · rintro ⟨y, hy, hyV, rfl⟩; exact ⟨e0 y, ⟨⟨y, hy, rfl⟩, hyV⟩, rfl⟩
  refine ⟨V, (hVmem _).2 ⟨p, hpW, hpV0, (hW p hpW).1.symm⟩, fun z hz => ?_, ?_⟩
  · obtain ⟨y, hy, -, rfl⟩ := (hVmem z).1 hz
    rw [← (hW y hy).1]
    exact e.map_source (hW y hy).2.1
  have hset : e '' (φ '' S ∩ e.source) ∩ (V : Set (Causal.Minkowski d)) =
      g • (e0 '' (S ∩ e0.source) ∩ (V0 : Set (Causal.Minkowski d))) ∩
        (V : Set (Causal.Minkowski d)) := by
    ext z
    constructor
    · rintro ⟨⟨m, ⟨hmT, hmsrc⟩, rfl⟩, hzV⟩
      refine ⟨?_, hzV⟩
      obtain ⟨y, hy, hyV0, hyz⟩ := (hVmem _).1 hzV
      have hm : φ y = m := e.injOn (hW y hy).2.1 hmsrc ((hW y hy).1.trans hyz)
      obtain ⟨s', hs', rfl⟩ := hmT
      obtain rfl : y = s' := hφ.2 hm
      exact Set.mem_smul_set.2 ⟨e0 y, ⟨⟨y, ⟨hs', (hW y hy).2.2⟩, rfl⟩, hyV0⟩, hyz⟩
    · rintro ⟨hzA, hzV⟩
      obtain ⟨a, ⟨⟨s', ⟨hsS, hssrc⟩, rfl⟩, -⟩, rfl⟩ := Set.mem_smul_set.1 hzA
      obtain ⟨y, hy, -, hyz⟩ := (hVmem _).1 hzV
      have h1 : e0 y = e0 s' := MulAction.injective g hyz
      obtain rfl : y = s' := e0.injOn (hW y hy).2.2 hssrc h1
      exact ⟨⟨φ y, ⟨⟨y, hsS, rfl⟩, (hW y hy).2.1⟩, (hW y hy).1⟩, hzV⟩
  rw [hset]
  refine (hL0.smul Causal.Flat.isom_strongMorphism g).restrict fun z hz => ?_
  obtain ⟨y, hy, hyV0, rfl⟩ := (hVmem z).1 hz
  rw [← SetLike.mem_coe, Causal.Flat.coe_smulOpens]
  exact Set.smul_mem_smul_set hyV0

/-- The same, for a surjective one, in both directions. -/
theorem isSpacelikeLipschitz_image_iff {φ : X → Y} (hφ : IsIsometricEmbedding d φ) (hs : Surjective φ) {S : Set X} :
    IsSpacelikeLipschitz d (φ '' S) ↔ IsSpacelikeLipschitz d S := by
  refine ⟨fun h => ?_, isSpacelikeLipschitz_image hφ⟩
  have h1 := isSpacelikeLipschitz_image (BTZCauchyEasy.isIsometricEmbedding_surjInv hφ hs) h
  rwa [← image_comp, show surjInv hs ∘ φ = id from funext (leftInverse_surjInv ⟨hφ.injective, hs⟩), image_id] at h1

end Lipschitz

end FlatStructures

section RegFlat

open Causal.Flat

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]

/-- The charts of the regular part of `M`, restricted to an open `U` of regular points. -/
@[reducible] noncomputable def regChartedSpace (U : Opens M) (hU : (U : Set M) ⊆ Reg 𝐆 𝐗 M) : ChartedSpace 𝐗 U where
  atlas := {e | ∃ (y : U), ∃ c ∈ aeAtlas 𝐆 𝐗 M, e = c.subtypeRestr ⟨y⟩}
  chartAt y := (mem_support.1 (hU y.2)).choose.subtypeRestr ⟨y⟩
  mem_chart_source y := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact (mem_support.1 (hU y.2)).choose_spec.2
  chart_mem_atlas y := ⟨y, _, (mem_support.1 (hU y.2)).choose_spec.1, rfl⟩

/-- The chart changes are in `𝐆`. -/
theorem hasGroupoid_regChartedSpace (U : Opens M) (hU : (U : Set M) ⊆ Reg 𝐆 𝐗 M) :
    letI := regChartedSpace U hU
    HasGroupoid U (Causal.gxGroupoid 𝐆 𝐗) := by
  letI := regChartedSpace U hU
  refine ⟨?_⟩
  rintro _ _ ⟨y, c, hc, rfl⟩ ⟨y', c', hc', rfl⟩
  refine Causal.symm_trans_mem_gxGroupoid fun x hx => ?_
  rw [OpenPartialHomeomorph.subtypeRestr_source, OpenPartialHomeomorph.subtypeRestr_source] at hx
  obtain ⟨g, hg⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M).1.1.eventually_smul_eq hc hc' hx.1 hx.2
  exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩

/-- **The regular part as a flat spacetime**, from the singular structure alone: an open connected `U ⊆ reg(M)` with the charts of `reg(M)`. For
`U = reg(M)` this is `reg(M)` as an `𝕄`-manifold (l.261–263). -/
noncomputable def flatOf [T2Space M] (U : Opens M) (hU : (U : Set M) ⊆ Reg 𝐆 𝐗 M) [ConnectedSpace U] : FlatSpacetime.{0} 2 :=
  letI := regChartedSpace U hU
  haveI := hasGroupoid_regChartedSpace U hU
  FlatSpacetime.of U

/-- `reg(M)`, as an open set. -/
def regOpens (M : Type) [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] : Opens M := ⟨Reg 𝐆 𝐗 M, isOpen_reg 𝐆 𝐗 M⟩

/-- `reg(M)` is connected when `M` is. -/
instance connectedSpace_regOpens [ConnectedSpace M] : ConnectedSpace (regOpens M) :=
  isConnected_iff_connectedSpace.1 (isPortly_reg 𝐆 𝐗 M).isConnected

/-- **`reg(M)` as a flat spacetime.** -/
noncomputable def regFlat (M : Type) [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] [T2Space M] [ConnectedSpace M] : FlatSpacetime.{0} 2 :=
  flatOf (regOpens M) subset_rfl

variable [ChartedSpace E0Y M]

/-- `reg(M)` is the carrier of `e0RegMFlat M`. -/
theorem IsSame.e0RegM_eq (h : IsSame M) [HasGroupoid M e0Groupoid] : E0LM.e0RegM M = regOpens M := Opens.ext h.reg_eq.symm

variable [T2Space M] [ConnectedSpace M]

/-- The inclusion of `reg(M)` in an open set of regular points, between the flat structures. -/
def flatIncl [HasGroupoid M e0Groupoid] {U : Opens M} (hU : (U : Set M) ⊆ Reg 𝐆 𝐗 M) [ConnectedSpace U] (hU' : (E0LM.e0RegM M : Set M) ⊆ U) :
    e0RegMFlat M → flatOf U hU := fun y => (⟨(show E0LM.e0RegM M from y).1, hU' (show E0LM.e0RegM M from y).2⟩ : U)

/-- **The flat structure is the same**: the identity of `reg(M)` is an isometry from `GX.e0RegMFlat M` onto `reg(M)` with the charts of the
singular structure; the open set can be named `E0LM.e0RegM M` or `regOpens M`. -/
theorem IsSame.isIsometricEmbedding_flatOf (h : IsSame M) [HasGroupoid M e0Groupoid] {U : Opens M} (hU : (U : Set M) ⊆ Reg 𝐆 𝐗 M) [ConnectedSpace U]
    (hU' : (E0LM.e0RegM M : Set M) ⊆ U) :
    IsIsometricEmbedding 2 (flatIncl hU hU') := by
  refine ⟨isLocalIsometry_iff_eventually.2 ⟨?_, fun x => ?_⟩, fun a b hab =>
    Subtype.ext (congrArg (fun y : flatOf U hU => (show U from y).1) hab)⟩
  · exact (continuous_subtype_val (p := fun x => x ∈ E0LM.e0RegM M)).subtype_mk _
  · have h1 : E0LM.regChartM (show E0LM.e0RegM M from x) ∈ aeAtlas 𝐆 𝐗 M :=
      (h.isAEChart_chartAt _).trans_chart_mem_aeAtlas (e0Atlas_subset (E0LM.regAtlasChart_mem _))
    have h2 := (mem_support.1 (hU (hU' (show E0LM.e0RegM M from x).2))).choose_spec
    obtain ⟨g, hg⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M).1.1.eventually_smul_eq h1 h2.1
      ⟨mem_chart_source E0Y _, E0LM.mem_regAtlasChart_source _⟩ h2.2
    exact ⟨g, (continuous_subtype_val (p := fun x => x ∈ E0LM.e0RegM M)).continuousAt.eventually hg⟩

/-- The isometry from `GX.e0RegMFlat M` onto `reg(M)`. -/
def IsSame.regMap (h : IsSame M) [HasGroupoid M e0Groupoid] : e0RegMFlat M → regFlat M :=
  flatIncl (U := regOpens M) subset_rfl h.reg_eq.symm.subset

/-- It is an isometric embedding. -/
theorem IsSame.isIsometricEmbedding_regMap (h : IsSame M) [HasGroupoid M e0Groupoid] : IsIsometricEmbedding 2 h.regMap :=
  h.isIsometricEmbedding_flatOf subset_rfl _

/-- It is onto. -/
theorem IsSame.surjective_regMap (h : IsSame M) [HasGroupoid M e0Groupoid] : Surjective h.regMap := fun y =>
  ⟨(show E0LM.e0RegM M from ⟨(show regOpens M from y).1, h.reg_eq.le (show regOpens M from y).2⟩), rfl⟩

/-- **What an isometry carries holds for `GX.e0RegMFlat M` if and only if it holds for `reg(M)`.** -/
theorem IsSame.regFlat_iff (h : IsSame M) [HasGroupoid M e0Groupoid] {P : FlatSpacetime.{0} 2 → Prop}
    (hP : ∀ (A B : FlatSpacetime.{0} 2) (φ : A → B), IsIsometricEmbedding 2 φ → Surjective φ → P A → P B) : P (regFlat M) ↔ P (e0RegMFlat M) :=
  ⟨hP _ _ _ (BTZCauchyEasy.isIsometricEmbedding_surjInv h.isIsometricEmbedding_regMap h.surjective_regMap)
    (leftInverse_surjInv ⟨h.isIsometricEmbedding_regMap.injective, h.surjective_regMap⟩).surjective,
    hP _ _ _ h.isIsometricEmbedding_regMap h.surjective_regMap⟩

/-- « Globally hyperbolic » is the same. -/
theorem IsSame.gh_iff (h : IsSame M) [HasGroupoid M e0Groupoid] : GH (regFlat M) ↔ GH (e0RegMFlat M) :=
  h.regFlat_iff fun _ _ _ hφ hs => Cla.cover_gh_of_isIsometricEmbedding_of_surjective hφ hs

/-- « Cauchy-maximal » is the same. -/
theorem IsSame.mgh_iff (h : IsSame M) [HasGroupoid M e0Groupoid] : MGH (regFlat M) ↔ MGH (e0RegMFlat M) :=
  h.regFlat_iff fun _ _ _ hφ hs => BTZCauchyEasy.mgh_of_isIsometricEmbedding_of_surjective hφ hs

/-- « Cauchy-complete » is the same. -/
theorem IsSame.isCauchyComplete_iff (h : IsSame M) [HasGroupoid M e0Groupoid] : IsCauchyComplete 2 (regFlat M) ↔ IsCauchyComplete 2 (e0RegMFlat M) :=
  h.regFlat_iff (P := fun A => IsCauchyComplete 2 A) fun _ _ _ hφ hs => BTZCauchyEasy.isCauchyComplete_of_isIsometricEmbedding_of_surjective hφ hs

/-- « Absolutely maximal » is the same. -/
theorem IsSame.absMax_iff (h : IsSame M) [HasGroupoid M e0Groupoid] {P : FlatSpacetime.{0} 2 → Prop} : AbsMax P (regFlat M) ↔ AbsMax P (e0RegMFlat M) :=
  h.regFlat_iff fun _ _ _ hφ _ => absMax_of_isIsometricEmbedding hφ

/-- « Spacelike Lipschitz », for the regular part of a subset `S` of `M`, is the same. -/
theorem IsSame.isSpacelikeLipschitz_iff (h : IsSame M) [HasGroupoid M e0Groupoid] {S : Set M} :
    IsSpacelikeLipschitz 2 {y : regFlat M | (show regOpens M from y).1 ∈ S} ↔ IsSpacelikeLipschitz 2 (E0Surgery.regSet M S) := by
  rw [← isSpacelikeLipschitz_image_iff h.isIsometricEmbedding_regMap h.surjective_regMap]
  have h1 : h.regMap '' E0Surgery.regSet M S = {y : regFlat M | (show regOpens M from y).1 ∈ S} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      obtain ⟨z, rfl⟩ := h.surjective_regMap y
      exact ⟨z, hy, rfl⟩
  rw [h1]

end RegFlat

section Developing

open Causal.Flat

/-- A developing pair for a flat structure is one for each flat structure with the same chart changes. -/
theorem isDevelopingPair_of_isLocalIsometry_id {X : Type*} [TopologicalSpace X] {c₁ c₂ : ChartedSpace 𝐗 X}
    (hid : @IsLocalIsometry 2 X X _ c₁ _ c₂ id) {x₀ : X} {D : Causal.UniversalCover X x₀ → 𝐗}
    {ρ : Causal.Deck (Causal.UniversalCover.proj X x₀) →* 𝐆} (h : @IsDevelopingPair 2 X _ c₁ x₀ D ρ) : @IsDevelopingPair 2 X _ c₂ x₀ D ρ := by
  obtain ⟨hc, h₁⟩ := @IsDevelopingPair.gx 2 X _ c₁ x₀ D ρ h
  obtain ⟨hpc, hp₁⟩ := @isGXMorphism_flatCover_proj 2 X _ c₁ x₀
  obtain ⟨-, hp₂⟩ := @isGXMorphism_flatCover_proj 2 X _ c₂ x₀
  have key : (letI := @flatCoverChartedSpace 2 X _ c₂ x₀; Causal.IsGXMorphism 𝐆 𝐗 D) := by
    letI := @flatCoverChartedSpace 2 X _ c₂ x₀
    refine Causal.IsGXMorphism.mk hc fun z => ?_
    obtain ⟨a, ha⟩ := h₁ z
    obtain ⟨b, hb⟩ := hp₁ z
    obtain ⟨b', hb'⟩ := hp₂ z
    obtain ⟨k, hk⟩ := ((@isLocalIsometry_iff_eventually 2 X X _ c₁ _ c₂ id).1 hid).2 (Causal.UniversalCover.proj X x₀ z)
    refine ⟨a * b⁻¹ * k⁻¹ * b', ?_⟩
    filter_upwards [ha, hb, hb', hpc.continuousAt.eventually hk] with w h1 h2 h3 h4
    simp only [id_eq] at h4
    rw [h1, mul_smul, mul_smul, mul_smul, ← h3, h4, inv_smul_smul, h2, inv_smul_smul]
  exact @IsDevelopingPair.mk 2 X _ c₂ x₀ D ρ key (@IsDevelopingPair.equiv 2 X _ c₁ x₀ D ρ h)

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] [ChartedSpace E0Y M] [T2Space M] [ConnectedSpace M]

/-- `reg(M)` with the charts of the singular structure, on the carrier of `GX.e0RegMFlat M`. -/
noncomputable def IsSame.regFlat' (h : IsSame M) [HasGroupoid M e0Groupoid] : FlatSpacetime.{0} 2 :=
  haveI := e0RegM_connectedSpace M
  flatOf (E0LM.e0RegM M) h.reg_eq.symm.subset

/-- It is `regFlat M`: the two open sets are equal. -/
theorem IsSame.regFlat'_eq (h : IsSame M) [HasGroupoid M e0Groupoid] : h.regFlat' = regFlat M := by
  have key : ∀ (U V : Opens M) (hU : (U : Set M) ⊆ Reg 𝐆 𝐗 M) (hV : (V : Set M) ⊆ Reg 𝐆 𝐗 M) [ConnectedSpace U] [ConnectedSpace V],
      U = V → flatOf U hU = flatOf V hV := by rintro U _ _ _ _ _ rfl; rfl
  haveI := e0RegM_connectedSpace M
  exact key _ _ _ _ h.e0RegM_eq

/-- **Developing maps and holonomies are the same**: the universal cover depends on the topology only, and a pair `(D, ρ)` is developing for
`GX.e0RegMFlat M` if and only if it is for `reg(M)` with the charts of the singular structure. -/
theorem IsSame.isDevelopingPair_iff (h : IsSame M) [HasGroupoid M e0Groupoid] (x₀ : e0RegMFlat M)
    (D : Causal.UniversalCover (e0RegMFlat M) x₀ → 𝐗) (ρ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀) →* 𝐆) :
    IsDevelopingPair x₀ D ρ ↔ @IsDevelopingPair 2 h.regFlat' h.regFlat'.top h.regFlat'.cs x₀ D ρ := by
  haveI := e0RegM_connectedSpace M
  let φ : e0RegMFlat M → h.regFlat' := flatIncl h.reg_eq.symm.subset subset_rfl
  have h1 : IsIsometricEmbedding 2 φ := h.isIsometricEmbedding_flatOf _ _
  have hs : Surjective φ := fun y => ⟨y, rfl⟩
  have h2 := BTZCauchyEasy.isIsometricEmbedding_surjInv h1 hs
  rw [show surjInv hs = id from funext fun y => rightInverse_surjInv hs y] at h2
  exact ⟨isDevelopingPair_of_isLocalIsometry_id h1.1, isDevelopingPair_of_isLocalIsometry_id h2.1⟩

end Developing

/-! ## 7. The local morphisms, and the `C¹` Cauchy surfaces of `GX/BTZ` -/

section Local

variable {M : Type} [TopologicalSpace M] [ChartedSpace E0Y M] [SingularGXStructure 𝐆 𝐗 M]
  {N : Type} [TopologicalSpace N] [ChartedSpace E0Y N] [SingularGXStructure 𝐆 𝐗 N]

/-- **The local embeddings are the same**: the injective `𝔼₀`-morphisms on an open set `W` are the a.e. isomorphism charts of source `W`. -/
theorem isE0Mor_injOn_iff [Nonempty M] (hM : IsSame M) (hN : IsSame N) {f : M → N} {W : Set M} (hW : IsOpen W) :
    IsE0Mor f W ∧ InjOn f W ↔ ∃ h : OpenPartialHomeomorph M N, IsIsoChart h ∧ h.source = W ∧ EqOn f h W := by
  constructor
  · rintro ⟨hf, hi⟩
    have hloc := fun x (hx : x ∈ W) => exists_isIsoChart_of_isE0Mor hM hN hW hf hx
    have hc : ContinuousOn f W := fun x hx => by
      obtain ⟨h, -, hxh, -, hfh⟩ := hloc x hx
      exact (((h.continuousOn.congr hfh).continuousAt (h.open_source.mem_nhds hxh))).continuousWithinAt
    have ho : IsOpenMap (W.restrict f) := by
      refine isOpenMap_iff_nhds_le.2 fun x => ?_
      obtain ⟨h, -, hxh, hhW, hfh⟩ := hloc x x.2
      have h1 : map f (𝓝 (x : M)) = 𝓝 (f x) := by
        rw [map_congr (eventuallyEq_of_mem (h.open_source.mem_nhds hxh) hfh), h.map_nhds_eq hxh, hfh hxh]
      show 𝓝 (f x) ≤ map (f ∘ Subtype.val) (𝓝 x)
      rw [← map_map, hW.isOpenEmbedding_subtypeVal.map_nhds_eq, h1]
    refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f W) hc ho hW, isIsoChart_iff.2 (isAEChart_of_locally fun x hx => ?_),
      rfl, fun x _ => rfl⟩
    obtain ⟨h, h1, hxh, -, hfh⟩ := hloc x hx
    exact ⟨h, isIsoChart_iff.1 h1, hxh, eventuallyEq_of_mem (h.open_source.mem_nhds hxh) hfh⟩
  · rintro ⟨h, h1, rfl, hfh⟩
    exact ⟨isE0Mor_of_isIsoChart hM hN h1 hW subset_rfl hfh, h.injOn.congr hfh.symm⟩

/-- `Y` agrees with itself. -/
theorem isSame_e0Y : IsSame E0Y := by
  refine ⟨fun e he => ?_⟩
  obtain rfl : e = OpenPartialHomeomorph.refl E0Y := he
  exact isIsoChart_iff.2 Causal.isAEChart_refl

variable (C : Causal.Causality M)

omit [ChartedSpace E0Y M] in
/-- **The `C¹` spacelike compact Cauchy surfaces of `GX/BTZ`, from the singular structure alone**: `S` is a compact Cauchy surface, spacelike
Lipschitz in the flat charts of `reg(M)`, and where a spear of `𝔼₀`, embedded in `M` by an a.e. isomorphism chart, meets `S` in a graph above the
closed disc that stays in the shaft, this graph is `C¹` on the rim. -/
structure IsC1SpacelikeCauchy [T2Space M] [ConnectedSpace M] (S : Set M) : Prop where
  cauchy : C.IsCauchySurface S
  compact : IsCompact S
  reg : Causal.Flat.IsSpacelikeLipschitz 2 {y : regFlat M | (show regOpens M from y).1 ∈ S}
  rim : ∀ (R v : ℝ) (h : OpenPartialHomeomorph E0Y M) (τS : ℂ → ℝ), 0 < R → IsIsoChart h → E0Spear.spearY v R ⊆ h.source →
    ContinuousOn τS (Metric.closedBall 0 R) → (∀ z : ℂ, ‖z‖ ≤ R → v + R / 2 < τS z) →
    (∀ x ∈ E0Spear.spear v R, (h (E0.paperInY x) ∈ S ↔ x.1 = τS x.2)) → ContDiff ℝ 1 (E0Surgery.rimFun τS R)

variable {C}

/-- **It is `GX.E0Surgery.IsE0C1SpacelikeCauchy`**, which so does not depend on the atlas. -/
theorem IsSame.isC1SpacelikeCauchy_iff [T2Space M] [ConnectedSpace M] [HasGroupoid M e0Groupoid] (hM : IsSame M) (hC : IsSpacetime C) {S : Set M} :
    IsC1SpacelikeCauchy C S ↔ E0Surgery.IsE0C1SpacelikeCauchy M S := by
  obtain ⟨-, -, rfl⟩ := hM.isSpacetime_iff.1 hC
  constructor
  · intro h
    refine ⟨h.1, h.2, hM.isSpacelikeLipschitz_iff.1 h.3, fun R v W ψ τS hR hW hs hψ hi hτ hsh hS => ?_⟩
    obtain ⟨k, hk, rfl, hkψ⟩ := (isE0Mor_injOn_iff isSame_e0Y hM hW).1 ⟨hψ, hi⟩
    exact h.4 R v k τS hR hk hs hτ hsh fun x hx => by rw [← hkψ (hs ⟨x, hx, rfl⟩)]; exact hS x hx
  · intro h
    refine ⟨h.1, h.2, hM.isSpacelikeLipschitz_iff.2 h.3, fun R v k τS hR hk hs hτ hsh hS => ?_⟩
    obtain ⟨h1, h2⟩ := (isE0Mor_injOn_iff isSame_e0Y hM k.open_source).2 ⟨k, hk, rfl, fun _ _ => rfl⟩
    exact h.4 R v k.source k τS hR k.open_source hs h1 h2 hτ hsh hS

/-- **Spear neighbourhoods given by a chart** (`GX.E0Spear.IsSpearNbhd`) from the singular structure alone: a closed `U` that is the image of a
spear of `𝔼₀` by an a.e. isomorphism chart, defined on an open set that contains the spear. In l.611–617 the isomorphism is asked on `U` only: that form
is `GX.EGeZeroSpears.IsSpearNbhd`, and a chart gives one (`GX.EGeZeroSpears.isSpearNbhd_of_chart`). -/
theorem IsSame.isSpearNbhd_iff (hM : IsSame M) {p : M} {R : ℝ} {U : Set M} : E0Spear.IsSpearNbhd p R U ↔ 0 < R ∧ IsClosed U ∧
    ∃ (v : ℝ) (h : OpenPartialHomeomorph E0Y M), IsIsoChart h ∧ E0Spear.spearY v R ⊆ h.source ∧ h (E0Spear.yVertex v) = p ∧
      U = h '' E0Spear.spearY v R := by
  constructor
  · rintro ⟨h1, h2, v, W, ψ, hW, hs, hψ, hi, hp, rfl⟩
    obtain ⟨k, hk, rfl, hkψ⟩ := (isE0Mor_injOn_iff isSame_e0Y hM hW).1 ⟨hψ, hi⟩
    have hv : E0Spear.yVertex v ∈ E0Spear.spearY v R := ⟨_, E0Spear.vertex_mem_spear h1.le, rfl⟩
    exact ⟨h1, h2, v, k, hk, hs, by rw [← hkψ (hs hv)]; exact hp, image_congr fun x hx => hkψ (hs hx)⟩
  · rintro ⟨h1, h2, v, k, hk, hs, hp, rfl⟩
    obtain ⟨h3, h4⟩ := (isE0Mor_injOn_iff isSame_e0Y hM k.open_source).2 ⟨k, hk, rfl, fun _ _ => rfl⟩
    exact ⟨h1, h2, v, k.source, k, k.open_source, hs, h3, h4, hp, rfl⟩

end Local

/-! ## 8. A theorem of `GX/BTZ` in the words of l.261–273 -/

section Printed

open Causal.Flat

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- **`GX.E0MixedDiamond.cor_abs_max_C1_spear` for the `𝔼₀`-manifolds of l.273**, no chart in `Y` being given: if `M` is a connected `𝔼₀`-manifold,
globally hyperbolic, with a `C¹` compact Cauchy surface, and Cauchy-maximal, then `reg(M)` is globally hyperbolic, Cauchy-complete (with a space-like
Lipschitz surface, where l.227 has a smooth one) and absolutely maximal. -/
theorem abs_max_of_isEManifold [T2Space M] [ConnectedSpace M] (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic)
    {S : Set M} (hS : IsC1SpacelikeCauchy C S) {A : Set ℝ} (hA : (0 : ℝ) ∈ A) (hmax : IsCauchyMaximal C A) :
    GH (regFlat M) ∧ IsCauchyComplete 2 (regFlat M) ∧ AbsMax (fun _ => True) (regFlat M) := by
  letI := e0ChartedSpace hM
  have h := isSame_e0ChartedSpace hM
  haveI := h.hasGroupoid
  haveI := hC.secondCountable
  have hS' := (h.isC1SpacelikeCauchy_iff hC).1 hS
  have hmax' := (h.isCauchyMaximal_iff hC hA).1 hmax
  obtain ⟨-, -, rfl⟩ := h.isSpacetime_iff.1 hC
  obtain ⟨h1, h2, h3⟩ := E0MixedDiamond.cor_abs_max_C1_spear hG ⟨S, hS'⟩ hmax'
  exact ⟨h.gh_iff.2 h1, h.isCauchyComplete_iff.2 h2, h.absMax_iff.2 h3⟩

end Printed

/-! ## 9. The instance: `𝔼₀`, and its half `{τ < 0}`, which is not Cauchy-maximal -/

section Instance

open Causal.Causality

/-- `τ` increases strictly along `≤` of `𝔼₀`. -/
theorem fst_lt_of_le {x y : E0} (h : E0.causality.le ⊤ x y) (hne : x ≠ y) : x.1 < y.1 := by
  have hd := (E0.le_top_iff.1 h).dist_le
  rcases (E0.calculus_le h).2.2.1.lt_or_eq with h' | h'
  · exact h'
  · rw [h', sub_self, mul_zero] at hd; exact absurd (dist_le_zero.1 hd) hne

/-- A causal curve of `𝔼₀` with `τ` bounded below can be extended to the past. -/
theorem pastExtensible_top {J : Set ℝ} {γ : ℝ → E0} (hγ : E0.causality.CausalCurveIn ⊤ J γ) (hJ : BddBelow J) {a : ℝ}
    (hT : ∀ u ∈ J, a < (γ u).1) : E0.causality.PastExtensible ⊤ J γ := by
  by_cases hmin : ∃ a', IsLeast J a'
  · obtain ⟨a', ha⟩ := hmin
    exact pastExtensible_of_isLeast E0.causallyArcConnected E0.isCausal hγ ha (E0.Jminus_ne_singleton trivial)
  have hglb : IsGLB J (sInf J) := isGLB_csInf hγ.nonempty hJ
  have hαJ : sInf J ∉ J := fun hα => hmin ⟨_, hα, hglb.1⟩
  have hgt : ∀ u ∈ J, sInf J < u := fun u hu => lt_of_le_of_ne (hglb.1 hu) fun he => hαJ (he ▸ hu)
  obtain ⟨p, hp⟩ := E0.exists_tendsto_of_bddBelow (fun u hu u' hu' h => E0.le_top_iff.1 (hγ.le_of_le hu hu' h)) hγ.nonempty hγ.ordConnected
    hglb hαJ ⟨a, by rintro _ ⟨u, hu, rfl⟩; exact (hT u hu).le⟩
  exact pastExtensible_of_tendsto_opens E0.isClosed_Jminus E0.stronglyCausal E0.causallyArcConnected E0.isCausal hγ trivial hgt
    (Causal.Flat.ordConnected_insert_of_isGLB hγ.ordConnected hglb) hp (E0.Jminus_ne_singleton trivial)

/-- A causal curve of `𝔼₀` with `τ` bounded above can be extended to the future. -/
theorem futureExtensible_top {J : Set ℝ} {γ : ℝ → E0} (hγ : E0.causality.CausalCurveIn ⊤ J γ) (hJ : BddAbove J) {a : ℝ}
    (hT : ∀ u ∈ J, (γ u).1 < a) : E0.causality.FutureExtensible ⊤ J γ := by
  by_cases hmax : ∃ b', IsGreatest J b'
  · obtain ⟨b', hb⟩ := hmax
    exact futureExtensible_of_isGreatest E0.causallyArcConnected E0.isCausal hγ hb (E0.Jplus_ne_singleton trivial)
  have hlub : IsLUB J (sSup J) := isLUB_csSup hγ.nonempty hJ
  have hβJ : sSup J ∉ J := fun hβ => hmax ⟨_, hβ, hlub.1⟩
  have hlt : ∀ u ∈ J, u < sSup J := fun u hu => lt_of_le_of_ne (hlub.1 hu) fun he => hβJ (he ▸ hu)
  obtain ⟨p, hp⟩ := E0.exists_tendsto_of_bddAbove (fun u hu u' hu' h => E0.le_top_iff.1 (hγ.le_of_le hu hu' h)) hγ.nonempty hγ.ordConnected
    hlub hβJ ⟨a, by rintro _ ⟨u, hu, rfl⟩; exact (hT u hu).le⟩
  exact futureExtensible_of_tendsto_opens E0.isClosed_Jplus E0.stronglyCausal E0.causallyArcConnected E0.isCausal hγ trivial hlt
    (Causal.Flat.ordConnected_insert_of_isLUB hγ.ordConnected hlub) hp (E0.Jplus_ne_singleton trivial)

/-- **`{τ = a}` is a Cauchy surface of `𝔼₀`.** -/
theorem isCauchySurface_level_E0 (a : ℝ) : E0.causality.IsCauchySurface {z : E0 | z.1 = a} := by
  intro I γ hγ
  have hle := fun u (hu : u ∈ I) u' (hu' : u' ∈ I) h => hγ.1.le_of_le hu hu' h
  obtain ⟨hpi, hfi⟩ := inextensible_iff.1 hγ
  obtain ⟨hd, hsub, htan, hpast, hfut⟩ := hγ.1.arctanReparam
  have hbb : BddBelow (Real.arctan '' I) := ⟨-(Real.pi / 2), fun u hu => (hsub hu).1.le⟩
  have hba : BddAbove (Real.arctan '' I) := ⟨Real.pi / 2, fun u hu => (hsub hu).2.le⟩
  obtain ⟨s₁, hs₁, h₁⟩ : ∃ s ∈ I, (γ s).1 ≤ a := by
    by_contra hcon
    push Not at hcon
    exact hpi.2 (hpast (pastExtensible_top hd hbb fun u hu => hcon _ (htan u hu)))
  obtain ⟨s₂, hs₂, h₂⟩ : ∃ s ∈ I, a ≤ (γ s).1 := by
    by_contra hcon
    push Not at hcon
    exact hfi.2 (hfut (futureExtensible_top hd hba fun u hu => hcon _ (htan u hu)))
  obtain ⟨s, hs, hsc⟩ : ∃ s ∈ I, (γ s).1 = a := by
    rcases le_total s₁ s₂ with h12 | h21
    · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc h12 (continuous_fst.comp_continuousOn (hγ.1.continuousOn_Icc hs₁ hs₂)) ⟨h₁, h₂⟩
      exact ⟨s, hγ.1.ordConnected.out hs₁ hs₂ hs, hs0⟩
    · exact ⟨s₂, hs₂, le_antisymm ((E0.calculus_le (hle s₂ hs₂ s₁ hs₁ h21)).2.2.1.trans h₁) h₂⟩
  refine ⟨γ s, ⟨⟨s, hs, rfl⟩, hsc⟩, ?_⟩
  rintro _ ⟨⟨s', hs', rfl⟩, hs'c⟩
  have hs'c' : (γ s').1 = a := hs'c
  by_contra hne
  rcases le_total s s' with h | h
  · exact absurd (fst_lt_of_le (hle s hs s' hs' h) (Ne.symm hne)) (by rw [hsc, hs'c']; exact lt_irrefl _)
  · exact absurd (fst_lt_of_le (hle s' hs' s hs h) hne) (by rw [hsc, hs'c']; exact lt_irrefl _)

/-- The time `τ` of `𝔼₀`. -/
noncomputable def tau (x : EAll none) : ℝ := (E0.toPaper x).1

/-- It is continuous. -/
theorem continuous_tau : Continuous tau := continuous_fst.comp E0.toPaper.continuous

/-- The half `{τ < 0}` of `𝔼₀`. -/
noncomputable def pastHalf : Opens (EAll none) := ⟨{x | tau x < 0}, isOpen_lt continuous_tau continuous_const⟩

/-- `τ` increases strictly along `≤`. -/
theorem tau_lt {x y : EAll none} (h : (modelCausality none).le ⊤ x y) (hne : x ≠ y) : tau x < tau y :=
  fst_lt_of_le ((isCausalIso_modelIso none).le_top_iff.1 h) fun h1 => hne (E0.toPaper.injective h1)

/-- `{τ = a}` is a Cauchy surface of `𝔼₀`, for the causality of the model. -/
theorem isCauchySurface_tau (a : ℝ) : (modelCausality none).IsCauchySurface {x | tau x = a} := by
  refine ((isCausalIso_modelIso none).isEMorphism.isCauchySurfaceOn_image_iff E0.toPaper.injective.injOn (V := ⊤) (U := ⊤) le_rfl ?_
    (subset_univ _)).2 ?_
  · rw [Opens.coe_top, Opens.coe_top, image_univ]; exact E0.toPaper.surjective.range_eq.symm
  · have h1 : modelIso none '' {x | tau x = a} = {z : E0 | z.1 = a} := Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      fun z hz => ⟨E0.toPaper.symm z, by show (E0.toPaper _).1 = a; rw [Homeomorph.apply_symm_apply]; exact hz, E0.toPaper.apply_symm_apply z⟩
    rw [h1]
    exact isCauchySurface_level_E0 a

/-- `{τ < 0}` is connected. -/
instance connectedSpace_pastHalf : ConnectedSpace pastHalf := by
  have hc : IsConnected {w : ℝ × ℂ | w.1 < 0} :=
    ⟨⟨(-1, 0), by norm_num⟩, (convex_halfSpace_lt (f := fun w : ℝ × ℂ => w.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).isPreconnected⟩
  have h := hc.image E0.toPaper.symm E0.toPaper.symm.continuous.continuousOn
  have h1 : E0.toPaper.symm '' {w : ℝ × ℂ | w.1 < 0} = (pastHalf : Set (EAll none)) := by
    rw [E0.toPaper.symm.image_eq_preimage_symm]; rfl
  rw [h1] at h
  exact isConnected_iff_connectedSpace.1 h

/-- `{τ < 0}` is a past set. -/
theorem mem_pastHalf_of_le {x y : EAll none} (hx : x ∈ pastHalf) (h : (modelCausality none).le ⊤ y x) : y ∈ pastHalf := by
  by_cases hne : y = x
  · exact hne ▸ hx
  · exact (tau_lt h hne).trans hx

/-- **The inclusion `{τ < 0} → 𝔼₀` is a Cauchy embedding.** -/
theorem isCauchyEmb_pastHalf : IsCauchyEmb (openCausality (modelCausality none) pastHalf) (modelCausality none) (Subtype.val : pastHalf → EAll none) := by
  have hA := causallyArcConnected_model none
  have hG := globallyHyperbolic_model none
  have hW : (modelCausality none).IsCauchySurfaceOn pastHalf {x | tau x = -1} :=
    isCauchySurfaceOn_of_isPast hA hG.1 continuous_tau (fun _ _ => tau_lt) (W := pastHalf) (fun _ _ => mem_pastHalf_of_le)
      (fun x hx => show tau x < 0 by rw [show tau x = -1 from hx]; norm_num) (isCauchySurface_tau (-1))
  haveI : Nonempty pastHalf := inferInstance
  have hm := isEMorphismOn_of_chartIso (chartIso_opens (modelCausality none) pastHalf)
  have hr : (Subtype.val : pastHalf → EAll none) '' (Subtype.val ⁻¹' {x | tau x = -1}) = {x | tau x = -1} := by
    refine image_preimage_eq_of_subset fun x hx => ⟨⟨x, ?_⟩, rfl⟩
    show tau x < 0
    rw [show tau x = -1 from hx]; norm_num
  refine ⟨Causal.Causality.globallyHyperbolic_toSubtype (Causal.Causality.GloballyHyperbolicOn.of_causallyConvexIn hA hG ⟨le_top, fun _ _ _ hq _ hz =>
    mem_pastHalf_of_le hq (Causal.Causality.mem_diamond.1 hz).2⟩), hG, isAEMorphism_opensSingular_val pastHalf,
    pastHalf.isOpen.isOpenEmbedding_subtypeVal, Subtype.val ⁻¹' {x | tau x = -1}, ?_, by rw [hr]; exact isCauchySurface_tau (-1)⟩
  refine (hm.isCauchySurfaceOn_image_iff Subtype.val_injective.injOn (V := ⊤) (U := pastHalf) (fun _ _ => by simp [Causal.mem_chartSource])
    (by simp) (subset_univ _)).2 ?_
  exact hr.symm ▸ hW

/-- The point `(τ, 0)` of the axis is singular. -/
theorem axis_mem_sing (t : ℝ) : E0.toPaper.symm (t, 0) ∈ Sing 𝐆 𝐗 (EAll none) := fun h =>
  (E0.mem_reg_iff_toPaper _).1 h (by rw [Homeomorph.apply_symm_apply]; rfl)

/-- `𝔼₀` is an `𝔼₀`-manifold in the sense of l.273. -/
theorem isEManifold_model : BTZType.IsEManifold (EAll none) {0} := fun x _ => ⟨0, rfl, hasType_model none x⟩

/-- **An instance of the dictionary**: `N = 𝔼₀` and `M = {τ < 0}`, two connected `𝔼₀`-manifolds in the sense of l.261–273, globally
hyperbolic, with BTZ points; `M → N` is a Cauchy embedding that is not onto. So `M` is not Cauchy-maximal, neither in the sense of l.233–234, for any set
of types that contains `0`, nor in that of `GX.E0Spear.IsE0CauchyMaximal`, for its atlas `e0ChartedSpace`. -/
theorem exists_instance : ∃ (M N : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 M)
    (_ : SingularGXStructure 𝐆 𝐗 N) (C : Causal.Causality M) (D : Causal.Causality N) (φ : M → N) (hM : BTZType.IsEManifold M {0})
    (_ : BTZType.IsEManifold N {0}), ConnectedSpace M ∧ ConnectedSpace N ∧ IsSpacetime C ∧ IsSpacetime D ∧ (singType M 0).Nonempty ∧
      (singType N 0).Nonempty ∧ IsCauchyEmb C D φ ∧ ¬ Surjective φ ∧ (∀ A : Set ℝ, 0 ∈ A → ¬ IsCauchyMaximal C A) ∧
        ¬ @IsE0CauchyMaximal M _ (e0ChartedSpace hM) := by
  have hN := isSpacetime_model none
  have hC : IsSpacetime (openCausality (modelCausality none) pastHalf) :=
    isSpacetime_opens hN pastHalf ((causallyArcConnected_model none).absolutelyMinimalOn_all pastHalf)
  have hφ := isCauchyEmb_pastHalf
  have hs : ∀ x : pastHalf, x ∈ Sing 𝐆 𝐗 pastHalf → BTZType.HasType 0 x := fun x hx => by
    obtain ⟨α, hα, h1⟩ := hC.isEManifold x hx
    haveI := hN.isEManifold.locallyConnectedSpace
    have h2 : (x : EAll none) ∈ Sing 𝐆 𝐗 (EAll none) := by rw [sing_opensSingular] at hx; exact hx
    obtain rfl : α = 0 := (hasType_image hφ.isAEMorphism hφ.isOpenEmbedding h1).unique h2 (hasType_model none x)
    exact h1
  have hM : BTZType.IsEManifold pastHalf {0} := fun x hx => ⟨0, rfl, hs x hx⟩
  have hp : (E0.toPaper.symm (-1, 0) : EAll none) ∈ pastHalf := by
    show (E0.toPaper (E0.toPaper.symm (-1, 0))).1 < 0
    rw [Homeomorph.apply_symm_apply]; norm_num
  have hpS : (⟨_, hp⟩ : pastHalf) ∈ Sing 𝐆 𝐗 pastHalf := by rw [sing_opensSingular]; exact axis_mem_sing (-1)
  have hns : ¬ Surjective (Subtype.val : pastHalf → EAll none) := fun h => by
    obtain ⟨x, hx⟩ := h (E0.toPaper.symm (0, 0))
    have h1 : tau x < 0 := x.2
    rw [hx] at h1
    have h2 : tau (E0.toPaper.symm (0, 0)) = 0 := by show (E0.toPaper _).1 = 0; rw [Homeomorph.apply_symm_apply]
    exact absurd h1 (by rw [h2]; exact lt_irrefl 0)
  have hnm : ∀ A : Set ℝ, 0 ∈ A → ¬ IsCauchyMaximal (openCausality (modelCausality none) pastHalf) A := fun A hA h =>
    hns (h (EAll none) (modelCausality none) _ hN (fun x hx => ⟨0, hA, hasType_model none x⟩) hφ)
  refine ⟨pastHalf, EAll none, _, _, _, _, _, _, _, hM, isEManifold_model, connectedSpace_pastHalf, inferInstance, hC, hN, ⟨_, hpS, hs _ hpS⟩,
    ⟨_, axis_mem_sing 0, hasType_model none _⟩, hφ, hns, hnm, fun h => ?_⟩
  exact hnm {0} rfl ((@IsSame.isCauchyMaximal_iff pastHalf _ (e0ChartedSpace hM) _ _ (isSame_e0ChartedSpace hM) _ hC {0} rfl).2 h)

end Instance

end E0Class
end GX
