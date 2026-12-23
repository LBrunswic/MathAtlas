import GX.BBS.AdSBTZSpace
import GX.BBS.HSBTZSphere
import GX.BBS.HSQuotient
import GX.BBS.HSBTZSpiral
import GX.BBS.SingularLines
import GX.Lorentz.DSTriangleApex

/-!
# The cone charts of `ℬ` along its two lines (BBS § 3.7): the suspension `e(𝔢(L))` of a BTZ-like circle `L` is homeomorphic to `{x₀ > −1} ⊂ ℬ` for the line `c` (`L` of past type), to `{x₀ < 1} ⊂ ℬ` for `c₊` (`L` of future type), and its singular line covers the whole line

Target `T-bbs-ads-btz-line-chart` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N62 § 3; DEC-214, DEC-275 (b), DEC-280 (a), DEC-315). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.1370–1377 and `bbsrem:open_domain_intersection_future`
(l.1379–1391). No label is marked: what is proved here is topological, with the reading in the
charts; the singular AdS structure on `ℬ` is `T-bbs-ads-btz-singular` (SCOPE (a)). 0 `sorry`,
standard axioms only.

> The resulting space is a manifold $\mathcal{B}$ containing two singular lines, that we abusively
> still denote $c$ and $c_+$, and is locally $\AdS_3$ outside $c$, $c_+$. (l.1373–1374)
>
> It follows easily that $c$ is a BTZ-like past singularity, and that $c_+$ is a BTZ-like future
> singularity. (l.1376–1377)
>
> If $I=i^+(\ell(p))$, then $L=i^+(L)$ and $i^-(L)=\emptyset$. The singularity is then called a
> \textit{BTZ-like past singularity}. (l.873–874)

## Main declarations

One construction with a sign `η = ±1` (DEC-214): `η = 1` is the line `c`, `η = −1` the line `c₊`.
`p = (0; 1, 0)` (`GX.SingularHSStructure.isoBasePt`) is the direction of `c` at the base point
`p₀ = (1; 0)` of the κ-cone, `Ξ = kStraight (−1) : ℝ^{1,2} ≃ₜ {x₀ > −1} ⊂ X₋₁` the cone map at `p₀`,
`B_c = HS.boost 1 c`.

* **`dγ₀` at `p₀` is the boost.** `γ₀` fixes `p₀` (`GX.adsBTZGamma_kBase`), is the restriction of a
  linear map (`GX.adsBTZGamma_hasFDerivAt`) which is `B_ζ` on `T_{p₀}X₋₁ ≃ ℝ^{1,2}`
  (`GX.adsBTZGamma_tangent`), and `Ξ(B_ζ u) = γ₀ Ξ(u)` (`GX.kStraight_boost`).
* **The wedge is a cone at `±p₀`.** For `u` with `|u₂| < η u_t`, the point of `ũAdS₃` over `η Ξ(u)`
  (`GX.adsBTZConePt`) is in `E` (`GX.adsBTZConePt_mem`) and has the rapidity of `u`
  (`GX.adsRapidity_adsBTZConePt`); one and only one `B_ζⁿ u`, `n ∈ ℤ`, has rapidity in
  `[φ₁, φ₁ + ζ[` (`GX.existsUnique_boost_rapidity`).
* **The class map.** `GX.adsBTZClass` sends `w ∈ E ∪ c̃ ∪ c̃₊` to the class of `γ₀ⁿ w ∈ W̄`
  (`GX.adsBTZClass_eq_mk_iff`); it is continuous, at the points of the lines too
  (`GX.continuousOn_adsBTZClass`). `x₀` and `y₁` descend to `ℬ` (`GX.AdSBTZSpace.x₀`, `.y₁`).
* **The circles.** `Δ.IsBTZLine η ζ` (`GX.GammaLinkCircle.DevData.IsBTZLine`): `Δ` is developing data
  of a circle at `p`, of type `.btzPast` (`η = 1`) or `.btzFuture` (`η = −1`), with holonomy `B_ζ` or
  `B_ζ⁻¹`. Such data exist for every `ζ > 0` (**`GX.exists_isBTZLine`**).
* **The homeomorphism.** For every such `Δ`, **`GX.GammaLinkCircle.DevData.IsBTZLine.lineHomeo`**
  `: Susp (BiSusp L) ≃ₜ {z : ℬ | −1 < η x₀ z}`, `[[E s, t], r] ↦` the class of the point over
  `η Ξ(r (cos t p + sin t w(s)))`, `w = Δ.vlift` (`…lineHomeo_suspPt`).
* **The lines.** The point of abscissa `b` of the singular line of `e(𝔢(L))` goes to the class of
  `(arccos η, η b e₁)` (`…lineHomeo_singLine`): abscissa `b` on `c`, abscissa `−b` on `c₊`. A point goes
  to the line iff it is on the singular line (`…lineHomeo_mem_line_iff`), which covers the whole line
  (`…lineHomeo_image_singLine`); the vertex goes to the point over `η p₀` (`…lineHomeo_vertex`); the
  other line is outside the image (`GX.disjoint_adsBTZLine_neg`).
* **How the chart reads off the lines.** `[[E s, t], r]` goes to `[q]` iff
  `π(q) = γ₀ⁿ (η Ξ(r (cos t p + sin t w(s))))` for some `n ∈ ℤ` (`…lineHomeo_eq_mk_iff`). Under
  `ℬ ∖ (c ∪ c₊) ≃ₜ E/⟨γ₀⟩` (`GX.adsBTZSpaceOrbitsHomeo`) it goes to the orbit of the point over
  `η Ξ(…)` (`…orbitsHomeo_lineHomeo`). In a κ-cone chart `χ` of `e(𝔢(L))`, near every point of its
  source, it goes to the orbit of `f z`, `f` continuous at the point, with `π(f z) = g χ(z)` for one
  `g ∈ G₋₁` (**`…lineHomeo_reads_kConeChart`**).
* **The statement in one theorem**: **`GX.adsBTZ_lineChart`**; both lines in the paper's names:
  `GX.adsBTZ_lineChart_both`. **Instance** (`GX.adsBTZ_lineChart_instance`): `φ₁ = 0`, `ζ = 1`, both
  signs, with explicit points of `ℬ`.
* **For any circle `L`** (for the lune of a tachyon): the coordinates `((s, t), r)` of `e(𝔢(L))`,
  `Δ.suspPt` and `Δ.suspDev`, with their fibres (`…suspPt_eq_iff`); a period
  `[a, a + 1] × [0, π] × ℝ₊` maps onto `e(𝔢(L))` by a quotient map
  (`…isQuotientMap_suspPt_period`) and properly to `ℝ^{1,2}` (`…isProperMap_suspDev_period`); hence
  `e(𝔢(L)) ≃ₜ Y` for a quotient map from the period to `Y` with the same fibres (`…periodHomeo`).

## Route

The two maps from a period of `(s, t, r)`, to `e(𝔢(L))` and to `{η x₀ > −1}`, are quotient maps with the
same fibres (`GX.quotientFibreHomeo`). Fibres: the points over `η Ξ(u)`, `η Ξ(u′)` have one class iff
`u′ = B_ζⁿ u`; the deck translation `s ↦ s + 1` is `B_ζ^{±1}`; and the developing map is injective
(`GX.GammaLinkCircle.DevData.d_injective`), so two directions of one period do not differ by a power
of `B_ζ` except at its ends. Properness: the invariant `N = (√(u_t² − u₂²), η u₁)` descends to `ℬ`
(`GX.adsBTZInvN`) and reads as `r v(s, t)`, `v` without zero.

« It follows easily » (l.1376) refers to causality; the type is proved here on the link: the
developed image of `L` is `i⁺(ℓ(p))` (l.873) for `c`, `i⁻(ℓ(p))` (l.875) for `c₊`. At `−p₀` the chart is
`−Ξ`, and `−id ∈ G₋₁` (`GX.neg_mem_kGroup`, so it preserves the time orientation).

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| `ℬ` (l.1372–1374) | ✓ `GX.AdSBTZSpace φ₁ ζ` (DEC-315) |
| `c`, `c₊`, `P₁`, `P₂`, `W` (l.1370) | ⚠ strengthened: at the geodesic of record `c̃ = adsInstLift` (DEC-275 (b)), `P₁ = P(φ₁)`, `P₂ = γ₀ P₁ = P(φ₁ + ζ)`: SCOPE (b) |
| « a hyperbolic element `γ₀` fixing every point in `c` » (l.1372) | ⚠ strengthened: `γ₀ = diag(1, B_ζ)` with `ζ > 0`, `W` on the side of increasing rapidity: SCOPE (c) |
| `φ₁` | ✓ every `φ₁` |
| the circle `L` (l.873–876) | ✓ every circle at `p` of type `.btzPast` / `.btzFuture` with developing data of holonomy `B_ζ^{±1}`; existence proved |
| `0 < δ`, `2δ ≤ ζ` | ✓ only in the two readings through `GX.adsBTZSpaceOrbitsHomeo`, a parameter of its construction, any such `δ` |

## SCOPE (disclosed)

* **(a) Not here**: the singular κ-structure on `ℬ`, that `lineHomeo` is an isomorphism for it, and
  the predicates « singular line », « class of a line » (`T-bbs-ads-btz-singular`, DEC-317).
  `…lineHomeo_reads_kConeChart` is the local statement in charts that such an isomorphism needs.
* **(b) Normalisation.** Everything is at the space-like geodesic of record `c̃ = adsInstLift`
  (DEC-275 (b)). The space `ℬ` of a general space-like geodesic `c` is homeomorphic to that of record, the lines
  going to the lines (`GX.adsGeneralData_printed`, `GX.BBS.AdSGeneralGeodesic`); the charts of this file are
  carried to it in `GX.AdSBTZData.space_singular` (`GX.BBS.AdSGeneralBTZ`).
* **(c)** `ζ < 0` is not stated here; its data are a case of (b).
* **(d) The sign of the holonomy.** Whether it is `B_ζ` or `B_ζ⁻¹` depends on the orientation of the
  period `s ↦ s + 1`; `IsBTZLine` allows both and the existence theorem does not say which occurs.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`isProperMap_of_comp_of_t2`, `isProperMap_iff_isCompact_preimage`, `Complex.arg`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX

open AdSCover AdSBTZDomain

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Rays over a compact space, and one period of a suspension -/

/-- **Rays over a compact space map properly**: for `X` compact and `v : X → V` continuous without
zero, `(x, r) ↦ r v(x)` is a proper map `X × ℝ₊ → V`. -/
theorem isProperMap_smul_of_ne_zero {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {v : X → V} (hv : Continuous v)
    (h0 : ∀ x, v x ≠ 0) : IsProperMap fun q : X × ℝ≥0 => (q.2 : ℝ) • v q.1 := by
  have hc : Continuous fun q : X × ℝ≥0 => (q.2 : ℝ) • v q.1 :=
    (NNReal.continuous_coe.comp continuous_snd).smul (hv.comp continuous_fst)
  obtain ⟨c, hc0, hcv⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ ‖v x‖ := by
    rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨1, one_pos, fun x => (hX.false x).elim⟩
    · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hv.norm.continuousOn
      exact ⟨‖v x₀‖, norm_pos_iff.2 (h0 x₀), fun x => hx₀ (mem_univ x)⟩
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  refine (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ≥0)) (b := Real.toNNReal (M / c)))).of_isClosed_subset
    (hK.isClosed.preimage hc) ?_
  rintro ⟨x, r⟩ hq
  refine ⟨mem_univ _, zero_le, ?_⟩
  have h1 : ‖(r : ℝ) • v x‖ ≤ M := hM _ hq
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg] at h1
  have h2 : (r : ℝ) * c ≤ M := (mul_le_mul_of_nonneg_left (hcv x) r.coe_nonneg).trans h1
  exact NNReal.le_toNNReal_of_coe_le ((le_div_iff₀ hc0).2 h2)

section Period

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **The coordinates `(s, t, r)` of `e(𝔢(L))`**: `((s, t), r) ↦ [[E s, t], r]`, `s ∈ ℝ` the
parameter of the universal covering of `L`, `t ∈ [0, π]` the angle from `p̄`, `r ≥ 0` the radius. -/
def suspPt (Δ : C.DevData) (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) : Susp (BiSusp L) :=
  Susp.mk (BiSusp.mk (Δ.E q.1.1) q.1.2, q.2)

/-- **The developed vector** `r (cos t p + sin t w(s)) ∈ ℝ^{1,2}` of `[[E s, t], r]`. -/
def suspDev (Δ : C.DevData) (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) : 𝕄 :=
  (q.2 : ℝ) • arcVec C.pt (Δ.vlift q.1.1) q.1.2

theorem continuous_suspPt (Δ : C.DevData) : Continuous Δ.suspPt := by
  refine Susp.continuous_mk.comp (Continuous.prodMk (BiSusp.continuous_mk'.comp ?_) continuous_snd)
  exact (Δ.periodic.isCoveringMap.continuous.comp continuous_fst.fst).prodMk continuous_fst.snd

theorem continuous_arcVec_vlift (Δ : C.DevData) :
    Continuous fun x : ℝ × Icc (0 : ℝ) π => arcVec C.pt (Δ.vlift x.1) x.2 := by
  have ht : Continuous fun x : ℝ × Icc (0 : ℝ) π => (x.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  exact ((Real.continuous_cos.comp ht).smul continuous_const).add
    ((Real.continuous_sin.comp ht).smul (Δ.continuous_vlift.comp continuous_fst))

theorem continuous_suspDev (Δ : C.DevData) : Continuous Δ.suspDev :=
  (NNReal.continuous_coe.comp continuous_snd).smul (Δ.continuous_arcVec_vlift.comp continuous_fst)

/-- **The fibres of the coordinates**: `[[E s, t], r] = [[E s′, t′], r′]` iff both are the vertex
(`r = r′ = 0`), or `r = r′` and (`t = t′` and `s′ − s ∈ ℤ`, or both are over `p̄`, or both over
`−p̄`). -/
theorem suspPt_eq_iff (Δ : C.DevData) (q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) :
    Δ.suspPt q = Δ.suspPt q' ↔ (q.2 = 0 ∧ q'.2 = 0) ∨ (q.2 = q'.2 ∧
      (((∃ n : ℤ, q'.1.1 = q.1.1 + n) ∧ q.1.2 = q'.1.2) ∨
        ((q.1.2 : ℝ) = 0 ∧ (q'.1.2 : ℝ) = 0) ∨ ((q.1.2 : ℝ) = π ∧ (q'.1.2 : ℝ) = π))) := by
  have hE : Δ.E q.1.1 = Δ.E q'.1.1 ↔ ∃ n : ℤ, q'.1.1 = q.1.1 + n :=
    ⟨Δ.periodic.fiber _ _, fun ⟨n, hn⟩ => by rw [hn, Δ.periodic.add_int]⟩
  unfold suspPt
  rw [Susp.mk_eq_mk, Prod.ext_iff, BiSusp.mk_eq_mk, hE]
  tauto

/-- **The coordinates are open off the vertex and the poles**: for `r > 0`, `0 < t < π`,
`𝓝 [[E s, t], r]` is the image of `𝓝 ((s, t), r)`. -/
theorem nhds_suspPt (Δ : C.DevData) {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hr : 0 < q.2)
    (ht : 0 < (q.1.2 : ℝ)) (ht' : (q.1.2 : ℝ) < π) : 𝓝 (Δ.suspPt q) = map Δ.suspPt (𝓝 q) := by
  obtain ⟨⟨s, t⟩, r⟩ := q
  have h1 : 𝓝 (Δ.E s) = map Δ.E (𝓝 s) :=
    (Δ.periodic.isCoveringMap.isLocalHomeomorph.map_nhds_eq s).symm
  have h2 : 𝓝 (BiSusp.mk (Δ.E s) t) =
      map (fun x : ℝ × Icc (0 : ℝ) π => BiSusp.mk (Δ.E x.1) x.2) (𝓝 (s, t)) := by
    have := BiSusp.nhds_mk (q := (Δ.E s, t)) ⟨mem_univ _, ht, ht'⟩
    refine this.trans ?_
    rw [nhds_prod_eq, h1, nhds_prod_eq, ← map_id (f := 𝓝 t), Filter.prod_map_map_eq, map_map,
      map_id]
    rfl
  show 𝓝 (Susp.mk (BiSusp.mk (Δ.E s) t, r)) = _
  rw [Susp.nhds_mk_of_pos (p := (BiSusp.mk (Δ.E s) t, r)) hr, nhds_prod_eq, h2, nhds_prod_eq,
    ← map_id (f := 𝓝 r), Filter.prod_map_map_eq, map_map, ← nhds_prod_eq, ← nhds_prod_eq]
  rfl

/-- One period `[a, a + 1]` of `s` in the coordinates. -/
def periodIncl (a : ℝ) (q : (Icc a (a + 1) × Icc (0 : ℝ) π) × ℝ≥0) : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 :=
  (((q.1.1 : ℝ), q.1.2), q.2)

theorem continuous_periodIncl (a : ℝ) : Continuous (periodIncl a) :=
  ((continuous_subtype_val.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd

/-- **One period is a quotient map onto `e(𝔢(L))`**: `[a, a + 1] × [0, π] × ℝ₊ → susp(𝔢(L))` is
proper and onto, for every `a`. -/
theorem isQuotientMap_suspPt_period (Δ : C.DevData) (a : ℝ) :
    IsQuotientMap (Δ.suspPt ∘ periodIncl a) := by
  haveI := C.t2Space_susp
  have hc := Δ.continuous_suspPt.comp (continuous_periodIncl a)
  have hp : IsProperMap (Δ.suspPt ∘ periodIncl a) :=
    isProperMap_of_comp_of_t2 hc Susp.continuous_r
      (isProperMap_snd_of_compactSpace (X := Icc a (a + 1) × Icc (0 : ℝ) π) (Y := ℝ≥0))
  refine hp.isClosedMap.isQuotientMap hc fun z => ?_
  obtain ⟨⟨x, r⟩, rfl⟩ := Susp.mk_surjective z
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos s a
  refine ⟨((⟨s + m • (1 : ℝ), Ico_subset_Icc_self hm⟩, t), r), ?_⟩
  show Susp.mk (BiSusp.mk (Δ.E (s + m • (1 : ℝ))) t, r) = _
  rw [show s + m • (1 : ℝ) = s + m by simp, Δ.periodic.add_int]

/-- **A period of the developed vector is a proper map to `ℝ^{1,2}`**, for any circle `L`
(its image is the cone over the lune of the directions `w([a, a + 1])` through `p`). -/
theorem isProperMap_suspDev_period (Δ : C.DevData) (a : ℝ) :
    IsProperMap (Δ.suspDev ∘ periodIncl a) := by
  have hc : Continuous fun x : Icc a (a + 1) × Icc (0 : ℝ) π => arcVec C.pt (Δ.vlift x.1) x.2 :=
    Δ.continuous_arcVec_vlift.comp (g := fun x : ℝ × Icc (0 : ℝ) π => arcVec C.pt (Δ.vlift x.1) x.2)
      (f := fun x : Icc a (a + 1) × Icc (0 : ℝ) π => ((x.1 : ℝ), x.2))
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have h0 : ∀ x : Icc a (a + 1) × Icc (0 : ℝ) π, arcVec C.pt (Δ.vlift x.1) x.2 ≠ 0 :=
    fun x => arcVec_ne_zero _ (Δ.tpMk_vlift_ne _) _
  have h := isProperMap_smul_of_ne_zero (V := 𝕄) hc h0
  exact h

/-- **The homeomorphism out of a period, for a general lune of directions**: if
`g : [a, a + 1] × [0, π] × ℝ₊ → Y` is a quotient map which identifies two points exactly when they
have the same coordinates in `e(𝔢(L))`, then `[[E s, t], r] ↦ g ((s, t), r)` is a homeomorphism
`e(𝔢(L)) ≃ₜ Y`. Nothing is asked of the type of `L`. -/
def periodHomeo (Δ : C.DevData) (a : ℝ) {Y : Type*} [TopologicalSpace Y]
    {g : (Icc a (a + 1) × Icc (0 : ℝ) π) × ℝ≥0 → Y} (hg : IsQuotientMap g)
    (h : ∀ q q', Δ.suspPt (periodIncl a q) = Δ.suspPt (periodIncl a q') ↔ g q = g q') :
    Susp (BiSusp L) ≃ₜ Y :=
  quotientFibreHomeo (Δ.isQuotientMap_suspPt_period a) hg h

theorem periodHomeo_suspPt (Δ : C.DevData) (a : ℝ) {Y : Type*} [TopologicalSpace Y]
    {g : (Icc a (a + 1) × Icc (0 : ℝ) π) × ℝ≥0 → Y} (hg : IsQuotientMap g)
    (h : ∀ q q', Δ.suspPt (periodIncl a q) = Δ.suspPt (periodIncl a q') ↔ g q = g q')
    (q : (Icc a (a + 1) × Icc (0 : ℝ) π) × ℝ≥0) :
    Δ.periodHomeo a hg h (Δ.suspPt (periodIncl a q)) = g q :=
  quotientFibreHomeo_apply (Δ.isQuotientMap_suspPt_period a) hg h q

end GammaLinkCircle.DevData

end Period

/-! ## 2. The boost `B_c` and `dγ₀` at `p₀` -/

/-- The boost `B_c = HS.boost 1 c` as a linear map of `ℝ^{1,2}`. -/
local notation "𝐁" c => ((HS.boost (d := 2) 1 c : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)

/-- `B_c (t, y₁, y₂) = (cosh c t + sinh c y₂, y₁, cosh c y₂ + sinh c t)`. -/
theorem adsBTZBoost_coords (c : ℝ) (v : 𝕄) :
    ((𝐁 c) v).1 = Real.cosh c * v.1 + Real.sinh c * v.2 1 ∧ ((𝐁 c) v).2 0 = v.2 0 ∧
      ((𝐁 c) v).2 1 = Real.cosh c * v.2 1 + Real.sinh c * v.1 := by
  rw [HS.boost_apply]
  refine ⟨rfl, by simp, ?_⟩
  simp; ring

theorem adsBTZ_mink_ext {v w : 𝕄} (h : v.1 = w.1) (h0 : v.2 0 = w.2 0) (h1 : v.2 1 = w.2 1) : v = w := by
  refine Prod.ext h ?_
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem adsBTZBoost_add (a b : ℝ) (v : 𝕄) : (𝐁 (a + b)) v = (𝐁 a) ((𝐁 b) v) := by
  rw [boost_one_add]; rfl

theorem adsBTZBoost_zero (v : 𝕄) : (𝐁 0) v = v := by
  rw [boost_one_zero]; rfl

/-- **`γ₀` fixes the base point `p₀` of the κ-cone** (a point of `c`). -/
theorem adsBTZGamma_kBase (ζ : ℝ) :
    ((adsBTZGamma ζ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2 := by
  show kLin _ _ = _
  rw [kLin_apply]; simp [kBase]

/-- `γ₀` is the restriction of a linear map of `ℝ × ℝ^{1,2}`, which is its own differential at
`p₀`. -/
theorem adsBTZGamma_hasFDerivAt (ζ : ℝ) :
    HasFDerivAt (fun q : KAmb 2 => ((adsBTZGamma ζ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) q)
      (LinearMap.toContinuousLinearMap
        (((adsBTZGamma ζ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2))
      (kBase 2) :=
  (LinearMap.toContinuousLinearMap
    (((adsBTZGamma ζ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)).hasFDerivAt

/-- **`dγ₀` at `p₀` is the boost `B_ζ`**: `γ₀` is the restriction of a linear map, so its
differential at `p₀` is that map on `T_{p₀}X₋₁`, which reads as `B_ζ` in
`kTangentEquiv : T_{p₀}X₋₁ ≃ ℝ^{1,2}`. -/
theorem adsBTZGamma_tangent (ζ : ℝ) (v : kTangent (-1) 2) :
    ∃ h : ((adsBTZGamma ζ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (v : KAmb 2) ∈ kTangent (-1) 2,
      kTangentEquiv (-1) 2 ⟨_, h⟩ = (𝐁 ζ) (kTangentEquiv (-1) 2 v) :=
  ⟨kLin_mem_kTangent (-1) _ v, kTangentEquiv_kLin (-1) _ v⟩

/-- **The cone map is equivariant**: `Ξ(B_ζ u) = γ₀ Ξ(u)`, `Ξ = kStraight (−1)`. -/
theorem kStraight_boost (ζ : ℝ) (u : 𝕄) :
    kStraight (-1) ((𝐁 ζ) u) =
      ((adsBTZGamma ζ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kStraight (-1) u) :=
  kStraight_lorentz (-1) (HS.boost 1 ζ).2 u

/-! ## 3. The map from the points of `ũAdS₃` in `E ∪ c̃ ∪ c̃₊` to `ℬ` -/

/-- `E ∪ c̃ ∪ c̃₊`. -/
def adsBTZHat : Set (AdSCover 2) := adsGeodDomain ∪ (adsInstLift ∪ adsConjGeod adsInstLift)

theorem mem_adsBTZHat_iff {w : AdSCover 2} : w ∈ adsBTZHat ↔
    w ∈ adsGeodDomain ∨ ∃ b ε : ℝ, (ε = 1 ∨ ε = -1) ∧ w = mk (Real.arccos ε) (b • eSp 0) := by
  refine or_congr Iff.rfl ?_
  rw [adsConjGeod_adsInstLift_eq_range, adsInstLift_eq_range]
  constructor
  · rintro (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨b, 1, Or.inl rfl, by rw [Real.arccos_one]; rfl⟩
    · exact ⟨b, -1, Or.inr rfl, by rw [Real.arccos_neg_one]⟩
  · rintro ⟨b, ε, rfl | rfl, rfl⟩
    · exact Or.inl ⟨b, by rw [Real.arccos_one]; rfl⟩
    · exact Or.inr ⟨b, by rw [Real.arccos_neg_one]⟩

section Class

variable (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)

include hζ in
/-- Every point of `E ∪ c̃ ∪ c̃₊` lies in some `W̄(φ₁′)`. -/
theorem exists_mem_closure_of_mem_hat {w : AdSCover 2} (hw : w ∈ adsBTZHat) :
    ∃ φ₁' : ℝ, w ∈ closure (adsBTZW φ₁' ζ) := by
  rcases mem_adsBTZHat_iff.1 hw with h | h
  · exact ⟨adsRapidity w, (mem_closure_adsBTZW_iff _ hζ).2 (Or.inl ⟨h, le_rfl, by linarith⟩)⟩
  · exact ⟨0, (mem_closure_adsBTZW_iff _ hζ).2 (Or.inr h)⟩

theorem closure_adsBTZW_subset_hat {w : AdSCover 2} (hζ : 0 < ζ) (hw : w ∈ closure (adsBTZW φ₁ ζ)) :
    w ∈ adsBTZHat :=
  mem_adsBTZHat_iff.2 (((mem_closure_adsBTZW_iff φ₁ hζ).1 hw).imp And.left id)

/-- **The invariant coordinates `((h, √(1 − h²) e^{2iπφ/ζ}), y₁)`** at every point of `ũAdS₃`
(meaningful on `E ∪ c̃ ∪ c̃₊`), the formula of `GX.adsBTZSphereMap`. -/
def adsBTZHatMap (ζ : ℝ) (w : AdSCover 2) : Sph2 × ℝ :=
  (adsBTZSpherePt (projIcc (-1) 1 (by norm_num) (adsBTZHeight w))
    (Circle.exp (2 * π / ζ * adsRapidity w)), w.space 0)

theorem adsBTZHatMap_eq (φ₁' : ℝ) (w : closure (adsBTZW φ₁' ζ)) :
    adsBTZHatMap ζ w = adsBTZSphereMap φ₁' hζ w := by
  rw [adsBTZHatMap, adsBTZSphereMap, projIcc_of_mem _ (adsBTZHeight_mem_Icc φ₁' hζ w.2)]

/-- **The class in `ℬ` of a point of `E ∪ c̃ ∪ c̃₊`**: `[γ₀ⁿ w]` for the `n` with `γ₀ⁿ w ∈ W̄`
(`GX.adsBTZClass_eq_mk_iff`). -/
def adsBTZClass (w : AdSCover 2) : AdSBTZSpace φ₁ ζ :=
  (adsBTZSpaceHomeo φ₁ hζ).symm (adsBTZHatMap ζ w)

/-- **`adsBTZClass w = [q]` iff `q = γ₀ⁿ w` for some `n ∈ ℤ`.** -/
theorem adsBTZClass_eq_mk_iff {w : AdSCover 2} (hw : w ∈ adsBTZHat) (q : closure (adsBTZW φ₁ ζ)) :
    adsBTZClass φ₁ hζ w = AdSBTZSpace.mk φ₁ ζ q ↔ ∃ n : ℤ, adsBTZMap (n * ζ) w = q := by
  obtain ⟨φ₁', hw'⟩ := exists_mem_closure_of_mem_hat hζ hw
  rw [adsBTZClass, Homeomorph.symm_apply_eq, adsBTZSpaceHomeo_mk,
    adsBTZHatMap_eq hζ φ₁' ⟨w, hw'⟩, adsBTZSphereMap_eq_iff]

/-- **Two points of `E ∪ c̃ ∪ c̃₊` have one class iff some `γ₀ⁿ` maps the first to the second.** -/
theorem adsBTZClass_eq_iff {w w' : AdSCover 2} (hw : w ∈ adsBTZHat) (hw' : w' ∈ adsBTZHat) :
    adsBTZClass φ₁ hζ w = adsBTZClass φ₁ hζ w' ↔ ∃ n : ℤ, adsBTZMap (n * ζ) w = w' := by
  obtain ⟨φ, h⟩ := exists_mem_closure_of_mem_hat hζ hw
  obtain ⟨φ', h'⟩ := exists_mem_closure_of_mem_hat hζ hw'
  rw [adsBTZClass, adsBTZClass, (adsBTZSpaceHomeo φ₁ hζ).symm.injective.eq_iff,
    adsBTZHatMap_eq hζ φ ⟨w, h⟩, adsBTZHatMap_eq hζ φ' ⟨w', h'⟩, adsBTZSphereMap_eq_iff]

theorem adsBTZClass_coe (q : closure (adsBTZW φ₁ ζ)) :
    adsBTZClass φ₁ hζ q = AdSBTZSpace.mk φ₁ ζ q := by
  rw [adsBTZClass, Homeomorph.symm_apply_eq, adsBTZSpaceHomeo_mk, adsBTZHatMap_eq hζ φ₁ q]

theorem continuous_adsBTZHeight : Continuous adsBTZHeight := by
  have h0 : Continuous fun w : AdSCover 2 => w.space 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_space
  exact (continuous_fst.comp continuous_adsCoverMap).neg.div
    (continuous_const.add (h0.pow 2)).sqrt fun w => (adsBTZ_sqrt_pos _).ne'

/-- **The map `E ∪ c̃ ∪ c̃₊ → ℬ` is continuous**, at the points of the two lines too, where the
rapidity has no limit but its coefficient `√(1 − h²)` tends to `0`. -/
theorem continuousOn_adsBTZClass : ContinuousOn (adsBTZClass φ₁ hζ) adsBTZHat := by
  refine (adsBTZSpaceHomeo φ₁ hζ).symm.continuous.comp_continuousOn ?_
  have h0 : Continuous fun w : AdSCover 2 => w.space 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_space
  refine ContinuousOn.prodMk ?_ h0.continuousOn
  have hh : Continuous fun w : AdSCover 2 =>
      ((projIcc (-1 : ℝ) 1 (by norm_num) (adsBTZHeight w) : Icc (-1 : ℝ) 1) : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_adsBTZHeight)
  have hr : Continuous fun w : AdSCover 2 =>
      √(1 - ((projIcc (-1 : ℝ) 1 (by norm_num) (adsBTZHeight w) : Icc (-1 : ℝ) 1) : ℝ) ^ 2) :=
    (continuous_const.sub (hh.pow 2)).sqrt
  rw [continuousOn_iff_continuous_restrict]
  refine Continuous.subtype_mk ((WithLp.prod_continuous_toLp 2 ℝ ℂ).comp ?_) _
  refine (hh.comp continuous_subtype_val).prodMk ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨w, hw⟩
  rcases mem_adsBTZHat_iff.1 hw with hE | ⟨b, ε, hε, rfl⟩
  · have hφ : ContinuousAt adsRapidity w :=
      continuousOn_adsRapidity.continuousAt (isOpen_adsGeodDomain.mem_nhds hE)
    have : ContinuousAt (fun w : AdSCover 2 =>
        √(1 - ((projIcc (-1 : ℝ) 1 (by norm_num) (adsBTZHeight w) : Icc (-1 : ℝ) 1) : ℝ) ^ 2) •
          (Circle.exp (2 * π / ζ * adsRapidity w) : ℂ)) w :=
      hr.continuousAt.smul ((continuous_subtype_val.comp Circle.exp.continuous).continuousAt.comp
        (continuousAt_const.mul hφ))
    exact this.comp (x := (⟨w, hw⟩ : adsBTZHat)) continuous_subtype_val.continuousAt
  · have hz : √(1 - ((projIcc (-1 : ℝ) 1 (by norm_num)
        (adsBTZHeight (mk (Real.arccos ε) (b • eSp 0))) : Icc (-1 : ℝ) 1) : ℝ) ^ 2) = 0 := by
      rw [adsBTZHeight_edge b hε]
      rcases hε with rfl | rfl <;> simp [projIcc]
    unfold ContinuousAt
    simp only [hz, zero_smul]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := (hr.comp continuous_subtype_val).tendsto
      (⟨mk (Real.arccos ε) (b • eSp 0), hw⟩ : adsBTZHat)
    simp only [Function.comp_apply, hz] at h1
    refine h1.congr fun x => ?_
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl

/-- **`x₀` on `ℬ`**: `[p] ↦ x₀(p)`, invariant by `γ₀`. -/
def AdSBTZSpace.x₀ (φ₁ ζ : ℝ) : AdSBTZSpace φ₁ ζ → ℝ :=
  Quot.lift (fun p => (adsCoverMap (p : AdSCover 2)).1) fun p q h => by
    show (adsCoverMap (p : AdSCover 2)).1 = (adsCoverMap (q : AdSCover 2)).1
    rw [h.2, adsCoverMap_fst_adsBTZMap _ h.1.1]

/-- **`y₁` on `ℬ`**: `[p] ↦ y₁(p)`, invariant by `γ₀`. -/
def AdSBTZSpace.y₁ (φ₁ ζ : ℝ) : AdSBTZSpace φ₁ ζ → ℝ :=
  Quot.lift (fun p => (p : AdSCover 2).space 0) fun p q h => by
    show (p : AdSCover 2).space 0 = (q : AdSCover 2).space 0
    rw [h.2, space_zero_adsBTZMap]

@[simp] theorem AdSBTZSpace.x₀_mk (φ₁ ζ : ℝ) (p : closure (adsBTZW φ₁ ζ)) :
    AdSBTZSpace.x₀ φ₁ ζ (AdSBTZSpace.mk φ₁ ζ p) = (adsCoverMap (p : AdSCover 2)).1 := rfl

@[simp] theorem AdSBTZSpace.y₁_mk (φ₁ ζ : ℝ) (p : closure (adsBTZW φ₁ ζ)) :
    AdSBTZSpace.y₁ φ₁ ζ (AdSBTZSpace.mk φ₁ ζ p) = (p : AdSCover 2).space 0 := rfl

theorem AdSBTZSpace.continuous_x₀ (φ₁ ζ : ℝ) : Continuous (AdSBTZSpace.x₀ φ₁ ζ) :=
  (AdSBTZSpace.isQuotientMap_mk φ₁ ζ).continuous_iff.2
    (continuous_fst.comp (continuous_adsCoverMap.comp continuous_subtype_val))

theorem AdSBTZSpace.continuous_y₁ (φ₁ ζ : ℝ) : Continuous (AdSBTZSpace.y₁ φ₁ ζ) :=
  (AdSBTZSpace.isQuotientMap_mk φ₁ ζ).continuous_iff.2
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_space.comp continuous_subtype_val))

theorem AdSBTZSpace.mk_surjective (φ₁ ζ : ℝ) : Function.Surjective (AdSBTZSpace.mk φ₁ ζ) :=
  (AdSBTZSpace.isQuotientMap_mk φ₁ ζ).surjective

/-- `x₀` and `y₁` of the class of a point of `E ∪ c̃ ∪ c̃₊`. -/
theorem x₀_y₁_adsBTZClass {w : AdSCover 2} (hw : w ∈ adsBTZHat) :
    AdSBTZSpace.x₀ φ₁ ζ (adsBTZClass φ₁ hζ w) = (adsCoverMap w).1 ∧
      AdSBTZSpace.y₁ φ₁ ζ (adsBTZClass φ₁ hζ w) = w.space 0 := by
  obtain ⟨q, hq⟩ := AdSBTZSpace.mk_surjective φ₁ ζ (adsBTZClass φ₁ hζ w)
  obtain ⟨n, hn⟩ := (adsBTZClass_eq_mk_iff φ₁ hζ hw q).1 hq.symm
  rw [← hq, AdSBTZSpace.x₀_mk, AdSBTZSpace.y₁_mk, ← hn, space_zero_adsBTZMap]
  refine ⟨?_, rfl⟩
  rcases mem_adsBTZHat_iff.1 hw with hE | ⟨b, ε, hε, rfl⟩
  · exact adsCoverMap_fst_adsBTZMap _ hE
  · rw [adsBTZMap_edge _ b hε]

end Class

/-! ## 4. The cone at `p₀`, with a sign: `u ↦` the point over `η Ξ(u)` -/

/-- Over a point of `X₋₁` with `t ≥ 0`, `adsLiftE` is a point covering it. -/
theorem adsCoverMap_adsLiftE {q : KAmb 2} (hq : q ∈ kModel (-1) 2) (ht : 0 ≤ q.2.1) :
    adsCoverMap (adsLiftE q) = q := by
  rcases ht.lt_or_eq with ht | ht
  · exact (adsLiftE_spec hq ht).1
  · have hr := adsRad_pos q.2.2
    rw [mem_kModel_neg_one_two_iff, ← ht] at hq
    have hq' : q.1 ^ 2 = adsRad q.2.2 ^ 2 := by linarith
    have hs : adsRad q.2.2 * (q.1 / adsRad q.2.2) = q.1 := by field_simp
    have h1 : (q.1 / adsRad q.2.2) ^ 2 = 1 := by rw [div_pow, hq', div_self (by positivity)]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show adsRad q.2.2 * Real.cos (Real.arccos (q.1 / adsRad q.2.2)) = q.1
      rw [Real.cos_arccos (by nlinarith) (by nlinarith), hs]
    · show adsRad q.2.2 * Real.sin (Real.arccos (q.1 / adsRad q.2.2)) = q.2.1
      rw [Real.sin_arccos, h1, ← ht]; simp

/-- A point of angle in `[0, π]` is recovered from the point it covers. -/
theorem adsLiftE_adsCoverMap {w : AdSCover 2} (h0 : 0 ≤ w.angle) (hπ : w.angle ≤ π) :
    adsLiftE (adsCoverMap w) = w := by
  refine ext_iff'.2 ⟨?_, rfl⟩
  show Real.arccos (adsRad w.space * Real.cos w.angle / adsRad w.space) = w.angle
  rw [mul_div_cancel_left₀ _ (adsRad_pos _).ne', Real.arccos_cos h0 hπ]

theorem angle_mem_of_mem_hat {w : AdSCover 2} (hw : w ∈ adsBTZHat) :
    0 ≤ w.angle ∧ w.angle ≤ π := by
  rcases mem_adsBTZHat_iff.1 hw with h | ⟨b, ε, hε, rfl⟩
  · have := (mem_adsGeodDomain_iff_time w).1 h
    exact ⟨this.1.le, this.2.1.le⟩
  · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- **The closed cone of `ℝ^{1,2}` on which the chart along `c` (`η = 1`) or `c₊` (`η = −1`) is
read**: the `η`-future wedge `{|u₂| < η u_t}` with its edge, the line `ℝ e₁`. -/
def adsBTZCone (η : ℝ) : Set 𝕄 := {u | |u.2 1| < η * u.1 ∨ (u.1 = 0 ∧ u.2 1 = 0)}

/-- **The point of `ũAdS₃` over `η Ξ(u)`**, `Ξ = kStraight (−1)` the cone map at `p₀`. -/
def adsBTZConePt (η : ℝ) (u : 𝕄) : AdSCover 2 := adsLiftE (η • kStraight (-1) u)

theorem adsBTZ_sign_mul_self {η : ℝ} (hη : η = 1 ∨ η = -1) : η * η = 1 := by
  rcases hη with rfl | rfl <;> norm_num

theorem smul_kStraight_mem {η : ℝ} (hη : η = 1 ∨ η = -1) (u : 𝕄) :
    η • kStraight (-1) u ∈ kModel (-1) 2 := by
  have h := (kStraight_mem_kE (-1) u).1
  have hs := adsBTZ_sign_mul_self hη
  simp only [kModel, mem_setOf_eq, kForm, Prod.smul_fst, Prod.smul_snd, Causal.Flat.minkQ_smul,
    smul_eq_mul] at h ⊢
  linear_combination h + ((kStraight (-1) u).1 ^ 2 +
    -1 * Causal.Flat.minkQ (kStraight (-1) u).2) * hs

/-- `m M = 1` for the radial factors of `Ξ` and `Ξ⁻¹`. -/
theorem kStr_factor (y : ℝ) : 2 / (1 + min (kStrX y) 1) * kStrM y = 1 := by
  have hc := one_add_min_pos (neg_one_lt_kStrX y)
  rcases le_or_gt y 0 with hy | hy
  · have h1 : 1 ≤ kStrX y := by
      rw [kStrX_of_nonpos hy]; exact Real.one_le_sqrt.2 (by linarith)
    rw [min_eq_right h1, kStrM_of_nonpos hy]; norm_num
  · have h2 : (4 - y) / (4 + y) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    rw [kStrX_of_pos hy, min_eq_left h2, kStrM_of_pos hy]
    have : (4 + y) ≠ 0 := by positivity
    field_simp
    ring

section Cone

variable {η : ℝ} (hη : η = 1 ∨ η = -1)

include hη in
/-- The values on the edge: `u = b e₁` goes to `(arccos η, η b e₁)`, a point of `c̃` for `η = 1`, of
`c̃₊` for `η = −1`. -/
theorem adsBTZConePt_line {u : 𝕄} (h0 : u.1 = 0) (h1 : u.2 1 = 0) :
    adsBTZConePt η u = mk (Real.arccos η) ((η * u.2 0) • eSp 0) := by
  have hQ : -1 * Causal.Flat.minkQ u = -(u.2 0 ^ 2) := by rw [minkQ_two, h0, h1]; ring
  have hy : -(u.2 0 ^ 2) ≤ 0 := by have := sq_nonneg (u.2 0); linarith
  have e2 : (η • kStraight (-1) u).2.2 = (η * u.2 0) • eSp 0 := by
    show η • ((kStrM (-1 * Causal.Flat.minkQ u)) • u.2) = _
    rw [hQ, kStrM_of_nonpos hy, one_smul]
    ext i; fin_cases i
    · simp [eSp]
    · simp [eSp, h1]
  have e1 : (η • kStraight (-1) u).1 = η * √(1 + (u.2 0) ^ 2) := by
    show η * kStrX (-1 * Causal.Flat.minkQ u) = _
    rw [hQ, kStrX_of_nonpos hy, sub_neg_eq_add]
  have hr : ∀ η : ℝ, (η = 1 ∨ η = -1) →
      adsRad ((η * u.2 0) • eSp 0 : EuclideanSpace ℝ (Fin 2)) = √(1 + (u.2 0) ^ 2) := by
    rintro η (rfl | rfl) <;> rw [adsRad, norm_smul_eSp, sq_abs] <;> congr 2 <;> ring
  rw [adsBTZConePt, adsLiftE, e1, e2, hr η hη, mul_div_assoc,
    div_self (adsBTZ_sqrt_pos _).ne', mul_one]

include hη in
/-- For `u` in the cone, `adsBTZConePt η u` covers `η Ξ(u)`. -/
theorem adsCoverMap_adsBTZConePt {u : 𝕄} (hu : u ∈ adsBTZCone η) :
    adsCoverMap (adsBTZConePt η u) = η • kStraight (-1) u := by
  refine adsCoverMap_adsLiftE (smul_kStraight_mem hη u) ?_
  show 0 ≤ η * (kStrM (-1 * Causal.Flat.minkQ u) * u.1)
  rcases hu with hu | hu
  · have := (abs_nonneg _).trans_lt hu
    have h2 := mul_pos (kStrM_pos (-1 * Causal.Flat.minkQ u)) this
    linarith
  · rw [hu.1]; simp

include hη in
/-- **The cone over the wedge is the wedge**: for `u` in the wedge the point over `η Ξ(u)` is in
`E`. -/
theorem adsBTZConePt_mem {u : 𝕄} (hu : |u.2 1| < η * u.1) :
    adsBTZConePt η u ∈ adsGeodDomain := by
  have hM := kStrM_pos (-1 * Causal.Flat.minkQ u)
  have ht : 0 < (η • kStraight (-1) u).2.1 := by
    show 0 < η * (kStrM (-1 * Causal.Flat.minkQ u) * u.1)
    have := mul_pos hM ((abs_nonneg _).trans_lt hu)
    linarith
  obtain ⟨h1, h2, h3⟩ := adsLiftE_spec (smul_kStraight_mem hη u) ht
  refine (mem_adsGeodDomain_iff_time _).2 ⟨h2, h3, ?_⟩
  rw [coe_adsCover, adsBTZConePt, h1]
  show |η * (kStrM (-1 * Causal.Flat.minkQ u) * u.2 1)| <
    η * (kStrM (-1 * Causal.Flat.minkQ u) * u.1)
  have ha : |η| = 1 := by rcases hη with rfl | rfl <;> simp
  rw [abs_mul, abs_mul, ha, abs_of_pos hM]
  have := mul_lt_mul_of_pos_left hu hM
  linarith

include hη in
theorem adsBTZConePt_mem_hat {u : 𝕄} (hu : u ∈ adsBTZCone η) : adsBTZConePt η u ∈ adsBTZHat := by
  rcases hu with hu | hu
  · exact Or.inl (adsBTZConePt_mem hη hu)
  · exact mem_adsBTZHat_iff.2 (Or.inr ⟨_, η, hη, adsBTZConePt_line hη hu.1 hu.2⟩)

include hη in
/-- **The rapidity of the point over `η Ξ(u)` is that of `u`**, `½ log((u_t + u₂)/(u_t − u₂))`. -/
theorem adsRapidity_adsBTZConePt {u : 𝕄} (hu : |u.2 1| < η * u.1) :
    adsRapidity (adsBTZConePt η u) = Real.log ((u.1 + u.2 1) / (u.1 - u.2 1)) / 2 := by
  have hc := adsCoverMap_adsBTZConePt hη (Or.inl hu)
  have hM := (kStrM_pos (-1 * Causal.Flat.minkQ u)).ne'
  have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  have e1 : (adsCoverMap (adsBTZConePt η u)).2.1 =
      (η * kStrM (-1 * Causal.Flat.minkQ u)) * u.1 := by
    rw [hc]; show η * (kStrM (-1 * Causal.Flat.minkQ u) * u.1) = _; ring
  have e2 : (adsBTZConePt η u).space 1 = (η * kStrM (-1 * Causal.Flat.minkQ u)) * u.2 1 := by
    show (adsCoverMap (adsBTZConePt η u)).2.2 1 = _
    rw [hc]; show η * (kStrM (-1 * Causal.Flat.minkQ u) * u.2 1) = _; ring
  rw [adsRapidity, e1, e2, ← mul_add, ← mul_sub, mul_div_mul_left _ _ (mul_ne_zero hη0 hM)]

include hη in
/-- The boosts preserve the cone. -/
theorem boost_mem_adsBTZCone (c : ℝ) {u : 𝕄} (hu : u ∈ adsBTZCone η) :
    (𝐁 c) u ∈ adsBTZCone η := by
  obtain ⟨h1, -, h3⟩ := adsBTZBoost_coords c u
  rcases hu with hu | hu
  · left
    rw [h1, h3]
    have e1 := Real.cosh_add_sinh c
    have e2 := Real.cosh_sub_sinh c
    have p1 := Real.exp_pos c
    have p2 := Real.exp_pos (-c)
    rw [abs_lt] at hu ⊢
    rcases hη with rfl | rfl
    · constructor
      · nlinarith [mul_pos p1 (by linarith : 0 < u.1 + u.2 1)]
      · nlinarith [mul_pos p2 (by linarith : 0 < u.1 - u.2 1)]
    · constructor
      · nlinarith [mul_pos p2 (by linarith : 0 < -(u.1 - u.2 1))]
      · nlinarith [mul_pos p1 (by linarith : 0 < -(u.1 + u.2 1))]
  · right; rw [h1, h3, hu.1, hu.2]; simp

include hη in
/-- **Equivariance**: `γ₀` maps the point over `η Ξ(u)` to the point over `η Ξ(B_c u)`. -/
theorem adsBTZMap_adsBTZConePt (c : ℝ) {u : 𝕄} (hu : u ∈ adsBTZCone η) :
    adsBTZMap c (adsBTZConePt η u) = adsBTZConePt η ((𝐁 c) u) := by
  rw [adsBTZMap, adsCoverMap_adsBTZConePt hη hu, map_smul, ← kStraight_boost, adsBTZConePt]

include hη in
theorem adsBTZConePt_injOn : InjOn (adsBTZConePt η) (adsBTZCone η) := by
  intro u hu u' hu' h
  have h1 := congrArg adsCoverMap h
  rw [adsCoverMap_adsBTZConePt hη hu, adsCoverMap_adsBTZConePt hη hu'] at h1
  have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  have h2 := smul_right_injective (KAmb 2) hη0 h1
  rw [← kStraightInv_kStraight (-1) u, h2, kStraightInv_kStraight]

theorem continuous_adsBTZConePt (η : ℝ) : Continuous (adsBTZConePt η) :=
  continuous_adsLiftE.comp ((continuous_kStraight (-1)).const_smul η)

/-! ## 5. The cone onto `{η x₀ > −1} ⊂ ℬ` -/

variable (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)

/-- **The class in `ℬ` of the point over `η Ξ(u)`.** -/
def adsBTZConeClass (η : ℝ) (u : 𝕄) : AdSBTZSpace φ₁ ζ := adsBTZClass φ₁ hζ (adsBTZConePt η u)

include hη in
theorem continuousOn_adsBTZConeClass :
    ContinuousOn (adsBTZConeClass φ₁ hζ η) (adsBTZCone η) :=
  (continuousOn_adsBTZClass φ₁ hζ).comp (continuous_adsBTZConePt η).continuousOn
    fun _ hu => adsBTZConePt_mem_hat hη hu

include hη in
/-- **The fibres: the orbits of `⟨B_ζ⟩`.** -/
theorem adsBTZConeClass_eq_iff {u u' : 𝕄} (hu : u ∈ adsBTZCone η) (hu' : u' ∈ adsBTZCone η) :
    adsBTZConeClass φ₁ hζ η u = adsBTZConeClass φ₁ hζ η u' ↔ ∃ n : ℤ, (𝐁 (n * ζ)) u = u' := by
  rw [adsBTZConeClass, adsBTZConeClass, adsBTZClass_eq_iff φ₁ hζ (adsBTZConePt_mem_hat hη hu)
    (adsBTZConePt_mem_hat hη hu')]
  refine exists_congr fun n => ?_
  rw [adsBTZMap_adsBTZConePt hη _ hu]
  exact (adsBTZConePt_injOn hη).eq_iff (boost_mem_adsBTZCone hη _ hu) hu'

include hη in
/-- `η x₀ = X(−Q(u))` and `y₁ = η M(−Q(u)) u₁`. -/
theorem x₀_y₁_adsBTZConeClass {u : 𝕄} (hu : u ∈ adsBTZCone η) :
    η * AdSBTZSpace.x₀ φ₁ ζ (adsBTZConeClass φ₁ hζ η u) = kStrX (-1 * Causal.Flat.minkQ u) ∧
      AdSBTZSpace.y₁ φ₁ ζ (adsBTZConeClass φ₁ hζ η u) =
        η * (kStrM (-1 * Causal.Flat.minkQ u) * u.2 0) := by
  obtain ⟨h1, h2⟩ := x₀_y₁_adsBTZClass φ₁ hζ (adsBTZConePt_mem_hat hη hu)
  have hc := adsCoverMap_adsBTZConePt hη hu
  rw [adsBTZConeClass, h1, h2, show (adsBTZConePt η u).space 0 =
    (adsCoverMap (adsBTZConePt η u)).2.2 0 from rfl, hc]
  refine ⟨?_, rfl⟩
  show η * (η * kStrX _) = _
  rw [← mul_assoc, adsBTZ_sign_mul_self hη, one_mul]

include hη in
/-- The cone is sent into `{η x₀ > −1}`. -/
theorem neg_one_lt_x₀_adsBTZConeClass {u : 𝕄} (hu : u ∈ adsBTZCone η) :
    -1 < η * AdSBTZSpace.x₀ φ₁ ζ (adsBTZConeClass φ₁ hζ η u) := by
  rw [(x₀_y₁_adsBTZConeClass hη φ₁ hζ hu).1]; exact neg_one_lt_kStrX _

include hη in
/-- **Onto `{η x₀ > −1}`.** -/
theorem exists_adsBTZConeClass_eq {z : AdSBTZSpace φ₁ ζ} (hz : -1 < η * AdSBTZSpace.x₀ φ₁ ζ z) :
    ∃ u ∈ adsBTZCone η, adsBTZConeClass φ₁ hζ η u = z := by
  obtain ⟨q, rfl⟩ := AdSBTZSpace.mk_surjective φ₁ ζ z
  have hq := closure_adsBTZW_subset_hat φ₁ hζ q.2
  obtain ⟨h0, hπ⟩ := angle_mem_of_mem_hat hq
  have hs := adsBTZ_sign_mul_self hη
  set Q := adsCoverMap (q : AdSCover 2) with hQ
  have hE : η • Q ∈ kE (-1) 2 := by
    refine ⟨?_, hz⟩
    have h := adsCoverMap_mem (q : AdSCover 2)
    simp only [kModel, mem_setOf_eq, kForm, Prod.smul_fst, Prod.smul_snd,
      Causal.Flat.minkQ_smul, smul_eq_mul] at h ⊢
    linear_combination h + (Q.1 ^ 2 + -1 * Causal.Flat.minkQ Q.2) * hs
  have hX := kStraight_kStraightInv hE
  have hm : 0 < 2 / (1 + min (η • Q).1 1) := div_pos two_pos (one_add_min_pos hE.2)
  refine ⟨kStraightInv (η • Q), ?_, ?_⟩
  · set m := 2 / (1 + min (η • Q).1 1) with hmd
    have e1 : (kStraightInv (η • Q)).1 = m * (η * Q.2.1) := rfl
    have e2 : (kStraightInv (η • Q)).2 1 = m * (η * Q.2.2 1) := rfl
    show |(kStraightInv (η • Q)).2 1| < η * (kStraightInv (η • Q)).1 ∨ _ ∧ _
    rw [e1, e2]
    rcases mem_adsBTZHat_iff.1 hq with h | ⟨b, ε, hε, h⟩
    · left
      have h2 : |Q.2.2 1| < Q.2.1 := ((mem_adsGeodDomain_iff_time _).1 h).2.2
      have ha : |η| = 1 := by rcases hη with rfl | rfl <;> simp
      rw [abs_mul, abs_mul, ha, abs_of_pos hm]
      have h3 := mul_lt_mul_of_pos_left h2 hm
      have : η * (m * (η * Q.2.1)) = m * Q.2.1 := by linear_combination (m * Q.2.1) * hs
      rw [this, one_mul]; exact h3
    · right
      obtain ⟨-, f2, -, f4⟩ := adsBTZEdge_coords b hε
      have g2 : Q.2.1 = 0 := by rw [hQ, h]; exact f2
      have g4 : Q.2.2 1 = 0 := by rw [hQ, h]; exact f4
      rw [g2, g4]; simp
  · have : adsBTZConePt η (kStraightInv (η • Q)) = (q : AdSCover 2) := by
      rw [adsBTZConePt, hX, smul_smul, hs, one_smul, hQ, adsLiftE_adsCoverMap h0 hπ]
    rw [adsBTZConeClass, this, adsBTZClass_coe]

/-- **The invariant** `N : ℬ → ℝ²`,
`N = (2/(1 + min(η x₀, 1))) (√(1 + y₁² − x₀²), y₁)`: on the class of the point over `η Ξ(u)` it is
`(√(u_t² − u₂²), η u₁)` (`GX.adsBTZInvN_coneClass`). -/
def adsBTZInvN (φ₁ ζ η : ℝ) (z : AdSBTZSpace φ₁ ζ) : ℝ × ℝ :=
  (2 / (1 + min (η * AdSBTZSpace.x₀ φ₁ ζ z) 1)) •
    (√(1 + AdSBTZSpace.y₁ φ₁ ζ z ^ 2 - AdSBTZSpace.x₀ φ₁ ζ z ^ 2), AdSBTZSpace.y₁ φ₁ ζ z)

theorem continuousOn_adsBTZInvN (φ₁ ζ η : ℝ) :
    ContinuousOn (adsBTZInvN φ₁ ζ η) {z | -1 < η * AdSBTZSpace.x₀ φ₁ ζ z} := by
  have hx := AdSBTZSpace.continuous_x₀ φ₁ ζ
  have hy := AdSBTZSpace.continuous_y₁ φ₁ ζ
  refine ContinuousOn.smul ?_ ?_
  · refine continuousOn_const.div ?_ fun z hz => (one_add_min_pos hz).ne'
    exact (continuous_const.add ((continuous_const.mul hx).min continuous_const)).continuousOn
  · exact (((continuous_const.add (hy.pow 2)).sub (hx.pow 2)).sqrt.prodMk hy).continuousOn

include hη in
theorem adsBTZInvN_coneClass {u : 𝕄} (hu : u ∈ adsBTZCone η) :
    adsBTZInvN φ₁ ζ η (adsBTZConeClass φ₁ hζ η u) = (√(u.1 ^ 2 - u.2 1 ^ 2), η * u.2 0) := by
  obtain ⟨h1, h2⟩ := x₀_y₁_adsBTZConeClass hη φ₁ hζ hu
  have hs := adsBTZ_sign_mul_self hη
  have hf := kStr_factor (-1 * Causal.Flat.minkQ u)
  have hk := kStrX_sq_add (-1 * Causal.Flat.minkQ u)
  have hM := kStrM_pos (-1 * Causal.Flat.minkQ u)
  have hx : AdSBTZSpace.x₀ φ₁ ζ (adsBTZConeClass φ₁ hζ η u) ^ 2 =
      kStrX (-1 * Causal.Flat.minkQ u) ^ 2 := by
    rw [← h1]; linear_combination -(AdSBTZSpace.x₀ φ₁ ζ (adsBTZConeClass φ₁ hζ η u) ^ 2) * hs
  rw [adsBTZInvN, h1, hx, h2]
  set M := kStrM (-1 * Causal.Flat.minkQ u) with hMd
  set X := kStrX (-1 * Causal.Flat.minkQ u) with hXd
  have hin : 1 + (η * (M * u.2 0)) ^ 2 - X ^ 2 = M ^ 2 * (u.1 ^ 2 - u.2 1 ^ 2) := by
    rw [minkQ_two] at hk
    linear_combination (M ^ 2 * u.2 0 ^ 2) * hs - hk
  rw [hin, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
  refine Prod.ext ?_ ?_
  · show 2 / (1 + min X 1) * (M * _) = _
    rw [← mul_assoc, hf, one_mul]
  · show 2 / (1 + min X 1) * (η * (M * u.2 0)) = _
    linear_combination (η * u.2 0) * hf

end Cone

/-! ## 6. The circles of the two lines, and the homeomorphism -/

/-- **The type of the line**: `.btzPast` for `η = 1` (the line `c`), `.btzFuture` for `η = −1` (the
line `c₊`). -/
def adsBTZLineType (η : ℝ) : LinkType := if η = 1 then .btzPast else .btzFuture

/-- **The line of `ℬ`**: `c` for `η = 1`, `c₊` for `η = −1`. -/
def adsBTZLine (φ₁ ζ η : ℝ) : Set (AdSBTZSpace φ₁ ζ) :=
  if η = 1 then AdSBTZSpace.pastLine φ₁ ζ else AdSBTZSpace.futureLine φ₁ ζ

/-- The direction `p = (0; 1, 0)` of `c` at `p₀`, `GX.SingularHSStructure.isoBasePt`. -/
local notation "p₁" => SingularHSStructure.isoBasePt

theorem adsBTZ_isoBasePt_coords : (p₁ : 𝕄).1 = 0 ∧ (p₁ : 𝕄).2 0 = 1 ∧ (p₁ : 𝕄).2 1 = 0 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [SingularHSStructure.isoBasePt]

/-- `γ₀`'s block fixes `p`: `B_c ∈ Γ_p`. -/
theorem adsBTZBoost_isoBasePt (c : ℝ) : (𝐁 c) (p₁ : 𝕄) = p₁ := by
  obtain ⟨h0, h1, h2⟩ := adsBTZ_isoBasePt_coords
  obtain ⟨g0, g1, g2⟩ := adsBTZBoost_coords c (p₁ : 𝕄)
  exact adsBTZ_mink_ext (by rw [g0, h0, h2]; ring) g1 (by rw [g2, h0, h2]; ring)

/-- `B_c` as an element of `Γ_p`. -/
def boostGammaP (c : ℝ) : GammaP p₁ := ⟨HS.boost 1 c, adsBTZBoost_isoBasePt c⟩

/-- `perpLin p w = (w_t; 0, w₂)`. -/
theorem perpLin_isoBasePt (w : 𝕄) :
    (perpLin p₁ w).1 = w.1 ∧ (perpLin p₁ w).2 0 = 0 ∧ (perpLin p₁ w).2 1 = w.2 1 := by
  obtain ⟨h0, h1, h2⟩ := adsBTZ_isoBasePt_coords
  have hQ : Causal.Flat.minkQ (p₁ : 𝕄) = 1 := by rw [minkQ_two, h0, h1, h2]; norm_num
  have hB : Causal.Flat.minkB (p₁ : 𝕄) w = w.2 0 := by rw [minkB_two, h0, h1, h2]; ring
  rw [perpLin_apply, hQ, hB]
  refine ⟨?_, ?_, ?_⟩
  · show 1 * w.1 - w.2 0 * (p₁ : 𝕄).1 = _; rw [h0]; ring
  · show 1 * w.2 0 - w.2 0 * (p₁ : 𝕄).2 0 = _; rw [h1]; ring
  · show 1 * w.2 1 - w.2 0 * (p₁ : 𝕄).2 1 = _; rw [h2]; ring

/-- **The `η`-time-like directions at `p` are those of the wedge.** -/
theorem isFutureTimelike_dsProj_isoBasePt_iff {η : ℝ} (hη : η = 1 ∨ η = -1) {w : 𝕄}
    (hw : tpMk p₁ w ≠ 0) :
    Causal.Flat.IsFutureTimelike (η • dsProj p₁ (dirOf p₁ w)) ↔ |w.2 1| < η * w.1 := by
  obtain ⟨g0, g1, g2⟩ := perpLin_isoBasePt w
  rw [dsProj_dirOf p₁ hw, smul_comm,
    HS.isFutureTimelike_smul_iff (inv_pos.2 (norm_pos_iff.2 hw))]
  unfold Causal.Flat.IsFutureTimelike
  rw [Causal.Flat.minkQ_smul, minkQ_two, g0, g1, g2]
  show 0 < η * (perpLin p₁ w).1 ∧ _ ↔ _
  rw [g0]
  have hs := adsBTZ_sign_mul_self hη
  have e : (η * w.1) ^ 2 = w.1 ^ 2 := by linear_combination (w.1 ^ 2) * hs
  constructor
  · rintro ⟨h1, h2⟩
    exact abs_lt_of_sq_lt_sq (by rw [e]; nlinarith) h1.le
  · intro h
    have h1 := (abs_nonneg _).trans_lt h
    refine ⟨h1, ?_⟩
    have := sq_lt_sq' (by linarith [neg_abs_le (w.2 1), h]) ((le_abs_self _).trans_lt h)
    rw [e] at this; nlinarith

section Line

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **`Δ` is developing data of a circle of the line `c` (`η = 1`) or `c₊` (`η = −1`) of `ℬ`**: the
circle is at the direction `p` of `c`, of type `.btzPast` (resp. `.btzFuture`), and its holonomy is
`B_ζ` or `B_ζ⁻¹ = B_{−ζ}`. Such data exist (`GX.exists_isBTZLine`). -/
structure GammaLinkCircle.DevData.IsBTZLine (Δ : C.DevData) (η ζ : ℝ) : Prop where
  sign : η = 1 ∨ η = -1
  pt_eq : C.pt = p₁
  type : C.HasType (adsBTZLineType η)
  hol : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) = HS.boost 1 (ε * ζ)

namespace GammaLinkCircle.DevData.IsBTZLine

variable {Δ : C.DevData} {η ζ : ℝ}

/-- Every developed direction is `η`-time-like. -/
theorem isFutureTimelike (h : Δ.IsBTZLine η ζ) (s : ℝ) :
    Causal.Flat.IsFutureTimelike (η • dsProj C.pt (Δ.d s)) := by
  rcases h.sign with rfl | rfl
  · have ht := h.type
    rw [adsBTZLineType, if_pos rfl] at ht
    obtain ⟨θ, hθ, E, D, f, hd, hr, -, -, himg⟩ := ht
    have hL : ∀ x, x ∈ C.iPlusL := fun x => by
      obtain ⟨s', rfl⟩ := hd.1.surjective x
      exact (hd.mem_iPlusL_iff s').2 (himg ▸ ⟨_, mem_range_self s', rfl⟩)
    have h1 : s ∈ Δ.d ⁻¹' iPlus C.pt := by rw [Δ.dev.preimage_iPlus]; exact hL _
    rw [mem_preimage, iPlus_of_deSitter (HS.mem_piece_iff_region.2 hr)] at h1
    rw [one_smul]; exact h1
  · have ht := h.type
    rw [adsBTZLineType, if_neg (by norm_num)] at ht
    obtain ⟨θ, hθ, E, D, f, hd, hr, -, -, himg⟩ := ht
    have hpre : ∀ s', E s' ∈ C.iMinusL ↔ linkCover C.pt θ (D s') ∈ iMinus C.pt := fun s' =>
      (Set.ext_iff.1 hd.2.2.2.1.preimage_iMinus s').symm
    have hL : ∀ x, x ∈ C.iMinusL := fun x => by
      obtain ⟨s', rfl⟩ := hd.1.surjective x
      exact (hpre s').2 (himg ▸ ⟨_, mem_range_self s', rfl⟩)
    have h1 : s ∈ Δ.d ⁻¹' iMinus C.pt := by rw [Δ.dev.preimage_iMinus]; exact hL _
    rw [mem_preimage, iMinus_of_deSitter (HS.mem_piece_iff_region.2 hr)] at h1
    rw [neg_one_smul]; exact h1

/-- **The developed lifts lie in the wedge.** -/
theorem vlift_mem (h : Δ.IsBTZLine η ζ) (s : ℝ) : |(Δ.vlift s).2 1| < η * (Δ.vlift s).1 := by
  have h1 := h.isFutureTimelike s
  have h2 := Δ.tpMk_vlift_ne s
  rw [← Δ.dirOf_vlift s] at h1
  have hp := h.pt_eq
  generalize C.pt = p at h1 h2 hp
  subst hp
  exact (isFutureTimelike_dsProj_isoBasePt_iff h.sign h2).1 h1

/-- `w(s + n) = B_{nεζ} w(s)`. -/
theorem exists_vlift_add_int (h : Δ.IsBTZLine η ζ) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    ∀ (n : ℤ) (s : ℝ), Δ.vlift (s + n) = (𝐁 ((ε * n : ℤ) * ζ)) (Δ.vlift s) := by
  obtain ⟨ε', hε', hhol⟩ := h.hol
  obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε : ℝ) = ε' := by
    rcases hε' with rfl | rfl
    · exact ⟨1, Or.inl rfl, by norm_num⟩
    · exact ⟨-1, Or.inr rfl, by norm_num⟩
  have h1 : ∀ s, Δ.vlift (s + 1) = (𝐁 (ε * ζ)) (Δ.vlift s) := fun s => by
    rw [Δ.vlift_add_one, hhol]
  refine ⟨ε, hε, fun n => ?_⟩
  induction n using Int.induction_on with
  | zero => intro s; simp [adsBTZBoost_zero]
  | succ k ih =>
    intro s
    rw [show s + (((k : ℤ) + 1 : ℤ) : ℝ) = (s + ((k : ℤ) : ℝ)) + 1 by push_cast; ring, h1, ih,
      ← adsBTZBoost_add]
    congr 3; push_cast; ring
  | pred k ih =>
    intro s
    have h2 := h1 (s + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    rw [show s + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
      ih] at h2
    have h3 := congrArg (𝐁 (-(ε * ζ))) h2
    rw [← adsBTZBoost_add, ← adsBTZBoost_add, neg_add_cancel, adsBTZBoost_zero] at h3
    rw [← h3]
    congr 3; push_cast; ring

/-- The coordinates of the developed vector. -/
theorem suspDev_coords (h : Δ.IsBTZLine η ζ) (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) :
    (Δ.suspDev q).1 = q.2 * Real.sin q.1.2 * (Δ.vlift q.1.1).1 ∧
    (Δ.suspDev q).2 0 = q.2 * (Real.cos q.1.2 + Real.sin q.1.2 * (Δ.vlift q.1.1).2 0) ∧
    (Δ.suspDev q).2 1 = q.2 * Real.sin q.1.2 * (Δ.vlift q.1.1).2 1 := by
  obtain ⟨h0, h1, h2⟩ := adsBTZ_isoBasePt_coords
  rw [suspDev, h.pt_eq]
  refine ⟨?_, ?_, ?_⟩
  · show (q.2 : ℝ) * (Real.cos q.1.2 * (p₁ : 𝕄).1 + Real.sin q.1.2 * (Δ.vlift q.1.1).1) = _
    rw [h0]; ring
  · show (q.2 : ℝ) * (Real.cos q.1.2 * (p₁ : 𝕄).2 0 + Real.sin q.1.2 * (Δ.vlift q.1.1).2 0) = _
    rw [h1]; ring
  · show (q.2 : ℝ) * (Real.cos q.1.2 * (p₁ : 𝕄).2 1 + Real.sin q.1.2 * (Δ.vlift q.1.1).2 1) = _
    rw [h2]; ring

/-- **The developed vectors lie in the cone**, in the open wedge when `r sin t > 0`. -/
theorem suspDev_mem (h : Δ.IsBTZLine η ζ) (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) :
    Δ.suspDev q ∈ adsBTZCone η ∧
      (0 < (q.2 : ℝ) * Real.sin q.1.2 → |(Δ.suspDev q).2 1| < η * (Δ.suspDev q).1) := by
  obtain ⟨h1, -, h3⟩ := h.suspDev_coords q
  have hs : 0 ≤ (q.2 : ℝ) * Real.sin q.1.2 :=
    mul_nonneg q.2.coe_nonneg (Real.sin_nonneg_of_mem_Icc q.1.2.2)
  have key : 0 < (q.2 : ℝ) * Real.sin q.1.2 → |(Δ.suspDev q).2 1| < η * (Δ.suspDev q).1 := by
    intro hpos
    rw [h1, h3, abs_mul, abs_of_pos hpos]
    have := mul_lt_mul_of_pos_left (h.vlift_mem q.1.1) hpos
    linarith
  refine ⟨?_, key⟩
  rcases hs.lt_or_eq with hpos | h0
  · exact Or.inl (key hpos)
  · exact Or.inr ⟨by rw [h1, ← h0, zero_mul], by rw [h3, ← h0, zero_mul]⟩

/-- **The deck translations are the powers of the boost.** -/
theorem exists_boost_suspDev (h : Δ.IsBTZLine η ζ) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    ∀ (n : ℤ) (s : ℝ) (t : Icc (0 : ℝ) π) (r : ℝ≥0),
      Δ.suspDev ((s + n, t), r) = (𝐁 ((ε * n : ℤ) * ζ)) (Δ.suspDev ((s, t), r)) := by
  obtain ⟨ε, hε, hv⟩ := h.exists_vlift_add_int
  refine ⟨ε, hε, fun n s t r => ?_⟩
  simp only [suspDev, arcVec]
  rw [hv, map_smul, map_add, map_smul, map_smul, h.pt_eq, adsBTZBoost_isoBasePt]

/-- **Injectivity off the poles and the vertex**: equal developed vectors have the same coordinates
in `e(𝔢(L))`. -/
theorem suspPt_eq_of_suspDev_eq (h : Δ.IsBTZLine η ζ) {q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}
    (e : Δ.suspDev q = Δ.suspDev q') : Δ.suspPt q = Δ.suspPt q' := by
  obtain ⟨h1, h2, h3⟩ := h.suspDev_coords q
  obtain ⟨h1', h2', h3'⟩ := h.suspDev_coords q'
  rw [Δ.suspPt_eq_iff]
  obtain ⟨⟨s, t⟩, r⟩ := q
  obtain ⟨⟨s', t'⟩, r'⟩ := q'
  simp only at h1 h2 h3 h1' h2' h3' ⊢
  rw [e] at h1 h2 h3
  have hzero : ∀ (s : ℝ) (t : Icc (0 : ℝ) π) (r : ℝ≥0), Δ.suspDev ((s, t), r) = 0 → r = 0 := by
    intro s t r h0
    exact NNReal.coe_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right
      (arcVec_ne_zero _ (Δ.tpMk_vlift_ne _) _))
  have hz' : ∀ (s : ℝ) (t : Icc (0 : ℝ) π), Δ.suspDev ((s, t), 0) = 0 := fun s t => by
    simp [suspDev]
  rcases eq_zero_or_pos r with rfl | hr
  · exact Or.inl ⟨rfl, hzero _ _ _ (e.symm.trans (hz' _ _))⟩
  rcases eq_zero_or_pos r' with rfl | hr'
  · exact Or.inl ⟨hzero _ _ _ (e.trans (hz' _ _)), rfl⟩
  right
  have hr : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have hr' : (0 : ℝ) < r' := NNReal.coe_pos.2 hr'
  have hw : ∀ s, (Δ.vlift s).1 ≠ 0 := fun s h0 => by
    have := (abs_nonneg _).trans_lt (h.vlift_mem s)
    rw [h0, mul_zero] at this; exact lt_irrefl _ this
  have hsin : ∀ t : Icc (0 : ℝ) π, Real.sin t = 0 → (t : ℝ) = 0 ∨ (t : ℝ) = π := by
    intro t h0
    rcases t.2.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · rcases t.2.2.eq_or_lt with h' | h'
      · exact Or.inr h'
      · exact absurd h0 (Real.sin_pos_of_pos_of_lt_pi h h').ne'
  have hT := Real.sin_nonneg_of_mem_Icc t.2
  have hT' := Real.sin_nonneg_of_mem_Icc t'.2
  by_cases hst : Real.sin t = 0
  · have hst' : Real.sin t' = 0 := by
      have h4 : (r' : ℝ) * Real.sin t' * (Δ.vlift s').1 = 0 := by
        rw [← h1', h1, hst, mul_zero, zero_mul]
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (hw s'))).resolve_left hr'.ne'
    rw [hst] at h2
    rw [hst'] at h2'
    have h5 : (r : ℝ) * Real.cos t = r' * Real.cos t' := by
      rw [h2] at h2'; linarith
    rcases hsin t hst with ht | ht <;> rcases hsin t' hst' with ht' | ht' <;>
      rw [ht, ht'] at h5 <;> simp only [Real.cos_zero, Real.cos_pi] at h5
    · exact ⟨NNReal.coe_injective (by linarith), Or.inr (Or.inl ⟨ht, ht'⟩)⟩
    · linarith
    · linarith
    · exact ⟨NNReal.coe_injective (by linarith), Or.inr (Or.inr ⟨ht, ht'⟩)⟩
  · have hA : 0 < (r : ℝ) * Real.sin t := mul_pos hr (lt_of_le_of_ne hT (Ne.symm hst))
    have hst' : Real.sin t' ≠ 0 := fun h0 => by
      have h4 : (r : ℝ) * Real.sin t * (Δ.vlift s).1 = 0 := by
        rw [← h1, h1', h0, mul_zero, zero_mul]
      exact hw s ((mul_eq_zero.1 h4).resolve_left hA.ne')
    have hA' : 0 < (r' : ℝ) * Real.sin t' := mul_pos hr' (lt_of_le_of_ne hT' (Ne.symm hst'))
    -- the directions agree
    have hd : Δ.d s = Δ.d s' := by
      rw [← Δ.dirOf_vlift, ← Δ.dirOf_vlift]
      have e' : tpMk C.pt (((r : ℝ) * Real.sin t) • Δ.vlift s) =
          tpMk C.pt (((r' : ℝ) * Real.sin t') • Δ.vlift s') := by
        have hsub : ∀ (s : ℝ) (t : Icc (0 : ℝ) π) (r : ℝ≥0), tpMk C.pt (Δ.suspDev ((s, t), r)) =
            tpMk C.pt (((r : ℝ) * Real.sin t) • Δ.vlift s) := fun s t r => by
          refine (tpMk_eq_tpMk_iff C.pt).2 ⟨r * Real.cos t, ?_⟩
          simp only [suspDev, arcVec, smul_add, smul_smul]
          abel
        rw [← hsub, ← hsub, e]
      have h6 := dirOf_congr C.pt e'
      rwa [dirOf_smul_of_pos _ (Δ.tpMk_vlift_ne s) hA,
        dirOf_smul_of_pos _ (Δ.tpMk_vlift_ne s') hA'] at h6
    have hss : s = s' := Δ.d_injective h.isFutureTimelike hd
    subst hss
    have h7 : (r : ℝ) * Real.sin t = r' * Real.sin t' :=
      mul_right_cancel₀ (hw s) (h1.symm.trans h1')
    have h8 : (r : ℝ) * Real.cos t = r' * Real.cos t' := by
      have := h2.symm.trans h2'
      linear_combination this - (Δ.vlift s).2 0 * h7
    have h9 : (r : ℝ) ^ 2 = (r' : ℝ) ^ 2 := by
      have a1 := Real.sin_sq_add_cos_sq t
      have a2 := Real.sin_sq_add_cos_sq t'
      calc (r : ℝ) ^ 2 = (r * Real.sin t) ^ 2 + (r * Real.cos t) ^ 2 := by
            linear_combination -(r : ℝ) ^ 2 * a1
        _ = (r' * Real.sin t') ^ 2 + (r' * Real.cos t') ^ 2 := by rw [h7, h8]
        _ = (r' : ℝ) ^ 2 := by linear_combination (r' : ℝ) ^ 2 * a2
    have h10 : (r : ℝ) = r' := (sq_eq_sq₀ hr.le hr'.le).1 h9
    refine ⟨NNReal.coe_injective h10, Or.inl ⟨⟨0, by simp⟩, Subtype.ext ?_⟩⟩
    rw [← h10] at h8
    exact Real.injOn_cos t.2 t'.2 (mul_left_cancel₀ hr.ne' h8)

/-- **The rapidity of the developed directions takes every value**, `½ log((w_t + w₂)/(w_t − w₂))` for
`w = Δ.vlift s`. -/
theorem exists_vlift_ratio (h : Δ.IsBTZLine η ζ) (hζ : 0 < ζ) (x : ℝ) :
    ∃ s, Real.log (((Δ.vlift s).1 + (Δ.vlift s).2 1) / ((Δ.vlift s).1 - (Δ.vlift s).2 1)) / 2
      = x := by
  have hη := h.sign
  have hcone : ∀ s, Δ.vlift s ∈ adsBTZCone η := fun s => Or.inl (h.vlift_mem s)
  have heq : ∀ s, adsRapidity (adsBTZConePt η (Δ.vlift s)) =
      Real.log (((Δ.vlift s).1 + (Δ.vlift s).2 1) / ((Δ.vlift s).1 - (Δ.vlift s).2 1)) / 2 :=
    fun s => adsRapidity_adsBTZConePt hη (h.vlift_mem s)
  have hc : Continuous fun s => adsRapidity (adsBTZConePt η (Δ.vlift s)) :=
    continuousOn_adsRapidity.comp_continuous
      ((continuous_adsBTZConePt η).comp Δ.continuous_vlift)
      fun s => adsBTZConePt_mem hη (h.vlift_mem s)
  obtain ⟨ε, hε, hv⟩ := h.exists_vlift_add_int
  have hadd : ∀ n : ℤ, adsRapidity (adsBTZConePt η (Δ.vlift ((0 : ℝ) + n))) =
      adsRapidity (adsBTZConePt η (Δ.vlift 0)) + ((ε * n : ℤ) : ℝ) * ζ := fun n => by
    rw [hv n 0, ← adsBTZMap_adsBTZConePt hη _ (hcone 0),
      adsRapidity_adsBTZMap _ (adsBTZConePt_mem hη (h.vlift_mem 0))]
  set ρ₀ := adsRapidity (adsBTZConePt η (Δ.vlift 0))
  obtain ⟨N, hN⟩ := exists_int_gt ((x - ρ₀) / ζ)
  obtain ⟨M, hM⟩ := exists_int_lt ((x - ρ₀) / ζ)
  rw [div_lt_iff₀ hζ] at hN
  rw [lt_div_iff₀ hζ] at hM
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 := hadd (ε * M)
  have h2 := hadd (ε * N)
  rw [← mul_assoc, hεε, one_mul] at h1 h2
  obtain ⟨s, hs⟩ := (isPreconnected_range hc).Icc_subset (mem_range_self _) (mem_range_self _)
    (show x ∈ Icc _ _ from ⟨by rw [h1]; linarith, by rw [h2]; linarith⟩)
  exact ⟨s, (heq s).symm.trans hs⟩

/-- **Every vector of the cone is developed.** -/
theorem exists_suspDev_eq (h : Δ.IsBTZLine η ζ) (hζ : 0 < ζ) {u : 𝕄} (hu : u ∈ adsBTZCone η) :
    ∃ q, Δ.suspDev q = u := by
  have polar : ∀ (A B : ℝ), 0 ≤ A → ∃ (t : Icc (0 : ℝ) π) (r : ℝ≥0),
      (r : ℝ) * Real.sin t = A ∧ (r : ℝ) * Real.cos t = B := by
    intro A B hA
    have hA' : 0 ≤ (Complex.mk B A).arg := Complex.arg_nonneg_iff.2 hA
    refine ⟨⟨(Complex.mk B A).arg, hA', Complex.arg_le_pi _⟩, ‖Complex.mk B A‖₊, ?_, ?_⟩
    · exact Complex.norm_mul_sin_arg _
    · exact Complex.norm_mul_cos_arg _
  rcases hu with hu | ⟨h0, h1⟩
  · obtain ⟨s, hs⟩ := h.exists_vlift_ratio hζ (Real.log ((u.1 + u.2 1) / (u.1 - u.2 1)) / 2)
    have hw := h.vlift_mem s
    set w := Δ.vlift s with hwd
    -- the ratios agree
    have hη := h.sign
    have hratio : (u.1 + u.2 1) / (u.1 - u.2 1) = (w.1 + w.2 1) / (w.1 - w.2 1) := by
      have pos : ∀ v : 𝕄, |v.2 1| < η * v.1 → 0 < (v.1 + v.2 1) / (v.1 - v.2 1) := by
        intro v hv
        rw [abs_lt] at hv
        rcases hη with rfl | rfl
        · exact div_pos (by linarith) (by linarith)
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      exact Real.log_injOn_pos (pos u hu) (pos w hw) (by linarith)
    have hne : ∀ v : 𝕄, |v.2 1| < η * v.1 → v.1 ≠ 0 ∧ v.1 - v.2 1 ≠ 0 ∧ 0 < η * v.1 := by
      intro v hv
      have h3 := (abs_nonneg _).trans_lt hv
      refine ⟨fun h0 => by rw [h0, mul_zero] at h3; exact lt_irrefl _ h3, fun h0 => ?_, h3⟩
      rw [abs_lt] at hv
      rcases hη with rfl | rfl <;> linarith [hv.1, hv.2]
    obtain ⟨u1, u2, u3⟩ := hne u hu
    obtain ⟨w1, w2, w3⟩ := hne w hw
    have hcross : u.2 1 * w.1 = u.1 * w.2 1 := by
      field_simp at hratio; linarith
    have hApos : 0 ≤ u.1 / w.1 := by
      have := div_pos u3 w3
      have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
      rw [mul_div_mul_left _ _ hη0] at this
      exact this.le
    obtain ⟨t, r, e1, e2⟩ := polar (u.1 / w.1) (u.2 0 - u.1 / w.1 * w.2 0) hApos
    obtain ⟨g1, g2, g3⟩ := h.suspDev_coords ((s, t), r)
    refine ⟨((s, t), r), adsBTZ_mink_ext ?_ ?_ ?_⟩
    · rw [g1]; show (r : ℝ) * Real.sin t * w.1 = _
      rw [e1]; field_simp
    · rw [g2]; show (r : ℝ) * (Real.cos t + Real.sin t * w.2 0) = _
      linear_combination e2 + w.2 0 * e1
    · rw [g3]; show (r : ℝ) * Real.sin t * w.2 1 = _
      rw [e1]; field_simp; linarith
  · obtain ⟨t, r, e1, e2⟩ := polar 0 (u.2 0) le_rfl
    obtain ⟨g1, g2, g3⟩ := h.suspDev_coords ((0, t), r)
    refine ⟨((0, t), r), adsBTZ_mink_ext ?_ ?_ ?_⟩
    · rw [g1, h0]; show (r : ℝ) * Real.sin t * _ = _; rw [e1, zero_mul]
    · rw [g2]; show (r : ℝ) * (Real.cos t + Real.sin t * _) = _
      linear_combination e2 + (Δ.vlift 0).2 0 * e1
    · rw [g3, h1]; show (r : ℝ) * Real.sin t * _ = _; rw [e1, zero_mul]

variable (φ₁ : ℝ) (hζ : 0 < ζ)

/-- **The fibres of the map to `ℬ` are those of the coordinates of `e(𝔢(L))`.** -/
theorem coneClass_suspDev_eq_iff (h : Δ.IsBTZLine η ζ) (q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) :
    adsBTZConeClass φ₁ hζ η (Δ.suspDev q) = adsBTZConeClass φ₁ hζ η (Δ.suspDev q') ↔
      Δ.suspPt q = Δ.suspPt q' := by
  rw [adsBTZConeClass_eq_iff h.sign φ₁ hζ (h.suspDev_mem q).1 (h.suspDev_mem q').1]
  obtain ⟨ε, hε, hv⟩ := h.exists_boost_suspDev
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨⟨s, t⟩, r⟩ := q
  have hshift : ∀ n : ℤ, Δ.suspPt ((s + n, t), r) = Δ.suspPt ((s, t), r) := fun n => by
    unfold suspPt; simp only; rw [Δ.periodic.add_int]
  constructor
  · rintro ⟨n, hn⟩
    have h1 := hv (ε * n) s t r
    rw [← mul_assoc, hεε, one_mul, hn] at h1
    rw [← hshift (ε * n)]
    exact h.suspPt_eq_of_suspDev_eq h1
  · intro hq
    rcases (Δ.suspPt_eq_iff _ _).1 hq with ⟨h1, h2⟩ | ⟨h1, ⟨⟨n, hn⟩, h2⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · refine ⟨0, ?_⟩
      simp only at h1
      rw [Int.cast_zero, zero_mul, adsBTZBoost_zero, suspDev, suspDev, h1, h2]; simp
    · obtain ⟨⟨s', t'⟩, r'⟩ := q'
      simp only at h1 h2 hn
      subst h1 h2 hn
      exact ⟨ε * n, (hv n s t r).symm⟩
    · refine ⟨0, ?_⟩
      simp only at h1 h2
      rw [Int.cast_zero, zero_mul, adsBTZBoost_zero, suspDev, suspDev, arcVec, arcVec, h1, h2, h3]
      simp
    · refine ⟨0, ?_⟩
      simp only at h1 h2
      rw [Int.cast_zero, zero_mul, adsBTZBoost_zero, suspDev, suspDev, arcVec, arcVec, h1, h2, h3]
      simp

/-- The map `((s, t), r) ↦` the class of the point over `η Ξ(r (cos t p + sin t w(s)))`, into
`{η x₀ > −1}`. -/
def toSpace (h : Δ.IsBTZLine η ζ) (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) :
    {z : AdSBTZSpace φ₁ ζ // -1 < η * AdSBTZSpace.x₀ φ₁ ζ z} :=
  ⟨adsBTZConeClass φ₁ hζ η (Δ.suspDev q),
    neg_one_lt_x₀_adsBTZConeClass h.sign φ₁ hζ (h.suspDev_mem q).1⟩

theorem continuous_toSpace (h : Δ.IsBTZLine η ζ) : Continuous (h.toSpace φ₁ hζ) :=
  ((continuousOn_adsBTZConeClass h.sign φ₁ hζ).comp_continuous Δ.continuous_suspDev
    fun q => (h.suspDev_mem q).1).subtype_mk _

/-- **One period is a quotient map onto `{η x₀ > −1} ⊂ ℬ`**: it is proper, because composed with
the invariant `N` it is `r v(s, t)` with `v` without zero on a compact set. -/
theorem isQuotientMap_toSpace (h : Δ.IsBTZLine η ζ) (a : ℝ) :
    IsQuotientMap (h.toSpace φ₁ hζ ∘ periodIncl a) := by
  haveI := t2Space_adsBTZSpace φ₁ hζ
  have hc := (h.continuous_toSpace φ₁ hζ).comp (continuous_periodIncl a)
  set N : {z : AdSBTZSpace φ₁ ζ // -1 < η * AdSBTZSpace.x₀ φ₁ ζ z} → ℝ × ℝ :=
    fun z => adsBTZInvN φ₁ ζ η z with hN
  have hNc : Continuous N :=
    (continuousOn_adsBTZInvN φ₁ ζ η).comp_continuous continuous_subtype_val fun z => z.2
  set v : Icc a (a + 1) × Icc (0 : ℝ) π → ℝ × ℝ := fun x =>
    (Real.sin x.2 * √((Δ.vlift x.1).1 ^ 2 - (Δ.vlift x.1).2 1 ^ 2),
      η * (Real.cos x.2 + Real.sin x.2 * (Δ.vlift x.1).2 0)) with hv
  have hvc : Continuous v := by
    have h1 : Continuous fun x : Icc a (a + 1) × Icc (0 : ℝ) π => Δ.vlift x.1 :=
      Δ.continuous_vlift.comp (continuous_subtype_val.comp continuous_fst)
    have ht : Continuous fun x : Icc a (a + 1) × Icc (0 : ℝ) π => (x.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hy : ∀ i : Fin 2, Continuous fun x : Icc a (a + 1) × Icc (0 : ℝ) π =>
        (Δ.vlift x.1).2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp h1)
    exact ((Real.continuous_sin.comp ht).mul
        (((continuous_fst.comp h1).pow 2).sub ((hy 1).pow 2)).sqrt).prodMk
      (continuous_const.mul ((Real.continuous_cos.comp ht).add
        ((Real.continuous_sin.comp ht).mul (hy 0))))
  have hvlt : ∀ s, 0 < (Δ.vlift s).1 ^ 2 - (Δ.vlift s).2 1 ^ 2 := fun s => by
    have h1 := h.vlift_mem s
    have h2 := sq_lt_sq' (by linarith [neg_abs_le ((Δ.vlift s).2 1)])
      ((le_abs_self _).trans_lt h1)
    have h3 : (η * (Δ.vlift s).1) ^ 2 = (Δ.vlift s).1 ^ 2 := by
      linear_combination ((Δ.vlift s).1 ^ 2) * adsBTZ_sign_mul_self h.sign
    linarith
  have hv0 : ∀ x, v x ≠ 0 := by
    intro x hx
    have h1 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    simp only [hv, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have h3 : Real.sin x.2 = 0 :=
      (mul_eq_zero.1 h1).resolve_right (Real.sqrt_pos.2 (hvlt _)).ne'
    rw [h3, zero_mul, add_zero] at h2
    have h4 : Real.cos x.2 = 0 :=
      (mul_eq_zero.1 h2).resolve_left (by rcases h.sign with rfl | rfl <;> norm_num)
    have := Real.sin_sq_add_cos_sq x.2
    rw [h3, h4] at this; norm_num at this
  have hcomp : N ∘ (h.toSpace φ₁ hζ ∘ periodIncl a) = fun q => (q.2 : ℝ) • v q.1 := by
    funext q
    obtain ⟨g1, g2, g3⟩ := h.suspDev_coords (periodIncl a q)
    have hsin : 0 ≤ (q.2 : ℝ) * Real.sin q.1.2 :=
      mul_nonneg q.2.coe_nonneg (Real.sin_nonneg_of_mem_Icc q.1.2.2)
    show adsBTZInvN φ₁ ζ η (adsBTZConeClass φ₁ hζ η (Δ.suspDev (periodIncl a q))) = _
    rw [adsBTZInvN_coneClass h.sign φ₁ hζ (h.suspDev_mem _).1, g1, g2, g3]
    refine Prod.ext ?_ ?_
    · show √(((q.2 : ℝ) * Real.sin q.1.2 * (Δ.vlift q.1.1).1) ^ 2 -
        ((q.2 : ℝ) * Real.sin q.1.2 * (Δ.vlift q.1.1).2 1) ^ 2) =
          (q.2 : ℝ) * (Real.sin q.1.2 * √((Δ.vlift q.1.1).1 ^ 2 - (Δ.vlift q.1.1).2 1 ^ 2))
      rw [← mul_assoc, mul_pow, mul_pow _ ((Δ.vlift q.1.1).2 1), ← mul_sub,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsin]
    · show η * ((q.2 : ℝ) * (Real.cos q.1.2 + Real.sin q.1.2 * (Δ.vlift q.1.1).2 0)) =
        (q.2 : ℝ) * (η * (Real.cos q.1.2 + Real.sin q.1.2 * (Δ.vlift q.1.1).2 0))
      ring
  have hp : IsProperMap (h.toSpace φ₁ hζ ∘ periodIncl a) :=
    isProperMap_of_comp_of_t2 hc hNc (by rw [hcomp]; exact isProperMap_smul_of_ne_zero hvc hv0)
  refine hp.isClosedMap.isQuotientMap hc ?_
  rintro ⟨z, hz⟩
  obtain ⟨u, hu, rfl⟩ := exists_adsBTZConeClass_eq h.sign φ₁ hζ hz
  obtain ⟨⟨⟨s, t⟩, r⟩, rfl⟩ := h.exists_suspDev_eq hζ hu
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos s a
  refine ⟨((⟨s + m • (1 : ℝ), Ico_subset_Icc_self hm⟩, t), r), Subtype.ext ?_⟩
  refine (h.coneClass_suspDev_eq_iff φ₁ hζ _ _).2 ?_
  show Susp.mk (BiSusp.mk (Δ.E (s + m • (1 : ℝ))) t, r) = Susp.mk (BiSusp.mk (Δ.E s) t, r)
  rw [show s + m • (1 : ℝ) = s + m by simp, Δ.periodic.add_int]

/-- **The cone chart of `ℬ` along the line `c` (`η = 1`) or `c₊` (`η = −1`)**:
`e(𝔢(L)) ≃ₜ {η x₀ > −1} ⊂ ℬ`, `[[E s, t], r] ↦` the class of the point over
`η Ξ(r (cos t p + sin t w(s)))`. -/
def lineHomeo (h : Δ.IsBTZLine η ζ) :
    Susp (BiSusp L) ≃ₜ {z : AdSBTZSpace φ₁ ζ // -1 < η * AdSBTZSpace.x₀ φ₁ ζ z} :=
  Δ.periodHomeo 0 (h.isQuotientMap_toSpace φ₁ hζ 0) fun q q' => by
    rw [← h.coneClass_suspDev_eq_iff φ₁ hζ, Function.comp_apply, Function.comp_apply,
      Subtype.ext_iff]
    rfl

/-- **The formula, for every parameter `s ∈ ℝ`.** -/
theorem lineHomeo_suspPt (h : Δ.IsBTZLine η ζ) (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) :
    (h.lineHomeo φ₁ hζ (Δ.suspPt q) : AdSBTZSpace φ₁ ζ) =
      adsBTZClass φ₁ hζ (adsBTZConePt η (Δ.suspDev q)) := by
  obtain ⟨q', hq'⟩ := (Δ.isQuotientMap_suspPt_period 0).surjective (Δ.suspPt q)
  rw [← hq']
  have h1 := Δ.periodHomeo_suspPt 0 (h.isQuotientMap_toSpace φ₁ hζ 0) (fun q q' => by
    rw [← h.coneClass_suspDev_eq_iff φ₁ hζ, Function.comp_apply, Function.comp_apply,
      Subtype.ext_iff]
    rfl) q'
  refine (congrArg Subtype.val h1).trans ?_
  exact (h.coneClass_suspDev_eq_iff φ₁ hζ _ _).2 hq'

end GammaLinkCircle.DevData.IsBTZLine

end Line

/-! ## 7. The lines, and how the chart reads off them -/

section Reading

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `[(arccos η, b e₁)]` is on the line of `η`, and every point of the line is of this form. -/
theorem mem_adsBTZLine_iff (φ₁ : ℝ) {ζ η : ℝ} (hζ : 0 < ζ) (hη : η = 1 ∨ η = -1)
    (z : AdSBTZSpace φ₁ ζ) : z ∈ adsBTZLine φ₁ ζ η ↔
      ∃ b : ℝ, z = AdSBTZSpace.mk φ₁ ζ ⟨_, adsBTZEdge_mem_closure_adsBTZW φ₁ hζ b hη⟩ := by
  rcases hη with rfl | rfl
  · rw [adsBTZLine, if_pos rfl]
    constructor
    · rintro ⟨⟨p, hp⟩, hpc, rfl⟩
      rw [mem_setOf_eq, adsInstLift_eq_range] at hpc
      obtain ⟨b, rfl⟩ := hpc
      refine ⟨b, congrArg _ (Subtype.ext ?_)⟩
      show adsGeodPt b = AdSCover.mk (Real.arccos 1) (b • eSp 0)
      rw [Real.arccos_one]; rfl
    · rintro ⟨b, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [mem_setOf_eq, adsInstLift_eq_range]
      refine ⟨b, ?_⟩
      show adsGeodPt b = AdSCover.mk (Real.arccos 1) (b • eSp 0)
      rw [Real.arccos_one]; rfl
  · rw [adsBTZLine, if_neg (by norm_num)]
    constructor
    · rintro ⟨⟨p, hp⟩, hpc, rfl⟩
      rw [mem_setOf_eq, adsConjGeod_adsInstLift_eq_range] at hpc
      obtain ⟨b, rfl⟩ := hpc
      refine ⟨b, congrArg _ (Subtype.ext ?_)⟩
      show AdSCover.mk π (b • eSp 0) = AdSCover.mk (Real.arccos (-1)) (b • eSp 0)
      rw [Real.arccos_neg_one]
    · rintro ⟨b, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [mem_setOf_eq, adsConjGeod_adsInstLift_eq_range]
      refine ⟨b, ?_⟩
      show AdSCover.mk π (b • eSp 0) = AdSCover.mk (Real.arccos (-1)) (b • eSp 0)
      rw [Real.arccos_neg_one]

/-- The line lies in `{η x₀ > −1}`: the chart covers all of it. -/
theorem adsBTZLine_subset (φ₁ : ℝ) {ζ η : ℝ} (hζ : 0 < ζ) (hη : η = 1 ∨ η = -1) :
    adsBTZLine φ₁ ζ η ⊆ {z | -1 < η * AdSBTZSpace.x₀ φ₁ ζ z} := by
  intro z hz
  obtain ⟨b, rfl⟩ := (mem_adsBTZLine_iff φ₁ hζ hη z).1 hz
  show -1 < η * (adsCoverMap (AdSCover.mk (Real.arccos η) (b • eSp 0) : AdSCover 2)).1
  rw [(adsBTZEdge_coords b hη).1, ← mul_assoc, adsBTZ_sign_mul_self hη, one_mul]
  linarith [adsBTZ_sqrt_pos b]

/-- The other line does not meet `{η x₀ > −1}`: the chart sees one line only. -/
theorem disjoint_adsBTZLine_neg (φ₁ : ℝ) {ζ η : ℝ} (hζ : 0 < ζ) (hη : η = 1 ∨ η = -1) :
    Disjoint (adsBTZLine φ₁ ζ (-η)) {z | -1 < η * AdSBTZSpace.x₀ φ₁ ζ z} := by
  have hη' : -η = 1 ∨ -η = -1 := by
    rcases hη with rfl | rfl
    · right; norm_num
    · left; norm_num
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨b, rfl⟩ := (mem_adsBTZLine_iff φ₁ hζ hη' z).1 hz
  have h1 : -1 < η * (adsCoverMap (AdSCover.mk (Real.arccos (-η)) (b • eSp 0) : AdSCover 2)).1 := hz'
  rw [(adsBTZEdge_coords b hη').1, ← mul_assoc, mul_neg, adsBTZ_sign_mul_self hη] at h1
  have : 1 ≤ √(1 + b ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg b])
  linarith

namespace GammaLinkCircle.DevData.IsBTZLine

variable {Δ : C.DevData} {η ζ : ℝ} (φ₁ : ℝ) (hζ : 0 < ζ)

/-- **The singular line of `e(𝔢(L))` goes to the line of `ℬ`, point by point**: the point at
abscissa `b` of the singular line (`[p̄, b]` for `b ≥ 0`, `[−p̄, −b]` for `b ≤ 0`) goes to the class
of `(arccos η, η b e₁)`: the point of `c` of abscissa `b` for `η = 1`, the point of `c₊` of abscissa
`−b` for `η = −1`. -/
theorem lineHomeo_singLine (h : Δ.IsBTZLine η ζ) (b : ℝ) :
    haveI : Nonempty L := C.nonempty
    (h.lineHomeo φ₁ hζ (singLine L b) : AdSBTZSpace φ₁ ζ) =
      AdSBTZSpace.mk φ₁ ζ ⟨_, adsBTZEdge_mem_closure_adsBTZW φ₁ hζ (η * b) h.sign⟩ := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨q, hq, hsin, hcos⟩ : ∃ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, Δ.suspPt q = singLine L b ∧
      Real.sin q.1.2 = 0 ∧ (q.2 : ℝ) * Real.cos q.1.2 = b := by
    have hE : ∀ σ : L, ∃ s, Δ.E s = σ := Δ.periodic.surjective
    unfold singLine
    split_ifs with hb
    · obtain ⟨s, hs⟩ := hE (Classical.arbitrary L)
      refine ⟨((s, ⟨π, Real.pi_pos.le, le_rfl⟩), Real.toNNReal (-b)), ?_, Real.sin_pi, ?_⟩
      · show Susp.mk (BiSusp.mk (Δ.E s) _, _) = _
        rw [hs]; rfl
      · show ((Real.toNNReal (-b) : ℝ≥0) : ℝ) * Real.cos π = b
        rw [Real.coe_toNNReal _ (by linarith), Real.cos_pi]; ring
    · obtain ⟨s, hs⟩ := hE (Classical.arbitrary L)
      refine ⟨((s, ⟨0, le_rfl, Real.pi_pos.le⟩), Real.toNNReal b), ?_, Real.sin_zero, ?_⟩
      · show Susp.mk (BiSusp.mk (Δ.E s) _, _) = _
        rw [hs]; rfl
      · show ((Real.toNNReal b : ℝ≥0) : ℝ) * Real.cos 0 = b
        rw [Real.coe_toNNReal _ (by linarith), Real.cos_zero, mul_one]
  obtain ⟨g1, g2, g3⟩ := h.suspDev_coords q
  rw [← hq, h.lineHomeo_suspPt φ₁ hζ, adsBTZConePt_line h.sign
    (by rw [g1, hsin]; ring) (by rw [g3, hsin]; ring), ← adsBTZClass_coe φ₁ hζ]
  simp only
  rw [g2, hsin, zero_mul, add_zero, hcos]

/-- **The vertex goes to the point of the line over `η p₀`.** -/
theorem lineHomeo_vertex (h : Δ.IsBTZLine η ζ) {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    (h.lineHomeo φ₁ hζ x : AdSBTZSpace φ₁ ζ) =
        AdSBTZSpace.mk φ₁ ζ ⟨_, adsBTZEdge_mem_closure_adsBTZW φ₁ hζ 0 h.sign⟩ ∧
      adsCoverMap (AdSCover.mk (Real.arccos η) ((0 : ℝ) • eSp 0) : AdSCover 2) = η • kBase 2 := by
  haveI : Nonempty L := C.nonempty
  constructor
  · have h0 : x = singLine L 0 := by
      refine Susp.eq_of_mem_O hx ?_
      rw [singLine, if_pos le_rfl, Susp.mk_mem_O]; simp
    rw [h0, h.lineHomeo_singLine φ₁ hζ]
    refine congrArg _ (Subtype.ext ?_)
    simp only [mul_zero]
  · obtain ⟨e1, e2, -, -⟩ := adsBTZEdge_coords 0 h.sign
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [e1]; show _ = η * 1; simp
    · rw [e2]; show _ = η * 0; simp
    · show (0 : ℝ) • eSp 0 = η • (0 : EuclideanSpace ℝ (Fin 2)); simp

/-- **`range singLine` goes onto the whole line `c` (resp. `c₊`), and nothing else goes there.** -/
theorem lineHomeo_mem_line_iff (h : Δ.IsBTZLine η ζ) (x : Susp (BiSusp L)) :
    haveI : Nonempty L := C.nonempty
    (h.lineHomeo φ₁ hζ x : AdSBTZSpace φ₁ ζ) ∈ adsBTZLine φ₁ ζ η ↔ x ∈ range (singLine L) := by
  haveI : Nonempty L := C.nonempty
  rw [mem_adsBTZLine_iff φ₁ hζ h.sign]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨η * b, (h.lineHomeo φ₁ hζ).injective (Subtype.ext ?_)⟩
    rw [h.lineHomeo_singLine φ₁ hζ, hb]
    refine congrArg _ (Subtype.ext ?_)
    simp only
    rw [← mul_assoc, adsBTZ_sign_mul_self h.sign, one_mul]
  · rintro ⟨b, rfl⟩
    exact ⟨_, h.lineHomeo_singLine φ₁ hζ b⟩

/-- **`e(𝔢(L)) ≃ₜ {η x₀ > −1}` takes the singular line onto the line.** -/
theorem lineHomeo_image_singLine (h : Δ.IsBTZLine η ζ) :
    haveI : Nonempty L := C.nonempty
    (fun x => (h.lineHomeo φ₁ hζ x : AdSBTZSpace φ₁ ζ)) '' range (singLine L) =
      adsBTZLine φ₁ ζ η := by
  haveI : Nonempty L := C.nonempty
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h.lineHomeo_mem_line_iff φ₁ hζ x).2 hx
  · intro hz
    have hz' := adsBTZLine_subset φ₁ hζ h.sign hz
    refine ⟨(h.lineHomeo φ₁ hζ).symm ⟨z, hz'⟩, ?_, by simp⟩
    rw [← h.lineHomeo_mem_line_iff φ₁ hζ]
    simpa using hz

/-- **The reading, with the ambiguity**: `[[E s, t], r]` goes to `[q]`, `q ∈ W̄`, iff
`π(q) = γ₀ⁿ (η Ξ(r (cos t p + sin t w(s))))` for some `n ∈ ℤ`. -/
theorem lineHomeo_eq_mk_iff (h : Δ.IsBTZLine η ζ) (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0)
    (z : closure (adsBTZW φ₁ ζ)) :
    (h.lineHomeo φ₁ hζ (Δ.suspPt q) : AdSBTZSpace φ₁ ζ) = AdSBTZSpace.mk φ₁ ζ z ↔
      ∃ n : ℤ, adsCoverMap (z : AdSCover 2) =
        ((adsBTZGamma ζ ^ n : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2)
          (η • kStraight (-1) (Δ.suspDev q)) := by
  have hq := (h.suspDev_mem q).1
  have hz := closure_adsBTZW_subset_hat φ₁ hζ z.2
  rw [h.lineHomeo_suspPt φ₁ hζ, adsBTZClass_eq_mk_iff φ₁ hζ (adsBTZConePt_mem_hat h.sign hq)]
  refine exists_congr fun n => ?_
  have hB := boost_mem_adsBTZCone h.sign (n * ζ) hq
  rw [adsBTZMap_adsBTZConePt h.sign _ hq, adsBTZGamma_zpow, map_smul, ← kStraight_boost,
    ← adsCoverMap_adsBTZConePt h.sign hB]
  constructor
  · rintro h1; rw [h1]
  · intro h1
    have h2 := congrArg adsLiftE h1
    obtain ⟨a1, a2⟩ := angle_mem_of_mem_hat hz
    obtain ⟨b1, b2⟩ := angle_mem_of_mem_hat (adsBTZConePt_mem_hat h.sign hB)
    rw [adsLiftE_adsCoverMap a1 a2, adsLiftE_adsCoverMap b1 b2] at h2
    exact h2.symm

/-- A regular point of `e(𝔢(L))` (`r > 0`, `0 < t < π`) goes off the two lines. -/
theorem lineHomeo_mem_compl (h : Δ.IsBTZLine η ζ) {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}
    (hq : 0 < (q.2 : ℝ) * Real.sin q.1.2) :
    (h.lineHomeo φ₁ hζ (Δ.suspPt q) : AdSBTZSpace φ₁ ζ) ∈
      (AdSBTZSpace.pastLine φ₁ ζ ∪ AdSBTZSpace.futureLine φ₁ ζ)ᶜ := by
  obtain ⟨z, hz⟩ := AdSBTZSpace.mk_surjective φ₁ ζ (h.lineHomeo φ₁ hζ (Δ.suspPt q))
  have h1 := adsBTZConePt_mem h.sign ((h.suspDev_mem q).2 hq)
  have h2 := hz.symm
  rw [h.lineHomeo_suspPt φ₁ hζ, adsBTZClass_eq_mk_iff φ₁ hζ (Or.inl h1)] at h2
  obtain ⟨n, hn⟩ := h2
  rw [← hz, AdSBTZSpace.mk_mem_compl_lines_iff φ₁ hζ, ← hn]
  exact adsBTZMap_mem _ h1

/-- **The reading in `E/⟨γ₀⟩`**: off the lines, `[[E s, t], r]` goes, under the homeomorphism
`ℬ ∖ (c ∪ c₊) ≃ₜ E/⟨γ₀⟩` (`GX.adsBTZSpaceOrbitsHomeo`), to the orbit of the point of `E` over
`η Ξ(r (cos t p + sin t w(s)))`. The power of `γ₀` is absorbed in the orbit. -/
theorem orbitsHomeo_lineHomeo {δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ ζ) (h : Δ.IsBTZLine η ζ)
    {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : 0 < (q.2 : ℝ) * Real.sin q.1.2) :
    adsBTZSpaceOrbitsHomeo φ₁ hδ h2δ
        ⟨h.lineHomeo φ₁ hζ (Δ.suspPt q), h.lineHomeo_mem_compl φ₁ hζ hq⟩ =
      orbitMk (Multiplicative ℤ) (AdSBTZDomain.mk (adsBTZConePt η (Δ.suspDev q))
        (adsBTZConePt_mem h.sign ((h.suspDev_mem q).2 hq))) := by
  have h1 := adsBTZConePt_mem h.sign ((h.suspDev_mem q).2 hq)
  obtain ⟨z, hz⟩ := AdSBTZSpace.mk_surjective φ₁ ζ (h.lineHomeo φ₁ hζ (Δ.suspPt q))
  have h2 := hz.symm
  rw [h.lineHomeo_suspPt φ₁ hζ, adsBTZClass_eq_mk_iff φ₁ hζ (Or.inl h1)] at h2
  obtain ⟨n, hn⟩ := h2
  have hzE : (z : AdSCover 2) ∈ adsGeodDomain := hn ▸ adsBTZMap_mem _ h1
  have e : (⟨h.lineHomeo φ₁ hζ (Δ.suspPt q), h.lineHomeo_mem_compl φ₁ hζ hq⟩ :
      ((AdSBTZSpace.pastLine φ₁ ζ ∪ AdSBTZSpace.futureLine φ₁ ζ)ᶜ : Set (AdSBTZSpace φ₁ ζ))) =
      ⟨AdSBTZSpace.mk φ₁ ζ z, (AdSBTZSpace.mk_mem_compl_lines_iff φ₁ hζ z).2 hzE⟩ :=
    Subtype.ext hz.symm
  rw [e, adsBTZSpaceOrbitsHomeo_mk φ₁ hδ h2δ z hzE]
  exact (orbitMk_mk_eq_iff h1 hzE).2 ⟨n, hn⟩ |>.symm

/-- **The reading in the charts of `e(𝔢(L))`**: near every point of the source of a κ-cone chart
`χ` of the singular AdS structure of `e(𝔢(L))` (`κ = −1`), there are one element `g ∈ G₋₁` and a
map `f` to `E`, continuous at that point, such that `lineHomeo z` goes to the orbit of `f z` in `E/⟨γ₀⟩` and `f z` lies
over `g χ(z)`. As `orbitMk : E → E/⟨γ₀⟩` and `π : E → X₋₁` are local isomorphisms, this is the local
form of « `lineHomeo` is an isomorphism off the lines ». -/
theorem lineHomeo_reads_kConeChart {δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ ζ) (h : Δ.IsBTZLine η ζ)
    {χ : LiftedChart (BiSusp L)} (hχ : χ ∈ Δ.liftedSusp.atlas) {z₀ : Susp (BiSusp L)}
    (hz₀ : z₀ ∈ (χ.kConeChart (-1)).source) :
    ∃ (g : kGroup (-1) 2) (f : Susp (BiSusp L) → AdSBTZDomain ζ), ContinuousAt f z₀ ∧
      ∀ᶠ z in 𝓝 z₀,
        (∃ hz : (h.lineHomeo φ₁ hζ z : AdSBTZSpace φ₁ ζ) ∈
            (AdSBTZSpace.pastLine φ₁ ζ ∪ AdSBTZSpace.futureLine φ₁ ζ)ᶜ,
          adsBTZSpaceOrbitsHomeo φ₁ hδ h2δ ⟨h.lineHomeo φ₁ hζ z, hz⟩ =
            orbitMk (Multiplicative ℤ) (f z)) ∧
        adsCover (f z).pt = g • χ.kConeChart (-1) z := by
  classical
  obtain ⟨c, W, hW, hl, rfl⟩ := hχ
  rw [LiftedChart.kConeChart_source] at hz₀
  obtain ⟨⟨x₀, r₀⟩, ⟨⟨⟨σ₀, t₀⟩, ⟨hσ, ht⟩, rfl⟩, hr₀⟩, rfl⟩ := hz₀
  obtain ⟨s₀, rfl, A, hA⟩ := hl σ₀ hσ
  have hr₀ : 0 < r₀ := hr₀
  have hη := h.sign
  -- the lift of the sign
  obtain ⟨j, hj⟩ : ∃ j : kGroup (-1) 2, ∀ v, (j : KAmb 2 ≃ₗ[ℝ] KAmb 2) v = η • v := by
    rcases hη with rfl | rfl
    · exact ⟨1, fun v => (one_smul ℝ v).symm⟩
    · exact ⟨kNegOne (by decide), fun v => (neg_one_smul ℝ v).symm⟩
  set χ := liftedConeChart c W hW with hχd
  set B : 𝕄 ≃ₗ[ℝ] 𝕄 := (((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) with hBd
  set F : Susp (BiSusp L) → AdSCover 2 := fun z => adsBTZConePt η (B (χ.radial z)) with hF
  -- the chart in the coordinates `((s, t), r)`
  have hrad : ∀ᶠ q in 𝓝 (((s₀, t₀), r₀) : (ℝ × Icc (0 : ℝ) π) × ℝ≥0),
      B (χ.radial (Δ.suspPt q)) = Δ.suspDev q := by
    have h1 : ∀ᶠ q in 𝓝 (((s₀, t₀), r₀) : (ℝ × Icc (0 : ℝ) π) × ℝ≥0), W (Δ.E q.1.1) =
        ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift q.1.1) :=
      (continuous_fst.fst.tendsto (((s₀, t₀), r₀) : (ℝ × Icc (0 : ℝ) π) × ℝ≥0)).eventually hA
    filter_upwards [h1] with q hq
    have hBp : B (C.pt : 𝕄) = C.pt := (A⁻¹).2
    show B ((q.2 : ℝ) • arcVec C.pt (W (Δ.E q.1.1)) q.1.2) = _
    rw [hq, map_smul, arcVec, map_add, map_smul, map_smul, hBp, hBd, gammaP_coe_inv_apply]
    rfl
  have hmem : ∀ᶠ q in 𝓝 (((s₀, t₀), r₀) : (ℝ × Icc (0 : ℝ) π) × ℝ≥0),
      0 < (q.2 : ℝ) * Real.sin q.1.2 := by
    have hc : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => (q.2 : ℝ) * Real.sin q.1.2 :=
      (NNReal.continuous_coe.comp continuous_snd).mul
        (Real.continuous_sin.comp (continuous_subtype_val.comp continuous_fst.snd))
    exact hc.continuousAt.eventually (lt_mem_nhds (mul_pos (NNReal.coe_pos.2 hr₀)
      (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)))
  have hz₀ : Susp.mk (BiSusp.mk' (Δ.E s₀, t₀), r₀) = Δ.suspPt ((s₀, t₀), r₀) := rfl
  have hFE : ∀ᶠ z in 𝓝 (Δ.suspPt ((s₀, t₀), r₀)), F z ∈ adsGeodDomain := by
    rw [Δ.nhds_suspPt hr₀ ht.1 ht.2, eventually_map]
    filter_upwards [hrad, hmem] with q h1 h2
    show adsBTZConePt η (B (χ.radial (Δ.suspPt q))) ∈ _
    rw [h1]
    exact adsBTZConePt_mem hη ((h.suspDev_mem q).2 h2)
  have hFc : ContinuousAt F (Δ.suspPt ((s₀, t₀), r₀)) := by
    have h1 : ContinuousAt χ.radial (Δ.suspPt ((s₀, t₀), r₀)) :=
      χ.radialChart.continuousAt
        ⟨(BiSusp.mk' (Δ.E s₀, t₀), r₀), ⟨⟨(Δ.E s₀, t₀), ⟨hσ, ht⟩, rfl⟩, mem_Ioi.2 hr₀⟩, rfl⟩
    have h2 : Continuous fun u : 𝕄 => adsBTZConePt η (B u) :=
      (continuous_adsBTZConePt η).comp
        (LinearMap.continuous_of_finiteDimensional (B : 𝕄 →ₗ[ℝ] 𝕄))
    exact h2.continuousAt.comp h1
  set f : Susp (BiSusp L) → AdSBTZDomain ζ := fun z =>
    if hz : F z ∈ adsGeodDomain then AdSBTZDomain.mk (F z) hz else adsBTZBase ζ with hf
  have hfF : ∀ z, F z ∈ adsGeodDomain → (f z).pt = F z := fun z hz => by
    rw [hf]; simp only [dif_pos hz]; rfl
  refine ⟨j * kLinGroup (-1) 2 (A⁻¹ : GammaP C.pt), f, ?_, ?_⟩
  · have hind : IsInducing (AdSBTZDomain.pt : AdSBTZDomain ζ → AdSCover 2) :=
      IsInducing.subtypeVal
    rw [hz₀, hind.continuousAt_iff]
    refine hFc.congr ?_
    filter_upwards [hFE] with z hz
    exact (hfF z hz).symm
  · rw [hz₀, Δ.nhds_suspPt hr₀ ht.1 ht.2, eventually_map]
    filter_upwards [hrad, hmem] with q h1 h2
    have h3 : F (Δ.suspPt q) = adsBTZConePt η (Δ.suspDev q) := congrArg (adsBTZConePt η) h1
    have h4 := adsBTZConePt_mem hη ((h.suspDev_mem q).2 h2)
    have h5 := hfF _ (h3 ▸ h4 : F (Δ.suspPt q) ∈ adsGeodDomain)
    refine ⟨⟨h.lineHomeo_mem_compl φ₁ hζ h2, ?_⟩, Subtype.ext ?_⟩
    · rw [h.orbitsHomeo_lineHomeo φ₁ hζ hδ h2δ h2]
      exact congrArg _ (AdSBTZDomain.ext (h3.symm.trans h5.symm))
    · show adsCoverMap (f (Δ.suspPt q)).pt = (j : KAmb 2 ≃ₗ[ℝ] KAmb 2)
        (kLin B (kStraight (-1) (χ.radial (Δ.suspPt q))))
      rw [h5, h3, adsCoverMap_adsBTZConePt hη (h.suspDev_mem q).1, hj,
        ← kStraight_lorentz (-1) ((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2).2]
      exact congrArg (fun u => η • kStraight (-1) u) h1.symm

end GammaLinkCircle.DevData.IsBTZLine

end Reading

/-! ## 8. The circles exist -/

/-- **The circle of the line `c` (`η = 1`), resp. `c₊` (`η = −1`)**: at the direction `p` of `c`, for
every `ζ > 0`, a circle of type `.btzPast` (resp. `.btzFuture`) with developing data of holonomy
`B_ζ` or `B_ζ⁻¹`. -/
theorem exists_isBTZLine {η ζ : ℝ} (hη : η = 1 ∨ η = -1) (hζ : 0 < ζ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      Δ.IsBTZLine η ζ := by
  have hp := SingularHSStructure.isoBasePt_mem
  have hr := HS.region_eq_of_mem hp
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p₁
  -- a direction `σ` in the wedge, moved by `B_ζ`
  set w₀ : 𝕄 := (η, 0) with hw₀
  have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  have hw : tpMk p₁ w₀ ≠ 0 := fun h0 => by
    have h1 := (perpLin_isoBasePt w₀).1
    have h2 : perpLin p₁ w₀ = 0 := by rw [← dsProj_mk, h0, map_zero]
    rw [h2] at h1
    exact hη0 h1.symm
  set σ : Link p₁ := dirOf p₁ w₀ with hσd
  have hσ : Causal.Flat.IsFutureTimelike (η • dsProj p₁ σ) := by
    refine (isFutureTimelike_dsProj_isoBasePt_iff hη hw).2 ?_
    show |(0 : EuclideanSpace ℝ (Fin 2)) 1| < η * η
    rw [adsBTZ_sign_mul_self hη]; simp
  have hσP : (η = 1 → σ ∈ iPlus p₁) ∧ (η = -1 → σ ∈ iMinus p₁) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [iPlus_of_deSitter hp]
      rw [h, one_smul] at hσ; exact hσ
    · rw [iMinus_of_deSitter hp]
      rw [h, neg_one_smul] at hσ; exact hσ
  have hmove : boostGammaP ζ • σ ≠ σ := by
    intro h0
    rw [hσd, ← dirOf_gammaP _ _ hw] at h0
    have hw' := tpMk_gammaP_ne_zero (boostGammaP ζ) hw
    have h1 := congrArg (fun τ : Link p₁ => (dsProj p₁ τ).2 1) h0
    simp only [dsProj_dirOf p₁ hw', dsProj_dirOf p₁ hw] at h1
    have h2 : ‖tpMk p₁ ((𝐁 ζ) w₀)‖⁻¹ *
        (Real.cosh ζ * 0 + Real.sinh ζ * η) = ‖tpMk p₁ w₀‖⁻¹ * 0 := by
      have a1 := (perpLin_isoBasePt ((𝐁 ζ) w₀)).2.2.trans (adsBTZBoost_coords ζ w₀).2.2
      have a2 := (perpLin_isoBasePt w₀).2.2
      calc _ = ‖tpMk p₁ ((𝐁 ζ) w₀)‖⁻¹ *
            (perpLin p₁ ((𝐁 ζ) w₀)).2 1 := by rw [a1]; rfl
        _ = ‖tpMk p₁ w₀‖⁻¹ * (perpLin p₁ w₀).2 1 := h1
        _ = _ := by rw [a2]; rfl
    rw [mul_zero, mul_zero, zero_add] at h2
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hw'))
      (mul_ne_zero (Real.sinh_pos_iff.2 hζ).ne' hη0) h2
  -- the lift of `B_ζ` with fixed points
  obtain ⟨g, hg, hfix⟩ := exists_lift_fixed
    (show (0 : ℝ) < Causal.Flat.minkQ (p₁ : 𝕄) from hp).le θ (boostGammaP ζ)
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective p₁ θ σ
  have hne : g t₀ ≠ t₀ := fun h0 => hmove (by rw [← ht₀, ← hg, h0])
  have hh : GTilde.IsHyperbolic g := (isHyperbolic_iff_ne_one_of_lift hp hg hfix).2
    fun h1 => hne (by rw [h1]; rfl)
  have main : ∀ (ρ : GammaP p₁) (f : GTilde) (ε : ℝ), (ε = 1 ∨ ε = -1) →
      (ρ : Causal.Flat.lorentz 2) = HS.boost 1 (ε * ζ) →
      (∀ t, linkCover p₁ θ (f t) = ρ • linkCover p₁ θ t) → (∃ x, f x = x) →
      GTilde.IsHyperbolic f → t₀ < f t₀ →
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
        Δ.IsBTZLine η ζ := by
    intro ρ f ε hε hρ hf hfix' hh' hlt
    obtain ⟨L, _, cs, hcs, hL, E, ψ, hE, hψc, hψm, hψr, hψf, hdev⟩ :=
      exists_gammaLinkCircle_quotient_of_lt_apply p₁ (isCoveringMap_linkCover p₁ θ).isLocalHomeomorph
        hlt hf
    have hLD : (GammaLinkCircle.mk p₁ cs hcs hL).IsLiftedDev θ E ψ f :=
      ⟨hE, hψc, hψm, hdev, hψf⟩
    have hmem : σ ∈ linkCover p₁ θ '' range ψ := by
      refine ⟨t₀, ?_, ht₀⟩
      rw [hψr]
      exact mem_connectedComponentIn (show t₀ ∈ {x : ℝ | x < f x} from hlt)
    have htype : (GammaLinkCircle.mk p₁ cs hcs hL).HasType (adsBTZLineType η) := by
      have h3 := GammaLinkCircle.IsLiftedDev.spacelike_degree_zero (C := ⟨p₁, cs, hcs, hL⟩) hθ hLD
        hp hh' hfix'
      rcases hη with rfl | rfl
      · have hσ1 := hσP.1 rfl
        have himg : linkCover p₁ θ '' range ψ = iPlus p₁ := by
          rcases h3 with ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨hi, -⟩
          · exact hi
          · have hσM : σ ∈ iMinus p₁ := by
              have := hmem
              rw [show linkCover p₁ θ '' range ψ = iMinus p₁ from hi] at this; exact this
            exact (iPlus_not_iMinus_ds hr σ hσ1 hσM).elim
          · exact (iPlus_not_spacelike_ds hr σ hσ1 (hi hmem)).elim
        rw [adsBTZLineType, if_pos rfl]
        exact ⟨θ, hθ, E, ψ, f, hLD, hr, hh', hfix', himg⟩
      · have hσ1 := hσP.2 rfl
        have himg : linkCover p₁ θ '' range ψ = iMinus p₁ := by
          rcases h3 with ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨hi, -⟩
          · have hσM : σ ∈ iPlus p₁ := by
              have := hmem
              rw [show linkCover p₁ θ '' range ψ = iPlus p₁ from hi] at this; exact this
            exact (iPlus_not_iMinus_ds hr σ hσM hσ1).elim
          · exact hi
          · exact (iMinus_not_spacelike_ds hr σ hσ1 (hi hmem)).elim
        rw [adsBTZLineType, if_neg (by norm_num)]
        exact ⟨θ, hθ, E, ψ, f, hLD, hr, hh', hfix', himg⟩
    obtain ⟨Δ, -, -, hΔ⟩ := DSApex.exists_devData (GammaLinkCircle.mk p₁ cs hcs hL) hE hdev
      (ρ := ρ) (fun s => by
        show linkCover p₁ θ (ψ (s + 1)) = ρ • linkCover p₁ θ (ψ s)
        rw [hψf, hf])
    exact ⟨L, inferInstance, _, Δ, hη, rfl, htype, ε, hε, by rw [hΔ]; exact hρ⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine main (boostGammaP ζ)⁻¹ g⁻¹ (-1) (Or.inr rfl) ?_ (fun t => ?_) ?_ ?_ ?_
    · have h1 : HS.boost (d := 2) 1 (-1 * ζ) * HS.boost 1 ζ = 1 := by
        refine Subtype.ext (LinearEquiv.ext fun v => ?_)
        show (𝐁 (-1 * ζ)) ((𝐁 ζ) v) = v
        rw [← adsBTZBoost_add, neg_one_mul, neg_add_cancel, adsBTZBoost_zero]
      exact (eq_inv_of_mul_eq_one_left h1).symm
    · have := hg (g⁻¹ t)
      rw [GTilde.apply_inv_apply] at this
      rw [this, inv_smul_smul]
    · obtain ⟨x, hx⟩ := hfix
      refine ⟨x, ?_⟩
      conv_lhs => rw [← hx]
      exact GTilde.inv_apply_apply g x
    · unfold GTilde.IsHyperbolic PSL2.IsHyperbolic
      rw [map_inv, GTilde.trSq_inv]
      exact hh
    · have := (GTilde.strictMono g⁻¹) hlt
      rwa [GTilde.inv_apply_apply] at this
  · exact main (boostGammaP ζ) g 1 (Or.inl rfl) (by rw [one_mul]; rfl) hg hfix hh hlt

/-! ## 9. The fundamental domain, the statement in one piece, and the instance -/

/-- **The `⟨B_ζ⟩`-saturation of the directions between `P₁` and `P₂` is the whole wedge**, exactly
once: for `u` in the open wedge there is one and only one `n ∈ ℤ` for which the point over
`η Ξ(B_ζⁿ u)` has rapidity in `[φ₁, φ₁ + ζ[`. -/
theorem existsUnique_boost_rapidity {η ζ : ℝ} (hη : η = 1 ∨ η = -1) (hζ : 0 < ζ) (φ₁ : ℝ) {u : 𝕄}
    (hu : |u.2 1| < η * u.1) :
    ∃! n : ℤ, adsRapidity (adsBTZConePt η ((𝐁 (n * ζ)) u)) ∈ Ico φ₁ (φ₁ + ζ) := by
  have key : ∀ n : ℤ, adsRapidity (adsBTZConePt η ((𝐁 (n * ζ)) u)) =
      adsRapidity (adsBTZConePt η u) + n • ζ := fun n => by
    rw [← adsBTZMap_adsBTZConePt hη _ (Or.inl hu), adsRapidity_adsBTZMap _ (adsBTZConePt_mem hη hu),
      zsmul_eq_mul]
  simp only [key]
  exact existsUnique_add_zsmul_mem_Ico hζ _ φ₁

/-- **The cone chart of `ℬ` along `c` (`η = 1`, `.btzPast`) and along `c₊` (`η = −1`,
`.btzFuture`)**, at the geodesic of record, for every `φ₁` and `ζ > 0`: a circle `L` at the direction
`p` of `c` with developing data `Δ` of holonomy `B_ζ` or `B_ζ⁻¹`, and an open embedding
`H : e(𝔢(L)) → ℬ` such that
* its image is `{η x₀ > −1}`: `{x₀ > −1}` for `c`, `{x₀ < 1}` for `c₊`;
* `H [[E s, t], r] = [q]` iff `π(q) = γ₀ⁿ (η Ξ(r (cos t p + sin t w(s))))` for some `n ∈ ℤ`;
* the point of abscissa `b` of the singular line goes to the class of `(arccos η, η b e₁)`, so the
  singular line goes onto the whole of `c` (resp. `c₊`), and only it goes there; the vertex goes to
  the point over `η p₀`;
* off the lines, `H [[E s, t], r]` goes in `E/⟨γ₀⟩` to the orbit of the point over
  `η Ξ(r (cos t p + sin t w(s)))`. -/
theorem adsBTZ_lineChart (φ₁ : ℝ) {ζ η : ℝ} (hζ : 0 < ζ) (hη : η = 1 ∨ η = -1) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L)
      (Δ : C.DevData) (H : Susp (BiSusp L) → AdSBTZSpace φ₁ ζ),
      C.pt = p₁ ∧ C.HasType (adsBTZLineType η) ∧
      (((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) = HS.boost 1 ζ ∨
        ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) = (HS.boost 1 ζ)⁻¹) ∧
      IsOpenEmbedding H ∧ range H = {z | -1 < η * AdSBTZSpace.x₀ φ₁ ζ z} ∧
      (∀ (s : ℝ) (t : Icc (0 : ℝ) π) (r : ℝ≥0) (z : closure (adsBTZW φ₁ ζ)),
        H (Susp.mk (BiSusp.mk (Δ.E s) t, r)) = AdSBTZSpace.mk φ₁ ζ z ↔
          ∃ n : ℤ, adsCoverMap (z : AdSCover 2) =
            ((adsBTZGamma ζ ^ n : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2)
              (η • kStraight (-1) ((r : ℝ) • arcVec C.pt (Δ.vlift s) t))) ∧
      (∀ b : ℝ, H (singLine L b) =
        AdSBTZSpace.mk φ₁ ζ ⟨_, adsBTZEdge_mem_closure_adsBTZW φ₁ hζ (η * b) hη⟩) ∧
      (∀ x, H x ∈ adsBTZLine φ₁ ζ η ↔ x ∈ range (singLine L)) ∧
      H '' range (singLine L) = adsBTZLine φ₁ ζ η ∧
      (∀ x ∈ (Susp.O : Set (Susp (BiSusp L))),
        H x = AdSBTZSpace.mk φ₁ ζ ⟨_, adsBTZEdge_mem_closure_adsBTZW φ₁ hζ 0 hη⟩ ∧
        adsCoverMap (AdSCover.mk (Real.arccos η) ((0 : ℝ) • eSp 0) : AdSCover 2) = η • kBase 2) ∧
      ∀ (δ : ℝ) (hδ : 0 < δ) (h2δ : 2 * δ ≤ ζ) (s : ℝ) (t : Icc (0 : ℝ) π) (r : ℝ≥0),
        0 < (r : ℝ) * Real.sin t →
        ∃ (hz : H (Susp.mk (BiSusp.mk (Δ.E s) t, r)) ∈
            (AdSBTZSpace.pastLine φ₁ ζ ∪ AdSBTZSpace.futureLine φ₁ ζ)ᶜ)
          (hE : adsBTZConePt η ((r : ℝ) • arcVec C.pt (Δ.vlift s) t) ∈ adsGeodDomain),
          adsBTZSpaceOrbitsHomeo φ₁ hδ h2δ ⟨_, hz⟩ =
            orbitMk (Multiplicative ℤ) (AdSBTZDomain.mk _ hE) := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isBTZLine hη hζ
  have ho : IsOpen {z : AdSBTZSpace φ₁ ζ | -1 < η * AdSBTZSpace.x₀ φ₁ ζ z} :=
    isOpen_lt continuous_const (continuous_const.mul (AdSBTZSpace.continuous_x₀ φ₁ ζ))
  refine ⟨L, inferInstance, C.nonempty, C, Δ, fun x => h.lineHomeo φ₁ hζ x, h.pt_eq, h.type, ?_,
    ho.isOpenEmbedding_subtypeVal.comp (h.lineHomeo φ₁ hζ).isOpenEmbedding, ?_,
    fun s t r z => h.lineHomeo_eq_mk_iff φ₁ hζ ((s, t), r) z, h.lineHomeo_singLine φ₁ hζ,
    h.lineHomeo_mem_line_iff φ₁ hζ, h.lineHomeo_image_singLine φ₁ hζ,
    fun x hx => h.lineHomeo_vertex φ₁ hζ hx, fun δ hδ h2δ s t r hr =>
      ⟨h.lineHomeo_mem_compl φ₁ hζ (q := ((s, t), r)) hr,
        adsBTZConePt_mem hη ((h.suspDev_mem ((s, t), r)).2 hr),
        h.orbitsHomeo_lineHomeo φ₁ hζ hδ h2δ (q := ((s, t), r)) hr⟩⟩
  · obtain ⟨ε, rfl | rfl, he⟩ := h.hol
    · left; rw [he, one_mul]
    · right
      have h1 : HS.boost (d := 2) 1 (-1 * ζ) * HS.boost 1 ζ = 1 := by
        refine Subtype.ext (LinearEquiv.ext fun v => ?_)
        show (𝐁 (-1 * ζ)) ((𝐁 ζ) v) = v
        rw [← adsBTZBoost_add, neg_one_mul, neg_add_cancel, adsBTZBoost_zero]
      rw [he]; exact eq_inv_of_mul_eq_one_left h1
  · ext z
    constructor
    · rintro ⟨x, rfl⟩; exact (h.lineHomeo φ₁ hζ x).2
    · intro hz
      exact ⟨(h.lineHomeo φ₁ hζ).symm ⟨z, hz⟩, by simp⟩

/-- **The two lines, in the paper's names** (l.1376–1377, « `c` is a BTZ-like past singularity, and
[…] `c₊` is a BTZ-like future singularity », read on the link): for every `φ₁` and `ζ > 0`,
`e(𝔢(L))` for a circle `L` of type `.btzPast` embeds openly in `ℬ` onto `{x₀ > −1}`, its singular
line onto `c`; and `e(𝔢(L₊))` for a circle `L₊` of type `.btzFuture` embeds openly onto `{x₀ < 1}`,
its singular line onto `c₊`. The two images cover `ℬ`. This statement is topological: by itself it does
not distinguish past from future. That `c` is the past line and `c₊` the future one is in the clauses of
`adsBTZ_lineChart` that read the map as a class over `η Ξ`, and in `lineHomeo_reads_kConeChart`. -/
theorem adsBTZ_lineChart_both (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    (∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L)
      (_ : C.DevData) (H : Susp (BiSusp L) → AdSBTZSpace φ₁ ζ),
      C.HasType .btzPast ∧ IsOpenEmbedding H ∧ range H = {z | -1 < AdSBTZSpace.x₀ φ₁ ζ z} ∧
      H '' range (singLine L) = AdSBTZSpace.pastLine φ₁ ζ) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L)
      (_ : C.DevData) (H : Susp (BiSusp L) → AdSBTZSpace φ₁ ζ),
      C.HasType .btzFuture ∧ IsOpenEmbedding H ∧ range H = {z | AdSBTZSpace.x₀ φ₁ ζ z < 1} ∧
      H '' range (singLine L) = AdSBTZSpace.futureLine φ₁ ζ) ∧
    {z | -1 < AdSBTZSpace.x₀ φ₁ ζ z} ∪ {z | AdSBTZSpace.x₀ φ₁ ζ z < 1} = univ := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨L, i1, i2, C, Δ, H, -, ht, -, ho, hr, -, -, -, hl, -⟩ :=
      adsBTZ_lineChart φ₁ hζ (η := 1) (Or.inl rfl)
    rw [adsBTZLineType, if_pos rfl] at ht
    rw [adsBTZLine, if_pos rfl] at hl
    exact ⟨L, i1, i2, C, Δ, H, ht, ho, by rw [hr]; simp only [one_mul], hl⟩
  · obtain ⟨L, i1, i2, C, Δ, H, -, ht, -, ho, hr, -, -, -, hl, -⟩ :=
      adsBTZ_lineChart φ₁ hζ (η := -1) (Or.inr rfl)
    rw [adsBTZLineType, if_neg (by norm_num)] at ht
    rw [adsBTZLine, if_neg (by norm_num)] at hl
    refine ⟨L, i1, i2, C, Δ, H, ht, ho, ?_, hl⟩
    rw [hr]; ext z
    simp only [mem_setOf_eq]
    constructor <;> intro h <;> linarith
  · refine eq_univ_of_forall fun z => ?_
    rcases lt_or_ge (AdSBTZSpace.x₀ φ₁ ζ z) 1 with h | h
    · exact Or.inr h
    · exact Or.inl (show -1 < AdSBTZSpace.x₀ φ₁ ζ z by linarith)

/-- **Instance** (`φ₁ = 0`, `ζ = 1`, both signs). There are data `Δ` for the line of `η`; the vertex
goes to a point with `x₀ = η`, the point of abscissa `2` of the singular line to the class of
`(arccos η, 2η e₁)`; and there is a point of `e(𝔢(L))` off the singular line which goes to the class
of the point `w` of `P₁` over `(3η/5; 4/5; 0, 0) = η Ξ(η; 0, 0)`, which is also the class of the
other point `γ₀ w` of `P₂`. -/
theorem adsBTZ_lineChart_instance {η : ℝ} (hη : η = 1 ∨ η = -1) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L)
      (Δ : C.DevData) (h : Δ.IsBTZLine η 1),
      C.HasType (adsBTZLineType η) ∧
      (∀ x ∈ (Susp.O : Set (Susp (BiSusp L))),
        AdSBTZSpace.x₀ 0 1 (h.lineHomeo 0 one_pos x) = η) ∧
      (∃ hp : (AdSCover.mk (Real.arccos η) ((η * 2) • eSp 0) : AdSCover 2) ∈
          closure (adsBTZW 0 1),
        (h.lineHomeo 0 one_pos (singLine L 2) : AdSBTZSpace 0 1) = AdSBTZSpace.mk 0 1 ⟨_, hp⟩) ∧
      ∃ x ∉ range (singLine L), ∃ w w' : closure (adsBTZW 0 1),
        adsCoverMap (w : AdSCover 2) = (3 * η / 5, (4 / 5, 0)) ∧
        (w : AdSCover 2) ∈ adsBTZHalfPlane 0 ∧ (w' : AdSCover 2) = adsBTZMap 1 w ∧
        (w' : AdSCover 2) ∈ adsBTZHalfPlane (0 + 1) ∧ w ≠ w' ∧
        (h.lineHomeo 0 one_pos x : AdSBTZSpace 0 1) = AdSBTZSpace.mk 0 1 w ∧
        (h.lineHomeo 0 one_pos x : AdSBTZSpace 0 1) = AdSBTZSpace.mk 0 1 w' := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isBTZLine hη one_pos
  haveI := C.nonempty
  refine ⟨L, inferInstance, inferInstance, C, Δ, h, h.type, fun x hx => ?_,
    ⟨_, h.lineHomeo_singLine 0 one_pos 2⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := h.lineHomeo_vertex 0 one_pos hx
    rw [h1, AdSBTZSpace.x₀_mk]
    exact (congrArg Prod.fst h2).trans (show η * 1 = η from mul_one η)
  set u : 𝕄 := (η, 0) with hu
  have huw : |u.2 1| < η * u.1 := by
    show |(0 : EuclideanSpace ℝ (Fin 2)) 1| < η * η
    rw [adsBTZ_sign_mul_self hη]; simp
  obtain ⟨q, hq⟩ := h.exists_suspDev_eq one_pos (Or.inl huw)
  have hs := adsBTZ_sign_mul_self hη
  have hQ : -1 * Causal.Flat.minkQ u = 1 := by
    rw [minkQ_two]
    show -1 * (-η ^ 2 + (0 : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
      (0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) = 1
    simp only [PiLp.zero_apply]
    linear_combination hs
  have hE := adsBTZConePt_mem hη huw
  have hrap : adsRapidity (adsBTZConePt η u) = 0 := by
    rw [adsRapidity_adsBTZConePt hη huw]
    have e0 : u.2 1 = 0 := rfl
    have hη0 : u.1 ≠ 0 := by
      show η ≠ 0; rcases hη with rfl | rfl <;> norm_num
    rw [e0, add_zero, sub_zero, div_self hη0, Real.log_one, zero_div]
  have hP₁ : adsBTZConePt η u ∈ adsBTZHalfPlane 0 := ⟨hE, hrap⟩
  have hP₂ : adsBTZMap 1 (adsBTZConePt η u) ∈ adsBTZHalfPlane (0 + 1) :=
    ⟨adsBTZMap_mem _ hE, by rw [adsRapidity_adsBTZMap _ hE, hrap]⟩
  have hw := adsBTZCut_subset_closure 0 one_pos (Or.inl (Or.inr hP₁))
  have hw' := adsBTZCut_subset_closure 0 one_pos (Or.inr hP₂)
  have hH : (h.lineHomeo 0 one_pos (Δ.suspPt q) : AdSBTZSpace 0 1) =
      AdSBTZSpace.mk 0 1 ⟨_, hw⟩ := by
    rw [h.lineHomeo_suspPt 0 one_pos, hq]
    exact adsBTZClass_coe 0 one_pos ⟨_, hw⟩
  have hww : AdSBTZSpace.mk 0 1 ⟨_, hw⟩ = AdSBTZSpace.mk 0 1 ⟨_, hw'⟩ :=
    (AdSBTZSpace.mk_eq_mk_iff 0 one_pos _ _).2 (Or.inr (Or.inl ⟨hP₁, rfl⟩))
  refine ⟨Δ.suspPt q, fun hx => ?_, ⟨_, hw⟩, ⟨_, hw'⟩, ?_, hP₁, rfl, hP₂, fun he => ?_, hH,
    hH.trans hww⟩
  · have h1 := (h.lineHomeo_mem_line_iff 0 one_pos _).2 hx
    have h2 := (AdSBTZSpace.mk_mem_compl_lines_iff 0 one_pos ⟨_, hw⟩).2 hE
    rw [← hH] at h2
    refine h2 ?_
    unfold adsBTZLine at h1
    split_ifs at h1
    · exact Or.inl h1
    · exact Or.inr h1
  · show adsCoverMap (adsBTZConePt η u) = _
    rw [adsCoverMap_adsBTZConePt hη (Or.inl huw)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show η * kStrX (-1 * Causal.Flat.minkQ u) = 3 * η / 5
      rw [hQ, kStrX_of_pos one_pos]; ring
    · show η * (kStrM (-1 * Causal.Flat.minkQ u) * η) = 4 / 5
      rw [hQ, kStrM_of_pos one_pos]; linear_combination (4 / 5) * hs
    · show η • (kStrM (-1 * Causal.Flat.minkQ u) • (0 : EuclideanSpace ℝ (Fin 2))) = 0
      simp
  · have h1 := congrArg (fun z : closure (adsBTZW 0 1) => adsRapidity (z : AdSCover 2)) he
    simp only [hrap, hP₂.2] at h1
    norm_num at h1

end GX
