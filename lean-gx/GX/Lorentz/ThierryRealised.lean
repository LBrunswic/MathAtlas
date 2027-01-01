import GX.Lorentz.HypConeHSApex
import GX.BBS.HSThierryCases
import GX.BBS.HSBTZSphere
import GX.BBS.SuspIndependence

/-!
# BBS `bbsthm:thierry`, research: cases (2) and (3) are realised — the double of a hyperbolic triangle is a Big Bang, and the BTZ-like HS-sphere `𝔢(L)` is an interaction of black holes (or of white holes)

Target `T-bbs-thierry-realised` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N51
§§ 1, 2, 4). `papers/bbs/legacy/labeled/colI_v1.tex` l.2175–2225 (`bbsthm:thierry` and its proof)
and l.2231–2242 (`bbsrem:easy_construct_singular_hyperbolic`). Imports strict `GX` modules only
(`GX.Lorentz.HypConeHSApex`, `GX.BBS.HSThierryCases`, `GX.BBS.HSBTZSphere`,
`GX.BBS.SuspIndependence`; DEC-33). **0 `sorry`**, standard axioms only.

**No label is marked.** `bbsthm:thierry` is the classification (every singular causal positive
HS-sphere is in one of the four cases); this file proves the converse direction for two of the
cases, that they occur, in the case predicates of `GX.BBS.HSThierryCases` read as ruled by
**DEC-293**: « disk » is an open set homeomorphic to `ℝ²` (`GX.IsOpenDisk`), « annulus » one
homeomorphic to `Circle × ℝ`; case (2) is read with its proof's clause « and at least one de
Sitter region » (l.2219) and with one hyperbolic region present (`ThierryHoles`).
`bbsrem:easy_construct_singular_hyperbolic` is supported in its first sentence (the double is a
Big Bang, now with « only one hyperbolic region » as one connected region, not pointwise); its
white hole–black hole half (l.2233–2253) is in `GX.Lorentz.ThierryWhiteBlack`, the mark (DEC-294, DEC-388) in `GX.BBS.WhiteBlackCut`.

> (2) *Interaction of black holes or white holes:* There is no past or no future hyperbolic
> region, and every de Sitter region is a either a disk containing a unique BTZ-like
> singularity, or a disk with an extreme BTZ-like singularity removed. (l.2184–2185)
>
> (3) *Big Bang and Big Crunch:* There is no de Sitter region, and only one hyperbolic region,
> which is a singular hyperbolic sphere - if the time-like region is a future one, the
> singularity is called a Big Bang; if the time-like region is a past one, the singularity is a
> Big Crunch. (l.2187–2189)
>
> It is easy to construct singular hyperbolic spheres, *i.e.* Big Bang or Big Crunch: take for
> example the double of a hyperbolic triangle. (l.2232–2233)
>
> Consider the HS-surface $\Sigma_{m}$ associated to the BTZ black hole $\mathcal{B}_{m}$.
> (l.2234)

## Main declarations (all proved, 0 `sorry`)

* **Components.** `GX.thierry_components_eq_singleton`, `GX.thierry_components_empty`,
  `GX.thierry_components_union` (the components of `U ∪ V`, `U, V` open, disjoint, connected, are
  `U` and `V`).
* **Case (3).** `GX.UnorientedHypConeStructure.hypPart_toHS_true` (every point of a hyperbolic cone
  structure whose charts read in `ℍ²₊` is in `ℍ²₊(Σ)`: the regular ones through the charts, the
  cone points through their elliptic link at the pole,
  `GX.UnorientedHypConeStructure.mem_singPiece_hypPlus_toHS`), `…hypPart_toHS_false`,
  `…dsPart_toHS`, and `…toHS_isBigBangCrunch` (on a connected such surface: case (3) with the
  sign of a Big Bang, the whole surface its one future hyperbolic region). Assembly
  **`GX.HypTriangle.double_thierryBigBang`**: the double of every hyperbolic triangle is a singular
  HS-surface `≃ₜ 𝕊²`, causal, positive in both readings (`IsPositive`, and `IsPositiveGlue`
  through `GX.GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike`), with at most one
  hyperbolic region of each sign, in case (3) as a Big Bang, `hypRegions true = {univ}`,
  `dsPart = ∅`. Instance `GX.exists_double_thierryBigBang_pi_div_four` (`α = (π/4, π/4, π/4)`).
* **The orthonormal lift.** For `p ∈ dS²` and a lift `w`: `GX.thierryB` (`B(p, w)/Q(p)`),
  `GX.thierryPerp` (`w − (B/Q) p`), `GX.thierryA` (`√(−Q(w^⊥)/Q(p))`), `GX.thierryU`
  (`w^⊥/thierryA`, `⊥ p`, `Q = −Q(p)`: `GX.minkB_thierryU`, `GX.minkQ_thierryU`); the segment
  through `w` is the segment through `thierryU p w`, reparametrised by `suspAngle`
  (`GX.arcPt_eq_thierryU`, from `GX.arcPt_eq_arcPt_suspAngle`); `Γ_p`-invariance
  (`GX.thierryB_gammaP`, `GX.thierryA_gammaP`). `GX.ThierryTL ε` (future time-like for
  `ε = true`, past for `false`; instance `GX.thierryTL_timeUnit`).
* **The region of a point of a segment** (`GX.region_arcPt_thierry`): through an orthonormal lift
  `u`, `ε`-time-like, the point at angle `t ∈ [0, π]` is de Sitter iff `t < π/4` or `t > 3π/4`,
  in `ℍ²` of the sign `ε` iff `π/4 < t < 3π/4`, never in `ℍ²` of the other sign
  (`GX.thierry_cos_sq_sub_pos_iff`, `GX.thierry_cos_sq_sub_neg_iff`: `Q = Q(p) cos 2t`).
* **Discs and a band.** `GX.IsOpenDisk.preimage_homeomorph`; the cap of `𝕊²`
  (`GX.sph2CapHomeomorph`, `GX.ballHomeomorphPlane`, `GX.isOpenDisk_sph2Cap`); in `BiSusp S` for a
  circle `S`: `GX.BiSusp.isOpenDisk_ht_lt` (`{t < π/4}`), `GX.BiSusp.isOpenDisk_ht_gt`
  (`{t > 3π/4}`, by the flip), `GX.BiSusp.isConnected_band` (`{π/4 < t < 3π/4}`).
* **The BTZ-like `𝔢(L)`.** `GX.GammaLinkCircle.btzType ε` (`.btzPast` for `ε = true`,
  `.btzFuture` for `false`); `GX.GammaLinkCircle.DevData.thierryTL_vlift` (the `p^⊥`-part of the
  lifted developing map is `ε`-time-like, from `L = i^±(L)`);
  `GX.GammaLinkCircle.DevData.exists_thierry_reparam` (a homeomorphism `G` of `𝔢(L)` reading every
  cone chart on a segment through an orthonormal lift, `GX.IsPeriodicCover.exists_descend`,
  `GX.BiSusp.reparamHomeo`); `GX.GammaLinkCircle.DevData.exists_thierry_parts`
  (`dS²(Σ) = G⁻¹{t < π/4} ∪ G⁻¹{t > 3π/4}`, `ℍ²_ε(Σ) = G⁻¹{π/4 < t < 3π/4}`, `ℍ²_{!ε}(Σ) = ∅`).
  Assembly **`GX.GammaLinkCircle.DevData.btz_thierryHoles`**: for every BTZ-like circle and every
  developing data, `𝔢(L)` is a singular HS-surface `≃ₜ 𝕊²`, causal, positive in both readings,
  singular at `p̄, −p̄` only, with at most one hyperbolic region of each sign (one of the sign `ε`,
  none of the other), in case (2) (DEC-293), with exactly two de Sitter regions, disjoint open
  discs about `p̄` and `−p̄`, each containing exactly one BTZ-like point. Instance
  `GX.exists_btz_thierryHoles_isoBasePt` (both signs, at `isoBasePt`).

## Hypothesis checklist

| BBS / N51 | here |
|---|---|
| « singular causal positive HS-surface, homeomorphic to the sphere » (l.2176) | ✓ proved of both instances (`IsSingularHSSurface`, `≃ₜ Sph2`, `IsCausal`, `IsPositive` and `IsPositiveGlue`), not assumed |
| « at most one past … at most one future hyperbolic component » | ✓ `AtMostOneHypRegion`, for both |
| « disk », « annulus » | ⚠ DEC-293 (`GX.IsOpenDisk`, `GX.IsOpenAnnulus`, `GX.BBS.HSThierryCases`) |
| (2) « no past or no future hyperbolic region » | ✓ with DEC-293's clauses: one hyperbolic region present, at least one de Sitter region (`ThierryHoles`) |
| (2) « a disk containing a unique BTZ-like singularity » | ✓ both de Sitter regions, the first alternative of `IsHoleRegion` |
| (3) « no de Sitter region, and only one hyperbolic region » | ✓ `IsBigBangCrunch true`, the region the whole double (connected, not pointwise: closes `GX.Lorentz.HypConeHSApex` SCOPE (c)) |
| (3) « future … Big Bang » | ✓ `b = true` |
| N51 § 2 « its de Sitter regions are the two cones `{t < t*(x)} ∪ {±p̄}`, discs » | ✓ `t*` is `π/4` after the reparametrisation `G` (`exists_thierry_parts`) |
| « every `Δ` » | ✓ `btz_thierryHoles` holds for every developing data |

## SCOPE (disclosed)

* **(a)** `bbsthm:thierry` itself (the classification) is not proved here; for what is proved of it, and under which
  hypotheses, see `GX.BBS.HSThierryCases` SCOPE (a).
* **(b)** The hyperbolic region of the BTZ-like `𝔢(L)` is shown connected (the band); that it is
  an annulus is not claimed (case (2) asks nothing of it).
* **(c)** The second alternative of case (2) (a disc with an extreme BTZ-like point removed) is
  not realised here but in `GX.Lorentz.ThierryExtreme`. The Big Crunch side of case (3) is in `GX.Lorentz.ThierryCrunch`, case (4) in
  `GX.Lorentz.ThierryWhiteBlack`; neither is in this file.
* **(d)** The identification of `𝔢(L)` with the paper's `Σ_m = U/⟨γ₀⟩ ∪ {p̄, −p̄}` is not in this
  file: `GX.PrintedCut.sigma_eq` (`GX.BBS.WhiteBlackCut`) (`GX.BBS.HSBTZSphere` SCOPE (a)); the paper's `U` contains `ℍ²₋`, which is the sign
  `ε = false` (`.btzFuture`) here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports above (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 0. Connected components of a union of connected open sets -/

/-- The components in a connected set `P` of its points: `{P}`. -/
theorem thierry_components_eq_singleton {X : Type*} [TopologicalSpace X] {P : Set X}
    (hc : IsConnected P) : {U | ∃ x ∈ P, U = connectedComponentIn P x} = {P} := by
  ext U
  simp only [mem_setOf_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hc.isPreconnected.connectedComponentIn hx
  · rintro rfl
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨x, hx, (hc.isPreconnected.connectedComponentIn hx).symm⟩

/-- The components in the empty set: none. -/
theorem thierry_components_empty {X : Type*} [TopologicalSpace X] :
    {U | ∃ x ∈ (∅ : Set X), U = connectedComponentIn (∅ : Set X) x} = ∅ := by
  ext U
  simp

/-- **The components of `U ∪ V`**, `U, V` open, disjoint, connected: `U` and `V`. -/
theorem thierry_components_union {X : Type*} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) (hUc : IsConnected U) (hVc : IsConnected V) :
    {W | ∃ x ∈ U ∪ V, W = connectedComponentIn (U ∪ V) x} = {U, V} := by
  ext W
  simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · left
      rw [connectedComponentIn_union_open_left hU hV hUV hx]
      exact hUc.isPreconnected.connectedComponentIn hx
    · right
      rw [union_comm, connectedComponentIn_union_open_left hV hU hUV.symm hx]
      exact hVc.isPreconnected.connectedComponentIn hx
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hUc.nonempty
      refine ⟨x, Or.inl hx, ?_⟩
      rw [connectedComponentIn_union_open_left hU hV hUV hx,
        hUc.isPreconnected.connectedComponentIn hx]
    · obtain ⟨x, hx⟩ := hVc.nonempty
      refine ⟨x, Or.inr hx, ?_⟩
      rw [union_comm, connectedComponentIn_union_open_left hV hU hUV.symm hx,
        hVc.isPreconnected.connectedComponentIn hx]

/-! ## 1. Case (3): a hyperbolic cone structure read in `ℍ²₊` is a Big Bang -/

namespace UnorientedHypConeStructure

variable {S : Type*} [TopologicalSpace S] (A : UnorientedHypConeStructure S)

/-- A cone point has a link at `p̄` at the future time-like pole. -/
theorem mem_singPiece_hypPlus_toHS {x : S} (hx : x ∈ A.toHS.sing) :
    x ∈ A.toHS.singPiece .hypPlus := by
  obtain ⟨α, hα, φ, h1, h2, h3⟩ := A.cone x hx
  exact ⟨AddCircle α, inferInstance, coneApexCircle α, A.isApexLink_coneApexCircle h1 h2 h3,
    coneApexCircle_pt_mem⟩

variable {A}

/-- **Every point is in `ℍ²₊(Σ)`** when every chart reads in `ℍ²₊`. -/
theorem hypPart_toHS_true
    (h : ∀ e ∈ A.toHS.atlas, ∀ x ∈ e.source, e x ∈ HS.piece 2 .hypPlus) :
    A.toHS.hypPart true = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ A.toHS.sing
  · exact Or.inr (A.mem_singPiece_hypPlus_toHS hx)
  · obtain ⟨e, he, hxe⟩ := A.toHS.exists_chart hx
    exact Or.inl ⟨e, he, hxe, h e he x hxe⟩

theorem hypPart_toHS_false
    (h : ∀ e ∈ A.toHS.atlas, ∀ x ∈ e.source, e x ∈ HS.piece 2 .hypPlus) :
    A.toHS.hypPart false = ∅ := by
  have := A.toHS.disjoint_hypPart
  rwa [hypPart_toHS_true h, univ_disjoint] at this

theorem dsPart_toHS
    (h : ∀ e ∈ A.toHS.atlas, ∀ x ∈ e.source, e x ∈ HS.piece 2 .hypPlus) :
    A.toHS.dsPart = ∅ := by
  have := A.toHS.disjoint_hypPart_dsPart true
  rwa [hypPart_toHS_true h, univ_disjoint] at this

/-- **A connected hyperbolic cone structure read in `ℍ²₊` is in case (3), a Big Bang**
(l.2187–2189): no de Sitter region, no past hyperbolic region, and the whole surface is its one
future hyperbolic region. -/
theorem toHS_isBigBangCrunch [ConnectedSpace S]
    (h : ∀ e ∈ A.toHS.atlas, ∀ x ∈ e.source, e x ∈ HS.piece 2 .hypPlus) :
    A.toHS.IsBigBangCrunch true ∧ A.toHS.hypRegions true = {univ} ∧
      A.toHS.hypRegions false = ∅ ∧ A.toHS.dsRegions = ∅ ∧ A.toHS.AtMostOneHypRegion := by
  have h1 : A.toHS.hypRegions true = {univ} := by
    show {U | ∃ x ∈ A.toHS.hypPart true, U = connectedComponentIn (A.toHS.hypPart true) x} = _
    rw [hypPart_toHS_true h]
    exact thierry_components_eq_singleton isConnected_univ
  have h2 : A.toHS.hypRegions false = ∅ := by
    show {U | ∃ x ∈ A.toHS.hypPart false, U = connectedComponentIn (A.toHS.hypPart false) x} = _
    rw [hypPart_toHS_false h]
    exact thierry_components_empty
  have h3 : A.toHS.dsRegions = ∅ := by
    show {U | ∃ x ∈ A.toHS.dsPart, U = connectedComponentIn A.toHS.dsPart x} = _
    rw [dsPart_toHS h]
    exact thierry_components_empty
  refine ⟨⟨h3, h2, univ, h1⟩, h1, h2, h3, fun b => ?_⟩
  cases b
  · rw [h2]; exact subsingleton_empty
  · rw [h1]; exact subsingleton_singleton

end UnorientedHypConeStructure

/-- **The double of a hyperbolic triangle is in case (3) of `bbsthm:thierry`, a Big Bang**
(l.2187–2189, l.2232–2233): a singular HS-surface homeomorphic to `𝕊²`, causal, positive in both
readings, with at most one hyperbolic region of each sign; no de Sitter region, no past
hyperbolic region, and the whole double as its one future hyperbolic region. -/
theorem HypTriangle.double_thierryBigBang (t : HypTriangle) :
    IsSingularHSSurface t.HypDouble t.coneStructure.toHS ∧ Nonempty (t.HypDouble ≃ₜ Sph2) ∧
      t.coneStructure.toHS.IsCausal ∧ t.coneStructure.toHS.IsPositive ∧
      t.coneStructure.toHS.IsPositiveGlue ∧ t.coneStructure.toHS.AtMostOneHypRegion ∧
      t.coneStructure.toHS.ThierryBigBang ∧ t.coneStructure.toHS.IsBigBangCrunch true ∧
      t.coneStructure.toHS.hypRegions true = {univ} ∧ t.coneStructure.toHS.dsPart = ∅ := by
  obtain ⟨h1, h2, -, -, -, -, h7⟩ := t.isSingularHSSurface_double
  obtain ⟨hc, hp⟩ := t.isCausal_isPositive_double
  haveI : ConnectedSpace t.HypDouble := inferInstanceAs (ConnectedSpace Sph2)
  obtain ⟨k1, k2, -, -, k5⟩ :=
    UnorientedHypConeStructure.toHS_isBigBangCrunch (A := t.coneStructure.toUnorientedHypConeStructure) h7
  refine ⟨h1, h2, hc, hp, ?_, k5, ⟨true, k1⟩, k1, k2,
    UnorientedHypConeStructure.dsPart_toHS (A := t.coneStructure.toUnorientedHypConeStructure) h7⟩
  rintro p ⟨i, rfl⟩
  obtain ⟨φ1, φ2, φ3⟩ := t.isConePoint_vertex i
  haveI : Fact (0 < 2 * t.α i) := ⟨by linarith [t.α_pos i]⟩
  refine ⟨AddCircle (2 * t.α i), inferInstance, coneApexCircle (2 * t.α i),
    t.coneStructure.toUnorientedHypConeStructure.isApexLink_coneApexCircle φ1 φ2 φ3, ?_⟩
  refine (GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike
    (by rw [show (coneApexCircle (2 * t.α i)).pt = HS.pole 2 from rfl, minkQ_pole]; norm_num)).2
    (isPositive_coneApexCircle (by linarith [t.α_lt_pi i]))

/-- **Instance**: the double of the triangle `α = (π/4, π/4, π/4)` is a Big Bang sphere in case (3). -/
theorem exists_double_thierryBigBang_pi_div_four :
    ∃ t : HypTriangle, t.α = (fun _ => Real.pi / 4) ∧ Function.Injective t.vertex ∧
      IsSingularHSSurface t.HypDouble t.coneStructure.toHS ∧ Nonempty (t.HypDouble ≃ₜ Sph2) ∧
      t.coneStructure.toHS.IsCausal ∧ t.coneStructure.toHS.IsPositive ∧
      t.coneStructure.toHS.AtMostOneHypRegion ∧ t.coneStructure.toHS.IsBigBangCrunch true := by
  obtain ⟨t, ht⟩ := exists_hypTriangle_pi_div_four
  obtain ⟨h1, h2, h3, h4, -, h6, -, h8, -⟩ := t.double_thierryBigBang
  exact ⟨t, ht, t.vertex_injective, h1, h2, h3, h4, h6, h8⟩

/-! ## 2. The segments of `𝔢(L)` read through an orthonormal lift -/

/-- **`cos² t − sin² t > 0` on `[0, π]`** exactly off `[π/4, 3π/4]`. -/
theorem thierry_cos_sq_sub_pos_iff {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    0 < Real.cos t ^ 2 - Real.sin t ^ 2 ↔ t < Real.pi / 4 ∨ 3 * Real.pi / 4 < t := by
  rw [← Real.cos_two_mul']
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := ht
  constructor
  · intro h
    by_contra hn
    push Not at hn
    rcases eq_or_lt_of_le hn.1 with he | hlt
    · rw [← he, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two] at h
      exact lt_irrefl 0 h
    rcases eq_or_lt_of_le hn.2 with he' | hlt'
    · rw [he', show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero] at h
      exact lt_irrefl 0 h
    exact absurd h (not_lt.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
      (by linarith)).le)
  · rintro (h | h)
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    · rw [← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- **`cos² t − sin² t < 0` on `[0, π]`** exactly on `]π/4, 3π/4[`. -/
theorem thierry_cos_sq_sub_neg_iff {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    Real.cos t ^ 2 - Real.sin t ^ 2 < 0 ↔ Real.pi / 4 < t ∧ t < 3 * Real.pi / 4 := by
  rw [← Real.cos_two_mul']
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := ht
  constructor
  · intro h
    have hn : ¬ (t < Real.pi / 4 ∨ 3 * Real.pi / 4 < t) := fun h' =>
      absurd ((thierry_cos_sq_sub_pos_iff ⟨h0, h1⟩).2 h') (by rw [← Real.cos_two_mul']; linarith)
    push Not at hn
    refine ⟨lt_of_le_of_ne hn.1 fun he => ?_, lt_of_le_of_ne hn.2 fun he => ?_⟩
    · rw [← he, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two] at h
      exact lt_irrefl 0 h
    · rw [he, show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero] at h
      exact lt_irrefl 0 h
  · rintro ⟨h2, h3⟩
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)

/-- `ε`-time-like: future time-like for `ε = true`, past time-like for `ε = false`. -/
def ThierryTL (ε : Bool) (v : 𝕄) : Prop := Causal.Flat.IsFutureTimelike (cond ε v (-v))

/-- **Instance of `ThierryTL`**: the time unit `(1, 0, 0)` is future time-like, its opposite past
time-like. -/
theorem thierryTL_timeUnit : ThierryTL true (Causal.Flat.timeUnit 2) ∧
    ThierryTL false (-Causal.Flat.timeUnit 2) :=
  ⟨isFutureTimelike_timeUnit, by
    show Causal.Flat.IsFutureTimelike (-(-Causal.Flat.timeUnit 2))
    rw [neg_neg]
    exact isFutureTimelike_timeUnit⟩

theorem mem_piece_hypPiece_iff_thierryTL {ε : Bool} {σ : HS 2} :
    σ ∈ HS.piece 2 (hypPiece ε) ↔ ThierryTL ε (σ : 𝕄) := by
  cases ε <;> rfl

theorem ThierryTL.smul {ε : Bool} {v : 𝕄} (h : ThierryTL ε v) {c : ℝ} (hc : 0 < c) :
    ThierryTL ε (c • v) := by
  cases ε
  · show Causal.Flat.IsFutureTimelike (-(c • v))
    rw [← smul_neg]
    exact (HS.isFutureTimelike_smul_iff hc).2 h
  · exact (HS.isFutureTimelike_smul_iff hc).2 h

theorem ThierryTL.minkQ_neg {ε : Bool} {v : 𝕄} (h : ThierryTL ε v) : Causal.Flat.minkQ v < 0 := by
  cases ε
  · have := h.2; simpa using this
  · exact h.2

/-- **A time-like vector pairing negatively with an `ε`-time-like one is `ε`-time-like.** -/
theorem ThierryTL.of_minkB_neg {ε : Bool} {u v : 𝕄} (hu : ThierryTL ε u)
    (hv : Causal.Flat.minkQ v < 0) (hB : Causal.Flat.minkB v u < 0) : ThierryTL ε v := by
  cases ε
  · refine Causal.Flat.isFutureTimelike_of_minkB_neg (u := -u) (by simpa using hv)
      ⟨hu.1.le, hu.2.le⟩ ?_
    show Causal.Flat.minkB (-v) (-u) < 0
    rw [Causal.Flat.minkB_neg_right, Causal.Flat.minkB_comm, Causal.Flat.minkB_neg_right,
      neg_neg, Causal.Flat.minkB_comm]
    exact hB
  · exact Causal.Flat.isFutureTimelike_of_minkB_neg hv ⟨hu.1.le, hu.2.le⟩ hB

section Lift

variable (p : HS 2)

/-- `B(p, w)/Q(p)`, the coefficient of `p` in `w`. -/
def thierryB (w : 𝕄) : ℝ := Causal.Flat.minkB (p : 𝕄) w / Causal.Flat.minkQ (p : 𝕄)

/-- `w − (B(p, w)/Q(p)) p`, the `minkB`-orthogonal projection of `w` onto `p^⊥`. -/
def thierryPerp (w : 𝕄) : 𝕄 := w - thierryB p w • (p : 𝕄)

/-- `√(−Q(w^⊥)/Q(p))`. -/
def thierryA (w : 𝕄) : ℝ :=
  √(-Causal.Flat.minkQ (thierryPerp p w) / Causal.Flat.minkQ (p : 𝕄))

/-- **The orthonormal lift**: `w^⊥ / thierryA`, with `Q = −Q(p)` and `B(p, ·) = 0`. -/
def thierryU (w : 𝕄) : 𝕄 := (thierryA p w)⁻¹ • thierryPerp p w

variable {p}

theorem minkB_thierryPerp (hP : 0 < Causal.Flat.minkQ (p : 𝕄)) (w : 𝕄) :
    Causal.Flat.minkB (p : 𝕄) (thierryPerp p w) = 0 := by
  rw [thierryPerp, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right,
    ← Causal.Flat.minkQ_eq_minkB, thierryB, div_mul_cancel₀ _ hP.ne', sub_self]

theorem thierryPerp_eq (hP : 0 < Causal.Flat.minkQ (p : 𝕄)) (w : 𝕄) :
    thierryPerp p w = (Causal.Flat.minkQ (p : 𝕄))⁻¹ • perpLin p w := by
  rw [thierryPerp, perpLin_apply, smul_sub, smul_smul, inv_mul_cancel₀ hP.ne', one_smul,
    smul_smul, thierryB, div_eq_inv_mul]

theorem thierryA_pos (hP : 0 < Causal.Flat.minkQ (p : 𝕄)) {w : 𝕄}
    (hT : Causal.Flat.minkQ (thierryPerp p w) < 0) : 0 < thierryA p w :=
  Real.sqrt_pos.2 (div_pos (neg_pos.2 hT) hP)

theorem minkQ_thierryU (hP : 0 < Causal.Flat.minkQ (p : 𝕄)) {w : 𝕄}
    (hT : Causal.Flat.minkQ (thierryPerp p w) < 0) :
    Causal.Flat.minkQ (thierryU p w) = -Causal.Flat.minkQ (p : 𝕄) := by
  have ha := thierryA_pos hP hT
  have hsq : thierryA p w ^ 2 = -Causal.Flat.minkQ (thierryPerp p w) / Causal.Flat.minkQ (p : 𝕄) :=
    Real.sq_sqrt (div_nonneg (neg_nonneg.2 hT.le) hP.le)
  rw [thierryU, Causal.Flat.minkQ_smul, inv_pow, hsq]
  field_simp
  rw [div_self hT.ne]

theorem minkB_thierryU (hP : 0 < Causal.Flat.minkQ (p : 𝕄)) (w : 𝕄) :
    Causal.Flat.minkB (p : 𝕄) (thierryU p w) = 0 := by
  rw [thierryU, Causal.Flat.minkB_smul_right, minkB_thierryPerp hP, mul_zero]

theorem thierryU_eq (w : 𝕄) :
    thierryU p w = (thierryA p w)⁻¹ • w + (-(thierryA p w)⁻¹ * thierryB p w) • (p : 𝕄) := by
  rw [thierryU, thierryPerp, smul_sub, smul_smul]
  module

/-- **A segment read through the orthonormal lift**: the point at angle `t` on the segment
through `w` is the point at angle `suspAngle a b t` on the segment through `thierryU p w`. -/
theorem arcPt_eq_thierryU {w : 𝕄} (hw : tpMk p w ≠ 0) (ha : 0 < thierryA p w) {t : ℝ}
    (ht : t ∈ Icc 0 Real.pi) :
    arcPt p w t = arcPt p (thierryU p w) (suspAngle (thierryA p w) (thierryB p w) t) := by
  have h := arcPt_eq_arcPt_suspAngle p hw (inv_pos.2 ha) (thierryU_eq (p := p) w) ht
  rw [h]
  congr 2
  · rw [inv_inv]
  · field_simp

/-- `Γ_p` fixes `B(p, ·)`. -/
theorem thierryB_gammaP (A : GammaP p) (w : 𝕄) :
    thierryB p (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w) = thierryB p w := by
  rw [thierryB, thierryB, ← Causal.Flat.lorentz.minkB_apply (A : Causal.Flat.lorentz 2).2 (p : 𝕄) w,
    gammaP_coe_apply_pt]

theorem thierryPerp_gammaP (A : GammaP p) (w : 𝕄) :
    thierryPerp p (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w) =
      ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (thierryPerp p w) := by
  rw [thierryPerp, thierryPerp, thierryB_gammaP, map_sub, map_smul, gammaP_coe_apply_pt]

theorem thierryA_gammaP (A : GammaP p) (w : 𝕄) :
    thierryA p (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w) = thierryA p w := by
  rw [thierryA, thierryA, thierryPerp_gammaP,
    Causal.Flat.lorentz.minkQ_apply (A : Causal.Flat.lorentz 2).2]

theorem continuous_thierryB : Continuous (thierryB p) := by
  unfold thierryB Causal.Flat.minkB
  fun_prop

theorem continuous_thierryA : Continuous (thierryA p) := by
  unfold thierryA thierryPerp
  have := continuous_thierryB (p := p)
  exact (((Causal.Flat.continuous_minkQ.comp (continuous_id.sub
    (this.smul continuous_const))).neg).div_const _).sqrt

/-- **The region of a point of a segment through an orthonormal lift**: for `u ⊥ p` with
`Q(u) = −Q(p)`, `ε`-time-like, the point at angle `t ∈ [0, π]` is de Sitter iff `t < π/4` or
`t > 3π/4`, and in `ℍ²` of the sign `ε` iff `π/4 < t < 3π/4`; never in `ℍ²` of the sign `!ε`. -/
theorem region_arcPt_thierry (hP : 0 < Causal.Flat.minkQ (p : 𝕄)) {u : 𝕄}
    (hB : Causal.Flat.minkB (p : 𝕄) u = 0) (hQ : Causal.Flat.minkQ u = -Causal.Flat.minkQ (p : 𝕄))
    {ε : Bool} (hu : ThierryTL ε u) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    (arcPt p u t ∈ HS.piece 2 .deSitter ↔ t < Real.pi / 4 ∨ 3 * Real.pi / 4 < t) ∧
      (arcPt p u t ∈ HS.piece 2 (hypPiece ε) ↔ Real.pi / 4 < t ∧ t < 3 * Real.pi / 4) ∧
      arcPt p u t ∉ HS.piece 2 (hypPiece (!ε)) := by
  have hu0 : tpMk p u ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 h0
    rw [hc, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB] at hB
    have hc0 : c = 0 := (mul_eq_zero.1 hB).resolve_right hP.ne'
    rw [hc, hc0, zero_smul, Causal.Flat.minkQ_zero] at hQ
    linarith
  set v := arcVec p u t with hvdef
  have hv0 : v ≠ 0 := arcVec_ne_zero p hu0 t
  have hcoe : (arcPt p u t : 𝕄) = ‖v‖⁻¹ • v := coe_rayNormalize _ hv0
  have hn : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv0)
  have hQv : Causal.Flat.minkQ v =
      Causal.Flat.minkQ (p : 𝕄) * (Real.cos t ^ 2 - Real.sin t ^ 2) := by
    rw [hvdef, arcVec, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul,
      Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, hB, hQ]
    ring
  have hQa : Causal.Flat.minkQ (arcPt p u t : 𝕄) = ‖v‖⁻¹ ^ 2 * Causal.Flat.minkQ v := by
    rw [hcoe, Causal.Flat.minkQ_smul]
  have hTL : ∀ ε' : Bool, ThierryTL ε' (arcPt p u t : 𝕄) ↔ ThierryTL ε' v := by
    intro ε'
    refine ⟨fun h => ?_, fun h => hcoe ▸ h.smul hn⟩
    have := h.smul (inv_pos.2 hn)
    rwa [hcoe, smul_smul, inv_mul_cancel₀ hn.ne', one_smul] at this
  have hneg : Causal.Flat.minkQ v < 0 ↔ Real.pi / 4 < t ∧ t < 3 * Real.pi / 4 := by
    rw [hQv, ← thierry_cos_sq_sub_neg_iff ht]
    constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith
  have hband : Real.pi / 4 < t ∧ t < 3 * Real.pi / 4 → ThierryTL ε v := by
    intro hb
    have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    refine hu.of_minkB_neg (hneg.2 hb) ?_
    rw [hvdef, arcVec, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
      Causal.Flat.minkB_smul_left, hB, ← Causal.Flat.minkQ_eq_minkB, hQ]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · show 0 < Causal.Flat.minkQ (arcPt p u t : 𝕄) ↔ _
    rw [hQa, ← thierry_cos_sq_sub_pos_iff ht, hQv]
    have h2 : 0 < ‖v‖⁻¹ ^ 2 := by positivity
    constructor
    · intro h
      have h3 : 0 < Causal.Flat.minkQ (p : 𝕄) * (Real.cos t ^ 2 - Real.sin t ^ 2) :=
        pos_of_mul_pos_right h h2.le
      exact pos_of_mul_pos_right h3 hP.le
    · intro h; positivity
  · rw [mem_piece_hypPiece_iff_thierryTL, hTL]
    exact ⟨fun h => hneg.1 h.minkQ_neg, hband⟩
  · rw [mem_piece_hypPiece_iff_thierryTL, hTL]
    intro h
    have h' := hband (hneg.1 h.minkQ_neg)
    cases ε
    · exact absurd h.1 (by have := h'.1; simp only [cond_false, Prod.fst_neg] at this; simp only [Bool.not_false, cond_true]; linarith)
    · exact absurd h.1 (by have := h'.1; simp only [cond_true] at this; simp only [Bool.not_true, cond_false, Prod.fst_neg]; linarith)

end Lift

/-! ## 3. Discs and a band in `𝔢(L)` -/

/-- A homeomorphic preimage of an open disc is an open disc. -/
theorem IsOpenDisk.preimage_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {U : Set Y} (h : IsOpenDisk U) : IsOpenDisk (e ⁻¹' U) :=
  ⟨h.1.preimage e.continuous,
    ⟨(e.subtype (p := fun x => x ∈ e ⁻¹' U) (q := fun y => y ∈ U) fun _ => Iff.rfl).trans
      h.2.some⟩⟩

theorem sph2_fst_sq_add (x : Sph2) : (x : Euc3).fst ^ 2 + ‖(x : Euc3).snd‖ ^ 2 = 1 := by
  have h := WithLp.prod_norm_eq_of_L2 (x : Euc3)
  rw [norm_raySphere] at h
  have h' := Real.sqrt_eq_one.1 h.symm
  rwa [Real.norm_eq_abs, sq_abs] at h'

/-- **A cap of `𝕊²` is a disc**: `{x : 𝕊² | c < x₀} ≃ₜ B(0, √(1 − c²)) ⊂ ℂ`, for `0 ≤ c`. -/
def sph2CapHomeomorph {c : ℝ} (hc0 : 0 ≤ c) :
    {x : Sph2 | c < (x : Euc3).fst} ≃ₜ Metric.ball (0 : ℂ) √(1 - c ^ 2) where
  toFun x := ⟨(x.1 : Euc3).snd, by
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _)]
    have h1 := sph2_fst_sq_add x.1
    have h2 : c < (x.1 : Euc3).fst := x.2
    nlinarith⟩
  invFun z := ⟨⟨WithLp.toLp 2 (√(1 - ‖(z : ℂ)‖ ^ 2), (z : ℂ)), by
    have hz : ‖(z : ℂ)‖ ^ 2 < 1 - c ^ 2 := by
      have := mem_ball_zero_iff.1 z.2
      rwa [Real.lt_sqrt (norm_nonneg _)] at this
    rw [mem_sphere_zero_iff_norm, WithLp.prod_norm_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by nlinarith)]
    simp⟩, by
    have hz : ‖(z : ℂ)‖ ^ 2 < 1 - c ^ 2 := by
      have := mem_ball_zero_iff.1 z.2
      rwa [Real.lt_sqrt (norm_nonneg _)] at this
    show c < √(1 - ‖(z : ℂ)‖ ^ 2)
    rw [Real.lt_sqrt hc0]
    linarith⟩
  left_inv x := by
    have h1 := sph2_fst_sq_add x.1
    have h2 : c < (x.1 : Euc3).fst := x.2
    have e : √(1 - ‖(x.1 : Euc3).snd‖ ^ 2) = (x.1 : Euc3).fst := by
      rw [show 1 - ‖(x.1 : Euc3).snd‖ ^ 2 = (x.1 : Euc3).fst ^ 2 by linarith,
        Real.sqrt_sq (by linarith)]
    refine Subtype.ext (Subtype.ext ?_)
    show WithLp.toLp 2 (√(1 - ‖(x.1 : Euc3).snd‖ ^ 2), (x.1 : Euc3).snd) = (x.1 : Euc3)
    rw [e]
    rfl
  right_inv z := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 ℝ ℂ).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (WithLp.prod_continuous_toLp 2 ℝ ℂ).comp (Continuous.prodMk ?_ continuous_subtype_val)
    exact (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)).sqrt

/-- A ball of `ℂ` is homeomorphic to `ℝ²`. -/
def ballHomeomorphPlane {r : ℝ} (hr : 0 < r) :
    Metric.ball (0 : ℂ) r ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (0 : ℂ) hr)).symm.trans
    (OpenPartialHomeomorph.univBall (0 : ℂ) r).toHomeomorphSourceTarget.symm).trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (E := ℂ) (0 : ℂ) r)).trans
      (Homeomorph.Set.univ ℂ))).trans Complex.orthonormalBasisOneI.repr.toHomeomorph

/-- **A cap of `𝕊²` is an open disc.** -/
theorem isOpenDisk_sph2Cap {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsOpenDisk {x : Sph2 | c < (x : Euc3).fst} :=
  ⟨isOpen_lt continuous_const (continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ ℂ).comp
      continuous_subtype_val)),
    ⟨(sph2CapHomeomorph hc0).trans (ballHomeomorphPlane (Real.sqrt_pos.2 (by nlinarith)))⟩⟩

namespace BiSusp

variable {S : Type*} [TopologicalSpace S]

theorem fst_toSph2 (φ : S ≃ₜ Circle) (y : BiSusp S) :
    (BiSusp.toSph2 φ y : Euc3).fst = Real.cos (ht y) := by
  obtain ⟨σ, t, rfl⟩ := mk_surjective y
  rfl

/-- **The cone `{t < π/4}` about `p̄` is an open disc.** -/
theorem isOpenDisk_ht_lt (φ : S ≃ₜ Circle) :
    IsOpenDisk {y : BiSusp S | ht y < Real.pi / 4} := by
  have hc := Real.cos_pi_div_four
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' two_pos]; norm_num
  have hc0 : 0 ≤ Real.cos (Real.pi / 4) := by rw [hc]; positivity
  have hc1 : Real.cos (Real.pi / 4) < 1 := by rw [hc]; linarith
  have e : {y : BiSusp S | ht y < Real.pi / 4} =
      BiSusp.homeomorphSph2 φ ⁻¹' {x : Sph2 | Real.cos (Real.pi / 4) < (x : Euc3).fst} := by
    ext y
    simp only [mem_setOf_eq, mem_preimage]
    show _ ↔ Real.cos (Real.pi / 4) < (BiSusp.toSph2 φ y : Euc3).fst
    rw [fst_toSph2]
    have hπ := Real.pi_pos
    exact (StrictAntiOn.lt_iff_gt Real.strictAntiOn_cos (a := Real.pi / 4) (b := ht y)
      ⟨by linarith, by linarith⟩ (ht_mem y)).symm
  rw [e]
  exact (isOpenDisk_sph2Cap hc0 hc1).preimage_homeomorph _

/-- **The cone `{t > 3π/4}` about `−p̄` is an open disc** (the flip of the one about `p̄`). -/
theorem isOpenDisk_ht_gt (φ : S ≃ₜ Circle) :
    IsOpenDisk {y : BiSusp S | 3 * Real.pi / 4 < ht y} := by
  have e : {y : BiSusp S | 3 * Real.pi / 4 < ht y} =
      BiSusp.flip ⁻¹' {y : BiSusp S | ht y < Real.pi / 4} := by
    ext y
    simp only [mem_setOf_eq, mem_preimage, ht_flip]
    constructor <;> intro h <;> linarith
  rw [e]
  exact (isOpenDisk_ht_lt φ).preimage_homeomorph _

/-- **The band `{π/4 < t < 3π/4}` is connected** (for a connected `S`). -/
theorem isConnected_band [ConnectedSpace S] :
    IsConnected {y : BiSusp S | Real.pi / 4 < ht y ∧ ht y < 3 * Real.pi / 4} := by
  have hπ := Real.pi_pos
  set f : S × ℝ → BiSusp S := fun q => mk q.1 (projIcc 0 Real.pi Real.pi_pos.le q.2)
  have hf : Continuous f :=
    continuous_mk'.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have hI : IsConnected (univ ×ˢ Ioo (Real.pi / 4) (3 * Real.pi / 4) : Set (S × ℝ)) :=
    isConnected_univ.prod (isConnected_Ioo (by linarith))
  convert hI.image f hf.continuousOn using 1
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨σ, t, rfl⟩ := mk_surjective y
    refine ⟨(σ, t), ⟨trivial, h1, h2⟩, ?_⟩
    show mk σ (projIcc 0 Real.pi Real.pi_pos.le t) = mk σ t
    rw [projIcc_val]
  · rintro ⟨⟨σ, t⟩, ⟨-, h1, h2⟩, rfl⟩
    have htm : t ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have e : ht (f (σ, t)) = t := by
      show ((projIcc 0 Real.pi Real.pi_pos.le t : Icc 0 Real.pi) : ℝ) = t
      rw [projIcc_of_mem _ htm]
    show Real.pi / 4 < ht (f (σ, t)) ∧ ht (f (σ, t)) < 3 * Real.pi / 4
    rw [e]
    exact ⟨h1, h2⟩

end BiSusp

/-! ## 4. The BTZ-like HS-sphere: its parts -/

namespace GammaLinkCircle

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- The type `.btzPast` (`ε = true`) or `.btzFuture` (`ε = false`). -/
abbrev btzType (ε : Bool) : LinkType := cond ε .btzPast .btzFuture

theorem hasType_btzType_or {ε : Bool} (hC : C.HasType (btzType ε)) :
    C.HasType .btzPast ∨ C.HasType .btzFuture := by
  cases ε
  · exact Or.inr hC
  · exact Or.inl hC

namespace DevData

/-- **The lifted developing map of a BTZ-like circle is time-like orthogonally to `p`**: for
`.btzPast` the `p^⊥`-part of every `vlift s` is future time-like, for `.btzFuture` past
time-like (`L = i⁺(L)`, resp. `L = i⁻(L)`, `GX.GammaLinkCircle.HasType.iPlusL_iMinusL`). -/
theorem thierryTL_vlift (Δ : C.DevData) {ε : Bool} (hC : C.HasType (btzType ε)) (s : ℝ) :
    ThierryTL ε (thierryPerp C.pt (Δ.vlift s)) := by
  have hp : C.pt ∈ HS.piece 2 .deSitter := (btz_data (hasType_btzType_or hC)).1
  have hP : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  obtain ⟨A, hA⟩ := Δ.dev.exists_eq_smul_chart s
  have hd : ThierryTL ε (dsProj C.pt (Δ.d s)) := by
    cases ε
    · have hL := (HasType.iPlusL_iMinusL.2.1 hC).1
      have hm : Δ.E s ∈ C.iMinusL := hL ▸ mem_univ _
      have h1 : Δ.d s ∈ iMinus C.pt := by rw [hA, smul_mem_iMinus_iff]; exact hm
      rw [iMinus_of_deSitter hp] at h1
      exact h1
    · have hL := (HasType.iPlusL_iMinusL.1 hC).1
      have hm : Δ.E s ∈ C.iPlusL := hL ▸ mem_univ _
      have h1 : Δ.d s ∈ iPlus C.pt := by rw [hA, smul_mem_iPlus_iff]; exact hm
      rw [iPlus_of_deSitter hp] at h1
      exact h1
  rw [← Δ.dirOf_vlift s, dsProj_dirOf _ (Δ.tpMk_vlift_ne s)] at hd
  have hn : 0 < ‖tpMk C.pt (Δ.vlift s)‖ := norm_pos_iff.2 (Δ.tpMk_vlift_ne s)
  have := hd.smul (mul_pos (inv_pos.2 hP) hn)
  rwa [smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one, ← thierryPerp_eq hP] at this

/-- **The segments of a BTZ-like `𝔢(L)`, reparametrised**: a homeomorphism `G` of `𝔢(L)`,
`[σ, t] ↦ [σ, t′]` (`GX.BiSusp.reparamHomeo`), fixing the heights `0` and `π`, such that every
cone chart reads a regular point `q` in the region of the point at angle `t′ = ht (G q)` on a
segment through an orthonormal lift `u` (`u ⊥ p`, `Q(u) = −Q(p)`, `ε`-time-like). -/
theorem exists_thierry_reparam (Δ : C.DevData) {ε : Bool} (hC : C.HasType (btzType ε)) :
    ∃ G : BiSusp L ≃ₜ BiSusp L, (∀ y, BiSusp.ht (G y) = 0 ↔ BiSusp.ht y = 0) ∧
      (∀ y, BiSusp.ht (G y) = Real.pi ↔ BiSusp.ht y = Real.pi) ∧
      ∀ q ∉ BiSusp.poles L, ∀ e ∈ Δ.suspAtlas, q ∈ e.source → ∃ u : 𝕄,
        Causal.Flat.minkB (C.pt : 𝕄) u = 0 ∧
        Causal.Flat.minkQ u = -Causal.Flat.minkQ (C.pt : 𝕄) ∧ ThierryTL ε u ∧
        HS.region (e q) = HS.region (arcPt C.pt u (BiSusp.ht (G q))) := by
  have hp : C.pt ∈ HS.piece 2 .deSitter := (btz_data (hasType_btzType_or hC)).1
  have hP : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  have hT := Δ.thierryTL_vlift hC
  have hTq : ∀ s, Causal.Flat.minkQ (thierryPerp C.pt (Δ.vlift s)) < 0 := fun s =>
    (hT s).minkQ_neg
  have hfa : Continuous fun s => thierryA C.pt (Δ.vlift s) :=
    continuous_thierryA.comp Δ.continuous_vlift
  have hfb : Continuous fun s => thierryB C.pt (Δ.vlift s) :=
    continuous_thierryB.comp Δ.continuous_vlift
  obtain ⟨aL, haL, haE⟩ := Δ.periodic.exists_descend hfa fun s => by
    simp only [Δ.vlift_add_one, thierryA_gammaP]
  obtain ⟨bL, hbL, hbE⟩ := Δ.periodic.exists_descend hfb fun s => by
    simp only [Δ.vlift_add_one, thierryB_gammaP]
  have ha0 : ∀ σ, 0 < aL σ := fun σ => by
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    rw [haE]
    exact thierryA_pos hP (hTq s)
  have hG : ∀ σ t, BiSusp.ht (BiSusp.reparamHomeo haL hbL ha0 (BiSusp.mk σ t)) =
      suspAngle (aL σ) (bL σ) t := fun σ t => by
    rw [BiSusp.reparamHomeo_apply, BiSusp.reparam_mk, BiSusp.ht_mk]
  refine ⟨BiSusp.reparamHomeo haL hbL ha0, fun y => ?_, fun y => ?_, fun q hq e he hqe => ?_⟩
  · obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
    rw [hG, BiSusp.ht_mk]
    exact suspAngle_eq_zero_iff (ha0 σ) _ t.2
  · obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
    rw [hG, BiSusp.ht_mk]
    exact suspAngle_eq_pi_iff (ha0 σ) _ t.2
  · obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective q
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    have h0 := BiSusp.notMem_poles_iff.1 hq
    rw [BiSusp.ht_mk] at h0
    obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (X := Unit) (x₀ := ()) he (ŝ := fun _ => s)
      continuous_const (τ := fun _ => t) h0.1 h0.2 hqe
    have ha := thierryA_pos hP (hTq s)
    refine ⟨thierryU C.pt (Δ.vlift s), minkB_thierryU hP _, minkQ_thierryU hP (hTq s),
      (hT s).smul (inv_pos.2 ha), ?_⟩
    rw [hg.self_of_nhds, HS.region_smul, hG, haE, hbE,
      arcPt_eq_thierryU (Δ.tpMk_vlift_ne s) ha t.2]

end DevData

end GammaLinkCircle

/-! ## 5. The BTZ-like HS-sphere is in case (2) -/

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The parts of a BTZ-like `𝔢(L)`**, through the reparametrisation `G`: `dS²(Σ)` is the two
cones `{t′ < π/4}` about `p̄` and `{t′ > 3π/4}` about `−p̄`, `ℍ²(Σ)` of the sign `ε` is the band
`{π/4 < t′ < 3π/4}`, and there is no point of `ℍ²(Σ)` of the other sign. -/
theorem exists_thierry_parts (Δ : C.DevData) {ε : Bool} (hC : C.HasType (btzType ε)) :
    haveI := C.nonempty
    ∃ G : BiSusp L ≃ₜ BiSusp L, G (BiSusp.north L) = BiSusp.north L ∧
      G (BiSusp.south L) = BiSusp.south L ∧
      Δ.suspStructure.dsPart = G ⁻¹' ({y | BiSusp.ht y < Real.pi / 4} ∪
        {y | 3 * Real.pi / 4 < BiSusp.ht y}) ∧
      Δ.suspStructure.hypPart ε =
        G ⁻¹' {y | Real.pi / 4 < BiSusp.ht y ∧ BiSusp.ht y < 3 * Real.pi / 4} ∧
      Δ.suspStructure.hypPart (!ε) = ∅ := by
  haveI := C.nonempty
  have hp : C.pt ∈ HS.piece 2 .deSitter := (btz_data (hasType_btzType_or hC)).1
  have hP : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  have hπ := Real.pi_pos
  obtain ⟨G, h0, hπG, hreg⟩ := Δ.exists_thierry_reparam hC
  have hGN : G (BiSusp.north L) = BiSusp.north L := BiSusp.eq_north_of_ht ((h0 _).2 rfl)
  have hGS : G (BiSusp.south L) = BiSusp.south L := BiSusp.eq_south_of_ht ((hπG _).2 rfl)
  set A := Δ.suspStructure
  have hNds : BiSusp.north L ∈ A.dsPart := Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hp⟩
  have hSds : BiSusp.south L ∈ A.dsPart := by
    refine Or.inr ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, ?_⟩
    show 0 < Causal.Flat.minkQ ((C.antipode.pt : HS 2) : 𝕄)
    rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg]
    exact hp
  have hpole : ∀ b : Bool, ∀ y ∈ BiSusp.poles L, y ∉ A.hypPart b := fun b y hy hyb => by
    rw [BiSusp.poles_eq] at hy
    rcases hy with rfl | rfl
    · exact Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) hyb hNds
    · exact Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) hyb hSds
  -- the regular points
  have key : ∀ y ∉ BiSusp.poles L, ∃ u : 𝕄, Causal.Flat.minkB (C.pt : 𝕄) u = 0 ∧
      Causal.Flat.minkQ u = -Causal.Flat.minkQ (C.pt : 𝕄) ∧ ThierryTL ε u ∧
      ∀ P : HSPiece, y ∈ A.regPiece P ↔ arcPt C.pt u (BiSusp.ht (G y)) ∈ HS.piece 2 P := by
    intro y hy
    obtain ⟨e, he, hye⟩ := A.exists_chart (x := y) hy
    obtain ⟨u, hB, hQ, hu, hr⟩ := hreg y hy e he hye
    refine ⟨u, hB, hQ, hu, fun P => ?_⟩
    rw [SingularHSStructure.mem_regPiece_iff_region he hye, hr, HS.mem_piece_iff_region]
  have hregpart : ∀ y ∉ BiSusp.poles L, ∀ P : HSPiece,
      y ∈ A.regPiece P ∪ A.singPiece P ↔ y ∈ A.regPiece P := fun y hy P =>
    ⟨fun h => h.resolve_right fun h' => hy (A.singPiece_subset_sing P h'), Or.inl⟩
  refine ⟨G, hGN, hGS, ?_, ?_, ?_⟩
  · ext y
    by_cases hy : y ∈ BiSusp.poles L
    · rw [BiSusp.poles_eq] at hy
      rcases hy with rfl | rfl
      · refine iff_of_true hNds ?_
        rw [mem_preimage, hGN]
        left
        show (0 : ℝ) < Real.pi / 4
        linarith
      · refine iff_of_true hSds ?_
        rw [mem_preimage, hGS]
        right
        show 3 * Real.pi / 4 < Real.pi
        linarith
    · obtain ⟨u, hB, hQ, hu, hk⟩ := key y hy
      show y ∈ A.regPiece .deSitter ∪ A.singPiece .deSitter ↔ _
      rw [hregpart y hy, hk, (region_arcPt_thierry hP hB hQ hu (BiSusp.ht_mem _)).1]
      rfl
  · ext y
    by_cases hy : y ∈ BiSusp.poles L
    · refine iff_of_false (hpole ε y hy) ?_
      rw [BiSusp.poles_eq] at hy
      rcases hy with rfl | rfl
      · rw [mem_preimage, hGN]
        rintro ⟨h1, -⟩
        exact absurd h1 (by show ¬ Real.pi / 4 < 0; linarith)
      · rw [mem_preimage, hGS]
        rintro ⟨-, h2⟩
        exact absurd h2 (by show ¬ Real.pi < 3 * Real.pi / 4; linarith)
    · obtain ⟨u, hB, hQ, hu, hk⟩ := key y hy
      show y ∈ A.regPiece (hypPiece ε) ∪ A.singPiece (hypPiece ε) ↔ _
      rw [hregpart y hy, hk, (region_arcPt_thierry hP hB hQ hu (BiSusp.ht_mem _)).2.1]
      rfl
  · refine eq_empty_iff_forall_notMem.2 fun y hyb => ?_
    by_cases hy : y ∈ BiSusp.poles L
    · exact hpole _ y hy hyb
    · obtain ⟨u, hB, hQ, hu, hk⟩ := key y hy
      have h1 : y ∈ A.regPiece (hypPiece (!ε)) := (hregpart y hy _).1 hyb
      rw [hk] at h1
      exact (region_arcPt_thierry hP hB hQ hu (BiSusp.ht_mem _)).2.2 h1

/-- **The BTZ-like HS-sphere is in case (2) of `bbsthm:thierry`, interaction of black holes or
white holes** (l.2184–2185, DEC-293), for every BTZ-like circle `L` and every developing data:
`𝔢(L)` is a causal positive singular HS-surface homeomorphic to `𝕊²`, singular at `p̄, −p̄`, with
at most one hyperbolic region of each sign: one of the sign `ε` (future for `.btzPast`, past for
`.btzFuture`) and none of the other; its two de Sitter regions are open discs, the one about `p̄`
containing the BTZ-like `p̄` and no other BTZ-like point, the one about `−p̄` likewise. -/
theorem btz_thierryHoles (Δ : C.DevData) {ε : Bool} (hC : C.HasType (btzType ε)) :
    haveI := C.nonempty
    IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
      Δ.suspStructure.IsCausal ∧ Δ.suspStructure.IsPositive ∧ Δ.suspStructure.IsPositiveGlue ∧
      Δ.suspStructure.sing = {BiSusp.north L, BiSusp.south L} ∧
      Δ.suspStructure.AtMostOneHypRegion ∧ Δ.suspStructure.ThierryHoles ∧
      Δ.suspStructure.hypRegions (!ε) = ∅ ∧ (∃ V, Δ.suspStructure.hypRegions ε = {V}) ∧
      ∃ U V : Set (BiSusp L), Δ.suspStructure.dsRegions = {U, V} ∧ Disjoint U V ∧
        BiSusp.north L ∈ U ∧ BiSusp.south L ∈ V ∧ IsOpenDisk U ∧ IsOpenDisk V ∧
        Δ.suspStructure.IsHoleRegion U ∧ Δ.suspStructure.IsHoleRegion V := by
  haveI := C.nonempty
  have hπ := Real.pi_pos
  obtain ⟨h1, h2, h3, h4, h4', h5, -, -, -, hanti⟩ :=
    Δ.btz_hsSphere (t := btzType ε) (by cases ε <;> simp) hC
  obtain ⟨G, hGN, hGS, hds, hhyp, hhypn⟩ := Δ.exists_thierry_parts hC
  have φ : L ≃ₜ Circle := Classical.choice C.isCircle
  haveI : ConnectedSpace L := φ.symm.surjective.connectedSpace φ.symm.continuous
  set A := Δ.suspStructure
  set N := G ⁻¹' {y : BiSusp L | BiSusp.ht y < Real.pi / 4} with hNdef
  set S := G ⁻¹' {y : BiSusp L | 3 * Real.pi / 4 < BiSusp.ht y} with hSdef
  set B := G ⁻¹' {y : BiSusp L | Real.pi / 4 < BiSusp.ht y ∧ BiSusp.ht y < 3 * Real.pi / 4}
  have hN : IsOpenDisk N := (BiSusp.isOpenDisk_ht_lt φ).preimage_homeomorph G
  have hS : IsOpenDisk S := (BiSusp.isOpenDisk_ht_gt φ).preimage_homeomorph G
  have hNS : Disjoint N S := Set.disjoint_left.2 fun y h h' => by
    have a : BiSusp.ht (G y) < Real.pi / 4 := h
    have b : 3 * Real.pi / 4 < BiSusp.ht (G y) := h'
    linarith
  have hdsR : A.dsRegions = {N, S} := by
    show {U | ∃ x ∈ A.dsPart, U = connectedComponentIn A.dsPart x} = _
    rw [hds, preimage_union]
    exact thierry_components_union hN.1 hS.1 hNS (isConnected_of_homeomorph hN.2.some)
      (isConnected_of_homeomorph hS.2.some)
  have hB : IsConnected B := by
    have := (BiSusp.isConnected_band (S := L)).image _ G.symm.continuous.continuousOn
    rwa [G.image_symm] at this
  have hhR : A.hypRegions ε = {B} := by
    show {U | ∃ x ∈ A.hypPart ε, U = connectedComponentIn (A.hypPart ε) x} = _
    rw [hhyp]
    exact thierry_components_eq_singleton hB
  have hhRn : A.hypRegions (!ε) = ∅ := by
    show {U | ∃ x ∈ A.hypPart (!ε), U = connectedComponentIn (A.hypPart (!ε)) x} = _
    rw [hhypn]
    exact thierry_components_empty
  have hNmem : BiSusp.north L ∈ N := by
    show BiSusp.ht (G (BiSusp.north L)) < Real.pi / 4
    rw [hGN]
    show (0 : ℝ) < Real.pi / 4
    linarith
  have hSmem : BiSusp.south L ∈ S := by
    show 3 * Real.pi / 4 < BiSusp.ht (G (BiSusp.south L))
    rw [hGS]
    show 3 * Real.pi / 4 < Real.pi
    linarith
  have hSN : BiSusp.south L ∉ N := fun h => Set.disjoint_left.1 hNS h hSmem
  have hNS' : BiSusp.north L ∉ S := fun h => Set.disjoint_left.1 hNS hNmem h
  have hsing : ∀ x, A.IsBTZLikeAt x → x = BiSusp.north L ∨ x = BiSusp.south L := by
    rintro x ⟨L', _, C', hC', -⟩
    have := hC'.mem_sing
    rwa [show A.sing = BiSusp.poles L from rfl, BiSusp.poles_eq] at this
  have hholeN : A.IsHoleRegion N := by
    refine Or.inl ⟨hN, BiSusp.north L, ⟨hNmem, L, inferInstance, C, Δ.isApexLink_north,
      hasType_btzType_or hC⟩, fun x ⟨hx, hxb⟩ => ?_⟩
    rcases hsing x hxb with rfl | rfl
    · rfl
    · exact absurd hx hSN
  have hholeS : A.IsHoleRegion S := by
    refine Or.inl ⟨hS, BiSusp.south L, ⟨hSmem, L, inferInstance, C.antipode, Δ.isApexLink_south,
      hasType_btzType_or hanti⟩, fun x ⟨hx, hxb⟩ => ?_⟩
    rcases hsing x hxb with rfl | rfl
    · exact absurd hx hNS'
    · rfl
  refine ⟨h1, h2, h3, h4, h4', h5, fun b => ?_, ⟨?_, ?_, ?_⟩, hhRn, ⟨B, hhR⟩,
    N, S, hdsR, hNS, hNmem, hSmem, hN, hS, hholeN, hholeS⟩
  · by_cases hb : b = ε
    · subst hb; rw [hhR]; exact subsingleton_singleton
    · have : b = !ε := by cases b <;> cases ε <;> simp_all
      subst this; rw [hhRn]; exact subsingleton_empty
  · cases ε
    · exact Or.inl ⟨hhRn, B, by rw [hhR]; rfl⟩
    · exact Or.inr ⟨hhRn, B, by rw [hhR]; rfl⟩
  · rw [hdsR]; exact insert_nonempty _ _
  · rw [hdsR]
    rintro U (rfl | rfl)
    · exact hholeN
    · exact hholeS

end GammaLinkCircle.DevData

/-- **Instance**: at `p₀ = isoBasePt`, for each sign `ε`, a circle of type `.btzPast`
(`ε = true`) or `.btzFuture` (`ε = false`) and developing data whose suspension is a causal
positive singular HS-sphere in case (2). -/
theorem exists_btz_thierryHoles_isoBasePt (ε : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType (GammaLinkCircle.btzType ε) ∧
      IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
      Δ.suspStructure.IsCausal ∧ Δ.suspStructure.IsPositive ∧
      Δ.suspStructure.AtMostOneHypRegion ∧ Δ.suspStructure.ThierryHoles := by
  obtain ⟨L, _, C, hCp, hC⟩ : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType (GammaLinkCircle.btzType ε) := by
    cases ε
    · exact exists_hasType_btzFuture SingularHSStructure.isoBasePt_mem
    · exact exists_hasType_btzPast SingularHSStructure.isoBasePt_mem
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, -⟩ := Δ.btz_thierryHoles hC
  exact ⟨L, inferInstance, C, Δ, hCp, hC, h1, h2, h3, h4, h7, h8⟩

end GX
