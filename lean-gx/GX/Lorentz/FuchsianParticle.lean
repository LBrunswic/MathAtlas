import GX.Lorentz.FuchsianStructure
import GX.BBS.EllipticAngle

/-!
# BBS § 7.1, the cone points of `M(S)` are particles of the printed angle: at a cone point `p` of angle `θ`, the chart `Φ = Ψ_θ ≫ T_{−τ₀} ≫ (lineStaticChart)⁻¹` reads `M(S)` near `(s₀, p)` as an open set of `e(𝔢(L))`, `L` time-like of cone angle `θ`; so `M(S)` is a particle structure, each line `ℝ × {p}` of the cone angle of `p`, and a singular AdS spacetime iff `S` is Hausdorff

Target `T-bbs-s7-fuchsian-particle` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N45 § 3; DEC-213, DEC-214, DEC-288 (a)–(b)). No ledger label of
`colI_v1.tex` is certified here and nothing is marked: this is the particle clause and the cone
angle clause of `bbslem:spacetime_particle_corresponding_singular` (l.2803–2808), the second step
of its proof (l.2822–2840), under the readings of record DEC-288 (a) (any hyperbolic cone surface)
and (b) (the time `s ∈ ℝ`, `tan t = sinh s`). Refactored by `T-bbs-s7-cone-upper` (DEC-290, N46
§ 3): the results of § 4 use no time orientation and are stated on the unoriented layer
`GX.UnorientedHypConeStructure`, so they apply to the structures of record by inheritance.
**0 `sorry`**, standard axioms only.

> $M(S)$ is an $AdS$ spacetime with a particle corresponding to the
> singular line $\{p\}\times(-\pi/2,\pi/2)$.  The corresponding cone
> angle is $\theta$. (l.2804–2806)
>
> Since the statement is local, it is
> sufficient to prove it for $P$. […] This map is a diffeomorphism of $P\times
> (-\pi/2,\pi/2)$ with an open domain of $\mathcal P_\theta$. (l.2829–2837)

## Main declarations

* **The direction is kept** (§ 1): `GX.dirOf_fuchsSpace`, and the Fuchsian chart commutes with the
  sector maps of the two cones, `GX.sectorMap_fuchsSpace` (`sphSector ∘ Ψ_s = Ψ_s ∘ hypSector`
  off the apex); `GX.fuchsSpace_eq_apex_iff`.
* **The model** (§ 2), in `e(𝔢(L))` for a time-like circle `C` with angle data `A`, `θ = C.coneAngle`:
  `…PushAngle.fuchsLineChart h hT s₀ = Ψ_θ ≫ T_{−τ₀} ≫ (lineStaticChart)⁻¹`, `τ₀ = arctan (sinh s₀)`
  (`GX.staticShift`, the time translation); `(s₀, apex)` is in its source
  (`…apex_mem_fuchsLineChart_source`), the singular sets match (`…fuchsLineChart_mem_sing_iff`);
  read in `AdS₃` after the sector chart `regChart` it is `kRot(−τ₀) ∘ F ∘ (id × x ∘ hypSector)`
  (`…adsCover_regChart_fuchsLineChart`); hence **`…PushAngle.isIso_fuchsLineChart`**: an
  isomorphism of `M(HypPlaneCone θ)` onto an open set of `e(𝔢(L))`.
* **Every `M(S)`** (§ 4), `A : UnorientedHypConeStructure S` (every `A : HypConeStructure S` by
  inheritance): `GX.UnorientedHypConeStructure.exists_isIso_line` (the open reading of `(s, p)`, `p` of angle `α`, with
  `C.coneAngle = α`, through `GX.exists_elliptic_coneAngle`), `…exists_isSingLinePointVia` (the
  vertex reading, by the centring translation), **`…fuchsK_hasTimelikeLines`**,
  **`…fuchsK_isParticleStructure`**, **`…fuchsK_coneAngle`** (every vertex reading of `(s, p)` is
  time-like of the cone angle of `p`), `…coneAngle_unique` (two cone charts at `p` have the same
  angle), `…fuchsK_isMassiveParticleStructure_iff` (massive iff every cone angle is `< 2π`),
  **`…isSingularAdSSpacetime_fuchsK`** for a Hausdorff `S` and `…isSingularAdSSpacetime_fuchsK_iff`
  (Hausdorff is necessary). The 3-manifold charts: `GX.hypSnSheetChart` (a sheet of `S_n` over
  `ℝ²`) at the regular points, a chart of `e(𝔢(L))` at the cone points.
* **Instances** (§ 5): `GX.fuchsK_selfConeStructure_particle` (`M(HypPlaneCone θ)`, every `θ > 0`:
  all the clauses, cone angle `θ`, massive iff `θ < 2π`), `GX.fuchsK_hypSnUpper_particle` (`M(S_n)` of
  record), `GX.fuchsK_hypPlaneUpper_particle` (the upper plane), `GX.fuchsK_hypSn_particle` (the
  unoriented `S_n`),
  `GX.exists_isIso_fuchsLineChart` (the hypotheses `A`, `h`, `hT` of the model chart inhabited for
  every `θ > 0` and `s₀`).

## Hypothesis checklist

| the paper / the target (N45 § 3) | here |
|---|---|
| « $S$ a hyperbolic surface with one cone point $p$ of angle $\theta$ » (l.2791) | ⚠ weakened (generalised, DEC-288 (a)): any `UnorientedHypConeStructure S` (no time orientation; every `HypConeStructure S` of record by inheritance), any set of cone points, any angles, no metric, no completeness |
| « a surface » (Hausdorff) | ✓ carried as `[T2Space S]` for the 3-manifold clause only, and necessary (`isSingularAdSSpacetime_fuchsK_iff`); the particle and cone-angle clauses need nothing |
| « a particle corresponding to the singular line » | ✓ `IsParticleStructure` (every point of every cone line read at the vertex of a time-like `e(𝔢(L))`) |
| « the corresponding cone angle is $\theta$ » | ✓ every vertex reading of `(s, p)` has cone angle `θ` (`coneAngle_eq_of_timelike`) |
| « an $AdS$ spacetime » | ✓ `IsSingularAdSSpacetime` (`bbsdef:singular_ads_spacetime_manifold`, κ = −1) |
| « it is sufficient to prove it for $P$ » | ✓ functoriality `isIso_fuchsKStructure_prod` then the model chart |
| `t ∈ (−π/2, π/2)` | ✓ the time `s ∈ ℝ`, `t = arctan (sinh s)` (DEC-288 (b)) |

## SCOPE (disclosed)

* **Local, not global.** The printed map of `P × (−π/2, π/2)` onto an open domain of `𝒫_θ`
  (l.2833–2837) is proved locally: about each `(s₀, apex)` through the window of the line static
  chart (`Susp.ball ε`), which is all the local statement uses. One global map is not built.
* **Not here.** The levels « orthogonal to the singular locus » (DEC-288 (c);
  T-bbs-s7-fuchsian-levels), the Causality of record (T-bbs-s7-fuchsian-causality), the metric
  `h` (l.2819–2820; the κ-layer carries no metric, DEC-262 (b); `h` as the pull-back of the metric of
  `AdS₃` by the normal evolution at the points of `S_n` is `GX.adsInner_printedEvolDeriv`, in
  `GX.Lorentz.FuchsianPrinted`).
* The cone angle of a cone point of `S` is not part of `UnorientedHypConeStructure`; it is shown well defined
  here (`coneAngle_unique`) through the 3-dimensional invariant, not by a 2-dimensional argument.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports `GX.Lorentz.FuchsianStructure` and `GX.BBS.EllipticAngle`
(DEC-33).
-/

noncomputable section

open Set Filter Topology Real NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The Fuchsian chart keeps the direction -/

theorem fuchsRad_eq_zero_iff (s : ℝ) {r : ℝ} : fuchsRad s r = 0 ↔ r = 0 := by
  rw [fuchsRad, arctan_eq_zero_iff, div_eq_zero_iff, or_iff_left (cosh_pos s).ne', sinh_eq_zero]

theorem fuchsRad_pos (s : ℝ) {r : ℝ} (hr : 0 < r) : 0 < fuchsRad s r := by
  exact arctan_pos.2 (div_pos (sinh_pos_iff.2 hr) (cosh_pos s))

theorem fuchsSpace_eq_apex_iff {α : ℝ} (s : ℝ) (x : HypPlaneCone α) :
    fuchsSpace s x = SphHemiCone.apex ↔ x = HypPlaneCone.apex := by
  rw [← SphHemiCone.rad_eq_zero, rad_fuchsSpace, fuchsRad_eq_zero_iff, HypPlaneCone.rad_eq_zero]

theorem dirOf_fuchsSpace {α : ℝ} (s : ℝ) {x : HypPlaneCone α} (hx : 0 < HypPlaneCone.rad x) :
    SphHemiCone.dirOf (fuchsSpace s x) = HypPlaneCone.dirOf x := by
  obtain ⟨p, rfl⟩ := HypPlaneCone.mk_surjective x
  rw [HypPlaneCone.rad_mk] at hx
  rw [fuchsSpace_mk, SphHemiCone.dirOf_mk (fuchsRad_pos s hx), HypPlaneCone.dirOf_mk hx]
  rfl

/-- **The Fuchsian chart commutes with the sector maps**: `sphSector ∘ Ψ_s = Ψ_s ∘ hypSector` off
the apex. -/
theorem sectorMap_fuchsSpace {α β : ℝ} [Fact (0 < α)] (φ₀ s : ℝ) {x : HypPlaneCone α}
    (hx : 0 < HypPlaneCone.rad x) :
    SphHemiCone.sectorMap α β φ₀ (fuchsSpace s x) =
      fuchsSpace s (HypPlaneCone.sectorMap α β φ₀ x) := by
  unfold SphHemiCone.sectorMap HypPlaneCone.sectorMap
  rw [fuchsSpace_mk, dirOf_fuchsSpace s hx]
  congr 1
  exact SphHemiConePoint.ext (rad_fuchsSpace s x) rfl

/-! ## 2. The model: `M(HypPlaneCone θ)` near `(s₀, apex)` is an open set of `e(𝔢(L))` -/

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable {Δ : C.DevData}

namespace PushAngle

variable (A : Δ.PushAngle) {ε : ℝ≥0}
  (h : Topology.IsQuotientMap (A.lineCylMap ε)) (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) (s₀ : ℝ)

/-- **The chart of a cone line**, `Φ := Ψ_θ ≫ T_{−τ₀} ≫ (lineStaticChart)⁻¹`, `τ₀ = arctan (sinh s₀)`:
the Fuchsian chart into `ℝ × H_θ`, the time translation bringing `(τ₀, apex)` to `(0, apex)`, and
the inverse of the static chart of the line of `e(𝔢(L))` (`θ = C.coneAngle`). -/
def fuchsLineChart :
    OpenPartialHomeomorph (ℝ × HypPlaneCone C.coneAngle) (Susp (BiSusp L)) :=
  ((fuchsChart C.coneAngle).trans
    (staticShift (X := SphHemiCone C.coneAngle) (-arctan (sinh s₀))).toOpenPartialHomeomorph).trans
    (A.lineStaticChart h hT).symm

theorem fuchsLineChart_apply (p : ℝ × HypPlaneCone C.coneAngle) :
    A.fuchsLineChart h hT s₀ p =
      A.staticInv ((fuchsMap C.coneAngle p).1 + -arctan (sinh s₀), (fuchsMap C.coneAngle p).2) :=
  rfl

theorem mem_fuchsLineChart_source {p : ℝ × HypPlaneCone C.coneAngle} :
    p ∈ (A.fuchsLineChart h hT s₀).source ↔
      ((fuchsMap C.coneAngle p).1 + -arctan (sinh s₀), (fuchsMap C.coneAngle p).2) ∈
        A.staticWin ε := by
  simp only [fuchsLineChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    lineStaticChart_target, fuchsChart_source, Homeomorph.toOpenPartialHomeomorph_source,
    OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply]
  simp only [preimage_univ, univ_inter, mem_preimage, Function.comp_apply, fuchsChart_apply,
    staticShift_apply]

/-- Read back in the static chart, the chart of a cone line is the shifted Fuchsian chart. -/
theorem lineStaticChart_fuchsLineChart {p : ℝ × HypPlaneCone C.coneAngle}
    (hp : p ∈ (A.fuchsLineChart h hT s₀).source) :
    A.fuchsLineChart h hT s₀ p ∈ (Susp.ball ε : Set (Susp (BiSusp L))) ∧
      A.lineStaticChart h hT (A.fuchsLineChart h hT s₀ p) =
        ((fuchsMap C.coneAngle p).1 + -arctan (sinh s₀), (fuchsMap C.coneAngle p).2) := by
  have hp' := (A.mem_fuchsLineChart_source h hT s₀).1 hp
  exact ⟨(A.lineStaticChart h hT).map_target hp', (A.lineStaticChart h hT).right_inv hp'⟩

/-- **The cone line point `(s₀, apex)` is in the source**, and goes to the singular line. -/
theorem apex_mem_fuchsLineChart_source (hε : 0 < ε) :
    (s₀, HypPlaneCone.apex) ∈ (A.fuchsLineChart h hT s₀).source := by
  rw [mem_fuchsLineChart_source, fuchsMap_apex, add_neg_cancel]
  haveI := C.nonempty
  have hO : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    show (singLine L 0).r = 0
    simp [singLine]
  have hOb : singLine L 0 ∈ (Susp.ball ε : Set (Susp (BiSusp L))) := Susp.O_subset_ball hε hO
  rw [← A.lineStaticHomeo_of_mem_O h hT ⟨singLine L 0, hOb⟩ hO]
  exact (A.lineStaticHomeo h hT ⟨singLine L 0, hOb⟩).2

/-- The singular sets match: a point of the source goes to the singular line of `e(𝔢(L))` iff it
lies on the apex line. -/
theorem fuchsLineChart_mem_sing_iff (κ : ℝ) {p : ℝ × HypPlaneCone C.coneAngle}
    (hp : p ∈ (A.fuchsLineChart h hT s₀).source) :
    A.fuchsLineChart h hT s₀ p ∈ (Δ.liftedSusp.kSuspStructure κ).sing ↔
      p.2 = HypPlaneCone.apex := by
  obtain ⟨hb, he⟩ := A.lineStaticChart_fuchsLineChart h hT s₀ hp
  have key := A.lineStaticHomeo_snd_eq_apex_iff h hT κ ⟨_, hb⟩
  rw [← A.lineStaticChart_apply h hT hb, he] at key
  rw [← key]
  exact fuchsSpace_eq_apex_iff p.1 p.2

variable [Fact (0 < C.coneAngle)]

/-- **Read in `AdS₃`, the sector chart of the line after `Φ` is a time rotation of the normal
evolution**: `π (R (Φ (s, x))) = kRot(−τ₀) F(s, x(sectorMap x))` off the apex. -/
theorem adsCover_regChart_fuchsLineChart (φ₀ δ : ℝ) (hδα : δ ≤ C.coneAngle / 4)
    (hδ2 : δ ≤ 2 * π / 4) {p : ℝ × HypPlaneCone C.coneAngle}
    (hp : p ∈ (A.fuchsLineChart h hT s₀).source) (hr : 0 < HypPlaneCone.rad p.2) :
    adsCover (A.regChart h hT φ₀ δ hδα hδ2 (A.fuchsLineChart h hT s₀ p)) =
      kRotElt (d := 2) (-arctan (sinh s₀)) •
        normalEvol (p.1, hypPlaneEmb (HypPlaneCone.sectorMap C.coneAngle (2 * π) φ₀ p.2)) := by
  obtain ⟨-, he⟩ := A.lineStaticChart_fuchsLineChart h hT s₀ hp
  set u := HypPlaneCone.sectorMap C.coneAngle (2 * π) φ₀ p.2 with hu_def
  have hu : HypPlaneCone.rad u = HypPlaneCone.rad p.2 := HypPlaneCone.rad_sectorMap _ _
  have hsec : SphHemiCone.sectorMap C.coneAngle (2 * π) φ₀ (fuchsMap C.coneAngle p).2 =
      fuchsSpace p.1 u := sectorMap_fuchsSpace φ₀ p.1 hr
  have hR : A.regChart h hT φ₀ δ hδα hδ2 (A.fuchsLineChart h hT s₀ p) =
      adsRotLift (-arctan (sinh s₀)) (fuchsAdSChart (p.1, u)) := by
    have e1 : A.regChart h hT φ₀ δ hδα hδ2 (A.fuchsLineChart h hT s₀ p) =
        adsStaticHomeo.symm ((A.lineStaticChart h hT (A.fuchsLineChart h hT s₀ p)).1,
          sphHemiConeTwoPiIso (SphHemiCone.sectorMap C.coneAngle (2 * π) φ₀
            (A.lineStaticChart h hT (A.fuchsLineChart h hT s₀ p)).2)) := rfl
    rw [e1, he, hsec, fuchsAdSChart_apply]
    simp only [adsRotLift, adsStaticHomeo_symm_apply, AdSCover.angle_mk, AdSCover.space_mk]
    congr 1
    show fuchsTime p.1 (HypPlaneCone.rad p.2) + _ = fuchsTime p.1 (HypPlaneCone.rad u) + _
    rw [hu]
  apply Subtype.ext
  rw [hR, adsCover_adsRotLift, adsCover_fuchsAdSChart]
  rfl

/-- **The cone line of the model is a singular line of `e(𝔢(L))`**: the chart `Φ` is an
isomorphism of singular κ = −1 structures from `M(HypPlaneCone θ)` onto an open set of `e(𝔢(L))`. -/
theorem isIso_fuchsLineChart :
    (fuchsKStructure (hypConeStructure C.coneAngle)).IsIso (Δ.liftedSusp.kSuspStructure (-1))
      (A.fuchsLineChart h hT s₀) := by
  set Φ := A.fuchsLineChart h hT s₀ with hΦ
  refine ⟨fun x hx => ?_, fun x hx hxs E hE hxE e' he' hxe' => ?_⟩
  · rw [A.fuchsLineChart_mem_sing_iff h hT s₀ (-1) hx, fuchsKStructure_sing, hypConeStructure_sing]
    simp only [mem_prod, mem_univ, true_and, mem_singleton_iff]
  obtain ⟨e, ⟨φ₀, δ, h1, h2, rfl⟩, rfl⟩ := hE
  have hα : 0 < C.coneAngle := Fact.out
  have hxa : x.2 ≠ HypPlaneCone.apex := fun hxa => hxs (by
    rw [fuchsKStructure_sing, hypConeStructure_sing]; exact ⟨trivial, hxa⟩)
  have hr : 0 < HypPlaneCone.rad x.2 :=
    lt_of_le_of_ne (HypPlaneCone.rad_nonneg _) (fun h0 => hxa (HypPlaneCone.rad_eq_zero.1 h0.symm))
  -- the sector of `x` in both cones
  set δ₁ : ℝ := min (C.coneAngle / 4) (π / 2) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδ₁α : δ₁ ≤ C.coneAngle / 4 := min_le_left _ _
  have hδ₁π : δ₁ ≤ π / 2 := min_le_right _ _
  have hδ₁2 : δ₁ ≤ 2 * π / 4 := by linarith
  set φ₁ : ℝ := angRep C.coneAngle (HypPlaneCone.dirOf x.2) with hφ₁
  set R := A.regChart h hT φ₁ δ₁ hδ₁α hδ₁2 with hRdef
  have hxsec : x.2 ∈ HypPlaneCone.sector C.coneAngle φ₁ δ₁ := HypPlaneCone.mem_sector_self hr hδ₁0
  obtain ⟨hb, he⟩ := A.lineStaticChart_fuchsLineChart h hT s₀ hx
  have hΦR : Φ x ∈ R.source := by
    refine (A.mem_regChart_source h hT φ₁ δ₁ hδ₁α hδ₁2).2 ⟨hb, ?_⟩
    rw [he]
    refine ⟨?_, ?_⟩
    · show 0 < SphHemiCone.rad (fuchsSpace x.1 x.2)
      rw [rad_fuchsSpace]; exact fuchsRad_pos _ hr
    · show ‖SphHemiCone.dirOf (fuchsSpace x.1 x.2) - (φ₁ : AddCircle C.coneAngle)‖ < δ₁
      rw [dirOf_fuchsSpace _ hr]; exact hxsec.2
  have hΦs : Φ x ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun hs =>
    hxa ((A.fuchsLineChart_mem_sing_iff h hT s₀ (-1) hx).1 hs)
  -- `R` against `e'` and a chart of `ũAdS₃`
  obtain ⟨g₁, hg₁⟩ := (A.isIso_regChart h hT φ₁ δ₁ hδ₁α hδ₁2).2 (Φ x) hΦR hΦs e' he' hxe'
    (chartAt (kModel (-1) 2) (R (Φ x)))
    (StructureGroupoid.chart_mem_maximalAtlas _ _) (mem_chart_source _ _)
  have hpb : chartAt (kModel (-1) 2) (R (Φ x)) ∈
      gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact StructureGroupoid.chart_mem_maximalAtlas _ _
  obtain ⟨g₂, hg₂⟩ := hpb _ (mem_chart_source _ _)
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] at hg₂
  -- the change of sector charts of the hyperbolic cone
  obtain ⟨g₃, hg₃⟩ := eventually_smul_eq_of_mem_gxGroupoid
    ((hypConeStructure C.coneAngle).compatible _ ⟨φ₀, δ, h1, h2, rfl⟩ _
      ⟨φ₁, δ₁, hδ₁α, hδ₁π, rfl⟩) (by rw [HypPlaneCone.hypSectorChart_source]; exact
        (by rw [fuchsKChart_source, HypPlaneCone.hypSectorChart_source] at hxE; exact hxE.2))
    (by rw [HypPlaneCone.hypSectorChart_source]; exact hxsec)
  refine ⟨g₁⁻¹ * g₂⁻¹ * kRotElt (-arctan (sinh s₀)) * hypGnToK g₃, ?_⟩
  have hcΦ : ContinuousAt Φ x := Φ.continuousAt hx
  have hcRΦ : ContinuousAt (fun y => R (Φ y)) x := (R.continuousAt hΦR).comp hcΦ
  filter_upwards [Φ.open_source.mem_nhds hx, hcΦ.eventually hg₁, hcRΦ.eventually hg₂,
    (continuous_snd.tendsto x).eventually hg₃,
    (HypPlaneCone.continuous_rad.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hr)]
    with y hy h1y h2y h3y h4y
  have hk := A.adsCover_regChart_fuchsLineChart h hT s₀ φ₁ δ₁ hδ₁α hδ₁2 hy h4y
  simp only [Function.comp_apply] at h4y
  rw [mul_smul, mul_smul, mul_smul, eq_inv_smul_iff, ← h1y, eq_inv_smul_iff, ← h2y, hk,
    fuchsKChart_apply]
  congr 1
  rw [← normalEvol_smul, ← h3y]
  rfl

end PushAngle

end GammaLinkCircle.DevData

/-! ## 3. Sheet charts of `S_n` (the chart cover of a surface; T2 from the subtype) -/

/-- **The inverse of a sheet chart lands in `S_n`**: `(σ √(1 + |y|²), 0, y) ∈ S_n` for `σ = ±1`. -/
theorem hypSnSheetPt_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : EuclideanSpace ℝ (Fin 2)) :
    ((σ * √(1 + ‖y‖ ^ 2), ((0 : ℝ), y)) : KAmb 2) ∈ hypSnSet := by
  refine mem_hypSnSet_iff.2 ⟨rfl, ?_⟩
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  show (σ * √(1 + ‖y‖ ^ 2)) ^ 2 - ‖y‖ ^ 2 = 1
  rw [mul_pow, hσ2, one_mul, Real.sq_sqrt (by positivity)]
  ring

/-- **A sheet chart of `S_n`**: the sheet `{σ x₀ > 0}` (`σ = ±1`) projected on its space
coordinate `y ∈ ℝ²`, with inverse `y ↦ (σ √(1 + |y|²), 0, y)`. -/
def hypSnSheetChart (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    OpenPartialHomeomorph HypSn (EuclideanSpace ℝ (Fin 2)) where
  toFun z := (z : KAmb 2).2.2
  invFun y := ⟨(σ * √(1 + ‖y‖ ^ 2), ((0 : ℝ), y)), hypSnSheetPt_mem hσ y⟩
  source := {z | 0 < σ * (z : KAmb 2).1}
  target := univ
  map_source' _ _ := trivial
  map_target' y _ := by
    show 0 < σ * (σ * √(1 + ‖y‖ ^ 2))
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [← mul_assoc, hσ2, one_mul]
    exact Real.sqrt_pos.2 (by positivity)
  left_inv' z hz := by
    have hz' : 0 < σ * (z : KAmb 2).1 := hz
    obtain ⟨h0, h1⟩ := mem_hypSnSet_iff.1 z.2
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have habs : σ * (z : KAmb 2).1 = |(z : KAmb 2).1| := by
      rcases hσ with rfl | rfl
      · rw [one_mul] at hz' ⊢; exact (abs_of_pos hz').symm
      · rw [neg_one_mul] at hz' ⊢
        exact (abs_of_neg (by linarith)).symm
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext h0.symm rfl)
    show σ * √(1 + ‖(z : KAmb 2).2.2‖ ^ 2) = (z : KAmb 2).1
    rw [show 1 + ‖(z : KAmb 2).2.2‖ ^ 2 = (z : KAmb 2).1 ^ 2 by linarith, sqrt_sq_eq_abs,
      ← habs, ← mul_assoc, hσ2, one_mul]
  right_inv' _ _ := rfl
  open_source := isOpen_lt continuous_const
    (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
  open_target := isOpen_univ
  continuousOn_toFun :=
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (continuous_const.mul (continuous_const.add (continuous_norm.pow 2)).sqrt).prodMk
      (continuous_const.prodMk continuous_id)

theorem hypSn_exists_chart (z : HypSn) :
    ∃ e : OpenPartialHomeomorph HypSn (EuclideanSpace ℝ (Fin 2)), z ∈ e.source := by
  have h1 := (mem_hypSnSet_iff.1 z.2).2
  have hne : (z : KAmb 2).1 ≠ 0 := fun h0 => by
    rw [h0] at h1; nlinarith [sq_nonneg ‖(z : KAmb 2).2.2‖]
  rcases hne.lt_or_gt with hn | hp
  · exact ⟨hypSnSheetChart (-1) (Or.inr rfl), show 0 < -1 * (z : KAmb 2).1 by linarith⟩
  · exact ⟨hypSnSheetChart 1 (Or.inl rfl), show 0 < 1 * (z : KAmb 2).1 by linarith⟩

/-- `ℝ × ℝ² ≃ₜ ℝ³`. -/
def realProdPlaneHomeo : ℝ × EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  have hr : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Module.finrank_prod]
  (ContinuousLinearEquiv.ofFinrankEq hr).toHomeomorph

/-! ## 4. Every `M(S)` is a singular AdS spacetime and a particle structure of the cone angles of `S` -/

namespace UnorientedHypConeStructure

variable {S : Type*} [TopologicalSpace S] (A : UnorientedHypConeStructure S)

/-- **The open reading of a cone line**: at a cone point `p` of angle `α` (any cone chart `φ`), for
every time `s`, `(s, p)` has a neighbourhood isomorphic to an open set of `e(𝔢(L))` for a
time-like circle `L` of cone angle `α`. -/
theorem exists_isIso_line {p : S} {α : ℝ} [Fact (0 < α)] {φ : OpenPartialHomeomorph S (HypPlaneCone α)}
    (hpφ : p ∈ φ.source) (hφp : φ p = HypPlaneCone.apex)
    (hiso : A.toSingularChartStructure.IsIso (hypConeStructure α) φ) (s : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (Φ : OpenPartialHomeomorph (ℝ × S) (Susp (BiSusp L))),
      C.coneAngle = α ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧ (s, p) ∈ Φ.source ∧
        A.fuchsK.IsIso (Δ.liftedSusp.kSuspStructure (-1)) Φ := by
  obtain ⟨L, _, C, hpt, hca, -⟩ := exists_elliptic_coneAngle minkQ_pole_neg (Fact.out : 0 < α)
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 := hpt ▸ minkQ_pole_neg
  obtain ⟨P⟩ := Δ.nonempty_pushAngle hp
  obtain ⟨ε₀, hε₀, hgood⟩ := P.exists_lineStatic_radius
  obtain ⟨h, hT⟩ := hgood ε₀ le_rfl
  subst hca
  refine ⟨L, inferInstance, C, Δ,
    ((OpenPartialHomeomorph.refl ℝ).prod φ).trans (P.fuchsLineChart h hT s), rfl, hp, ?_,
    (isIso_fuchsKStructure_prod hiso).trans (P.isIso_fuchsLineChart h hT s)⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source]
  refine ⟨⟨trivial, hpφ⟩, ?_⟩
  show (s, φ p) ∈ (P.fuchsLineChart h hT s).source
  rw [hφp]
  exact P.apex_mem_fuchsLineChart_source h hT s hε₀

/-- **The vertex reading of a cone line, with the cone angle of the cone chart.** -/
theorem exists_isSingLinePointVia {p : S} {α : ℝ} [Fact (0 < α)]
    {φ : OpenPartialHomeomorph S (HypPlaneCone α)}
    (hpφ : p ∈ φ.source) (hφp : φ p = HypPlaneCone.apex)
    (hiso : A.toSingularChartStructure.IsIso (hypConeStructure α) φ) (s : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = α ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧
        A.fuchsK.IsSingLinePointVia (s, p) Δ := by
  obtain ⟨L, _, C, Δ, Φ, hca, hp, hx, hiso'⟩ := A.exists_isIso_line hpφ hφp hiso s
  haveI : Nonempty L := C.nonempty
  have hpS : p ∈ A.sing := (hiso.1 p hpφ).1 (by rw [hφp]; rfl)
  have hφx : Φ (s, p) ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := (hiso'.1 _ hx).2 ⟨trivial, hpS⟩
  rw [Δ.kSuspStructure_sing_eq (-1)] at hφx
  obtain ⟨t, ht⟩ := hφx
  obtain ⟨hsrc, hO, hiso''⟩ := Δ.centrePH_spec (-1) t
  refine ⟨L, inferInstance, C, Δ, hca, hp, Φ.trans (Δ.centrePH (-1) t), ?_, ?_, hiso'.trans hiso''⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, by rw [mem_preimage, ← ht]; exact hsrc⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← ht]
    exact hO

/-- **`M(S)` has time-like lines.** -/
theorem fuchsK_hasTimelikeLines : A.fuchsK.HasTimelikeLines := by
  rintro ⟨s, p⟩ hx
  obtain ⟨α, hα, φ, hpφ, hφp, hiso⟩ := A.cone p hx.2
  obtain ⟨L, _, C, Δ, Φ, -, hp, hxΦ, hiso'⟩ := A.exists_isIso_line hpφ hφp hiso s
  exact ⟨L, inferInstance, C, Δ, Φ, hxΦ, hiso', hp⟩

/-- **`M(S)` is a particle structure** (every singular point read at the vertex of a time-like
`e(𝔢(L))`). -/
theorem fuchsK_isParticleStructure : A.fuchsK.IsParticleStructure :=
  SingularChartStructure.isParticleStructure_iff_hasTimelikeLines.2 A.fuchsK_hasTimelikeLines

/-- **The cone angle of the line `ℝ × {p}` is the cone angle of `p`**: every vertex reading of a
point `(s, p)` of a cone line, `p` of cone angle `α` in some cone chart, is time-like of cone angle
`α` (the printed « The corresponding cone angle is $\theta$ »). -/
theorem fuchsK_coneAngle {p : S} {α : ℝ} [Fact (0 < α)] {φ : OpenPartialHomeomorph S (HypPlaneCone α)}
    (hpφ : p ∈ φ.source) (hφp : φ p = HypPlaneCone.apex)
    (hiso : A.toSingularChartStructure.IsIso (hypConeStructure α) φ) (s : ℝ) {L' : Type}
    [TopologicalSpace L'] {C' : GammaLinkCircle L'} {Δ' : C'.DevData}
    (h' : A.fuchsK.IsSingLinePointVia (s, p) Δ') :
    Causal.Flat.minkQ ((C'.pt : HS 2) : 𝕄) < 0 ∧ C'.coneAngle = α := by
  obtain ⟨L, _, C, Δ, hca, hp, hv⟩ := A.exists_isSingLinePointVia hpφ hφp hiso s
  obtain ⟨e, hq⟩ := h'.coneAngle_eq_of_timelike hv hp
  exact ⟨hq, e.trans hca⟩

/-- **The cone angle of a cone point is well defined**: two cone charts at `p` have the same
angle. -/
theorem coneAngle_unique {p : S} {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    {φ : OpenPartialHomeomorph S (HypPlaneCone α)} {ψ : OpenPartialHomeomorph S (HypPlaneCone β)}
    (hpφ : p ∈ φ.source) (hφp : φ p = HypPlaneCone.apex)
    (hφ : A.toSingularChartStructure.IsIso (hypConeStructure α) φ)
    (hpψ : p ∈ ψ.source) (hψp : ψ p = HypPlaneCone.apex)
    (hψ : A.toSingularChartStructure.IsIso (hypConeStructure β) ψ) : α = β := by
  obtain ⟨L, _, C, Δ, hca, -, hv⟩ := A.exists_isSingLinePointVia hpφ hφp hφ 0
  exact hca.symm.trans (A.fuchsK_coneAngle hpψ hψp hψ 0 hv).2

/-- **`M(S)` is massive iff every cone angle of `S` is `< 2π`.** -/
theorem fuchsK_isMassiveParticleStructure_iff :
    A.fuchsK.IsMassiveParticleStructure ↔
      ∀ p ∈ A.sing, ∀ (α : ℝ) (_ : Fact (0 < α)) (φ : OpenPartialHomeomorph S (HypPlaneCone α)),
        p ∈ φ.source → φ p = HypPlaneCone.apex →
          A.toSingularChartStructure.IsIso (hypConeStructure α) φ → α < 2 * π := by
  constructor
  · intro hM p hp α _ φ hpφ hφp hiso
    obtain ⟨L, _, C, Δ, hv, -, hlt⟩ := hM (0, p) ⟨trivial, hp⟩
    rw [← (A.fuchsK_coneAngle hpφ hφp hiso 0 hv).2]
    exact hlt
  · rintro hall ⟨s, p⟩ hx
    obtain ⟨α, hα, φ, hpφ, hφp, hiso⟩ := A.cone p hx.2
    obtain ⟨L, _, C, Δ, hca, hp, hv⟩ := A.exists_isSingLinePointVia hpφ hφp hiso s
    exact ⟨L, inferInstance, C, Δ, hv, hp, hca ▸ hall p hx.2 α hα φ hpφ hφp hiso⟩

/-- **`M(S)` is a singular AdS spacetime** (`bbsdef:singular_ads_spacetime_manifold`) for a
Hausdorff `S`. -/
theorem isSingularAdSSpacetime_fuchsK [T2Space S] : IsSingularAdSSpacetime (ℝ × S) A.fuchsK := by
  refine ⟨⟨inferInstance, fun x => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨s, w⟩ := x
    by_cases hw : w ∈ A.sing
    · obtain ⟨α, hα, φ, hpφ, hφp, hiso⟩ := A.cone w hw
      obtain ⟨L, _, C, Δ, Φ, -, -, hxΦ, -⟩ := A.exists_isIso_line hpφ hφp hiso s
      obtain ⟨c, hc⟩ := (Δ.isSingularKSpacetime (-1)).1.exists_chart (Φ (s, w))
      exact ⟨Φ.trans c, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxΦ, hc⟩⟩
    · obtain ⟨e, -, hwe⟩ := A.toSingularChartStructure.exists_chart hw
      obtain ⟨c, hc⟩ := hypSn_exists_chart (e w)
      refine ⟨((OpenPartialHomeomorph.refl ℝ).prod (e.trans c)).trans
        realProdPlaneHomeo.toOpenPartialHomeomorph, ?_⟩
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
        OpenPartialHomeomorph.trans_source]
      exact ⟨⟨trivial, hwe, hc⟩, trivial⟩
  · obtain ⟨s, p⟩ := x
    obtain ⟨α, hα, φ, hpφ, hφp, hiso⟩ := A.cone p hx.2
    obtain ⟨L, _, C, Δ, Φ, -, -, hxΦ, hiso'⟩ := A.exists_isIso_line hpφ hφp hiso s
    exact ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, Φ, hxΦ, hiso'⟩

/-- **Hausdorff is necessary**: `M(S)` is a singular AdS spacetime iff `S` is Hausdorff. -/
theorem isSingularAdSSpacetime_fuchsK_iff : IsSingularAdSSpacetime (ℝ × S) A.fuchsK ↔ T2Space S := by
  refine ⟨fun hM => ?_, fun _ => A.isSingularAdSSpacetime_fuchsK⟩
  haveI := hM.1.t2Space
  exact (isEmbedding_prodMkRight (0 : ℝ)).t2Space

end UnorientedHypConeStructure

/-! ## 5. Instances -/

/-- **The model `M(HypPlaneCone θ)`, every `θ > 0`**: a singular AdS spacetime and a particle
structure, singular along the apex line, every vertex reading of which has cone angle `θ`; massive
iff `θ < 2π`. -/
theorem fuchsK_selfConeStructure_particle (θ : ℝ) [Fact (0 < θ)] :
    IsSingularAdSSpacetime (ℝ × HypPlaneCone θ) (HypPlaneCone.selfConeStructure θ).fuchsK ∧
      (HypPlaneCone.selfConeStructure θ).fuchsK.IsParticleStructure ∧
      (HypPlaneCone.selfConeStructure θ).fuchsK.sing = univ ×ˢ {HypPlaneCone.apex} ∧
      (∀ x ∈ (HypPlaneCone.selfConeStructure θ).fuchsK.sing, ∀ (L : Type) [TopologicalSpace L]
        (C : GammaLinkCircle L) (Δ : C.DevData),
        (HypPlaneCone.selfConeStructure θ).fuchsK.IsSingLinePointVia x Δ →
          Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧ C.coneAngle = θ) ∧
      ((HypPlaneCone.selfConeStructure θ).fuchsK.IsMassiveParticleStructure ↔ θ < 2 * π) := by
  set B := HypPlaneCone.selfConeStructure θ with hB
  have hrefl : B.toSingularChartStructure.IsIso (hypConeStructure θ)
      (OpenPartialHomeomorph.refl (HypPlaneCone θ)) := (hypConeStructure θ).isIso_refl
  have hall : ∀ x ∈ B.fuchsK.sing, ∀ (L : Type) [TopologicalSpace L]
      (C : GammaLinkCircle L) (Δ : C.DevData), B.fuchsK.IsSingLinePointVia x Δ →
        Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧ C.coneAngle = θ := by
    rintro ⟨s, p⟩ hx L _ C Δ hv
    have hp : p = HypPlaneCone.apex := hx.2
    subst hp
    exact B.fuchsK_coneAngle (φ := OpenPartialHomeomorph.refl _) (mem_univ _) rfl hrefl s hv
  refine ⟨B.isSingularAdSSpacetime_fuchsK, B.fuchsK_isParticleStructure, rfl, hall, ?_⟩
  rw [B.fuchsK_isMassiveParticleStructure_iff]
  constructor
  · intro hM
    exact hM HypPlaneCone.apex rfl θ inferInstance (OpenPartialHomeomorph.refl _) (mem_univ _) rfl
      hrefl
  · intro hθ p hp α _ φ hpφ hφp hiso
    have hp' : p = HypPlaneCone.apex := hp
    subst hp'
    rw [← B.coneAngle_unique (φ := OpenPartialHomeomorph.refl _) (mem_univ _) rfl hrefl hpφ hφp hiso]
    exact hθ

/-- **Instance of the hypotheses of the model chart**, every `θ > 0`, every time `s₀`: a time-like
circle of cone angle `θ` with developing and angle data, a radius `ε > 0` with the quotient clause
and `|T| < 1`; the chart of the cone line is then an isomorphism with `(s₀, apex)` in its source,
sent to the singular line. -/
theorem exists_isIso_fuchsLineChart (θ : ℝ) (hθ : 0 < θ) (s₀ : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (A : Δ.PushAngle) (_ : Fact (0 < C.coneAngle)), C.coneAngle = θ ∧
      Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧ ∃ ε : ℝ≥0, 0 < ε ∧
        ∃ (h : Topology.IsQuotientMap (A.lineCylMap ε)) (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1),
          (s₀, HypPlaneCone.apex) ∈ (A.fuchsLineChart h hT s₀).source ∧
          A.fuchsLineChart h hT s₀ (s₀, HypPlaneCone.apex) ∈
            (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
          (fuchsKStructure (hypConeStructure C.coneAngle)).IsIso
            (Δ.liftedSusp.kSuspStructure (-1)) (A.fuchsLineChart h hT s₀) := by
  obtain ⟨L, _, C, hpt, hca, -⟩ := exists_elliptic_coneAngle minkQ_pole_neg hθ
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 := hpt ▸ minkQ_pole_neg
  obtain ⟨P⟩ := Δ.nonempty_pushAngle hp
  haveI : Fact (0 < C.coneAngle) := ⟨hca ▸ hθ⟩
  obtain ⟨ε₀, hε₀, hgood⟩ := P.exists_lineStatic_radius
  obtain ⟨h, hT⟩ := hgood ε₀ le_rfl
  have hsrc := P.apex_mem_fuchsLineChart_source h hT s₀ hε₀
  exact ⟨L, inferInstance, C, Δ, P, inferInstance, hca, hp, ε₀, hε₀, h, hT, hsrc,
    (P.fuchsLineChart_mem_sing_iff h hT s₀ (-1) hsrc).2 rfl, P.isIso_fuchsLineChart h hT s₀⟩

/-- `M(S_n)` of the unoriented `S_n` (both sheets, the identity chart), no cone point:
`AdS₃ ∩ {|P_t| < 1}`, a singular AdS spacetime and (vacuously) a particle structure. -/
theorem fuchsK_hypSn_particle :
    IsSingularAdSSpacetime (ℝ × HypSn) hypSnConeStructure.fuchsK ∧
      hypSnConeStructure.fuchsK.IsParticleStructure := by
  exact ⟨hypSnConeStructure.isSingularAdSSpacetime_fuchsK,
    hypSnConeStructure.fuchsK_isParticleStructure⟩

/-- `M(S_n)` of record (`GX.hypSnUpperStructure`), no cone point: a singular AdS spacetime and
(vacuously) a particle structure. -/
theorem fuchsK_hypSnUpper_particle :
    IsSingularAdSSpacetime (ℝ × HypSn) hypSnUpperStructure.fuchsK ∧
      hypSnUpperStructure.fuchsK.IsParticleStructure :=
  ⟨hypSnUpperStructure.isSingularAdSSpacetime_fuchsK,
    hypSnUpperStructure.fuchsK_isParticleStructure⟩

/-- `M(upper plane)` (`GX.hypPlaneUpperStructure`, of record), no cone point: a singular AdS
spacetime and (vacuously) a particle structure. -/
theorem fuchsK_hypPlaneUpper_particle :
    IsSingularAdSSpacetime (ℝ × HypPlaneCone (2 * π)) hypPlaneUpperStructure.fuchsK ∧
      hypPlaneUpperStructure.fuchsK.IsParticleStructure :=
  ⟨hypPlaneUpperStructure.isSingularAdSSpacetime_fuchsK,
    hypPlaneUpperStructure.fuchsK_isParticleStructure⟩

end GX
