import GX.Lorentz.FuchsianChart
import GX.Lorentz.LineStaticCausal
import GX.BBS.SingularAdS

/-!
# BBS § 7.1, the hyperbolic cone surface of record: a singular `(G_n, S_n)`-structure, `S_n = n^⊥ ∩ AdS₃` and `G_n` the stabiliser of `n` in `G₋₁`, whose singular points have cone charts onto the model cone `HypPlaneCone α` and whose charts land in the upper sheet of `S_n`, with a compatible metric

Target `T-bbs-s7-cone-surface` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N45 § 1, N44 § 3; DEC-213, DEC-214, DEC-288 (a)). No ledger label of
`colI_v1.tex` is certified here and nothing is marked: this is the surface layer of
`bbslem:spacetime_particle_corresponding_singular` (l.2791–2820), under the reading of record
DEC-288 (a) (« S is any complete hyperbolic cone surface with any discrete set of cone points »).
Refactored by target `T-bbs-s7-cone-upper` (N46 § 3, DEC-290: « the hyperbolic cone surfaces of
record are time-oriented: their charts land in the upper sheet hypUpper = {x₀ > 0} »): the
unoriented layer `GX.UnorientedHypConeStructure` and the field `upper` of the definition of record.
**0 `sorry`**, standard axioms only.

> Let $S$ be a hyperbolic surface with one cone point $p$ of angle $\theta$. Denote by $\mu$ the
> corresponding singular hyperbolic metric on $S$. (`colI_v1.tex` l.2791–2794)
>
> A hyperbolic cone structure on `S` … has `toStr : SingularChartStructure G_n S_n S`; `cone : ∀ p
> ∈ toStr.sing, ∃ α > 0, ∃ φ : OpenPartialHomeomorph S (HypPlaneCone α), p ∈ φ.source ∧ φ p = apex
> ∧ toStr.IsIso (hypConeStructure α) φ`. (N45 § 1, **[r]**)

## Main declarations

* **(a) The model** `GX.hypSnSet = {x ∈ kModel (−1) 2 | kPolar (−1) x n = 0}` (`n = GX.adsNormalVec`,
  both sheets; `GX.mem_hypSnSet_iff`: `t = 0`, `x₀² − ‖y‖² = 1`), the space `GX.HypSn`; the group
  `GX.hypGn = kGroup (−1) 2 ⊓ stab n` acting on it (`GX.instMulActionHypGnHypSn`,
  `GX.instContinuousConstSMulHypGnHypSn`); the distance `GX.hypSnDist x y = arcosh ⟨x, y⟩`.
* **The upper sheet is `HypPlaneCone (2π)`**: `GX.hypPlaneEmb` (`(r, θ) ↦ x(r, θ)`,
  `GX.hypPlanePt`), isometric (`GX.kPolar_hypPlaneEmb`, `GX.hypSnDist_hypPlaneEmb`), injective,
  continuous, with continuous inverse `GX.hypPlaneInv` (`(x₀, 0, y) ↦ (arcosh x₀, arg y)`) on
  `GX.hypUpper = {x₀ > 0}`: the open partial homeomorphism `GX.hypPlaneOPH`.
* **(b) Directions and sectors** of `HypPlaneCone α`: `GX.HypPlaneCone.dirOf` (continuous off the
  apex, `GX.HypPlaneConePoint.continuousAt_θ`), `…sector`, `…sectorMap`, `…dist_sectorMap`,
  `…sectorPH` (the template of `GX.SphHemiCone`), and **the sector charts**
  `GX.HypPlaneCone.hypSectorChart α φ₀ δ` (`δ ≤ min(α/4, π/2)`), `(r, φ₀ + u) ↦ x(r, φ₀ + u)`,
  **isometric onto their image** (`GX.HypPlaneCone.hypSnDist_hypSectorChart`).
* **The rotations** `GX.snRot c ∈ G_n` (`diag(1, 1, R_c)`, `GX.minkSpaceRot_mem_lorentz`), turning
  `x(r, θ)` by `c` (`GX.snRot_smul_hypPlaneEmb`); the changes of sector charts are rotations by
  multiples of `α` (`GX.HypPlaneCone.hypSectorChart_compat`).
* **(c) The model cone** `GX.hypConeStructure α : SingularChartStructure G_n S_n (HypPlaneCone α)`,
  `sing = {apex}` (`GX.hypConeStructure_sing`), atlas `GX.hypConeAtlas α`.
* **(d) The unoriented layer** `GX.UnorientedHypConeStructure S` (a singular `(G_n, S_n)`-structure
  and a cone chart at every singular point, charts in either sheet; non-record); the cone points
  are closed (`GX.UnorientedHypConeStructure.isClosed_sing`) and discrete
  (`GX.UnorientedHypConeStructure.discreteTopology_sing`; a cone chart meets the singular set in its
  centre only, `…source_inter_sing`); the compatible metric `GX.UnorientedHypConeStructure.IsConeMetric`
  (locally the model distance in an atlas chart or in a cone chart); the time orientation
  `GX.UnorientedHypConeStructure.IsUpper` (every atlas chart in the upper sheet).
* **The definition of record** `GX.HypConeStructure S` (DEC-290): an unoriented structure with the
  field `upper` (every atlas chart lands in `GX.hypUpper`); `GX.HypConeStructure.isUpper`. Every
  result on the unoriented layer applies to it by inheritance (`A.IsConeMetric`, `A.sing`, …).
* **(e) Instances** — `GX.HypPlaneCone.selfConeStructure α` (one cone point, the apex, cone chart
  the identity; upper through the sector charts, `GX.hypPlaneEmb_fst_pos`) with its metric
  compatible (`GX.HypPlaneCone.isConeMetric_self`: sector charts off the apex); with no cone point,
  `GX.hypPlaneUpperStructure` (`HypPlaneCone (2π)`, the chart `hypPlaneOPH` onto the upper sheet) and
  `GX.hypSnUpperStructure` (`S_n`, both sheets charted onto the upper one: the identity on
  `GX.hypUpper`, the antipodal map `GX.hypSnNeg` on `GX.hypLower`); `GX.hypSnConeStructure` (`S_n`,
  the identity chart on both sheets) is unoriented only; at `α = π, 2π, 3π`:
  `GX.exists_hypConeStructure_instances`.

## Hypothesis checklist

| the target (N45 § 1) / the paper | here |
|---|---|
| « hyperbolic surface with one cone point of angle θ » (l.2791) | ⚠ weakened (generalised, DEC-288 (a)): any set of cone points, which is then closed and discrete; any angles `α > 0`; no completeness, connectedness or metric in the structure |
| the angle `θ > 0` | ✓ `[Fact (0 < α)]` inside the cone clause; inhabited at every `α > 0` (`selfConeStructure`) |
| the metric `μ` | ✓ a compatible datum `IsConeMetric` for `[MetricSpace S]` (DEC-84 pattern), not a field |
| sector charts with `δ ≤ min(α/4, π/2)`, isometric | ✓ |
| chart changes in `G_n` | ✓ rotations of the space plane, `det = 1`, time orientation kept |
| « $S$ » is modelled on one sheet of $S_n$ (N45 § 1, DEC-290) | ✓ the field `upper` of `HypConeStructure`: every atlas chart lands in `hypUpper`; the unoriented layer keeps both sheets |

## SCOPE (disclosed)

* **(0) Two sheets.** The structures of record chart into the upper sheet only (the field
  `upper`); `GX.UnorientedHypConeStructure` admits both, and `GX.hypSnConeStructure` uses both.
  `hypSnDist = arcosh kPolar` is the hyperbolic distance on each sheet of `S_n`
  only: across the sheets it is not a distance (it vanishes at `(1,0,0)`, `(−1,0,0)`). `HypSn` also
  carries the ambient subtype metric, which is not this distance: a compatible metric is always the
  datum of `IsConeMetric`, never `HypSn`'s ambient one.

* **The distance convention.** N45 and the target write `cosh d = −kPolar`; in the hub's sign
  convention (`kPolar (−1) p q = p₀q₀ − ⟨p_w, q_w⟩_{1,2}`) it is `cosh d = kPolar`
  (`GX.kPolar_hypPlanePt`), which is what `GX.hypSnDist` uses. Across the two sheets
  `kPolar ≤ −1` and `hypSnDist` is not a distance; it is only read inside one chart.
* **Not here.** That a non-apex point of `HypPlaneCone α` has a neighbourhood isometric to a
  hyperbolic disc beyond the sector charts; that the cone angle of a cone point is an invariant;
  that `IsConeMetric` makes the distance a length metric (no length clause, N45 § 1); that a cone
  point of angle `2π` is removable (it is kept singular, as a marked point, DEC-226 (a)).
  Orientation is built in (the changes lie in `kGroup`, `det = 1`), not stated topologically.
* **Model-free** helper `GX.eventually_eq_of_coe_eq_zero` (a real function vanishing modulo
  `p > 0` is locally constant at its points of continuity).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports `GX.Lorentz.FuchsianChart`, `GX.Lorentz.LineStaticCausal`,
`GX.BBS.SingularAdS` (DEC-33).
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-! ## 1. The model `S_n = n^⊥ ∩ AdS₃` and its group `G_n` -/

/-- **The model plane** `S_n = {x ∈ AdS₃ | ⟨x, n⟩ = 0}`, `n = (0, 1, 0)` (`GX.adsNormalVec`): both
sheets of `n^⊥ ∩ AdS₃` in `ℝ^{2,2}`. -/
def hypSnSet : Set (KAmb 2) := {x | x ∈ kModel (-1) 2 ∧ kPolar (-1) x adsNormalVec = 0}

/-- `S_n` as a space (the subspace topology of `ℝ^{2,2}`). -/
abbrev HypSn : Type := ↥hypSnSet

/-- **The group** `G_n`: the elements of `G₋₁ = kGroup (−1) 2` fixing the normal `n`. -/
def hypGn : Subgroup (KAmb 2 ≃ₗ[ℝ] KAmb 2) :=
  kGroup (-1) 2 ⊓ MulAction.stabilizer (KAmb 2 ≃ₗ[ℝ] KAmb 2) adsNormalVec

theorem mem_hypGn {g : KAmb 2 ≃ₗ[ℝ] KAmb 2} :
    g ∈ hypGn ↔ g ∈ kGroup (-1) 2 ∧ g adsNormalVec = adsNormalVec := Iff.rfl

theorem kPolar_adsNormalVec (x : KAmb 2) : kPolar (-1) x adsNormalVec = x.2.1 := by
  simp [kPolar, adsNormalVec, Causal.Flat.minkB]

theorem mem_hypSnSet_iff {x : KAmb 2} : x ∈ hypSnSet ↔ x.2.1 = 0 ∧ x.1 ^ 2 - ‖x.2.2‖ ^ 2 = 1 := by
  simp only [hypSnSet, mem_setOf_eq, kModel, kForm, kPolar_adsNormalVec, Causal.Flat.minkQ]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h2, ?_⟩; rw [h2] at h1; linarith
  · rintro ⟨h1, h2⟩; refine ⟨?_, h1⟩; rw [h1]; linarith

theorem hypGn_mem {g : KAmb 2 ≃ₗ[ℝ] KAmb 2} (hg : g ∈ hypGn) {x : KAmb 2} (hx : x ∈ hypSnSet) :
    g x ∈ hypSnSet := by
  refine ⟨kGroup_mem_kModel hg.1 hx.1, ?_⟩
  have h := kPolar_map (g := (g : KAmb 2 →ₗ[ℝ] KAmb 2)) hg.1.1 x adsNormalVec
  simp only [LinearEquiv.coe_coe] at h
  have hn : g adsNormalVec = adsNormalVec := hg.2
  rw [hn] at h
  rw [h]; exact hx.2

/-- **`G_n` acts on `S_n`** by restriction. -/
instance instMulActionHypGnHypSn : MulAction hypGn HypSn where
  smul g x := ⟨(g : KAmb 2 ≃ₗ[ℝ] KAmb 2) x, hypGn_mem g.2 x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem hypGn_smul_coe (g : hypGn) (x : HypSn) :
    ((g • x : HypSn) : KAmb 2) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) x := rfl

/-- The action is by homeomorphisms (each element is linear on a finite-dimensional space). -/
instance instContinuousConstSMulHypGnHypSn : ContinuousConstSMul hypGn HypSn where
  continuous_const_smul g := by
    refine Continuous.subtype_mk ?_ _
    exact (LinearMap.continuous_of_finiteDimensional
      ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)).comp continuous_subtype_val

/-- **The hyperbolic distance of `S_n`**: `cosh d(x, y) = ⟨x, y⟩` (the polar form `kPolar (−1)`;
on one sheet `⟨x, y⟩ ≥ 1`). -/
def hypSnDist (x y : HypSn) : ℝ := arcosh (kPolar (-1) (x : KAmb 2) y)

/-! ## 2. Directions and sectors of `HypPlaneCone α` -/

namespace HypPlaneConePoint

variable {α : ℝ}

/-- The radius is 1-Lipschitz. -/
theorem lipschitzWith_r : LipschitzWith 1 fun p : HypPlaneConePoint α => p.r :=
  LipschitzWith.of_dist_le_mul fun p q => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_r_sub_le_dist p q

/-- `sinh r₁ sinh r₂ (1 − cos δ) ≤ cosh d − 1`, `δ` the angle of the directions. -/
theorem sinh_mul_sinh_mul_le (p q : HypPlaneConePoint α) :
    sinh p.r * sinh q.r * (1 - cos (angDist p.θ q.θ)) ≤ cosh (dist p q) - 1 := by
  rw [dist_def, cosh_hypLaw]
  have h := one_le_cosh (p.r - q.r)
  rw [cosh_sub] at h
  nlinarith

/-- **Off the apex the direction is continuous.** -/
theorem continuousAt_θ {p : HypPlaneConePoint α} (hp : 0 < p.r) :
    ContinuousAt (fun q : HypPlaneConePoint α => q.θ) p := by
  have hs : 0 < sinh p.r := sinh_pos_iff.2 hp
  have hsinh : Tendsto (fun q : HypPlaneConePoint α => sinh q.r) (𝓝 p) (𝓝 (sinh p.r)) :=
    (continuous_sinh.comp lipschitzWith_r.continuous).tendsto p
  have hd : Tendsto (fun q : HypPlaneConePoint α => cosh (dist p q) - 1) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : HypPlaneConePoint α => cosh (dist p q) - 1 :=
      (continuous_cosh.comp (continuous_const.dist continuous_id)).sub continuous_const
    simpa using hc.tendsto p
  have hev : ∀ᶠ q in 𝓝 p, sinh p.r / 2 < sinh q.r :=
    hsinh.eventually (lt_mem_nhds (by linarith))
  have hc : 0 < sinh p.r * (sinh p.r / 2) := by positivity
  have hu : Tendsto (fun q : HypPlaneConePoint α => 1 - cos (angDist p.θ q.θ)) (𝓝 p)
      (𝓝 0) := by
    have hR : Tendsto (fun q : HypPlaneConePoint α =>
        (cosh (dist p q) - 1) / (sinh p.r * (sinh p.r / 2))) (𝓝 p) (𝓝 0) := by
      simpa using hd.div_const (sinh p.r * (sinh p.r / 2))
    refine squeeze_zero' (Eventually.of_forall fun q => by
      linarith [cos_le_one (angDist p.θ q.θ)]) ?_ hR
    filter_upwards [hev] with q hq
    rw [le_div_iff₀ hc]
    have h1 := sinh_mul_sinh_mul_le p q
    have h2 : 0 ≤ 1 - cos (angDist p.θ q.θ) := by
      linarith [cos_le_one (angDist p.θ q.θ)]
    have h3 : (1 - cos (angDist p.θ q.θ)) * (sinh p.r * (sinh p.r / 2)) ≤
        (1 - cos (angDist p.θ q.θ)) * (sinh p.r * sinh q.r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq.le hs.le) h2
    linarith
  have ha : Tendsto (fun q : HypPlaneConePoint α => angDist p.θ q.θ) (𝓝 p) (𝓝 0) := by
    have e : (fun q : HypPlaneConePoint α => angDist p.θ q.θ) =
        fun q => arccos (1 - (1 - cos (angDist p.θ q.θ))) := funext fun q => by
      rw [sub_sub_cancel, arccos_cos (angDist_nonneg _ _) (angDist_le_pi _ _)]
    rw [e]
    have := (continuous_arccos.tendsto (1 - 0)).comp (tendsto_const_nhds.sub hu)
    simpa [Function.comp_def] using this
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine ha.congr' ?_
  filter_upwards [ha.eventually (gt_mem_nhds pi_pos)] with q hq
  have : ‖p.θ - q.θ‖ < π := by
    rcases min_lt_iff.1 hq with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  rw [angDist, min_eq_left this.le, dist_eq_norm, norm_sub_rev]

/-- Off the apex, a point at distance `0` is the same polar point. -/
theorem eq_of_dist_eq_zero_of_r_pos {p q : HypPlaneConePoint α} (hp : 0 < p.r)
    (h : dist p q = 0) : p = q := by
  obtain ⟨hr, h'⟩ := HypPlaneCone.mk_eq_mk_iff_polar.1 (HypPlaneCone.mk_eq_mk_iff.2 h)
  rcases h' with h0 | hθ
  · exact absurd h0 hp.ne'
  · exact HypPlaneConePoint.ext hr hθ

end HypPlaneConePoint

namespace HypPlaneCone

variable {α β : ℝ}

/-- **The direction** of a point of the hyperbolic cone (`0` at the apex, where it is not
defined). -/
def dirOf (x : HypPlaneCone α) : AddCircle α :=
  SeparationQuotient.lift (fun p : HypPlaneConePoint α => if p.r = 0 then 0 else p.θ)
    (fun p q h => by
      have hd : dist p q = 0 := Metric.inseparable_iff.1 h
      by_cases hp : p.r = 0
      · have hq : q.r = 0 := by
          rw [HypPlaneConePoint.dist_of_r_eq_zero hp] at hd; exact hd
        simp [hp, hq]
      · rw [HypPlaneConePoint.eq_of_dist_eq_zero_of_r_pos
          (lt_of_le_of_ne p.r_nonneg (Ne.symm hp)) hd]) x

theorem dirOf_mk {p : HypPlaneConePoint α} (hp : 0 < p.r) : dirOf (mk p) = p.θ := by
  show (if p.r = 0 then 0 else p.θ) = p.θ
  rw [if_neg hp.ne']

theorem continuousAt_dirOf {x : HypPlaneCone α} (hx : 0 < rad x) : ContinuousAt dirOf x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [rad_mk] at hx
  show ContinuousAt (SeparationQuotient.lift _ _) (SeparationQuotient.mk p)
  rw [SeparationQuotient.continuousAt_lift]
  have hev : ∀ᶠ q in 𝓝 p, (if q.r = 0 then (0 : AddCircle α) else q.θ) = q.θ := by
    filter_upwards [(HypPlaneConePoint.lipschitzWith_r (α := α)).continuous.continuousAt.eventually
      (lt_mem_nhds hx)] with q hq
    rw [if_neg hq.ne']
  exact ((HypPlaneConePoint.continuousAt_θ hx).congr (hev.mono fun q hq => hq.symm))

/-- Off the apex, a point is given by its radius and its direction. -/
theorem mk_rad_dirOf {x : HypPlaneCone α} (hx : 0 < rad x) :
    mk ⟨rad x, dirOf x, rad_nonneg x⟩ = x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [rad_mk] at hx
  congr 1
  exact HypPlaneConePoint.ext (rad_mk p) (dirOf_mk hx)

/-- **The open sector** of half-angle `δ` about the direction `φ₀`, the apex removed. -/
def sector (α φ₀ δ : ℝ) : Set (HypPlaneCone α) :=
  {x | 0 < rad x ∧ ‖dirOf x - (φ₀ : AddCircle α)‖ < δ}

theorem isOpen_sector (φ₀ δ : ℝ) : IsOpen (sector α φ₀ δ) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have h1 : ∀ᶠ y in 𝓝 x, 0 < rad y := continuous_rad.continuousAt.eventually (lt_mem_nhds hx.1)
  have h2 : ∀ᶠ y in 𝓝 x, ‖dirOf y - (φ₀ : AddCircle α)‖ < δ :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.comp
      (continuousAt_dirOf hx.1)).eventually (gt_mem_nhds hx.2)
  exact h1.and h2

theorem apex_notMem_sector (φ₀ δ : ℝ) : (apex : HypPlaneCone α) ∉ sector α φ₀ δ := fun h => by
  have := h.1; rw [rad, dist_self] at this; exact lt_irrefl _ this

/-- Every point off the apex lies in the sector of every positive half-angle about its own
direction. -/
theorem mem_sector_self [Fact (0 < α)] {x : HypPlaneCone α} (hx : 0 < rad x) {δ : ℝ}
    (hδ : 0 < δ) : x ∈ sector α (angRep α (dirOf x)) δ := by
  refine ⟨hx, ?_⟩
  rw [coe_angRep, sub_self, norm_zero]; exact hδ

variable [Fact (0 < α)]

/-- **The sector map** `HypPlaneCone α → HypPlaneCone β` about `φ₀`: the radius kept, the
direction `φ₀ + r` (`r ∈ [−α/2, α/2[` the representative of the direction relative to `φ₀`) read
modulo `β`. -/
def sectorMap (α β φ₀ : ℝ) [Fact (0 < α)] (x : HypPlaneCone α) : HypPlaneCone β :=
  mk ⟨rad x, ((φ₀ + angRep α (dirOf x - φ₀) : ℝ) : AddCircle β), rad_nonneg x⟩

theorem rad_sectorMap (φ₀ : ℝ) (x : HypPlaneCone α) : rad (sectorMap α β φ₀ x) = rad x :=
  rad_mk _

theorem dirOf_sectorMap (φ₀ : ℝ) {x : HypPlaneCone α} (hx : 0 < rad x) :
    dirOf (sectorMap α β φ₀ x) = ((φ₀ + angRep α (dirOf x - φ₀) : ℝ) : AddCircle β) :=
  dirOf_mk hx

variable [Fact (0 < β)]

theorem sectorMap_mem {φ₀ δ : ℝ} (hδβ : δ ≤ β / 4) {x : HypPlaneCone α}
    (hx : x ∈ sector α φ₀ δ) : sectorMap α β φ₀ x ∈ sector β φ₀ δ := by
  refine ⟨by rw [rad_sectorMap]; exact hx.1, ?_⟩
  rw [dirOf_sectorMap φ₀ hx.1, AddCircle.coe_add, add_sub_cancel_left]
  have hr : |angRep α (dirOf x - φ₀)| < δ := by rw [← norm_eq_abs_angRep]; exact hx.2
  rw [(AddCircle.norm_coe_eq_abs_iff β (Fact.out : 0 < β).ne').2 (by
    rw [abs_of_pos (Fact.out : 0 < β)]; linarith [(Fact.out : 0 < β)])]
  exact hr

theorem sectorMap_sectorMap {φ₀ δ : ℝ} (hδβ : δ ≤ β / 4) {x : HypPlaneCone α}
    (hx : x ∈ sector α φ₀ δ) : sectorMap β α φ₀ (sectorMap α β φ₀ x) = x := by
  have hr : |angRep α (dirOf x - φ₀)| < δ := by rw [← norm_eq_abs_angRep]; exact hx.2
  conv_rhs => rw [← mk_rad_dirOf hx.1]
  show mk ⟨rad (sectorMap α β φ₀ x), ((φ₀ + angRep β (dirOf (sectorMap α β φ₀ x) - φ₀) : ℝ) :
    AddCircle α), rad_nonneg _⟩ = _
  congr 1
  refine HypPlaneConePoint.ext (rad_sectorMap φ₀ x) ?_
  show ((φ₀ + angRep β (dirOf (sectorMap α β φ₀ x) - φ₀) : ℝ) : AddCircle α) = dirOf x
  have e : (((φ₀ + angRep α (dirOf x - φ₀) : ℝ) : AddCircle β) - (φ₀ : AddCircle β)) =
      ((angRep α (dirOf x - φ₀) : ℝ) : AddCircle β) := by
    rw [AddCircle.coe_add]; abel
  rw [dirOf_sectorMap φ₀ hx.1, e, angRep_coe (by linarith [(Fact.out : 0 < β)]),
    AddCircle.coe_add, coe_angRep]
  abel

/-- **The sector map is an isometry on the sector** (`δ ≤ α/4, β/4`). -/
theorem dist_sectorMap {φ₀ δ : ℝ} (hδα : δ ≤ α / 4) (hδβ : δ ≤ β / 4) {x y : HypPlaneCone α}
    (hx : x ∈ sector α φ₀ δ) (hy : y ∈ sector α φ₀ δ) :
    dist (sectorMap α β φ₀ x) (sectorMap α β φ₀ y) = dist x y := by
  have hrx : |angRep α (dirOf x - φ₀)| < δ := by rw [← norm_eq_abs_angRep]; exact hx.2
  have hry : |angRep α (dirOf y - φ₀)| < δ := by rw [← norm_eq_abs_angRep]; exact hy.2
  set rx := angRep α (dirOf x - φ₀)
  set ry := angRep α (dirOf y - φ₀)
  have hd : |rx - ry| < 2 * δ := by
    rw [abs_lt] at hrx hry ⊢; constructor <;> linarith
  conv_rhs => rw [← mk_rad_dirOf hx.1, ← mk_rad_dirOf hy.1]
  unfold sectorMap
  rw [dist_mk, dist_mk, HypPlaneConePoint.dist_def, HypPlaneConePoint.dist_def]
  congr 1
  simp only
  have e1 : ((φ₀ + rx : ℝ) : AddCircle β) - ((φ₀ + ry : ℝ) : AddCircle β) =
      ((rx - ry : ℝ) : AddCircle β) := by
    rw [← AddCircle.coe_sub]; congr 1; ring
  have e2 : dirOf x - dirOf y = ((rx - ry : ℝ) : AddCircle α) := by
    rw [AddCircle.coe_sub, coe_angRep, coe_angRep]; abel
  rw [angDist, angDist, e1, e2,
    (AddCircle.norm_coe_eq_abs_iff β (Fact.out : 0 < β).ne').2 (by
      rw [abs_of_pos (Fact.out : 0 < β)]; linarith),
    (AddCircle.norm_coe_eq_abs_iff α (Fact.out : 0 < α).ne').2 (by
      rw [abs_of_pos (Fact.out : 0 < α)]; linarith)]

/-- **The sector chart** `HypPlaneCone α ⊇ sector → sector ⊆ HypPlaneCone β`, an isometry
(`dist_sectorMap`). -/
def sectorPH (α β φ₀ δ : ℝ) [Fact (0 < α)] [Fact (0 < β)] (hδα : δ ≤ α / 4) (hδβ : δ ≤ β / 4) :
    OpenPartialHomeomorph (HypPlaneCone α) (HypPlaneCone β) where
  toFun := sectorMap α β φ₀
  invFun := sectorMap β α φ₀
  source := sector α φ₀ δ
  target := sector β φ₀ δ
  map_source' _ hx := sectorMap_mem hδβ hx
  map_target' _ hx := sectorMap_mem hδα hx
  left_inv' _ hx := sectorMap_sectorMap hδβ hx
  right_inv' _ hx := sectorMap_sectorMap hδα hx
  open_source := isOpen_sector φ₀ δ
  open_target := isOpen_sector φ₀ δ
  continuousOn_toFun := (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [dist_sectorMap hδα hδβ hx hy, NNReal.coe_one, one_mul]).continuousOn
  continuousOn_invFun := (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [dist_sectorMap hδβ hδα hx hy, NNReal.coe_one, one_mul]).continuousOn

end HypPlaneCone

/-! ## 3. `HypPlaneCone (2π)` is the upper sheet of `S_n` -/

theorem hypPlanePt_mem_hypSnSet (P : HypPlaneConePoint (2 * π)) : hypPlanePt P ∈ hypSnSet :=
  ⟨hypPlanePt_mem P, kPolar_hypPlanePt_adsNormalVec P⟩

theorem hypPlanePt_eq_of_dist_eq_zero {P Q : HypPlaneConePoint (2 * π)} (h : dist P Q = 0) :
    hypPlanePt P = hypPlanePt Q := by
  obtain ⟨hr, h'⟩ := HypPlaneCone.mk_eq_mk_iff_polar.1 (HypPlaneCone.mk_eq_mk_iff.2 h)
  rcases h' with h0 | hθ
  · have h0' : Q.r = 0 := hr ▸ h0
    simp [hypPlanePt, h0, h0']
  · simp [hypPlanePt, hr, hθ]

/-- **The embedding** `HypPlaneCone (2π) → S_n`, `(r, θ) ↦ (cosh r, 0, sinh r e^{iθ})`
(`GX.hypPlanePt`), well defined at the apex. -/
def hypPlaneEmb (x : HypPlaneCone (2 * π)) : HypSn :=
  SeparationQuotient.lift (fun P => (⟨hypPlanePt P, hypPlanePt_mem_hypSnSet P⟩ : HypSn))
    (fun _ _ h => Subtype.ext (hypPlanePt_eq_of_dist_eq_zero (Metric.inseparable_iff.1 h))) x

theorem hypPlaneEmb_mk (P : HypPlaneConePoint (2 * π)) :
    (hypPlaneEmb (HypPlaneCone.mk P) : KAmb 2) = hypPlanePt P := rfl

/-- **The embedding is isometric**: `⟨ι x, ι y⟩ = cosh d(x, y)`. -/
theorem kPolar_hypPlaneEmb (x y : HypPlaneCone (2 * π)) :
    kPolar (-1) (hypPlaneEmb x : KAmb 2) (hypPlaneEmb y) = cosh (dist x y) := by
  obtain ⟨P, rfl⟩ := HypPlaneCone.mk_surjective x
  obtain ⟨Q, rfl⟩ := HypPlaneCone.mk_surjective y
  exact kPolar_hypPlanePt P Q

theorem hypSnDist_hypPlaneEmb (x y : HypPlaneCone (2 * π)) :
    hypSnDist (hypPlaneEmb x) (hypPlaneEmb y) = dist x y := by
  rw [hypSnDist, kPolar_hypPlaneEmb, arcosh_cosh dist_nonneg]

theorem kPolar_self_of_mem {x : KAmb 2} (hx : x ∈ hypSnSet) : kPolar (-1) x x = 1 := by
  rw [kPolar_self]; exact hx.1

theorem hypPlaneEmb_injective : Function.Injective hypPlaneEmb := by
  intro x y h
  have h1 := kPolar_hypPlaneEmb x y
  rw [h, kPolar_self_of_mem (hypPlaneEmb y).2] at h1
  have h2 : dist x y = 0 := by
    have := arcosh_cosh (dist_nonneg (x := x) (y := y))
    rw [← h1, arcosh_zero] at this; exact this.symm
  exact dist_eq_zero.1 h2

theorem hypPlaneEmb_fst (x : HypPlaneCone (2 * π)) :
    (hypPlaneEmb x : KAmb 2).1 = cosh (HypPlaneCone.rad x) := by
  obtain ⟨P, rfl⟩ := HypPlaneCone.mk_surjective x
  rw [hypPlaneEmb_mk, HypPlaneCone.rad_mk]; rfl

theorem hypPlaneEmb_fst_pos (x : HypPlaneCone (2 * π)) : 0 < (hypPlaneEmb x : KAmb 2).1 := by
  rw [hypPlaneEmb_fst]; exact cosh_pos _

/-- On `S_n`, `‖y_x − y_z‖² = (x₀ − z₀)² − 2 + 2⟨x, z⟩`. -/
theorem hypSn_norm_sub_sq (x z : HypSn) :
    ‖(x : KAmb 2).2.2 - (z : KAmb 2).2.2‖ ^ 2 =
      ((x : KAmb 2).1 - (z : KAmb 2).1) ^ 2 - 2 + 2 * kPolar (-1) (x : KAmb 2) z := by
  obtain ⟨hx0, hx1⟩ := mem_hypSnSet_iff.1 x.2
  obtain ⟨hz0, hz1⟩ := mem_hypSnSet_iff.1 z.2
  simp only [kPolar, Causal.Flat.minkB, hx0, hz0, mul_zero, neg_zero, zero_add]
  rw [norm_sub_sq_real]
  linarith

theorem continuous_hypPlaneEmb : Continuous hypPlaneEmb := by
  refine continuous_induced_rng.2 ?_
  show Continuous fun x : HypPlaneCone (2 * π) => (hypPlaneEmb x : KAmb 2)
  have hc : Continuous fun x : HypPlaneCone (2 * π) => (hypPlaneEmb x : KAmb 2).2.2 := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have e : ∀ y, ‖(hypPlaneEmb y : KAmb 2).2.2 - (hypPlaneEmb x : KAmb 2).2.2‖ =
        √((cosh (HypPlaneCone.rad y) - cosh (HypPlaneCone.rad x)) ^ 2 - 2 +
          2 * cosh (dist y x)) := fun y => by
      rw [← hypPlaneEmb_fst, ← hypPlaneEmb_fst, ← kPolar_hypPlaneEmb, ← hypSn_norm_sub_sq,
        sqrt_sq (norm_nonneg _)]
    simp only [e]
    have hf : Continuous fun y : HypPlaneCone (2 * π) =>
        √((cosh (HypPlaneCone.rad y) - cosh (HypPlaneCone.rad x)) ^ 2 - 2 +
          2 * cosh (dist y x)) := by
      have := HypPlaneCone.continuous_rad (α := 2 * π)
      fun_prop
    have := hf.tendsto x
    simpa using this
  have e : (fun x : HypPlaneCone (2 * π) => (hypPlaneEmb x : KAmb 2)) =
      fun x => (cosh (HypPlaneCone.rad x), ((0 : ℝ), (hypPlaneEmb x : KAmb 2).2.2)) := by
    funext x
    refine Prod.ext (hypPlaneEmb_fst x) (Prod.ext ?_ rfl)
    exact (mem_hypSnSet_iff.1 (hypPlaneEmb x).2).1
  rw [e]
  have := HypPlaneCone.continuous_rad (α := 2 * π)
  fun_prop

/-- The upper sheet `{x₀ > 0}` of `S_n`, an open set. -/
def hypUpper : Set HypSn := {z | 0 < (z : KAmb 2).1}

theorem isOpen_hypUpper : IsOpen hypUpper :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)

theorem one_le_fst_of_mem_hypUpper {z : HypSn} (hz : z ∈ hypUpper) : 1 ≤ (z : KAmb 2).1 := by
  obtain ⟨-, h1⟩ := mem_hypSnSet_iff.1 z.2
  have hz' : 0 < (z : KAmb 2).1 := hz
  nlinarith [sq_nonneg ‖(z : KAmb 2).2.2‖]

/-- **The inverse of the embedding**: `(x₀, 0, y) ↦ (arcosh x₀, arg y)`. -/
def hypPlaneInv (z : HypSn) : HypPlaneCone (2 * π) :=
  HypPlaneCone.mk ⟨arcosh (max 1 (z : KAmb 2).1),
    ((Complex.arg (Complex.orthonormalBasisOneI.repr.symm (z : KAmb 2).2.2) : ℝ) :
      AddCircle (2 * π)), arcosh_nonneg (le_max_left _ _)⟩

theorem hypPlaneEmb_hypPlaneInv {z : HypSn} (hz : z ∈ hypUpper) :
    hypPlaneEmb (hypPlaneInv z) = z := by
  have h1 := one_le_fst_of_mem_hypUpper hz
  obtain ⟨ht, hn⟩ := mem_hypSnSet_iff.1 z.2
  apply Subtype.ext
  rw [hypPlaneInv, hypPlaneEmb_mk]
  simp only [hypPlanePt, max_eq_right h1]
  set w := Complex.orthonormalBasisOneI.repr.symm (z : KAmb 2).2.2
  have hw : ‖w‖ = ‖(z : KAmb 2).2.2‖ := by
    simp only [w, LinearIsometryEquiv.norm_map]
  have hs : sinh (arcosh (z : KAmb 2).1) = ‖(z : KAmb 2).2.2‖ := by
    rw [sinh_arcosh h1, show (z : KAmb 2).1 ^ 2 - 1 = ‖(z : KAmb 2).2.2‖ ^ 2 by linarith,
      sqrt_sq (norm_nonneg _)]
  have hc : ((AddCircle.toCircle ((Complex.arg w : ℝ) : AddCircle (2 * π)) : Circle) : ℂ) =
      Complex.exp (Complex.arg w * Complex.I) := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 2
    rw [div_self (by positivity), one_mul]
  refine Prod.ext (cosh_arcosh h1) (Prod.ext ht.symm ?_)
  show sinh (arcosh (z : KAmb 2).1) • Complex.orthonormalBasisOneI.repr
    (AddCircle.toCircle ((Complex.arg w : ℝ) : AddCircle (2 * π)) : ℂ) = (z : KAmb 2).2.2
  rw [hs, hc, ← hw, ← LinearIsometryEquiv.map_smul, Complex.real_smul,
    Complex.norm_mul_exp_arg_mul_I]
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply _

theorem hypPlaneInv_hypPlaneEmb (x : HypPlaneCone (2 * π)) :
    hypPlaneInv (hypPlaneEmb x) = x :=
  hypPlaneEmb_injective (hypPlaneEmb_hypPlaneInv (hypPlaneEmb_fst_pos x))

theorem dist_hypPlaneInv {z w : HypSn} (hz : z ∈ hypUpper) (hw : w ∈ hypUpper) :
    dist (hypPlaneInv z) (hypPlaneInv w) = arcosh (kPolar (-1) (z : KAmb 2) w) := by
  conv_rhs => rw [← hypPlaneEmb_hypPlaneInv hz, ← hypPlaneEmb_hypPlaneInv hw]
  rw [kPolar_hypPlaneEmb, arcosh_cosh dist_nonneg]

theorem continuousOn_hypPlaneInv : ContinuousOn hypPlaneInv hypUpper := by
  intro z hz
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hev : ∀ᶠ w in 𝓝[hypUpper] z, dist (hypPlaneInv w) (hypPlaneInv z) =
      arcosh (kPolar (-1) (w : KAmb 2) z) :=
    eventually_nhdsWithin_of_forall fun w hw => dist_hypPlaneInv hw hz
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hk : Continuous fun w : HypSn => kPolar (-1) (w : KAmb 2) z := by
    unfold kPolar Causal.Flat.minkB
    fun_prop
  have h1 : ∀ w ∈ hypUpper, kPolar (-1) (w : KAmb 2) z ∈ Ici (1 : ℝ) := fun w hw => by
    have e := kPolar_hypPlaneEmb (hypPlaneInv w) (hypPlaneInv z)
    rw [hypPlaneEmb_hypPlaneInv hw, hypPlaneEmb_hypPlaneInv hz] at e
    rw [e, mem_Ici]; exact one_le_cosh _
  have h2 := (continuousOn_arcosh.comp hk.continuousOn h1) z hz
  rw [ContinuousWithinAt] at h2
  simp only [Function.comp_def, kPolar_self_of_mem z.2, arcosh_zero] at h2
  exact h2

/-- **`HypPlaneCone (2π)` is the upper sheet of `S_n`**, as an open partial homeomorphism with
source everything and target `GX.hypUpper`. -/
def hypPlaneOPH : OpenPartialHomeomorph (HypPlaneCone (2 * π)) HypSn where
  toFun := hypPlaneEmb
  invFun := hypPlaneInv
  source := univ
  target := hypUpper
  map_source' x _ := hypPlaneEmb_fst_pos x
  map_target' _ _ := trivial
  left_inv' x _ := hypPlaneInv_hypPlaneEmb x
  right_inv' _ hz := hypPlaneEmb_hypPlaneInv hz
  open_source := isOpen_univ
  open_target := isOpen_hypUpper
  continuousOn_toFun := continuous_hypPlaneEmb.continuousOn
  continuousOn_invFun := continuousOn_hypPlaneInv

/-! ## 4. The rotations of the space plane lie in `G_n` -/

/-- The rotation by `a ∈ 𝕊¹` of the space plane `ℝ²` of `ℝ^{1,2}` (read in `ℂ`). -/
def spaceRot (a : Circle) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.symm.trans ((rotation a).trans Complex.orthonormalBasisOneI.repr)

/-- The rotation by `a` of the space plane of `ℝ^{1,2}`, the time axis fixed. -/
def minkSpaceRot (a : Circle) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2 :=
  LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (spaceRot a).toLinearEquiv

theorem minkSpaceRot_apply (a : Circle) (v : Causal.Minkowski 2) :
    minkSpaceRot a v = (v.1, spaceRot a v.2) := rfl

theorem det_spaceRot (a : Circle) :
    LinearMap.det ((spaceRot a).toLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
  have : ((spaceRot a).toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (Complex.orthonormalBasisOneI.repr.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        ((rotation a).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ
        (Complex.orthonormalBasisOneI.repr.toLinearEquiv.symm :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) :=
    LinearMap.ext fun _ => rfl
  rw [this, LinearMap.det_conj, det_rotation]

/-- **The rotations of the space plane lie in `SO₀(1,2)`.** -/
theorem minkSpaceRot_mem_lorentz (a : Circle) : minkSpaceRot a ∈ Causal.Flat.lorentz 2 := by
  have hQ : ∀ v, Causal.Flat.minkQ (minkSpaceRot a v) = Causal.Flat.minkQ v := fun v => by
    simp only [minkSpaceRot_apply, Causal.Flat.minkQ, LinearIsometryEquiv.norm_map]
  refine ⟨hQ, fun v hv => ⟨hv.1, by rw [hQ]; exact hv.2⟩, ?_⟩
  have : (minkSpaceRot a : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) =
      LinearMap.prodMap LinearMap.id ((spaceRot a).toLinearEquiv :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ext fun _ => rfl
  rw [this, LinearMap.det_prodMap, LinearMap.det_id, one_mul, det_spaceRot]

/-- **The rotation of `S_n` by the angle `c`**, an element of `G_n`: `diag(1, 1, R_c)` on
`ℝ × ℝ^{1,2}`, fixing `(1, 0, 0)` and `n`. -/
def snRot (c : ℝ) : hypGn :=
  ⟨kLin (minkSpaceRot (Circle.exp c)), kLin_mem_kGroup _ (minkSpaceRot_mem_lorentz _), by
    show kLin (minkSpaceRot (Circle.exp c)) adsNormalVec = adsNormalVec
    simp [adsNormalVec, minkSpaceRot_apply]⟩

/-- `R_c` turns the direction of `x(r, θ)` by `c`. -/
theorem snRot_smul_hypPlaneEmb (c : ℝ) (P : HypPlaneConePoint (2 * π)) :
    snRot c • hypPlaneEmb (HypPlaneCone.mk P) =
      hypPlaneEmb (HypPlaneCone.mk ⟨P.r, P.θ + (c : AddCircle (2 * π)), P.r_nonneg⟩) := by
  apply Subtype.ext
  rw [hypGn_smul_coe, hypPlaneEmb_mk, hypPlaneEmb_mk]
  show kLin (minkSpaceRot (Circle.exp c)) (hypPlanePt P) = _
  simp only [kLin_apply, minkSpaceRot_apply, hypPlanePt, LinearIsometryEquiv.map_smul]
  congr 3
  rw [AddCircle.toCircle_add, AddCircle.toCircle_apply_mk,
    div_self (by positivity : (2 * π : ℝ) ≠ 0), one_mul]
  simp [spaceRot, rotation_apply, mul_comm]

/-! ## 5. The sector charts of `HypPlaneCone α` into `S_n` -/

/-- A real function whose class modulo `p > 0` vanishes is locally constant at every point of
continuity. -/
theorem eventually_eq_of_coe_eq_zero {X : Type*} [TopologicalSpace X] {p : ℝ} (hp : 0 < p)
    {f : X → ℝ} {x : X} (hf : ContinuousAt f x) (h : ∀ z, ((f z : ℝ) : AddCircle p) = 0) :
    ∀ᶠ z in 𝓝 x, f z = f x := by
  filter_upwards [hf (Metric.ball_mem_nhds (f x) hp)] with z hz
  rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hz
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff p).1 (h z)
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff p).1 (h x)
  rw [← hn, ← hm, zsmul_eq_mul, zsmul_eq_mul, ← sub_mul, abs_mul, abs_of_pos hp] at hz
  have h1 : |((n - m : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_sub]; by_contra hc; rw [not_lt] at hc; nlinarith
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at h1
  rw [← hn, ← hm, h1]

namespace HypPlaneCone

variable {α : ℝ} [Fact (0 < α)]

/-- **The sector chart** of `HypPlaneCone α` about the direction `φ₀`, of half-angle
`δ ≤ min(α/4, π/2)`: `(r, φ₀ + u) ↦ x(r, φ₀ + u) ∈ S_n`, `|u| < δ` (the sector map onto
`HypPlaneCone (2π)`, then `GX.hypPlaneOPH`). -/
def hypSectorChart (α φ₀ δ : ℝ) [Fact (0 < α)] (hδα : δ ≤ α / 4) (hδπ : δ ≤ π / 2) :
    OpenPartialHomeomorph (HypPlaneCone α) HypSn :=
  (sectorPH α (2 * π) φ₀ δ hδα (by linarith)).trans hypPlaneOPH

variable {φ₀ δ : ℝ} {hδα : δ ≤ α / 4} {hδπ : δ ≤ π / 2}

theorem hypSectorChart_source : (hypSectorChart α φ₀ δ hδα hδπ).source = sector α φ₀ δ := by
  simp [hypSectorChart, sectorPH, hypPlaneOPH]

theorem hypSectorChart_apply (x : HypPlaneCone α) :
    hypSectorChart α φ₀ δ hδα hδπ x =
      hypPlaneEmb (mk ⟨rad x, ((φ₀ + angRep α (dirOf x - φ₀) : ℝ) : AddCircle (2 * π)),
        rad_nonneg x⟩) := rfl

/-- **The sector charts are isometric onto their image**: the distance of `S_n` between the
images is the cone distance. -/
theorem hypSnDist_hypSectorChart {x y : HypPlaneCone α} (hx : x ∈ sector α φ₀ δ)
    (hy : y ∈ sector α φ₀ δ) :
    hypSnDist (hypSectorChart α φ₀ δ hδα hδπ x) (hypSectorChart α φ₀ δ hδα hδπ y) = dist x y := by
  rw [hypSectorChart_apply, hypSectorChart_apply, hypSnDist_hypPlaneEmb]
  exact dist_sectorMap (β := 2 * π) hδα (by linarith) hx hy

/-- **The changes of sector charts are rotations of `S_n`, in `G_n`**: near every point of the
overlap, by a multiple of `α`. -/
theorem hypSectorChart_compat {φ₁ δ₁ : ℝ} (hδα₁ : δ₁ ≤ α / 4) (hδπ₁ : δ₁ ≤ π / 2) :
    (hypSectorChart α φ₀ δ hδα hδπ).symm.trans (hypSectorChart α φ₁ δ₁ hδα₁ hδπ₁) ∈
      gxGroupoid hypGn HypSn := by
  have hα : 0 < α := Fact.out
  refine symm_trans_mem_gxGroupoid fun x hx => ?_
  rw [hypSectorChart_source, hypSectorChart_source] at hx
  set f : HypPlaneCone α → ℝ := fun z =>
    (φ₁ + angRep α (dirOf z - φ₁)) - (φ₀ + angRep α (dirOf z - φ₀)) with hf
  have hrep : ∀ {ψ ε : ℝ}, ε ≤ α / 4 → x ∈ sector α ψ ε →
      ContinuousAt (fun z => angRep α (dirOf z - (ψ : AddCircle α))) x := fun {ψ ε} hε hxs =>
    ContinuousAt.comp (g := angRep α) (f := fun z => dirOf z - (ψ : AddCircle α))
      (continuousAt_angRep (by linarith [hxs.2]))
      ((continuousAt_dirOf hxs.1).sub continuousAt_const)
  have hcont : ContinuousAt f x :=
    (continuousAt_const.add (hrep hδα₁ hx.2)).sub (continuousAt_const.add (hrep hδα hx.1))
  have hzero : ∀ z, ((f z : ℝ) : AddCircle α) = 0 := fun z => by
    simp only [hf, AddCircle.coe_sub, AddCircle.coe_add, coe_angRep]; abel
  refine ⟨snRot (f x), ?_⟩
  filter_upwards [eventually_eq_of_coe_eq_zero hα hcont hzero] with z hz
  rw [hypSectorChart_apply, hypSectorChart_apply, snRot_smul_hypPlaneEmb]
  congr 3
  rw [← hz, ← AddCircle.coe_add]
  congr 1
  simp only [hf]; ring

end HypPlaneCone

/-! ## 6. The model cone as a singular `(G_n, S_n)`-structure -/

open HypPlaneCone in
/-- The atlas of the model cone: every sector chart of half-angle `δ ≤ min(α/4, π/2)`. -/
def hypConeAtlas (α : ℝ) [Fact (0 < α)] : Set (OpenPartialHomeomorph (HypPlaneCone α) HypSn) :=
  {e | ∃ (φ₀ δ : ℝ) (hδα : δ ≤ α / 4) (hδπ : δ ≤ π / 2), e = hypSectorChart α φ₀ δ hδα hδπ}

open HypPlaneCone in
/-- **The model cone** `hypConeStructure α : SingularChartStructure G_n S_n (HypPlaneCone α)`: the
apex singular, the sector charts as atlas, the changes rotations of `S_n` in `G_n`. -/
def hypConeStructure (α : ℝ) [Fact (0 < α)] :
    SingularChartStructure hypGn HypSn (HypPlaneCone α) where
  sing := {apex}
  atlas := hypConeAtlas α
  compatible := by
    rintro _ ⟨φ₀, δ, h1, h2, rfl⟩ _ ⟨φ₁, δ₁, h3, h4, rfl⟩
    exact hypSectorChart_compat h3 h4
  support_eq := by
    have hα : 0 < α := Fact.out
    ext x
    simp only [support, mem_iUnion, mem_compl_iff, mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨e, ⟨φ₀, δ, h1, h2, rfl⟩, hx⟩ rfl
      rw [hypSectorChart_source] at hx
      exact apex_notMem_sector _ _ hx
    · intro hx
      have hr : 0 < rad x := lt_of_le_of_ne (rad_nonneg x) (fun h => hx (rad_eq_zero.1 h.symm))
      refine ⟨_, ⟨angRep α (HypPlaneCone.dirOf x), min (α / 4) (π / 2), min_le_left _ _, min_le_right _ _,
        rfl⟩, ?_⟩
      rw [hypSectorChart_source]
      exact mem_sector_self hr (lt_min (by linarith) (by linarith [pi_pos]))

theorem hypConeStructure_sing (α : ℝ) [Fact (0 < α)] :
    (hypConeStructure α).sing = {HypPlaneCone.apex} := rfl

/-! ## 7. Hyperbolic cone structures: the definition of record -/

/-- **An unoriented hyperbolic cone structure** on `S` (N45 § 1, non-record): a singular
`(G_n, S_n)`-structure whose every singular point `p` has a cone chart, an isomorphism `φ` of a
neighbourhood of `p` onto an open set of the model cone `HypPlaneCone α` (`α > 0`, the cone angle)
with `p ↦ apex` (the 2-dimensional `IsSingLinePointVia`). Its atlas charts may land in either sheet
of `S_n`; the definition of record, `GX.HypConeStructure`, adds that they land in the upper one
(DEC-290). -/
structure UnorientedHypConeStructure (S : Type*) [TopologicalSpace S] extends
    SingularChartStructure hypGn HypSn S where
  /-- every singular point is a cone point -/
  cone : ∀ p ∈ sing, ∃ (α : ℝ) (_ : Fact (0 < α)) (φ : OpenPartialHomeomorph S (HypPlaneCone α)),
    p ∈ φ.source ∧ φ p = HypPlaneCone.apex ∧
      toSingularChartStructure.IsIso (hypConeStructure α) φ

namespace UnorientedHypConeStructure

variable {S : Type*} [TopologicalSpace S] (A : UnorientedHypConeStructure S)

/-- **The cone points are closed.** -/
theorem isClosed_sing : IsClosed A.sing := A.toSingularChartStructure.isClosed_sing

/-- A cone chart of a cone point `p` meets the singular set in `p` only. -/
theorem source_inter_sing {p : S} {α : ℝ} [Fact (0 < α)]
    {φ : OpenPartialHomeomorph S (HypPlaneCone α)} (hp : p ∈ φ.source)
    (hφp : φ p = HypPlaneCone.apex) (hiso : A.toSingularChartStructure.IsIso (hypConeStructure α) φ) :
    φ.source ∩ A.sing = {p} := by
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxφ, hx⟩
    have h1 : φ x ∈ (hypConeStructure α).sing := (hiso.1 x hxφ).2 hx
    exact φ.injOn hxφ hp (h1.trans hφp.symm)
  · intro hx
    rw [hx]
    exact ⟨hp, (hiso.1 p hp).1 hφp⟩

/-- **The cone points are discrete.** -/
theorem discreteTopology_sing : DiscreteTopology A.sing := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨p, hp⟩
  obtain ⟨α, _, φ, hpφ, hφp, hiso⟩ := A.cone p hp
  refine isOpen_induced_iff.2 ⟨φ.source, φ.open_source, ?_⟩
  ext ⟨x, hx⟩
  have h := A.source_inter_sing hpφ hφp hiso
  simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
  constructor
  · intro hxφ
    have : x ∈ φ.source ∩ A.sing := ⟨hxφ, hx⟩
    rw [h] at this; exact this
  · rintro rfl; exact hpφ

/-- **A compatible metric** (the DEC-84 pattern): every point has a neighbourhood on which the
distance is the model distance read in one chart, an atlas chart (the distance `GX.hypSnDist` of
`S_n`) or a cone chart (the distance of `HypPlaneCone α`). -/
def IsConeMetric {S : Type*} [MetricSpace S] (A : UnorientedHypConeStructure S) : Prop :=
  ∀ x : S, ∃ V ∈ 𝓝 x,
    (∃ e ∈ A.atlas, V ⊆ e.source ∧ ∀ a ∈ V, ∀ b ∈ V, dist a b = hypSnDist (e a) (e b)) ∨
    (∃ (α : ℝ) (_ : Fact (0 < α)) (φ : OpenPartialHomeomorph S (HypPlaneCone α)),
      V ⊆ φ.source ∧ A.toSingularChartStructure.IsIso (hypConeStructure α) φ ∧
        ∀ a ∈ V, ∀ b ∈ V, dist a b = dist (φ a) (φ b))

/-- **Upper (time-oriented)**: every atlas chart lands in the upper sheet `{x₀ > 0}` of `S_n`. On
that sheet the normal `n` is future (`kTime p n = x₀`); on the lower sheet it is past. -/
def IsUpper : Prop := ∀ e ∈ A.atlas, ∀ x ∈ e.source, e x ∈ hypUpper

end UnorientedHypConeStructure

/-- **A hyperbolic cone structure** on `S` (the definition of record, N45 § 1, DEC-290): an
unoriented hyperbolic cone structure (`GX.UnorientedHypConeStructure`: a singular
`(G_n, S_n)`-structure with a cone chart onto `HypPlaneCone α` at every singular point) whose atlas
charts land in the upper sheet `GX.hypUpper = {x₀ > 0}` of `S_n` (time-oriented: the normal
evolution runs to the future). -/
structure HypConeStructure (S : Type*) [TopologicalSpace S] extends
    UnorientedHypConeStructure S where
  /-- every atlas chart lands in the upper sheet (DEC-290) -/
  upper : ∀ e ∈ atlas, ∀ x ∈ e.source, e x ∈ hypUpper

namespace HypConeStructure

variable {S : Type*} [TopologicalSpace S] (A : HypConeStructure S)

/-- **A hyperbolic cone structure of record is upper** (the field `upper`). -/
theorem isUpper : A.IsUpper := A.upper

end HypConeStructure

/-! ## 8. Instances -/

namespace HypPlaneCone

variable (α : ℝ) [Fact (0 < α)]

/-- **The model cone is a hyperbolic cone structure** with one cone point, the apex, of angle `α`
(the cone chart the identity): the printed « one cone point ». It is upper: its sector charts land
in the upper sheet (`GX.hypPlaneEmb_fst_pos`). -/
def selfConeStructure : HypConeStructure (HypPlaneCone α) where
  toSingularChartStructure := hypConeStructure α
  cone p hp := ⟨α, inferInstance, OpenPartialHomeomorph.refl _, mem_univ p, hp,
    (hypConeStructure α).isIso_refl⟩
  upper := by
    rintro _ ⟨φ₀, δ, h1, h2, rfl⟩ x -
    rw [hypSectorChart_apply]
    exact hypPlaneEmb_fst_pos _

theorem selfConeStructure_sing : (selfConeStructure α).sing = {apex} := rfl

/-- **Its metric is compatible**: off the apex through a sector chart (an isometry onto its image
in `S_n`), at the apex through the identity. -/
theorem isConeMetric_self : (selfConeStructure α).IsConeMetric := by
  have hα : 0 < α := Fact.out
  intro x
  by_cases hx : x = apex
  · exact ⟨univ, univ_mem, Or.inr ⟨α, inferInstance, OpenPartialHomeomorph.refl _,
      subset_univ _, (hypConeStructure α).isIso_refl, fun _ _ _ _ => rfl⟩⟩
  · have hr : 0 < rad x := lt_of_le_of_ne (rad_nonneg x) (fun h => hx (rad_eq_zero.1 h.symm))
    have hδ : 0 < min (α / 4) (π / 2) := lt_min (by linarith) (by linarith [pi_pos])
    refine ⟨sector α (angRep α (dirOf x)) (min (α / 4) (π / 2)),
      (isOpen_sector _ _).mem_nhds (mem_sector_self hr hδ), Or.inl ⟨_,
        ⟨angRep α (dirOf x), min (α / 4) (π / 2), min_le_left _ _, min_le_right _ _, rfl⟩,
        by rw [hypSectorChart_source], fun a ha b hb => (hypSnDist_hypSectorChart ha hb).symm⟩⟩

end HypPlaneCone

/-- **`S_n` with no cone point, unoriented**: the identity chart, on both sheets. It is not upper
(a point of the lower sheet is its own image); the record instances on `S_n` and on the upper
sheet are `GX.hypSnUpperStructure` and `GX.hypPlaneUpperStructure`. -/
def hypSnConeStructure : UnorientedHypConeStructure HypSn where
  sing := ∅
  atlas := {OpenPartialHomeomorph.refl HypSn}
  compatible e he e' he' := by
    rw [mem_singleton_iff] at he he'
    subst he he'
    exact symm_trans_mem_gxGroupoid fun _ _ =>
      ⟨1, Eventually.of_forall fun z => (one_smul hypGn z).symm⟩
  support_eq := by simp [support]
  cone _ h := absurd h (notMem_empty _)

/-- **The upper plane**: `HypPlaneCone (2π)` with no cone point, the one chart `hypPlaneOPH`
onto the upper sheet; a hyperbolic cone structure of record. -/
def hypPlaneUpperStructure : HypConeStructure (HypPlaneCone (2 * π)) where
  sing := ∅
  atlas := {hypPlaneOPH}
  compatible e he e' he' := by
    rw [mem_singleton_iff] at he he'
    subst he he'
    exact symm_trans_mem_gxGroupoid fun _ _ =>
      ⟨1, Eventually.of_forall fun z => (one_smul hypGn _).symm⟩
  support_eq := by simp [support, hypPlaneOPH]
  cone _ h := absurd h (notMem_empty _)
  upper := by
    rintro e he x -
    rw [show e = hypPlaneOPH from he]
    exact hypPlaneEmb_fst_pos x

/-- `S_n` is symmetric: `x ∈ S_n → −x ∈ S_n`. -/
theorem neg_mem_hypSnSet {x : KAmb 2} (hx : x ∈ hypSnSet) : -x ∈ hypSnSet := by
  rw [mem_hypSnSet_iff] at hx ⊢
  refine ⟨?_, ?_⟩
  · show -x.2.1 = 0
    rw [hx.1, neg_zero]
  · show (-x.1) ^ 2 - ‖-x.2.2‖ ^ 2 = 1
    rw [neg_sq, norm_neg]
    exact hx.2

/-- The antipodal map `z ↦ −z` of `S_n`, exchanging its two sheets. -/
def hypSnNeg : HypSn ≃ₜ HypSn where
  toFun z := ⟨-(z : KAmb 2), neg_mem_hypSnSet z.2⟩
  invFun z := ⟨-(z : KAmb 2), neg_mem_hypSnSet z.2⟩
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)
  continuous_toFun := (continuous_subtype_val.neg).subtype_mk _
  continuous_invFun := (continuous_subtype_val.neg).subtype_mk _

/-- The lower sheet `{x₀ < 0}` of `S_n`, an open set. -/
def hypLower : Set HypSn := {z | (z : KAmb 2).1 < 0}

theorem isOpen_hypLower : IsOpen hypLower :=
  isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const

/-- `S_n` is the union of its two sheets: `x₀² = 1 + ‖y‖² ≥ 1`. -/
theorem mem_hypUpper_or_mem_hypLower (z : HypSn) : z ∈ hypUpper ∨ z ∈ hypLower := by
  obtain ⟨-, h1⟩ := mem_hypSnSet_iff.1 z.2
  rcases lt_trichotomy (z : KAmb 2).1 0 with h | h | h
  · exact Or.inr h
  · exfalso; rw [h] at h1; nlinarith [sq_nonneg ‖(z : KAmb 2).2.2‖]
  · exact Or.inl h

/-- The upper chart of `S_n`: the identity on the upper sheet. -/
def hypSnUpperChart : OpenPartialHomeomorph HypSn HypSn :=
  (OpenPartialHomeomorph.refl HypSn).restrOpen hypUpper isOpen_hypUpper

/-- The lower chart of `S_n`: the antipodal map on the lower sheet, onto the upper sheet. -/
def hypSnLowerChart : OpenPartialHomeomorph HypSn HypSn :=
  hypSnNeg.toOpenPartialHomeomorph.restrOpen hypLower isOpen_hypLower

theorem hypSnUpperChart_source : hypSnUpperChart.source = hypUpper := by
  simp [hypSnUpperChart]

theorem hypSnLowerChart_source : hypSnLowerChart.source = hypLower := by
  simp [hypSnLowerChart]

/-- **`S_n` with no cone point, as a structure of record**: both sheets, each charted onto the upper
sheet (the identity on the upper sheet, the antipodal map on the lower one). -/
def hypSnUpperStructure : HypConeStructure HypSn where
  sing := ∅
  atlas := {hypSnUpperChart, hypSnLowerChart}
  compatible e he e' he' := by
    refine symm_trans_mem_gxGroupoid fun x hx => ?_
    have hU := hypSnUpperChart_source
    have hL := hypSnLowerChart_source
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact ⟨1, Eventually.of_forall fun z => (one_smul hypGn _).symm⟩
    · rw [hU, hL] at hx
      have h1 : 0 < (x : KAmb 2).1 := hx.1
      have h2 : (x : KAmb 2).1 < 0 := hx.2
      linarith
    · rw [hU, hL] at hx
      have h1 : (x : KAmb 2).1 < 0 := hx.1
      have h2 : 0 < (x : KAmb 2).1 := hx.2
      linarith
    · exact ⟨1, Eventually.of_forall fun z => (one_smul hypGn _).symm⟩
  support_eq := by
    ext z
    simp only [support, mem_iUnion, compl_empty, mem_univ, iff_true, exists_prop]
    rcases mem_hypUpper_or_mem_hypLower z with h | h
    · exact ⟨hypSnUpperChart, Or.inl rfl, by rw [hypSnUpperChart_source]; exact h⟩
    · exact ⟨hypSnLowerChart, Or.inr rfl, by rw [hypSnLowerChart_source]; exact h⟩
  cone _ h := absurd h (notMem_empty _)
  upper := by
    rintro e (rfl | rfl) x hx
    · rw [hypSnUpperChart_source] at hx; exact hx
    · rw [hypSnLowerChart_source] at hx
      show 0 < -(x : KAmb 2).1
      have : (x : KAmb 2).1 < 0 := hx
      linarith

/-- The instances, at the angles `π`, `2π`, `3π`: each model cone is a hyperbolic cone structure
with one cone point and a compatible metric. -/
theorem exists_hypConeStructure_instances :
    (∃ A : HypConeStructure (HypPlaneCone π), A.sing = {HypPlaneCone.apex} ∧ A.IsConeMetric) ∧
    (∃ A : HypConeStructure (HypPlaneCone (2 * π)), A.sing = {HypPlaneCone.apex} ∧
      A.IsConeMetric) ∧
    (∃ A : HypConeStructure (HypPlaneCone (3 * π)), A.sing = {HypPlaneCone.apex} ∧
      A.IsConeMetric) ∧
    (∃ A : HypConeStructure HypSn, A.sing = ∅) := by
  haveI : Fact (0 < π) := ⟨pi_pos⟩
  haveI : Fact (0 < 3 * π) := ⟨by positivity⟩
  exact ⟨⟨_, HypPlaneCone.selfConeStructure_sing π, HypPlaneCone.isConeMetric_self π⟩,
    ⟨_, HypPlaneCone.selfConeStructure_sing (2 * π), HypPlaneCone.isConeMetric_self (2 * π)⟩,
    ⟨_, HypPlaneCone.selfConeStructure_sing (3 * π), HypPlaneCone.isConeMetric_self (3 * π)⟩,
    ⟨hypSnUpperStructure, rfl⟩⟩

end GX
