import GX.Lorentz.LineStaticChart
import GX.Lorentz.ConeSliceRegular
import GX.BTZ.Causality

/-!
# BBS § 6, the static chart of a time-like line at `κ = −1`, its causal half on the regular part: the static chart of `GX.Lorentz.LineStaticChart`, restricted to the regular points of the ball about the vertex of `e(𝔢(L))`, is a `Causal.ChartIso` from every Causality of record onto `Causal.staticCausality H_α`, and its static time is a local time function there

Target `T-bbs-s6-line-time` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no `\label`, so
nothing is marked; route `papers/bbs/NOTES-3+1.md` N38 § 5, N37 § 5, N36 § 5; DEC-213, DEC-214).
Imports the strict `GX.Lorentz.LineStaticChart`, `GX.Lorentz.ConeSliceRegular` and
`GX.BTZ.Causality` only. **0 `sorry`**, standard axioms only. The whole ball (the line points)
is `GX.Lorentz.LineStaticCausalLine` (1 `sorry`).

> The same map is a `Causal.ChartIso` from the Causality of record of `e(𝔢(L))` (near the vertex)
> onto `staticCausality (SphHemiCone α)`. The regular points go through `exists_isIso_adsCover`,
> `adsCoverCausality_iff_static` and a sector isometry of `H_α` with `AdSHemi 2`. The line points
> go through `TimelikeCausality`. (N38 § 5)

## Main declarations

In the model `e(𝔢(L))` of a time-like `(Γ_p, ℓ(p))`-circle `C`, angle data `A : Δ.PushAngle`,
`α = C.coneAngle`, every Causality `C'` with `C'.toPrecausality` the precausality of record of
`Δ.liftedSusp.kSuspStructure (−1)`:

* **The chart** `GX.GammaLinkCircle.DevData.PushAngle.lineStaticChart`: `lineStaticHomeo` as an
  open partial homeomorphism `Susp.ball ε → staticWin ε ⊆ ℝ × H_α`.
* **Sectors** (model-free): `GX.SphHemiCone.sectorPH α β φ₀ δ`, `(σ, φ₀ + r) ↦ (σ, φ₀ + r)` from
  the sector `|r| < δ` of `H_α` onto that of `H_β`, an isometry for `δ ≤ α/4, β/4`
  (`GX.SphHemiCone.dist_sectorMap`); `GX.chartIso_prod_of_dist_eq`: `(t, x) ↦ (t, f x)` is a
  `Causal.ChartIso` of static spacetimes for every distance-preserving open partial
  homeomorphism `f`.
* **The regular points** — `…PushAngle.pushGr_M_static` (the graph point over
  `(sin t / cos σ, tan σ, φ)` is `diag(1, F) π(t, tan σ e^{iφ})`, `π : ũAdS₃ → X₋₁`);
  `…PushAngle.regChart` (the static chart, a sector map into `ℝ × H_{2π}`, `H_{2π} ≅ AdSHemi 2`,
  `adsStaticHomeo⁻¹`); **`…PushAngle.isIso_regChart`** (an isomorphism of singular AdS structures
  onto an open set of `ũAdS₃`); `…PushAngle.exists_isoNear_reg`; and
  **`…PushAngle.chartIso_lineStaticChart_reg`**: the static chart restricted to the regular part
  of the ball is a `Causal.ChartIso C' (Causal.staticCausality H_α)`.
* **The local time function** — `GX.staticTime_of_chartIso` (model-free: the time of a static
  chart isomorphism does not decrease along `≤_U`, increases strictly between distinct points and
  along `≪_U`); **`…PushAngle.lineStaticTime_reg`** (every open `U` of regular points of the ball).
* **The line in static coordinates** (a first step for the line points) —
  `GX.kle_adsCoverMap_axis_iff`, `GX.kle_adsCoverMap_to_axis_iff` (`KLe (−1)` between `π(θ, 0)` and
  `π(t, tan σ e^{iφ})` is `σ ≤ ±(t − θ)` for `|t − θ| < π/2`), `…PushAngle.lineVal_eq_kLin`
  (`lineVal (singLine s) = diag(1, F) π(θ_p(s), 0)`) and `…PushAngle.kle_lineVal_iff_static`: read in
  the frame, the line point of proper time `θ` and a point `z` of a sector chart are `KLe`-related
  iff `d(apex, x) ≤ ±(t − θ)`, `(t, x)` the static coordinates of `z`.
* **Small radii** — `…PushAngle.exists_lineStatic_radius'`: with `ε₀ √(−Q(p)) ≤ 2` every line point
  of the ball is on the arc `cos θ ≥ 0`, the clause `LineStaticChart` assumed
  (`GX.cos_lineTheta_nonneg`, `GX.singLine_r_coe`).
* **Instance** — `GX.GammaLinkCircle.DevData.exists_lineStaticCausal_instance`: the elliptic
  circle of cone angle `π`, with `adsTimelikeCausality`; the regular part of the ball is non-empty.

## Hypothesis checklist

| N38 § 5 / the target | here |
|---|---|
| the Causality of record of `e(𝔢(L))` | ✓ every `C'` with `C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (−1)).precausality` (`adsTimelikeCausality` is one) |
| « the same map » as T-bbs-s6-line-static-homeo | ✓ `lineStaticChart` is `lineStaticHomeo` |
| onto `staticCausality (SphHemiCone α)`, `α` the cone angle | ✓ `[Fact (0 < C.coneAngle)]`, always inhabited (`…fact_coneAngle_pos`) |
| regular points: `exists_isIso_adsCover`, `adsCoverCausality_iff_static`, a sector isometry | ✓ with an explicit isomorphism `regChart` in place of `exists_isIso_adsCover` (whose lift is not static) |
| line points | not here: `GX.Lorentz.LineStaticCausalLine` |
| `t` strictly increasing along the causal curves of record | ✓ on the regular part |

## SCOPE (disclosed)

* **(a) Regular part only.** The `ChartIso` is that of the chart restricted to `ball ∖ 𝓛`; its
  extension through the line is `GX.Lorentz.LineStaticCausalLine` (one `sorry`).
* **(b) `TimelikeCausality` is not used in the proofs** (the instance takes `adsTimelikeCausality`);
  the regular points are read through `ũAdS₃`.
* **(c) Not here.** Push-up and the cone slice at a line point, which follow from the
  whole-ball `ChartIso` by `pushUpOn_of_chartIso`, `coneSlice_of_chartIso`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the three strict imports.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-! ## Representatives on a circle -/

section AngRep
variable (p : ℝ) [hp : Fact (0 < p)]

/-- The representative in `[−p/2, p/2[` of a point of `ℝ/pℤ`. -/
def angRep (θ : AddCircle p) : ℝ := (AddCircle.equivIco p (-(p / 2)) θ : ℝ)

variable {p}

theorem coe_angRep (θ : AddCircle p) : ((angRep p θ : ℝ) : AddCircle p) = θ :=
  AddCircle.coe_equivIco

theorem angRep_mem (θ : AddCircle p) : angRep p θ ∈ Ico (-(p / 2)) (-(p / 2) + p) :=
  (AddCircle.equivIco p (-(p / 2)) θ).2

theorem abs_angRep_le (θ : AddCircle p) : |angRep p θ| ≤ p / 2 := by
  have h := angRep_mem θ
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem norm_eq_abs_angRep (θ : AddCircle p) : ‖θ‖ = |angRep p θ| := by
  conv_lhs => rw [← coe_angRep θ]
  rw [AddCircle.norm_coe_eq_abs_iff p hp.out.ne', abs_of_pos hp.out]
  exact abs_angRep_le θ

theorem angRep_coe {r : ℝ} (hr : |r| < p / 2) : angRep p (r : AddCircle p) = r := by
  unfold angRep
  rw [AddCircle.equivIco_coe_of_mem]
  rw [abs_lt] at hr
  constructor <;> linarith [hr.1, hr.2]

theorem continuousAt_angRep {θ : AddCircle p} (hθ : ‖θ‖ < p / 2) :
    ContinuousAt (angRep p) θ := by
  have hne : θ ≠ ((-(p / 2) : ℝ) : AddCircle p) := by
    intro h
    rw [h, AddCircle.norm_coe_eq_abs_iff p hp.out.ne' |>.2 (by
      rw [abs_neg, abs_of_pos (half_pos hp.out), abs_of_pos hp.out])] at hθ
    rw [abs_neg, abs_of_pos (half_pos hp.out)] at hθ
    exact lt_irrefl _ hθ
  exact continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco p _ hne)

end AngRep

/-! ## The direction off the apex -/

namespace SphHemiConePoint
variable {α : ℝ}

theorem eq_of_dist_eq_zero_of_σ_pos {p q : SphHemiConePoint α} (hp : 0 < p.σ)
    (h : dist p q = 0) : p = q := by
  have hσ : p.σ = q.σ := sub_eq_zero.1 (abs_nonpos_iff.1 ((abs_σ_sub_le_dist p q).trans h.le))
  rw [dist_def, ← hσ, sphLaw, Real.arccos_eq_zero] at h
  have hs : 0 < Real.sin p.σ := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [p.σ_lt, Real.pi_pos])
  have h2 := Real.sin_sq_add_cos_sq p.σ
  have hc : 1 ≤ Real.cos (angDist p.θ q.θ) := by
    by_contra hn
    rw [not_le] at hn
    have : Real.sin p.σ * Real.sin p.σ * Real.cos (angDist p.θ q.θ) <
        Real.sin p.σ * Real.sin p.σ := by
      have := mul_pos hs hs
      nlinarith
    nlinarith
  have ha0 := angDist_nonneg p.θ q.θ
  have ha1 := angDist_le_pi p.θ q.θ
  have hz : angDist p.θ q.θ = 0 := by
    by_contra hn
    have hpos : 0 < angDist p.θ q.θ := lt_of_le_of_ne ha0 (Ne.symm hn)
    have : Real.cos (angDist p.θ q.θ) < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ha1 hpos
    linarith
  have hθ : p.θ = q.θ := by
    unfold angDist at hz
    rcases min_choice ‖p.θ - q.θ‖ Real.pi with h' | h'
    · rw [h'] at hz; exact sub_eq_zero.1 (norm_eq_zero.1 hz)
    · rw [h'] at hz; exact absurd hz Real.pi_ne_zero
  exact SphHemiConePoint.ext hσ hθ

end SphHemiConePoint


namespace SphHemiCone
variable {α : ℝ}

/-- **The direction** of a point of `H_α` (`0` at the apex, where it is not defined). -/
def dirOf (x : SphHemiCone α) : AddCircle α :=
  SeparationQuotient.lift (fun p : SphHemiConePoint α => if p.σ = 0 then 0 else p.θ)
    (fun p q h => by
      have hd : dist p q = 0 := Metric.inseparable_iff.1 h
      by_cases hp : p.σ = 0
      · have hq : q.σ = 0 := by
          rw [SphHemiConePoint.dist_of_σ_eq_zero hp] at hd; exact hd
        simp [hp, hq]
      · rw [SphHemiConePoint.eq_of_dist_eq_zero_of_σ_pos
          (lt_of_le_of_ne p.σ_nonneg (Ne.symm hp)) hd]) x

theorem dirOf_mk {p : SphHemiConePoint α} (hp : 0 < p.σ) : dirOf (mk p) = p.θ := by
  show (if p.σ = 0 then 0 else p.θ) = p.θ
  rw [if_neg hp.ne']

theorem continuousAt_dirOf {x : SphHemiCone α} (hx : 0 < rad x) : ContinuousAt dirOf x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [rad_mk] at hx
  show ContinuousAt (SeparationQuotient.lift _ _) (SeparationQuotient.mk p)
  rw [SeparationQuotient.continuousAt_lift]
  have hev : ∀ᶠ q in 𝓝 p, (if q.σ = 0 then (0 : AddCircle α) else q.θ) = q.θ := by
    filter_upwards [(SphHemiConePoint.lipschitzWith_σ (α := α)).continuous.continuousAt.eventually
      (lt_mem_nhds hx)] with q hq
    rw [if_neg hq.ne']
  exact ((SphHemiConePoint.continuousAt_θ hx).congr (hev.mono fun q hq => hq.symm))

/-- Off the apex, a point is given by its radius and its direction. -/
theorem mk_rad_dirOf {x : SphHemiCone α} (hx : 0 < rad x) :
    mk ⟨rad x, dirOf x, rad_nonneg x, rad_lt x⟩ = x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [rad_mk] at hx
  congr 1
  exact SphHemiConePoint.ext (rad_mk p) (dirOf_mk hx)

theorem continuous_rad : Continuous (rad : SphHemiCone α → ℝ) :=
  continuous_const.dist continuous_id

end SphHemiCone


/-! ## Sectors of `H_α` and `H_β` -/

namespace SphHemiCone

variable {α β : ℝ}

/-- **The open sector** of half-angle `δ` about the direction `φ₀`, the apex removed. -/
def sector (α φ₀ δ : ℝ) : Set (SphHemiCone α) :=
  {x | 0 < rad x ∧ ‖dirOf x - (φ₀ : AddCircle α)‖ < δ}

theorem isOpen_sector (φ₀ δ : ℝ) : IsOpen (sector α φ₀ δ) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have h1 : ∀ᶠ y in 𝓝 x, 0 < rad y := continuous_rad.continuousAt.eventually (lt_mem_nhds hx.1)
  have h2 : ∀ᶠ y in 𝓝 x, ‖dirOf y - (φ₀ : AddCircle α)‖ < δ :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.comp
      (continuousAt_dirOf hx.1)).eventually (gt_mem_nhds hx.2)
  exact h1.and h2

variable [Fact (0 < α)]

/-- **The sector map** `H_α → H_β` about `φ₀`: the radius kept, the direction `φ₀ + r`
(`r ∈ [−α/2, α/2[` the representative of the direction relative to `φ₀`) read modulo `β`. -/
def sectorMap (α β φ₀ : ℝ) [Fact (0 < α)] (x : SphHemiCone α) : SphHemiCone β :=
  mk ⟨rad x, ((φ₀ + angRep α (dirOf x - φ₀) : ℝ) : AddCircle β), rad_nonneg x, rad_lt x⟩

theorem rad_sectorMap (φ₀ : ℝ) (x : SphHemiCone α) : rad (sectorMap α β φ₀ x) = rad x :=
  rad_mk _

theorem dirOf_sectorMap (φ₀ : ℝ) {x : SphHemiCone α} (hx : 0 < rad x) :
    dirOf (sectorMap α β φ₀ x) = ((φ₀ + angRep α (dirOf x - φ₀) : ℝ) : AddCircle β) :=
  dirOf_mk hx

variable [Fact (0 < β)]

theorem sectorMap_mem {φ₀ δ : ℝ} (hδβ : δ ≤ β / 4) {x : SphHemiCone α}
    (hx : x ∈ sector α φ₀ δ) : sectorMap α β φ₀ x ∈ sector β φ₀ δ := by
  refine ⟨by rw [rad_sectorMap]; exact hx.1, ?_⟩
  rw [dirOf_sectorMap φ₀ hx.1, AddCircle.coe_add, add_sub_cancel_left]
  have hr : |angRep α (dirOf x - φ₀)| < δ := by rw [← norm_eq_abs_angRep]; exact hx.2
  rw [(AddCircle.norm_coe_eq_abs_iff β (Fact.out : 0 < β).ne').2 (by
    rw [abs_of_pos (Fact.out : 0 < β)]; linarith [(Fact.out : 0 < β)])]
  exact hr

theorem sectorMap_sectorMap {φ₀ δ : ℝ} (hδβ : δ ≤ β / 4) {x : SphHemiCone α}
    (hx : x ∈ sector α φ₀ δ) : sectorMap β α φ₀ (sectorMap α β φ₀ x) = x := by
  have hr : |angRep α (dirOf x - φ₀)| < δ := by rw [← norm_eq_abs_angRep]; exact hx.2
  conv_rhs => rw [← mk_rad_dirOf hx.1]
  show mk ⟨rad (sectorMap α β φ₀ x), ((φ₀ + angRep β (dirOf (sectorMap α β φ₀ x) - φ₀) : ℝ) :
    AddCircle α), rad_nonneg _, rad_lt _⟩ = _
  congr 1
  refine SphHemiConePoint.ext (rad_sectorMap φ₀ x) ?_
  show ((φ₀ + angRep β (dirOf (sectorMap α β φ₀ x) - φ₀) : ℝ) : AddCircle α) = dirOf x
  have e : (((φ₀ + angRep α (dirOf x - φ₀) : ℝ) : AddCircle β) - (φ₀ : AddCircle β)) =
      ((angRep α (dirOf x - φ₀) : ℝ) : AddCircle β) := by
    rw [AddCircle.coe_add]; abel
  rw [dirOf_sectorMap φ₀ hx.1, e, angRep_coe (by linarith [(Fact.out : 0 < β)]),
    AddCircle.coe_add, coe_angRep]
  abel

/-- **The sector map is an isometry on the sector** (`δ ≤ α/4, β/4`). -/
theorem dist_sectorMap {φ₀ δ : ℝ} (hδα : δ ≤ α / 4) (hδβ : δ ≤ β / 4) {x y : SphHemiCone α}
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
  rw [dist_mk, dist_mk, SphHemiConePoint.dist_def, SphHemiConePoint.dist_def]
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

end SphHemiCone


/-! ## Static spacetimes over isometric open sets -/

section StaticIsometry

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A curve of the static spacetime over `X` inside `U` is carried by an isometric `f` to a curve
over `Y` of the same Lipschitz constant, inside the image of `U`. -/
theorem staticCurve_map (f : X → Y) {S : Set X} (hf : ∀ a ∈ S, ∀ b ∈ S, dist (f a) (f b) = dist a b)
    {U : Set (ℝ × X)} (hU : ∀ z ∈ U, z.2 ∈ S) {L : ℝ} {γ : ℝ → X} {a b : ℝ}
    (h : Causal.StaticCurve L U γ a b) :
    Causal.StaticCurve L ((fun z : ℝ × X => (z.1, f z.2)) '' U) (f ∘ γ) a b := by
  refine ⟨fun τ hτ τ' hτ' => ?_, fun τ hτ => ⟨(τ, γ τ), h.mem τ hτ, rfl⟩⟩
  rw [Function.comp_apply, Function.comp_apply,
    hf _ (hU _ (h.mem τ hτ)) _ (hU _ (h.mem τ' hτ'))]
  exact h.lip τ hτ τ' hτ'

/-- **The static spacetimes over two metric spaces are isomorphic over an isometry of open sets**:
`(t, x) ↦ (t, f x)` is a chart isomorphism of `Causal.staticCausality X` onto
`Causal.staticCausality Y`, for every open partial homeomorphism `f` preserving distances on its
source. -/
theorem chartIso_prod_of_dist_eq [Causal.GeodesicSpace X] [Causal.GeodesicSpace Y]
    (f : OpenPartialHomeomorph X Y)
    (hf : ∀ a ∈ f.source, ∀ b ∈ f.source, dist (f a) (f b) = dist a b) :
    Causal.ChartIso (Causal.staticCausality X) (Causal.staticCausality Y)
      ((OpenPartialHomeomorph.refl ℝ).prod f) := by
  intro U hU p hp q hq
  set Φ := (OpenPartialHomeomorph.refl ℝ).prod f
  have hUs : ∀ z ∈ (U : Set (ℝ × X)), z.2 ∈ f.source := fun z hz => (hU hz).2
  have hΦ : ∀ z : ℝ × X, Φ z = (z.1, f z.2) := fun z => rfl
  have himg : ((Causal.chartImage Φ U : TopologicalSpace.Opens (ℝ × Y)) : Set (ℝ × Y)) =
      (fun z : ℝ × X => (z.1, f z.2)) '' U := by
    rw [Causal.coe_chartImage_of_le hU]
    rfl
  -- the converse map on curves
  have hback : ∀ {L : ℝ} {δ : ℝ → Y} {a b : ℝ},
      Causal.StaticCurve L ((fun z : ℝ × X => (z.1, f z.2)) '' U) δ a b →
        Causal.StaticCurve L U (f.symm ∘ δ) a b ∧ ∀ τ ∈ Icc a b, f (f.symm (δ τ)) = δ τ := by
    intro L δ a b h
    have hpre : ∀ τ ∈ Icc a b, (τ, f.symm (δ τ)) ∈ (U : Set (ℝ × X)) ∧
        f.symm (δ τ) ∈ f.source ∧ f (f.symm (δ τ)) = δ τ := by
      intro τ hτ
      obtain ⟨z, hz, hze⟩ := h.mem τ hτ
      have h1 : z.1 = τ := congrArg Prod.fst hze
      have h2 : f z.2 = δ τ := congrArg Prod.snd hze
      have h3 : f.symm (δ τ) = z.2 := by rw [← h2]; exact f.left_inv (hUs z hz)
      refine ⟨?_, by rw [h3]; exact hUs z hz, by rw [h3, h2]⟩
      rw [h3, ← h1]; exact hz
    refine ⟨⟨fun τ hτ τ' hτ' => ?_, fun τ hτ => (hpre τ hτ).1⟩, fun τ hτ => (hpre τ hτ).2.2⟩
    rw [Function.comp_apply, Function.comp_apply, ← hf _ (hpre τ hτ).2.1 _ (hpre τ' hτ').2.1,
      (hpre τ hτ).2.2, (hpre τ' hτ').2.2]
    exact h.lip τ hτ τ' hτ'
  have hpe : f.symm (f p.2) = p.2 := f.left_inv (hUs p hp)
  have hqe : f.symm (f q.2) = q.2 := f.left_inv (hUs q hq)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h1, γ, hγp, hγq, hγ⟩ := h
    show Causal.staticLe _ (Φ p) (Φ q)
    rw [himg, hΦ, hΦ]
    exact ⟨h1, f ∘ γ, by simp [hγp], by simp [hγq], staticCurve_map f hf hUs hγ⟩
  · have h' : Causal.staticLe ((fun z : ℝ × X => (z.1, f z.2)) '' U) (p.1, f p.2) (q.1, f q.2) := by
      rw [← himg]; exact h
    obtain ⟨h1, δ, hδp, hδq, hδ⟩ := h'
    obtain ⟨hc, -⟩ := hback hδ
    exact ⟨h1, f.symm ∘ δ, by simp only [Function.comp_apply]; rw [hδp, hpe],
      by simp only [Function.comp_apply]; rw [hδq, hqe], hc⟩
  · obtain ⟨h1, L, hL, γ, hγp, hγq, hγ⟩ := h
    show Causal.staticLt _ (Φ p) (Φ q)
    rw [himg, hΦ, hΦ]
    exact ⟨h1, L, hL, f ∘ γ, by simp [hγp], by simp [hγq], staticCurve_map f hf hUs hγ⟩
  · have h' : Causal.staticLt ((fun z : ℝ × X => (z.1, f z.2)) '' U) (p.1, f p.2) (q.1, f q.2) := by
      rw [← himg]; exact h
    obtain ⟨h1, L, hL, δ, hδp, hδq, hδ⟩ := h'
    obtain ⟨hc, -⟩ := hback hδ
    exact ⟨h1, L, hL, f.symm ∘ δ, by simp only [Function.comp_apply]; rw [hδp, hpe],
      by simp only [Function.comp_apply]; rw [hδq, hqe], hc⟩

/-- **The time of a static chart is a time function** for the causality it is an isomorphism
from: along `≤_U` it does not decrease and increases strictly between distinct points, along
`≪_U` it increases strictly (`U` in the source). -/
theorem staticTime_of_chartIso [Causal.GeodesicSpace X] {M : Type*} [TopologicalSpace M]
    {C : Causal.Causality M} {e : OpenPartialHomeomorph M (ℝ × X)}
    (he : Causal.ChartIso C (Causal.staticCausality X) e)
    {U : TopologicalSpace.Opens M} (hU : U ≤ Causal.chartSource e) {x y : M} :
    (C.le U x y → (e x).1 ≤ (e y).1 ∧ (x ≠ y → (e x).1 < (e y).1)) ∧
      (C.lt U x y → (e x).1 < (e y).1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hx := C.le_mem_left h
    have hy := C.le_mem_right h
    have h' : Causal.staticLe _ (e x) (e y) := ((he U hU x hx y hy).1.1 h)
    have hd := Causal.staticLe.dist_le h'
    have h0 := dist_nonneg (x := (e x).2) (y := (e y).2)
    refine ⟨by linarith, fun hne => lt_of_le_of_ne (by linarith) fun heq => hne ?_⟩
    exact e.injOn (hU hx) (hU hy) (Causal.staticLe.eq_of_fst_eq h' heq)
  · have hx := C.lt_mem_left h
    have hy := C.lt_mem_right h
    have h' : Causal.staticLt _ (e x) (e y) := ((he U hU x hx y hy).2.1 h)
    have hd := Causal.staticLt.dist_lt h'
    linarith [dist_nonneg (x := (e x).2) (y := (e y).2)]

end StaticIsometry


namespace SphHemiCone

variable {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]

/-- **The sector chart** `H_α ⊇ sector → sector ⊆ H_β`, an isometry (`dist_sectorMap`). -/
def sectorPH (α β φ₀ δ : ℝ) [Fact (0 < α)] [Fact (0 < β)] (hδα : δ ≤ α / 4) (hδβ : δ ≤ β / 4) :
    OpenPartialHomeomorph (SphHemiCone α) (SphHemiCone β) where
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

theorem dist_sectorPH {φ₀ δ : ℝ} (hδα : δ ≤ α / 4) (hδβ : δ ≤ β / 4) :
    ∀ x ∈ (sectorPH α β φ₀ δ hδα hδβ).source, ∀ y ∈ (sectorPH α β φ₀ δ hδα hδβ).source,
      dist (sectorPH α β φ₀ δ hδα hδβ x) (sectorPH α β φ₀ δ hδα hδβ y) = dist x y :=
  fun _ hx _ hy => dist_sectorMap hδα hδβ hx hy

end SphHemiCone

local notation "𝕄" => Causal.Minkowski 2

/-- The point `tan σ · e^{iφ}` of `ℝ²`. -/
def polarVec (σ φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (((Real.tan σ : ℝ) : ℂ) * (Circle.exp φ : ℂ))

theorem polarVec_eq (σ φ : ℝ) : polarVec σ φ =
    !₂[((((Real.tan σ : ℝ) : ℂ) * (Circle.exp φ : ℂ))).re,
      ((((Real.tan σ : ℝ) : ℂ) * (Circle.exp φ : ℂ))).im] := by
  unfold polarVec
  ext i
  fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]

theorem norm_polarVec {σ φ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < Real.pi / 2) :
    ‖polarVec σ φ‖ = Real.tan σ := by
  rw [polarVec, LinearIsometryEquiv.norm_map, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 h1.le)]

theorem adsRad_polarVec {σ φ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < Real.pi / 2) :
    adsRad (polarVec σ φ) = 1 / Real.cos σ := by
  have hc : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  rw [adsRad, norm_polarVec h0 h1, one_div, ← Real.inv_sqrt_one_add_tan_sq hc, inv_inv]

/-- **The causal relation of `ũAdS₃` from the axis, in static coordinates**: for `|t − θ| < π/2`,
the axis point `π(θ, 0)` is `KLe`-related to `π(t, tan σ e^{iφ})` iff `σ ≤ t − θ`, i.e. iff the
distance `σ` of the space point to the pole is at most the static time elapsed. -/
theorem kle_adsCoverMap_axis_iff {θ t σ φ : ℝ} (h : |t - θ| < Real.pi / 2) (h0 : 0 ≤ σ)
    (h1 : σ < Real.pi / 2) :
    KLe (-1) (adsCoverMap (AdSCover.mk θ (0 : EuclideanSpace ℝ (Fin 2))))
      (adsCoverMap (AdSCover.mk t (polarVec σ φ))) ↔ σ ≤ t - θ := by
  have hc : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hct : 0 < Real.cos (t - θ) := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 h).1, (abs_lt.1 h).2⟩
  rw [kle_neg_one_iff (adsCoverMap_mem _) (adsCoverMap_mem _)]
  have hR0 : adsRad (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by simp [adsRad]
  have hpol : kPolar (-1) (adsCoverMap (AdSCover.mk θ (0 : EuclideanSpace ℝ (Fin 2))))
      (adsCoverMap (AdSCover.mk t (polarVec σ φ))) = Real.cos (t - θ) / Real.cos σ := by
    simp only [kPolar, adsCoverMap, AdSCover.space_mk, AdSCover.angle_mk, hR0,
      adsRad_polarVec h0 h1, Causal.Flat.minkB, inner_zero_left, Real.cos_sub]
    field_simp
    ring
  have hads : adsTime (adsCoverMap (AdSCover.mk θ (0 : EuclideanSpace ℝ (Fin 2))))
      (adsCoverMap (AdSCover.mk t (polarVec σ φ))) = Real.sin (t - θ) / Real.cos σ := by
    simp only [adsTime, adsCoverMap, AdSCover.space_mk, AdSCover.angle_mk, hR0,
      adsRad_polarVec h0 h1, Real.sin_sub]
    field_simp
  rw [hpol, hads]
  constructor
  · rintro ⟨-, h2, h3⟩
    have hs : 0 ≤ Real.sin (t - θ) := by
      have := mul_nonneg h3 hc.le; rwa [div_mul_cancel₀ _ hc.ne'] at this
    have ht0 : 0 ≤ t - θ := by
      by_contra hn
      rw [not_le] at hn
      have := Real.sin_neg_of_neg_of_neg_pi_lt hn (by linarith [(abs_lt.1 h).1, Real.pi_pos])
      linarith
    have hcos : Real.cos (t - θ) ≤ Real.cos σ := by rwa [div_le_one hc] at h2
    by_contra hn
    rw [not_le] at hn
    have := Real.cos_lt_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) hn
    linarith
  · intro hle
    refine ⟨by have := div_pos hct hc; linarith, ?_, div_nonneg ?_ hc.le⟩
    · rw [div_le_one hc]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [(abs_lt.1 h).2, Real.pi_pos]) hle
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(abs_lt.1 h).2, Real.pi_pos])


/-- The same, the axis point last: `π(t, tan σ e^{iφ})` is `KLe`-related to `π(θ, 0)` iff
`σ ≤ θ − t`. -/
theorem kle_adsCoverMap_to_axis_iff {θ t σ φ : ℝ} (h : |t - θ| < Real.pi / 2) (h0 : 0 ≤ σ)
    (h1 : σ < Real.pi / 2) :
    KLe (-1) (adsCoverMap (AdSCover.mk t (polarVec σ φ)))
      (adsCoverMap (AdSCover.mk θ (0 : EuclideanSpace ℝ (Fin 2)))) ↔ σ ≤ θ - t := by
  have h' : |θ - t| < Real.pi / 2 := by rw [abs_sub_comm]; exact h
  have hc : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hct : 0 < Real.cos (θ - t) := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 h').1, (abs_lt.1 h').2⟩
  rw [kle_neg_one_iff (adsCoverMap_mem _) (adsCoverMap_mem _)]
  have hR0 : adsRad (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by simp [adsRad]
  have hpol : kPolar (-1) (adsCoverMap (AdSCover.mk t (polarVec σ φ)))
      (adsCoverMap (AdSCover.mk θ (0 : EuclideanSpace ℝ (Fin 2)))) =
      Real.cos (θ - t) / Real.cos σ := by
    simp only [kPolar, adsCoverMap, AdSCover.space_mk, AdSCover.angle_mk, hR0,
      adsRad_polarVec h0 h1, Causal.Flat.minkB, inner_zero_right, Real.cos_sub]
    field_simp
    ring
  have hads : adsTime (adsCoverMap (AdSCover.mk t (polarVec σ φ)))
      (adsCoverMap (AdSCover.mk θ (0 : EuclideanSpace ℝ (Fin 2)))) =
      Real.sin (θ - t) / Real.cos σ := by
    simp only [adsTime, adsCoverMap, AdSCover.space_mk, AdSCover.angle_mk, hR0,
      adsRad_polarVec h0 h1, Real.sin_sub]
    field_simp
  rw [hpol, hads]
  constructor
  · rintro ⟨-, h2, h3⟩
    have hs : 0 ≤ Real.sin (θ - t) := by
      have := mul_nonneg h3 hc.le; rwa [div_mul_cancel₀ _ hc.ne'] at this
    have ht0 : 0 ≤ θ - t := by
      by_contra hn
      rw [not_le] at hn
      have := Real.sin_neg_of_neg_of_neg_pi_lt hn (by linarith [(abs_lt.1 h').1, Real.pi_pos])
      linarith
    have hcos : Real.cos (θ - t) ≤ Real.cos σ := by rwa [div_le_one hc] at h2
    by_contra hn
    rw [not_le] at hn
    have := Real.cos_lt_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) hn
    linarith
  · intro hle
    refine ⟨by have := div_pos hct hc; linarith, ?_, div_nonneg ?_ hc.le⟩
    · rw [div_le_one hc]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [(abs_lt.1 h').2, Real.pi_pos]) hle
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [(abs_lt.1 h').2, Real.pi_pos])

theorem singLine_r_coe {L : Type*} [TopologicalSpace L] [Nonempty L] (s : ℝ) :
    ((singLine L s).r : ℝ) = |s| := by
  unfold singLine
  split_ifs with h
  · rw [Susp.r_mk, Real.coe_toNNReal _ (by linarith), abs_of_nonpos h]
  · rw [Susp.r_mk, Real.coe_toNNReal _ (by linarith), abs_of_pos (not_le.1 h)]

/-- `cos θ ≥ 0` on the arc `|s| √(−Q(P)) ≤ 2` of the line. -/
theorem cos_lineTheta_nonneg {P : 𝕄} {s : ℝ} (h : |s| * √(-Causal.Flat.minkQ P) ≤ 2) :
    0 ≤ Real.cos (lineTheta P s) := by
  have hq := Real.sqrt_nonneg (-Causal.Flat.minkQ P)
  have hu : |s * √(-Causal.Flat.minkQ P) / 2| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_nonneg hq, abs_two]; linarith
  have h1 : |Real.arctan (s * √(-Causal.Flat.minkQ P) / 2)| ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]
    rcases abs_le.1 hu with ⟨a, b⟩
    refine abs_le.2 ⟨?_, Real.arctan_le_arctan_iff.2 b⟩
    have := Real.arctan_le_arctan_iff.2 a
    rw [Real.arctan_neg] at this; linarith
  have h2 : |lineTheta P s| ≤ Real.pi / 2 := by
    unfold lineTheta
    rw [abs_mul, abs_mul, abs_two]
    rcases timeSign_eq_or P with h | h <;> rw [h] <;> norm_num <;> linarith
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 h2).1], (abs_le.1 h2).2⟩

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
namespace GammaLinkCircle.DevData
variable {Δ : C.DevData}
namespace PushAngle
variable (A : Δ.PushAngle)

/-- **The graph point over static coordinates is the covering point in the frame**:
`(√(1 + Q M), M) = diag(1, F) π(t, tan σ e^{iφ})` for `M` the graph coordinate of
`(sin t / cos σ, tan σ, φ)`, `|t| < π/2`. -/
theorem pushGr_M_static {t σ φ : ℝ} (ht : |t| < Real.pi / 2) (h0 : 0 ≤ σ)
    (h1 : σ < Real.pi / 2) :
    pushGr (A.M (Real.sin t / Real.cos σ, Real.tan σ, φ)) =
      kLin ((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (adsCoverMap (AdSCover.mk t (polarVec σ φ))) := by
  have hc : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 ht).1, (abs_lt.1 ht).2⟩
  have htan : 0 ≤ Real.tan σ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 h1.le
  have hQ := A.minkQ_M (x := (Real.sin t / Real.cos σ, Real.tan σ, φ)) htan
  simp only at hQ
  rw [pushGr, kLin_apply, adsCoverMap]
  simp only [AdSCover.space_mk, AdSCover.angle_mk]
  rw [adsRad_polarVec h0 h1]
  refine Prod.ext ?_ ?_
  · simp only
    rw [hQ, Real.tan_eq_sin_div_cos]
    have e : 1 + (-(Real.sin t / Real.cos σ) ^ 2 + (Real.sin σ / Real.cos σ) ^ 2) =
        (1 / Real.cos σ * Real.cos t) ^ 2 := by
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq σ]
    rw [e, Real.sqrt_sq (by positivity)]
  · show (A.F.A : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 _ _ _) = _
    congr 1
    rw [polarVec_eq, mink3]
    refine Prod.ext ?_ rfl
    show Real.sin t / Real.cos σ = 1 / Real.cos σ * Real.sin t
    ring

open Classical in
def lineStaticChart {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) :
    OpenPartialHomeomorph (Susp (BiSusp L)) (ℝ × SphHemiCone C.coneAngle) where
  toFun y := if hy : y ∈ (Susp.ball ε : Set (Susp (BiSusp L))) then A.lineStaticMap h ⟨y, hy⟩
    else (0, SphHemiCone.apex)
  invFun := A.staticInv
  source := Susp.ball ε
  target := A.staticWin ε
  map_source' y hy := by
    simp only [dif_pos hy]
    exact A.lineStaticMap_mem h hT _
  map_target' z hz := hz.2
  left_inv' y hy := by
    simp only [dif_pos hy]
    exact congrArg Subtype.val ((A.lineStaticHomeo h hT).symm_apply_apply ⟨y, hy⟩)
  right_inv' z hz := by
    simp only [dif_pos hz.2]
    exact congrArg Subtype.val ((A.lineStaticHomeo h hT).apply_symm_apply ⟨z, hz⟩)
  open_source := Susp.isOpen_ball ε
  open_target := A.isOpen_staticWin ε
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_restrict]
    have e : (Susp.ball ε).restrict (fun y => if hy : y ∈ (Susp.ball ε : Set (Susp (BiSusp L)))
        then A.lineStaticMap h ⟨y, hy⟩ else (0, SphHemiCone.apex)) = A.lineStaticMap h := by
      funext y; simp only [Set.restrict, dif_pos y.2]
    rw [e]; exact A.continuous_lineStaticMap h
  continuousOn_invFun := A.continuous_staticInv.continuousOn


theorem lineStaticChart_source {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) :
    (A.lineStaticChart h hT).source = Susp.ball ε := rfl

theorem lineStaticChart_target {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) :
    (A.lineStaticChart h hT).target = A.staticWin ε := rfl

theorem lineStaticChart_symm_apply {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) (z : ℝ × SphHemiCone C.coneAngle) :
    (A.lineStaticChart h hT).symm z = A.staticInv z := rfl

open Classical in
theorem lineStaticChart_apply {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) {y : Susp (BiSusp L)}
    (hy : y ∈ (Susp.ball ε : Set (Susp (BiSusp L)))) :
    A.lineStaticChart h hT y = (A.lineStaticHomeo h hT ⟨y, hy⟩ : ℝ × SphHemiCone C.coneAngle) := by
  show (if hy' : y ∈ (Susp.ball ε : Set (Susp (BiSusp L))) then A.lineStaticMap h ⟨y, hy'⟩
    else (0, SphHemiCone.apex)) = _
  rw [dif_pos hy]; rfl

include A in
/-- The cone angle of a time-like line is positive. -/
theorem fact_coneAngle_pos : Fact (0 < C.coneAngle) :=
  ⟨GammaLinkCircle.coneAngle_pos_of_timelike A.minkQ_pt_neg⟩


/-! ## The regular part: the static chart against `ũAdS₃` -/

section Reg

variable [Fact (0 < C.coneAngle)] {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
  (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) (φ₀ δ : ℝ) (hδα : δ ≤ C.coneAngle / 4)
  (hδ2 : δ ≤ 2 * Real.pi / 4)

/-- **The chart of a sector of the regular part into `ũAdS₃`**: the static chart, the sector map
`H_α → H_{2π}`, `H_{2π} ≅ AdSHemi 2`, and `ũAdS₃ ≅ ℝ × AdSHemi 2`. -/
def regChart : OpenPartialHomeomorph (Susp (BiSusp L)) (AdSCover 2) :=
  ((A.lineStaticChart h hT).trans ((OpenPartialHomeomorph.refl ℝ).prod
    (SphHemiCone.sectorPH C.coneAngle (2 * Real.pi) φ₀ δ hδα hδ2))).trans
    (((OpenPartialHomeomorph.refl ℝ).prod
      sphHemiConeTwoPiIso.toHomeomorph.toOpenPartialHomeomorph).trans
      adsStaticHomeo.symm.toOpenPartialHomeomorph)

theorem mem_regChart_source {z : Susp (BiSusp L)} :
    z ∈ (A.regChart h hT φ₀ δ hδα hδ2).source ↔
      z ∈ (Susp.ball ε : Set (Susp (BiSusp L))) ∧
        (A.lineStaticChart h hT z).2 ∈ SphHemiCone.sector C.coneAngle φ₀ δ := by
  simp [regChart, SphHemiCone.sectorPH, lineStaticChart_source]


/-- The angle `φ₀ + r` of a point of the sector chart. -/
def regAngle (z : Susp (BiSusp L)) : ℝ :=
  φ₀ + angRep C.coneAngle (SphHemiCone.dirOf (A.lineStaticChart h hT z).2 - φ₀)

/-- The graph-cylinder coordinates `(sin t / cos σ, tan σ, φ₀ + r)` of a point of the sector
chart. -/
def regCoord (z : Susp (BiSusp L)) : ℝ × ℝ × ℝ :=
  (Real.sin (A.lineStaticChart h hT z).1 / Real.cos (SphHemiCone.rad (A.lineStaticChart h hT z).2),
    Real.tan (SphHemiCone.rad (A.lineStaticChart h hT z).2), A.regAngle h hT φ₀ z)

theorem regChart_apply {z : Susp (BiSusp L)} (hz : z ∈ (A.regChart h hT φ₀ δ hδα hδ2).source) :
    A.regChart h hT φ₀ δ hδα hδ2 z = AdSCover.mk (A.lineStaticChart h hT z).1
      (polarVec (SphHemiCone.rad (A.lineStaticChart h hT z).2) (A.regAngle h hT φ₀ z)) := by
  have hz' := (A.mem_regChart_source h hT φ₀ δ hδα hδ2).1 hz
  set w := A.lineStaticChart h hT z
  show adsStaticHomeo.symm ((w.1, sphHemiConeTwoPiIso
    (SphHemiCone.sectorMap C.coneAngle (2 * Real.pi) φ₀ w.2))) = _
  rw [adsStaticHomeo_symm_apply]
  congr 1
  show (sphHemiConeTwoPiIso (SphHemiCone.mk _)).coord = _
  show (AdSHemi.of (SphHemiConePoint.gnomonic _)).coord = _
  show Complex.orthonormalBasisOneI.repr (GX.Cone.toPlane _) = _
  rw [polarVec, GX.Cone.toPlane]
  congr 2
  show ((AddCircle.toCircle ((A.regAngle h hT φ₀ z : ℝ) : AddCircle (2 * Real.pi)) : ℂ)) = _
  rw [AddCircle.toCircle_apply_mk, div_self (by positivity), one_mul]


theorem regChart_bounds {z : Susp (BiSusp L)} (hz : z ∈ (A.regChart h hT φ₀ δ hδα hδ2).source) :
    |(A.lineStaticChart h hT z).1| < Real.pi / 2 ∧
      0 < SphHemiCone.rad (A.lineStaticChart h hT z).2 ∧
        SphHemiCone.rad (A.lineStaticChart h hT z).2 < Real.pi / 2 := by
  have hz' := (A.mem_regChart_source h hT φ₀ δ hδα hδ2).1 hz
  exact ⟨((A.lineStaticChart h hT).map_source hz'.1).1, hz'.2.1, SphHemiCone.rad_lt _⟩

/-- **The point over the coordinates of the sector chart is the point itself.** -/
theorem pt_regCoord {z : Susp (BiSusp L)} (hz : z ∈ (A.regChart h hT φ₀ δ hδα hδ2).source) :
    A.pt (A.regCoord h hT φ₀ z) = z := by
  have hz' := (A.mem_regChart_source h hT φ₀ δ hδα hδ2).1 hz
  have hl : A.staticInv (A.lineStaticChart h hT z) = z := (A.lineStaticChart h hT).left_inv hz'.1
  set w := A.lineStaticChart h hT z with hw
  have hdir : ((A.regAngle h hT φ₀ z : ℝ) : AddCircle C.coneAngle) = SphHemiCone.dirOf w.2 := by
    show (((φ₀ + angRep C.coneAngle (SphHemiCone.dirOf w.2 - φ₀)) : ℝ) : AddCircle C.coneAngle) = _
    rw [AddCircle.coe_add, coe_angRep]; abel
  have hw2 : w.2 = SphHemiCone.mk ⟨SphHemiCone.rad w.2, (A.regAngle h hT φ₀ z : ℝ),
      SphHemiCone.rad_nonneg _, SphHemiCone.rad_lt _⟩ := by
    conv_lhs => rw [← SphHemiCone.mk_rad_dirOf hz'.2.1]
    rw [hdir]
  have htan : 0 ≤ Real.tan (SphHemiCone.rad w.2) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (SphHemiCone.rad_nonneg _)
      (SphHemiCone.rad_lt _).le
  conv_rhs => rw [← hl]
  have e1 : w = (w.1, w.2) := rfl
  rw [e1, hw2, staticInv_mk]
  show _ = A.ptCirc ((_, _), ((A.regAngle h hT φ₀ z : ℝ) : AddCircle C.coneAngle))
  rw [ptCirc_coe, max_eq_left htan]
  rfl


theorem continuousOn_regCoord :
    ContinuousOn (A.regCoord h hT φ₀) (A.regChart h hT φ₀ δ hδα hδ2).source := by
  intro z hz
  have hz' := (A.mem_regChart_source h hT φ₀ δ hδα hδ2).1 hz
  obtain ⟨-, hσ0, hσ1⟩ := A.regChart_bounds h hT φ₀ δ hδα hδ2 hz
  have hsub : (A.regChart h hT φ₀ δ hδα hδ2).source ⊆ (A.lineStaticChart h hT).source :=
    fun w hw => ((A.mem_regChart_source h hT φ₀ δ hδα hδ2).1 hw).1
  have he : ContinuousWithinAt (A.lineStaticChart h hT) (A.regChart h hT φ₀ δ hδα hδ2).source z :=
    ((A.lineStaticChart h hT).continuousOn z hz'.1).mono hsub
  have ht := (continuous_fst.continuousAt).comp_continuousWithinAt he
  have hσ : ContinuousWithinAt (fun w => SphHemiCone.rad (A.lineStaticChart h hT w).2)
      (A.regChart h hT φ₀ δ hδα hδ2).source z :=
    (SphHemiCone.continuous_rad.comp continuous_snd).continuousAt.comp_continuousWithinAt he
  have hc : Real.cos (SphHemiCone.rad (A.lineStaticChart h hT z).2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hσ1⟩).ne'
  have hnorm : ‖SphHemiCone.dirOf (A.lineStaticChart h hT z).2 - (φ₀ : AddCircle C.coneAngle)‖ <
      C.coneAngle / 2 := by
    have := hz'.2.2
    linarith [(Fact.out : 0 < C.coneAngle)]
  have hφ : ContinuousWithinAt (A.regAngle h hT φ₀) (A.regChart h hT φ₀ δ hδα hδ2).source z := by
    have h1 : ContinuousAt (fun x : SphHemiCone C.coneAngle =>
        φ₀ + angRep C.coneAngle (SphHemiCone.dirOf x - φ₀)) (A.lineStaticChart h hT z).2 :=
      by
        have ha : ContinuousAt (angRep C.coneAngle)
            (SphHemiCone.dirOf (A.lineStaticChart h hT z).2 - (φ₀ : AddCircle C.coneAngle)) :=
          continuousAt_angRep hnorm
        have hb : ContinuousAt (fun x : SphHemiCone C.coneAngle =>
            SphHemiCone.dirOf x - (φ₀ : AddCircle C.coneAngle)) (A.lineStaticChart h hT z).2 :=
          (SphHemiCone.continuousAt_dirOf hz'.2.1).sub continuousAt_const
        exact continuousAt_const.add (ContinuousAt.comp_of_eq (g := angRep C.coneAngle)
          (f := fun x : SphHemiCone C.coneAngle => SphHemiCone.dirOf x - (φ₀ : AddCircle C.coneAngle))
          ha hb rfl)
    have h2 : ContinuousAt (fun p : ℝ × SphHemiCone C.coneAngle =>
        φ₀ + angRep C.coneAngle (SphHemiCone.dirOf p.2 - φ₀)) (A.lineStaticChart h hT z) :=
      h1.comp (f := Prod.snd) continuous_snd.continuousAt
    have h3 := h2.comp_continuousWithinAt he
    unfold regAngle
    exact h3
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ hφ)
  · exact (Real.continuous_sin.continuousAt.comp_continuousWithinAt ht).div
      (Real.continuous_cos.continuousAt.comp_continuousWithinAt hσ) hc
  · exact (Real.continuousAt_tan.2 hc).comp_continuousWithinAt
      (f := fun w => SphHemiCone.rad (A.lineStaticChart h hT w).2) hσ


/-- **The sector chart is an isomorphism of singular AdS structures** onto its image in `ũAdS₃`:
read in a cone chart of `e(𝔢(L))` and in a chart of `ũAdS₃`, it is an element of `G₋₁`
(`pushGr_M_static`: the graph point over the static coordinates is the covering point). -/
theorem isIso_regChart : (Δ.liftedSusp.kSuspStructure (-1)).IsIso adsCoverStructure
    (A.regChart h hT φ₀ δ hδα hδ2) := by
  set Γ := A.regChart h hT φ₀ δ hδα hδ2 with hΓ
  have hO : IsOpen Γ.source := Γ.open_source
  refine ⟨fun z hz => ?_, fun y hy _ e1 he1 hye1 e2 he2 hye2 => ?_⟩
  · simp only [adsCoverStructure_sing, mem_empty_iff_false, false_iff]
    intro hs
    have hz' := (A.mem_regChart_source h hT φ₀ δ hδα hδ2).1 hz
    have h1 := (A.lineStaticHomeo_snd_eq_apex_iff h hT (-1) ⟨z, hz'.1⟩).2 hs
    rw [← A.lineStaticChart_apply h hT hz'.1] at h1
    have h2 := hz'.2.1
    rw [h1, ← SphHemiCone.rad_eq_zero.2 rfl] at h2
    exact lt_irrefl _ h2
  · let X : Γ.source → ℝ × ℝ × ℝ := fun w => A.regCoord h hT φ₀ w.1
    have hX : Continuous X :=
      (A.continuousOn_regCoord h hT φ₀ δ hδα hδ2).restrict
    have hpt : ∀ w : Γ.source, A.pt (X w) = w.1 := fun w => A.pt_regCoord h hT φ₀ δ hδα hδ2 w.2
    obtain ⟨g, hg⟩ := eventually_kChart_lift (Δ := Δ) (κ := -1) he1
      (ŝ := fun w => A.s (X w)) (A.continuous_s.comp hX)
      (τ := fun w => ⟨upAngle (A.α (X w)) (A.β (X w)), upAngle_mem _ _⟩)
      (ρ := fun w => Real.toNNReal √(A.α (X w) ^ 2 + A.β (X w) ^ 2)) (x₀ := ⟨y, hy⟩)
      (by show A.pt (X ⟨y, hy⟩) ∈ e1.source; rw [hpt]; exact hye1)
    have hval : ∀ᶠ w in 𝓝 (⟨y, hy⟩ : Γ.source), (e1 w.1 : KAmb 2) =
        kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          (kLin ((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (adsCoverMap (Γ w.1))) := by
      filter_upwards [hg] with w hw
      have hw' : (e1 (A.pt (X w)) : KAmb 2) = kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          (kStraight (-1) (((Real.toNNReal √(A.α (X w) ^ 2 + A.β (X w) ^ 2) : ℝ≥0) : ℝ) •
            arcVec C.pt (Δ.vlift (A.s (X w))) (upAngle (A.α (X w)) (A.β (X w))))) := hw
      rw [hpt] at hw'
      rw [hw']
      congr 1
      obtain ⟨ht, hσ0, hσ1⟩ := A.regChart_bounds h hT φ₀ δ hδα hδ2 w.2
      have hρ : 0 < (X w).2.1 := Real.tan_pos_of_pos_of_lt_pi_div_two hσ0 hσ1
      have hstat := A.pushGr_M_static (φ := A.regAngle h hT φ₀ w.1) ht hσ0.le hσ1
      have hQ' : -1 ≤ Causal.Flat.minkQ (A.M (X w)) := by
        have hm := pushGr_mem_kE (M := A.M (X w))
        have hq := A.minkQ_M (x := X w) hρ.le
        have hc : 0 < Real.cos (SphHemiCone.rad (A.lineStaticChart h hT w.1).2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hσ1⟩
        have hct : 0 < Real.cos (A.lineStaticChart h hT w.1).1 :=
          Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 ht).1, (abs_lt.1 ht).2⟩
        rw [hq]
        show -1 ≤ -(Real.sin (A.lineStaticChart h hT w.1).1 /
          Real.cos (SphHemiCone.rad (A.lineStaticChart h hT w.1).2)) ^ 2 +
            Real.tan (SphHemiCone.rad (A.lineStaticChart h hT w.1).2) ^ 2
        rw [Real.tan_eq_sin_div_cos, div_pow, div_pow, ← sub_nonneg]
        have e : -(Real.sin (A.lineStaticChart h hT w.1).1 ^ 2 /
            Real.cos (SphHemiCone.rad (A.lineStaticChart h hT w.1).2) ^ 2) +
            Real.sin (SphHemiCone.rad (A.lineStaticChart h hT w.1).2) ^ 2 /
            Real.cos (SphHemiCone.rad (A.lineStaticChart h hT w.1).2) ^ 2 - -1 =
            Real.cos (A.lineStaticChart h hT w.1).1 ^ 2 /
            Real.cos (SphHemiCone.rad (A.lineStaticChart h hT w.1).2) ^ 2 := by
          field_simp
          nlinarith [Real.sin_sq_add_cos_sq (A.lineStaticChart h hT w.1).1,
            Real.sin_sq_add_cos_sq (SphHemiCone.rad (A.lineStaticChart h hT w.1).2)]
        rw [e]; positivity
      rw [smul_arcVec_upAngle _ (A.β_pos hρ), ← A.lam_smul_M, ← kStraightInv_pushGr,
        kStraight_kStraightInv (pushGr_mem_kE hQ'), A.regChart_apply h hT φ₀ δ hδα hδ2 w.2]
      exact hstat
    have hval' : ∀ᶠ z in 𝓝 y, (e1 z : KAmb 2) =
        kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          (kLin ((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (adsCoverMap (Γ z))) := by
      have hmap : map Subtype.val (𝓝 (⟨y, hy⟩ : Γ.source)) = 𝓝 y :=
        hO.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, hy⟩
      rw [← hmap]
      exact hval
    have he2' : e2 ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
      rw [← maximalAtlas_adsCover]; exact he2
    obtain ⟨g₂, hg₂⟩ := he2' _ hye2
    have hg₂' : ∀ᶠ z in 𝓝 y, adsCover (Γ z) = g₂ • e2 (Γ z) := by
      filter_upwards [(Γ.continuousAt hy).eventually hg₂] with z hz
      simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] using hz
    refine ⟨(kLinGroup (-1) 2 (g : Causal.Flat.lorentz 2) *
      kLinGroup (-1) 2 (A.F.A : Causal.Flat.lorentz 2) * g₂)⁻¹, ?_⟩
    filter_upwards [hval', hg₂'] with z h1 h2
    rw [eq_inv_smul_iff]
    apply Subtype.ext
    rw [mul_smul, mul_smul, ← h2, h1]
    rfl


/-- The sector chart read back into `ℝ × H_α` (through `ℝ × AdSHemi 2` and `ℝ × H_{2π}`). -/
def regBack : OpenPartialHomeomorph (Susp (BiSusp L)) (ℝ × SphHemiCone C.coneAngle) :=
  (((A.regChart h hT φ₀ δ hδα hδ2).trans adsStaticHomeo.toOpenPartialHomeomorph).trans
    ((OpenPartialHomeomorph.refl ℝ).prod
      sphHemiConeTwoPiIso.symm.toHomeomorph.toOpenPartialHomeomorph)).trans
    ((OpenPartialHomeomorph.refl ℝ).prod
      (SphHemiCone.sectorPH (2 * Real.pi) C.coneAngle φ₀ δ hδ2 hδα))

theorem regBack_eq {z : Susp (BiSusp L)} (hz : z ∈ (A.regChart h hT φ₀ δ hδα hδ2).source) :
    z ∈ (A.regBack h hT φ₀ δ hδα hδ2).source ∧
      A.regBack h hT φ₀ δ hδα hδ2 z = A.lineStaticChart h hT z := by
  have hz' := (A.mem_regChart_source h hT φ₀ δ hδα hδ2).1 hz
  set w := A.lineStaticChart h hT z
  have hm : SphHemiCone.sectorMap C.coneAngle (2 * Real.pi) φ₀ w.2 ∈
      SphHemiCone.sector (2 * Real.pi) φ₀ δ := SphHemiCone.sectorMap_mem hδ2 hz'.2
  have hΓ : A.regChart h hT φ₀ δ hδα hδ2 z = adsStaticHomeo.symm
      (w.1, sphHemiConeTwoPiIso (SphHemiCone.sectorMap C.coneAngle (2 * Real.pi) φ₀ w.2)) := rfl
  have hval : ((OpenPartialHomeomorph.refl ℝ).prod
      sphHemiConeTwoPiIso.symm.toHomeomorph.toOpenPartialHomeomorph)
      (adsStaticHomeo (A.regChart h hT φ₀ δ hδα hδ2 z)) =
      (w.1, SphHemiCone.sectorMap C.coneAngle (2 * Real.pi) φ₀ w.2) := by
    rw [hΓ, Homeomorph.apply_symm_apply]
    show (w.1, sphHemiConeTwoPiIso.symm (sphHemiConeTwoPiIso _)) = _
    rw [IsometryEquiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · simp only [regBack, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    refine ⟨⟨⟨hz, by simp⟩, by simp⟩, ?_⟩
    show _ ∈ univ ×ˢ SphHemiCone.sector (2 * Real.pi) φ₀ δ
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      Homeomorph.toOpenPartialHomeomorph_apply]
    rw [hval]
    exact ⟨trivial, hm⟩
  · show ((OpenPartialHomeomorph.refl ℝ).prod
      (SphHemiCone.sectorPH (2 * Real.pi) C.coneAngle φ₀ δ hδ2 hδα))
      (((OpenPartialHomeomorph.refl ℝ).prod
      sphHemiConeTwoPiIso.symm.toHomeomorph.toOpenPartialHomeomorph)
      (adsStaticHomeo (A.regChart h hT φ₀ δ hδα hδ2 z))) = w
    rw [hval]
    show (w.1, SphHemiCone.sectorMap (2 * Real.pi) C.coneAngle φ₀
      (SphHemiCone.sectorMap C.coneAngle (2 * Real.pi) φ₀ w.2)) = w
    rw [SphHemiCone.sectorMap_sectorMap hδ2 hz'.2]


/-- The sector chart read back into `ℝ × H_α` is a chart isomorphism onto the static spacetime
over `H_α`, for every Causality extending the precausality of record. -/
theorem chartIso_regBack {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality) :
    Causal.ChartIso C' (Causal.staticCausality (SphHemiCone C.coneAngle))
      (A.regBack h hT φ₀ δ hδα hδ2) := by
  have h1 : Causal.ChartIso C' adsCoverCausality (A.regChart h hT φ₀ δ hδα hδ2) :=
    (A.isIso_regChart h hT φ₀ δ hδα hδ2).chartIso hC'
      (adsCoverStructure.regularCausality_toPrecausality _ _)
  have hiso : Causal.IsCausalIso adsCoverCausality (Causal.staticCausality (AdSHemi 2))
      adsStaticHomeo := Causal.isCausalIso_iff.2 adsCoverCausality_iff_static
  have h2 := ChartIso.trans_isCausalIso h1 hiso
  have h3 := chartIso_prod_of_dist_eq (X := AdSHemi 2) (Y := SphHemiCone (2 * Real.pi))
    sphHemiConeTwoPiIso.symm.toHomeomorph.toOpenPartialHomeomorph
    (fun a _ b _ => sphHemiConeTwoPiIso.symm.dist_eq a b)
  have h4 := chartIso_prod_of_dist_eq
    (SphHemiCone.sectorPH (2 * Real.pi) C.coneAngle φ₀ δ hδ2 hδα)
    (SphHemiCone.dist_sectorPH hδ2 hδα)
  exact E0.chartIso_trans (E0.chartIso_trans h2 h3) h4

/-- **At regular points the static chart is an isomorphism**: on the source of a sector chart,
the static chart carries the relations of every Causality extending the precausality of record
to those of `Causal.staticCausality H_α`. -/
theorem isoNear_lineStaticChart_reg {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality) :
    E0.IsoNear C' (Causal.staticCausality (SphHemiCone C.coneAngle)) (A.lineStaticChart h hT)
      (Causal.chartSource (A.regChart h hT φ₀ δ hδα hδ2)) :=
  (E0.isoNear_of_chartIso (A.chartIso_regBack h hT φ₀ δ hδα hδ2 hC')
    (fun _ hz => (A.regBack_eq h hT φ₀ δ hδα hδ2 hz).1)).congr
    (fun _ hz => (A.regBack_eq h hT φ₀ δ hδα hδ2 hz).1)
    (fun _ hz => ((A.mem_regChart_source h hT φ₀ δ hδα hδ2).1 hz).1)
    (fun _ hz => (A.regBack_eq h hT φ₀ δ hδα hδ2 hz).2)


end Reg

section Assembly

variable [Fact (0 < C.coneAngle)] {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
  (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1)

/-- **Local agreement at a regular point**: a regular point of the ball has an open neighbourhood
on which the static chart carries the relations of every Causality of record to those of
`Causal.staticCausality H_α`. -/
theorem exists_isoNear_reg {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {y : Susp (BiSusp L)} (hy : y ∈ (Susp.ball ε : Set (Susp (BiSusp L))))
    (hys : y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing) :
    ∃ O : TopologicalSpace.Opens (Susp (BiSusp L)), y ∈ O ∧
      O ≤ Causal.chartSource (A.lineStaticChart h hT) ∧
      E0.IsoNear C' (Causal.staticCausality (SphHemiCone C.coneAngle)) (A.lineStaticChart h hT)
        O := by
  have hα : 0 < C.coneAngle := Fact.out
  set δ : ℝ := min (C.coneAngle / 4) (2 * Real.pi / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδα : δ ≤ C.coneAngle / 4 := min_le_left _ _
  have hδ2 : δ ≤ 2 * Real.pi / 4 := min_le_right _ _
  set φ₀ : ℝ := angRep C.coneAngle (SphHemiCone.dirOf (A.lineStaticChart h hT y).2)
  have hrad : 0 < SphHemiCone.rad (A.lineStaticChart h hT y).2 := by
    rcases (SphHemiCone.rad_nonneg (A.lineStaticChart h hT y).2).eq_or_lt with h0 | h0
    · exfalso
      refine hys ((A.lineStaticHomeo_snd_eq_apex_iff h hT (-1) ⟨y, hy⟩).1 ?_)
      rw [← A.lineStaticChart_apply h hT hy]
      exact SphHemiCone.rad_eq_zero.1 h0.symm
    · exact h0
  have hyO : y ∈ (A.regChart h hT φ₀ δ hδα hδ2).source := by
    refine (A.mem_regChart_source h hT φ₀ δ hδα hδ2).2 ⟨hy, hrad, ?_⟩
    rw [coe_angRep, sub_self, norm_zero]
    exact hδ0
  exact ⟨Causal.chartSource (A.regChart h hT φ₀ δ hδα hδ2), hyO,
    fun z hz => ((A.mem_regChart_source h hT φ₀ δ hδα hδ2).1 hz).1,
    A.isoNear_lineStaticChart_reg h hT φ₀ δ hδα hδ2 hC'⟩

/-- **The static chart is a chart isomorphism on the regular part of the ball** (no `sorry`): the
static chart restricted to the regular points carries the relations of every Causality of record
to those of `Causal.staticCausality H_α`, on every open set of regular points of the ball. -/
theorem chartIso_lineStaticChart_reg {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality) :
    Causal.ChartIso C' (Causal.staticCausality (SphHemiCone C.coneAngle))
      ((A.lineStaticChart h hT).restrOpen _ (Δ.liftedSusp.kSuspStructure (-1)).regOpens.isOpen) := by
  have hmin : ∀ W : TopologicalSpace.Opens (Susp (BiSusp L)), C'.AbsolutelyMinimalOn W :=
    fun W => ((SingularChartStructure.causallyArcConnected hC').mono le_top).absolutelyMinimalOn
  have hminD : ∀ W : TopologicalSpace.Opens (ℝ × SphHemiCone C.coneAngle),
      (Causal.staticCausality (SphHemiCone C.coneAngle)).AbsolutelyMinimalOn W :=
    fun W => (Causal.staticCausality.causallyArcConnected.mono le_top).absolutelyMinimalOn
  refine E0.chartIso_of_isoNear hmin hminD fun y hy => ?_
  obtain ⟨O, hyO, hOs, hiso⟩ := A.exists_isoNear_reg h hT hC' hy.1 hy.2
  refine ⟨O ⊓ (Δ.liftedSusp.kSuspStructure (-1)).regOpens, ⟨hyO, hy.2⟩,
    fun z hz => ⟨hOs hz.1, hz.2⟩, ?_⟩
  exact (hiso.mono inf_le_left).congr (fun z hz => hOs hz.1) (fun z hz => ⟨hOs hz.1, hz.2⟩)
    (fun z _ => rfl)


end Assembly

/-! ## Small radii, without the arc condition on the line -/

/-- **Small radii**: the chart of `LineCylinderChart` is a quotient map, `|T| < 1` on its domain,
and every line point of the ball lies on the arc `cos θ ≥ 0`. -/
theorem exists_lineStatic_radius' : ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ ε : ℝ≥0, ε ≤ ε₀ →
    Topology.IsQuotientMap (A.lineCylMap ε) ∧ (∀ x ∈ A.lineCylDom ε, |x.1| < 1) ∧
      (haveI := C.nonempty
       ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s)) := by
  haveI := C.nonempty
  obtain ⟨ε₁, hε₁, hgood⟩ := A.exists_lineStatic_radius
  have hq : 0 < √(-Causal.Flat.minkQ (C.pt : 𝕄)) :=
    Real.sqrt_pos.2 (by linarith [A.minkQ_pt_neg])
  set ε₂ : ℝ≥0 := Real.toNNReal (2 / √(-Causal.Flat.minkQ (C.pt : 𝕄)))
  have hε₂ : (ε₂ : ℝ) = 2 / √(-Causal.Flat.minkQ (C.pt : 𝕄)) :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨min ε₁ ε₂, lt_min hε₁ (Real.toNNReal_pos.2 (by positivity)), fun ε hε => ?_⟩
  obtain ⟨h1, h2⟩ := hgood ε (hε.trans (min_le_left _ _))
  refine ⟨h1, h2, fun s hs => cos_lineTheta_nonneg ?_⟩
  have hr : ((singLine L s).r : ℝ) < ε := hs
  rw [singLine_r_coe] at hr
  have : |s| < 2 / √(-Causal.Flat.minkQ (C.pt : 𝕄)) := by
    rw [← hε₂]
    exact lt_of_lt_of_le hr (by exact_mod_cast hε.trans (min_le_right _ _))
  rw [lt_div_iff₀ hq] at this
  exact this.le

/-! ## The local time function -/

/-- **The static time is a local time function on the regular part** (no `sorry`): for every
Causality of record and every open `U` of regular points of the ball, `t` does not decrease along
`≤_U`, increases strictly between distinct points, and along `≪_U`. -/
theorem lineStaticTime_reg [Fact (0 < C.coneAngle)] {ε : ℝ≥0}
    (h : Topology.IsQuotientMap (A.lineCylMap ε)) (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1)
    {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {U : TopologicalSpace.Opens (Susp (BiSusp L))}
    (hU : (U : Set (Susp (BiSusp L))) ⊆ Susp.ball ε ∩ (Δ.liftedSusp.kSuspStructure (-1)).singᶜ)
    {x y : Susp (BiSusp L)} :
    (C'.le U x y → (A.lineStaticChart h hT x).1 ≤ (A.lineStaticChart h hT y).1 ∧
        (x ≠ y → (A.lineStaticChart h hT x).1 < (A.lineStaticChart h hT y).1)) ∧
      (C'.lt U x y → (A.lineStaticChart h hT x).1 < (A.lineStaticChart h hT y).1) :=
  staticTime_of_chartIso (A.chartIso_lineStaticChart_reg h hT hC') hU


/-! ## The line against the static chart -/

/-- **The developed line in the frame**: `lineVal (singLine s) = diag(1, F) π(θ, 0)`,
`θ = θ_p(s)` the proper time. -/
theorem lineVal_eq_kLin (s : ℝ) :
    haveI := C.nonempty
    C.lineVal (-1) (singLine L s) = kLin ((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (adsCoverMap (AdSCover.mk (lineTheta (C.pt : 𝕄) s) (0 : EuclideanSpace ℝ (Fin 2)))) := by
  haveI := C.nonempty
  rw [C.lineVal_singLine_neg_one A.minkQ_pt_neg s, kLin_apply, adsCoverMap]
  simp only [AdSCover.space_mk, AdSCover.angle_mk]
  have hR0 : adsRad (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by simp [adsRad]
  rw [hR0, one_mul, one_mul]
  refine Prod.ext rfl ?_
  show _ = (A.F.A : 𝕄 ≃ₗ[ℝ] 𝕄) (Real.sin (lineTheta (C.pt : 𝕄) s), 0)
  have hu : lineUnit (C.pt : 𝕄) = (A.F.A : 𝕄 ≃ₗ[ℝ] 𝕄) (1, 0) := by
    rw [A.F.eq_vecOf (lineUnit (C.pt : 𝕄)), A.ta_lineUnit, A.cz_lineUnit, TFrame.vecOf]
    congr 1
    refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [mink3]
  rw [hu, ← LinearEquiv.map_smul]
  show (A.F.A : 𝕄 ≃ₗ[ℝ] 𝕄) (Real.sin (lineTheta (C.pt : 𝕄) s) • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) = _
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- **The causal relation from a line point, in static coordinates** (step (ii) of the line
points): read in the frame, the line point of proper time `θ` is `KLe`-related to a point `z` of
a sector chart iff `d(apex, x) ≤ t − θ`, `(t, x)` the static coordinates of `z` (`|t − θ| < π/2`). -/
theorem kle_lineVal_iff_static [Fact (0 < C.coneAngle)] {ε : ℝ≥0}
    (h : Topology.IsQuotientMap (A.lineCylMap ε)) (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1)
    {φ₀ δ : ℝ} (hδα : δ ≤ C.coneAngle / 4) (hδ2 : δ ≤ 2 * Real.pi / 4) {s : ℝ}
    {z : Susp (BiSusp L)} (hz : z ∈ (A.regChart h hT φ₀ δ hδα hδ2).source)
    (hθ : |(A.lineStaticChart h hT z).1 - lineTheta (C.pt : 𝕄) s| < Real.pi / 2) :
    haveI := C.nonempty
    (KLe (-1) (C.lineVal (-1) (singLine L s)) (kLin ((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (adsCoverMap (A.regChart h hT φ₀ δ hδα hδ2 z))) ↔
      dist SphHemiCone.apex (A.lineStaticChart h hT z).2 ≤
        (A.lineStaticChart h hT z).1 - lineTheta (C.pt : 𝕄) s) ∧
    (KLe (-1) (kLin ((A.F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (adsCoverMap (A.regChart h hT φ₀ δ hδα hδ2 z))) (C.lineVal (-1) (singLine L s)) ↔
      dist SphHemiCone.apex (A.lineStaticChart h hT z).2 ≤
        lineTheta (C.pt : 𝕄) s - (A.lineStaticChart h hT z).1) := by
  haveI := C.nonempty
  obtain ⟨-, hσ0, hσ1⟩ := A.regChart_bounds h hT φ₀ δ hδα hδ2 hz
  have hinv := isKInvariant_kle (-1) (kLinGroup (-1) 2 (A.F.A : Causal.Flat.lorentz 2))
  rw [A.lineVal_eq_kLin s, A.regChart_apply h hT φ₀ δ hδα hδ2 hz]
  refine ⟨(hinv _ _ (adsCoverMap_mem _)).trans
      (kle_adsCoverMap_axis_iff hθ hσ0.le hσ1), (hinv _ _ (adsCoverMap_mem _)).trans
      (kle_adsCoverMap_to_axis_iff hθ hσ0.le hσ1)⟩

end PushAngle

/-! ## Instance -/

/-- **Instance**: the elliptic circle of cone angle `π` (a massive particle): its static chart,
with the Causality of record `adsTimelikeCausality` of `e(𝔢(L))`, is a chart isomorphism onto
`Causal.staticCausality H_π` on the regular part of the ball, which is non-empty. -/
theorem exists_lineStaticCausal_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (A : Δ.PushAngle) (_ : Fact (0 < C.coneAngle)), C.coneAngle = Real.pi ∧
      ∃ ε : ℝ≥0, 0 < ε ∧ ∃ (h : Topology.IsQuotientMap (A.lineCylMap ε))
        (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) (C' : Causal.Causality (Susp (BiSusp L))),
        C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality ∧
        Causal.ChartIso C' (Causal.staticCausality (SphHemiCone C.coneAngle))
          ((A.lineStaticChart h hT).restrOpen _
            (Δ.liftedSusp.kSuspStructure (-1)).regOpens.isOpen) ∧
        ∃ y ∈ (Susp.ball ε : Set (Susp (BiSusp L))),
          y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
  obtain ⟨A⟩ := Δ.nonempty_pushAngle hp
  haveI := A.fact_coneAngle_pos
  obtain ⟨ε₀, hε₀, hgood⟩ := A.exists_lineStatic_radius
  obtain ⟨h, hT⟩ := hgood ε₀ le_rfl
  obtain ⟨δ, hδ, hdom⟩ := A.exists_mem_lineCylDom hε₀
  have h2 : (0 : ℝ) < δ / 2 := by linarith
  have hx : ((0, δ / 2, 0) : ℝ × ℝ × ℝ) ∈ A.lineCylDom ε₀ :=
    hdom _ h2.le (by show |(0 : ℝ)| + δ / 2 < δ; rw [abs_zero]; linarith)
  have hA : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, inferInstance, C, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hp⟩
  refine ⟨L, inferInstance, C, Δ, A, inferInstance, hθ, ε₀, hε₀, h, hT,
    (Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hA, rfl,
    A.chartIso_lineStaticChart_reg h hT rfl, A.pt (0, δ / 2, 0), hx.2, A.pt_notMem_sing h2⟩

end GammaLinkCircle.DevData
end GX
