import GX.Lorentz.ExponentAtlas
import GX.Lorentz.MetricTimeSmooth

/-!
# BBS § 6.3: smooth metrics that dominate the singular AdS metric `g₀`, across the lines; `g₀` is stably causal if and only if it has a time function, for every cone angle

* **`bbsrem:stablecausal`** — `colI_v1.tex:2402` — `bbsrem_stablecausal`, every cone angle, in the readings of record DEC-336, DEC-340,
  DEC-345: at the lines of angle `≥ 2π`, for which § 6.1 does not construct `ζ`, its exponent is `2`.

Targets `T-bbs-s6-singular-domination` and `T-bbs-s6-stablecausal-full`, paper `bbs`. `l.` is a line of
`papers/bbs/legacy/labeled/colI_v1.tex`. **0 `sorry`**, standard axioms only.

> For this differentiable structure, the null cones of `g₀` degenerate along singular lines to half-lines tangent to the
> "singular" line […]. Obviously, we can extend the definition of domination to the more general case `g₀ ≺ g` where `g₀` is our
> singular metric and `g` a smooth regular metric. […] `g₀` is stably causal if there is a smooth Lorentzian metric `g′` which is
> chronological and such that `g₀ ≺ g′`. Theorem [l.2394] is still valid in this more general context. Indeed, there is a smooth
> Lorentzian metric `g` such that `g₀ ≺ g ≺ g′` […]. (l.2405–2415)

## Main declarations

`A` is the singular AdS structure of `M`, `g₀` its metric. `β` is an exponent (`GX.ExponentAtlas`): near a line of angle `θ` the coordinates are
`(t, ζ)`, `|ζ| = tan(σ/2)^{β(θ)}`, and `M` has the `C^∞` structure `smoothStructureB β`. `IsDegenerate β A`: `β > 1` at the cone angles of `M`.
* **`bbsrem_stablecausal`**: the remark, any cone angles, for `ofRecord`: `2π/θ`, the printed exponent, if `θ < 2π`, and `2` if `θ ≥ 2π`.
  `remark_of_isDegenerate`: the same for every `β` with `IsDegenerate β A`. The parts:
* `IsFutureVec β A x v`, `IsCausalVec`: the causal vectors of `g₀`; at a regular point those of `ũAdS₃`, at a point of a line the half-line
  of `∂_t`; one chart is enough (`isFutureVec_iff_ads`, `isFutureVec_iff_line`). `isFutureVec_iff_velocity`: the multiples `≥ 0` of the velocity
  of the line. **`isDegenerate_iff_closure`**: they are the limits of the regular cones, at all the lines, if and only if `IsDegenerate β A`.
* **`SingDominates β A g`**: `g₀ ≺ g`. **`IsStablyCausalFor β hA`**: l.2411–2412.
* **`exists_metric_between`**: if `g₀ ≺ g′` there is `g` with `g₀ ≺ g ≺ g′`.
* **`exists_orientation_causalCurves`**: if `g₀ ≺ g`, the causal curves of record of `g₀`, across the lines too, are causal curves of `g`,
  and every time function of `g`, only continuous, is one of `(M, g₀)`. Any `β`. `exists_orientation_timeFunction`: `C^∞` functions.
* **`isStablyCausalFor_iff`**: both halves, and the `C^∞` time function. `IsSingStablyCausal.exists_timeFunction`: « ⇒ » by the argument
  of the text; `isStablyCausalFor_of_isSmoothTimeFunctionOn`: « ⇐ ». `isStablyCausalFor_iff_reg`: if and only if `g₀` is on `M*`.
* **`isStablyCausalFor_congr`**: the stable causality of `g₀` is the same for all the `β` with `IsDegenerate β A`.
  `isStablyCausalFor_iff_of_massive`: angles `< 2π`, printed exponent, the structure `GX.ParticleAtlas.smoothStructure`.
* **The printed exponent**: `singDominates_false`, `isStablyCausalFor_false`: if `β(θ) < 1` at a line, no `g` dominates `g₀`. So with
  the exponent `2π/θ` the remark fails for an angle `> 2π` as soon as `M` has a time function: `largeAngle_instance`.
* Tools: `zeta_estimate`; `exists_chart_closed`; `exists_small_form`; `isTimeFunctionFor_of_inc`; `isSingStablyCausal_iff_metric`.
* Instances: `isStablyCausalFor_instance`, a particle of any angle, not globally hyperbolic; `isStablyCausalFor_instance_angles`, the angles `π`,
  `2π`, `4π`; `adsQuadric_isStablyCausalFor_false`, `AdS₃`.

## The proof

On the cones of `g₀`, `|dζ| ≤ max(β, 2π/θ) |ζ|^{1 − 1/β} dt`, so they are closed in the tangent bundle when `β > 1`. Let `B` be a `C^∞` field of
quadratic forms, `> 0` on them. There is a `C^∞` field `q` of positive definite forms with `q(v) < B(v)` there: the forms allowed at a point
are a convex set, so it is enough to have `q` near each point, `ε` times a Euclidean form, by compactness. Interposition is `g = g′ + q`,
`B = −g′`; « ⇐ » is `g′ = q − dT²`, `B = dT²`, chronological since `dT ≠ 0` on its time-like vectors. `V` is a partition of unity of the `∂_t`.
A future vector of `g₀` is one of `g`, the cone being convex; then `dS > 0` on them, and `S` increases along the causal curves of `M`, first
off the lines. Curves: for `g ≺ m ≺ g′`, near a point `p`, the linear functions positive on the cone of `m` at `p` increase along `≤` of `g₀`, so
the chords are in this cone, and the segments of the chart are time-like for `g′`.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular AdS manifold, massive particles only (l.2276–2277) | ✓ `IsParticleStructure`, κ = −1, any cone angles, `2π` included |
| « manifold » | ✓ `T2Space M`, `SecondCountableTopology M`: not printed, visible, as in DEC-338 (a) |
| « this differentiable structure » (l.2405) | ✓ `smoothStructureB ofRecord hA`, a choice, DEC-345 (b), see (a), (b) |
| « `g₀ ≺ g` » (l.2408–2410) | ✓ DEC-336 with the cone of `g₀`; at the lines the half-line of l.2406 |
| « smooth regular metric », « chronological » | ✓ `LorentzMetric` on `M`, lines included; `LorentzMetric.IsChronological`, DEC-336 |
| « time function » | ✓ `IsTimeFunctionFor`, DEC-338 (b), DEC-340 (a): continuous |
| « still valid in this more general context » (l.2413) | ✓ both implications, and the smooth one, DEC-340 (d) |

## SCOPE (disclosed)

* **(a) The exponent.** L.2295–2300 construct `ζ` by removing a wedge, so for `α = θ/2π < 1`, with the exponent `1/α`, kept here. For `θ ≥ 2π`
  the text constructs no `ζ`; the value `2` is a choice (DEC-345 (b)), and nothing depends on it: `remark_of_isDegenerate` is the remark for every
  exponent for which l.2405–2406 hold, and `isStablyCausalFor_congr`. The exponent `1/α` for all angles would not do: l.2405–2406 then hold if
  and only if all the angles are `< 2π`, and for an angle `> 2π` the equivalence fails as soon as `M` has a time function. See SCOPE (a), (b) of `GX.ExponentAtlas`, for the angle `2π` too.
* **(b) The atlas** is `(t, ζ)`, `t` the static time: the coordinates of l.2295–2305, centred at all the points of a line, are not a
  differentiable atlas for angles `< 2π` (`GX.ParticleAtlas.printed_incompatible`).
* **(c) Not here**: that `g₀` on `M*` is a `LorentzMetric`, `GX.RegularMetric.regMetric`, and `bbslem:singstable`: `GX/Lorentz/RegularMetric.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open Bundle Set Filter Topology Metric TopologicalSpace
open scoped ContDiff Manifold
open GX.SurgeryKey GX.SlicePush GX.SlicePushOff GX.SingularChartStructure GX.AdSCover GX.SphHemiCone
open GX.GraphReplace GX.SmoothGraph GX.CauchySmoothing GX.CauchyTrap GX.TimeStep GX.InextensibleCurves
open GX.ParticleChart GX.ParticleSplitting GX.ParticleAtlas GX.SmoothTimeFunction GX.TimeAcrossLines GX.TimeSmoothLines
open GX.MetricDomination GX.ExponentAtlas
open scoped GX.MetricDomination.LorentzMetric

namespace GX.SingularDomination

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. The cones of `ũAdS₃` in the coordinates `(t, y)` and in the coordinates `(t, ζ)` -/

section Cone

theorem isClosed_isFutureCausal : IsClosed {p : 𝔼 × (ℝ × 𝔼) | TimeStep.IsFutureCausal p.1 p.2} := by
  have h2 : Continuous (adsRad (d := 2)) := continuous_adsRad
  have h3 : IsClosed {p : 𝔼 × (ℝ × 𝔼) | spQ p.1 p.2.2 ≤ adsRad (d := 2) p.1 ^ 2 * p.2.1 ^ 2} := by
    have k1 : Continuous fun p : 𝔼 × (ℝ × 𝔼) => (p.1, p.2.2) := by fun_prop
    have k2 : Continuous fun p : 𝔼 × (ℝ × 𝔼) => spQ p.1 p.2.2 := by
      have k := continuous_spQ.comp k1
      exact k
    have k3 : Continuous fun p : 𝔼 × (ℝ × 𝔼) => adsRad (d := 2) p.1 := h2.comp continuous_fst
    have k4 : Continuous fun p : 𝔼 × (ℝ × 𝔼) => p.2.1 := by fun_prop
    exact isClosed_le k2 ((k3.pow 2).mul (k4.pow 2))
  have h4 : IsClosed {p : 𝔼 × (ℝ × 𝔼) | 0 ≤ p.2.1} := isClosed_le continuous_const (continuous_fst.comp continuous_snd)
  have e : {p : 𝔼 × (ℝ × 𝔼) | TimeStep.IsFutureCausal p.1 p.2} =
      {p | 0 ≤ p.2.1} ∩ {p | spQ p.1 p.2.2 ≤ adsRad (d := 2) p.1 ^ 2 * p.2.1 ^ 2} := Set.ext fun p => isFutureCausal_iff_spQ
  rw [e]
  exact h4.inter h3

theorem smul_causal {y : 𝔼} {v : ℝ × 𝔼} (h : TimeStep.IsFutureCausal y v) {c : ℝ} (hc : 0 ≤ c) : TimeStep.IsFutureCausal y (c • v) := by
  rw [isFutureCausal_iff_spQ] at h ⊢
  refine ⟨mul_nonneg hc h.1, ?_⟩
  show spQ y (c • v.2) ≤ adsRad y ^ 2 * (c * v.1) ^ 2
  rw [spQ_smul]
  have := mul_le_mul_of_nonneg_left h.2 (sq_nonneg c)
  linarith

theorem causal_add_time {y : 𝔼} {v : ℝ × 𝔼} (h : TimeStep.IsFutureCausal y v) {δ : ℝ} (hδ : 0 < δ) :
    IsFutureTimelike y (v + δ • (1, 0)) := by
  rw [isFutureCausal_iff_spQ] at h
  have h3 := pow_pos (adsRad_pos y) 2
  refine ⟨?_, ?_⟩
  · show 0 < v.1 + δ * 1
    linarith [h.1]
  · show spQ y (v.2 + δ • 0) < adsRad y ^ 2 * (v.1 + δ * 1) ^ 2
    rw [smul_zero, add_zero]
    refine h.2.trans_lt (mul_lt_mul_of_pos_left ?_ h3)
    nlinarith [h.1]

/-- The closed cone is convex. -/
theorem add_causal {y : 𝔼} {v v' : ℝ × 𝔼} (h : TimeStep.IsFutureCausal y v) (h' : TimeStep.IsFutureCausal y v') :
    TimeStep.IsFutureCausal y (v + v') := by
  have h1 : Tendsto (fun δ : ℝ => ((y, (v + δ • (1, 0)) + (v' + δ • (1, 0))) : 𝔼 × (ℝ × 𝔼))) (𝓝[>] 0) (𝓝 (y, v + v')) := by
    have : Continuous fun δ : ℝ => ((y, (v + δ • (1, 0)) + (v' + δ • (1, 0))) : 𝔼 × (ℝ × 𝔼)) := by fun_prop
    have h2 := this.tendsto 0
    simp only [zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine isClosed_isFutureCausal.mem_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact ((causal_add_time h hδ).add (causal_add_time h' hδ)).causal

theorem causal_fst_pos {y : 𝔼} {v : ℝ × 𝔼} (h : TimeStep.IsFutureCausal y v) (hv : v ≠ 0) : 0 < v.1 := by
  have := h.lt hv (ℓ := 0) fun w hw => by
    have h1 := (spQ_nonneg y w).1.lt_of_ne fun h => hw ((spQ_nonneg y w).2 h.symm)
    rw [spQ] at h1
    simpa using h1
  simpa using this

/-- **The stereographic coordinate is conformal**: `|D stereo(u)|² = |u|²_y/(1 + r)²`, `r = √(1 + |y|²)`. -/
theorem norm_fderiv_stereo (y u : 𝔼) : ‖fderiv ℝ ParticleAtlas.stereo y u‖ ^ 2 = spQ y u / (1 + adsRad y) ^ 2 := by
  have hr := adsRad_pos y
  have h1 : (1 + adsRad y) ≠ 0 := by positivity
  set L := Complex.orthonormalBasisOneI.repr.symm with hL
  have h2 : HasFDerivAt (fun y : 𝔼 => (1 + adsRad y)⁻¹) _ y :=
    (hasDerivAt_inv h1).comp_hasFDerivAt y ((hasFDerivAt_adsRad y).const_add 1)
  have h3 : HasFDerivAt ParticleAtlas.stereo _ y := h2.smul L.toContinuousLinearEquiv.hasFDerivAt
  have h4 : fderiv ℝ ParticleAtlas.stereo y u = L ((1 + adsRad y)⁻¹ • u + (-((1 + adsRad y) ^ 2)⁻¹ * (inner ℝ y u / adsRad y)) • y) := by
    have e : (-((1 + adsRad y) ^ 2)⁻¹ • (1 / (2 * adsRad y)) • 2 • (innerSL ℝ) y) u =
        -((1 + adsRad y) ^ 2)⁻¹ * (inner ℝ y u / adsRad y) := by
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
      field_simp; simp
    rw [h3.fderiv, map_add, map_smul, map_smul, ← e]
    rfl
  rw [h4, L.norm_map, ← real_inner_self_eq_norm_sq, spQ]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm y u]
  have h5 : ‖y‖ ^ 2 = adsRad y ^ 2 - 1 := by linarith [adsRad_sq y]
  rw [h5]
  simp
  field_simp
  ring

/-- `|D(w^c)(u)| = c |w^c| |u|/|w|`. -/
theorem norm_fderiv_branch (c : ℝ) (hc : 0 ≤ c) {φ₀ r s : ℝ} (hr : 0 < r) (hs : |s - φ₀| < Real.pi) (u : ℂ) :
    ‖fderiv ℝ (branch c φ₀) ((r : ℂ) * (Circle.exp s : ℂ)) u‖ = c * r ^ c / r * ‖u‖ := by
  set w := (r : ℂ) * (Circle.exp s : ℂ) with hw
  have hwr : ‖w‖ = r := by rw [hw, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hw0 : w ≠ 0 := by rw [← norm_pos_iff, hwr]; exact hr
  have e : w * Complex.exp (-(φ₀ * Complex.I)) = Complex.exp ((Real.log r : ℝ) + ((s - φ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [hw, Circle.coe_exp, mul_assoc, ← Complex.exp_add, Complex.exp_add ((Real.log r : ℝ) : ℂ), ← Complex.ofReal_exp,
      Real.exp_log hr]
    congr 2; push_cast; ring
  have hsl : w * Complex.exp (-(φ₀ * Complex.I)) ∈ Complex.slitPlane := by
    have hl : Complex.log (w * Complex.exp (-(φ₀ * Complex.I))) = (Real.log r : ℝ) + ((s - φ₀ : ℝ) : ℂ) * Complex.I := by
      rw [e]
      refine Complex.log_exp ?_ ?_ <;> simp <;> linarith [(abs_lt.1 hs).1, (abs_lt.1 hs).2]
    rw [Complex.mem_slitPlane_iff_arg, ← Complex.log_im, hl]
    refine ⟨?_, by rw [e]; exact Complex.exp_ne_zero _⟩
    simp; linarith [(abs_lt.1 hs).2]
  have h1 : HasDerivAt (branch c φ₀) (branch c φ₀ w * (c * (1 * Complex.exp (-(φ₀ * Complex.I)) /
      (w * Complex.exp (-(φ₀ * Complex.I)))))) w :=
    (((((hasDerivAt_id w).mul_const _).clog hsl).const_mul (c : ℂ)).add_const _).cexp
  have h2 : HasFDerivAt (branch c φ₀) _ w := h1.hasFDerivAt.restrictScalars ℝ
  have h3 : ‖branch c φ₀ w‖ = r ^ c := by
    rw [hw, (branch_spec c hr hs).1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  have h4 : (1 * Complex.exp (-(φ₀ * Complex.I)) / (w * Complex.exp (-(φ₀ * Complex.I)))) = w⁻¹ := by
    have := Complex.exp_ne_zero (-(φ₀ * Complex.I))
    field_simp
  rw [h2.fderiv, h4]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, norm_smul, norm_mul, h3,
    norm_inv, hwr, Complex.norm_real, Real.norm_of_nonneg hc]
  field_simp

variable {θ : ℝ} [hθ : Fact (0 < θ)]

/-- `tan(σ/2)^{c-1} = |ζ|^m`, `c = 2π/θ`, `m = 1 − θ/2π`. -/
theorem rpow_mass {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ (2 * Real.pi / θ) / ρ = (ρ ^ (2 * Real.pi / θ)) ^ (1 - θ / (2 * Real.pi)) := by
  have h0 := hθ.out
  rw [← Real.rpow_mul hρ.le, ← Real.rpow_sub_one hρ.ne']
  congr 1
  have := Real.pi_pos
  field_simp

/-- **The differential of `(t, y) ↦ (t, ζ)`** off the line: it keeps `dt`, and `|dζ| = (2π/θ) |ζ|^m |dy|_y/(1 + r)`. -/
theorem fderiv_zeta_sector (φ₀ : ℝ) {z : ParticleSpace θ} (hz : z ∈ (particleChart θ φ₀).source) (v : ℝ × 𝔼) :
    (fderiv ℝ (fun p : ℝ × 𝔼 => zetaChart θ ((particleChart θ φ₀).symm (mk p.1 p.2))) (coords (particleChart θ φ₀ z)) v).1 =
        v.1 ∧
      ‖(fderiv ℝ (fun p : ℝ × 𝔼 => zetaChart θ ((particleChart θ φ₀).symm (mk p.1 p.2)))
          (coords (particleChart θ φ₀ z)) v).2‖ ^ 2 =
        (2 * Real.pi / θ * ‖(zetaChart θ z).2‖ ^ (1 - θ / (2 * Real.pi))) ^ 2 *
          (spQ (particleChart θ φ₀ z).space v.2 / (1 + adsRad (particleChart θ φ₀ z).space) ^ 2) := by
  set Γ := particleChart θ φ₀ with hΓ
  set c := 2 * Real.pi / θ with hc
  have hc0 : 0 < c := exponent_pos
  have hcoord : ∀ w, coords (Γ w) = (w.1, polarVec (rad w.2) (secAngle φ₀ w.2)) := fun w => by
    rw [hΓ, particleChart_apply]; rfl
  have hstereo : ∀ w : ParticleSpace θ, ParticleAtlas.stereo (coords (Γ w)).2 =
      ((Real.tan (rad w.2 / 2) : ℝ) : ℂ) * (Circle.exp (secAngle φ₀ w.2) : ℂ) := fun w => by
    rw [hcoord]; exact stereo_polarVec (rad_nonneg _) (rad_lt _)
  have hs1 : ∀ w ∈ Γ.source, |secAngle φ₀ w.2 - φ₀| < Real.pi := fun w hw => by
    have h1 := abs_secAngle_sub (mem_particleChart_source.1 hw)
    linarith [width_le_right (θ := θ), Real.pi_pos]
  have hpos : ∀ w ∈ Γ.source, 0 < Real.tan (rad w.2 / 2) := fun w hw =>
    (tan_half_mem (rad_nonneg _) (rad_lt _)).2.2 (mem_particleChart_source.1 hw).1
  have heq : (fun p : ℝ × 𝔼 => zetaChart θ (Γ.symm (mk p.1 p.2))) =ᶠ[𝓝 (coords (Γ z))]
      fun p => (p.1, branch c φ₀ (ParticleAtlas.stereo p.2)) := by
    filter_upwards [(tendsto_mk_coords _).eventually (Γ.open_target.mem_nhds (Γ.map_source hz))] with p hp
    set w := Γ.symm (mk p.1 p.2) with hw
    have hws : w ∈ Γ.source := Γ.map_target hp
    have hwp : coords (Γ w) = p := by rw [hw, Γ.right_inv hp]; rfl
    show zetaChart θ w = _
    rw [← hwp, hstereo, (branch_spec c (hpos w hws) (hs1 w hws)).1, zetaChart_apply, zetaMap_eq φ₀, hcoord]
  have hb : DifferentiableAt ℝ (branch c φ₀) (ParticleAtlas.stereo (coords (Γ z)).2) := by
    rw [hstereo]; exact (branch_spec c (hpos z hz) (hs1 z hz)).2.differentiableAt infty_ne
  have hb2 : HasFDerivAt (fun p : ℝ × 𝔼 => branch c φ₀ (ParticleAtlas.stereo p.2))
      ((fderiv ℝ (branch c φ₀) (ParticleAtlas.stereo (coords (Γ z)).2)).comp
        ((fderiv ℝ ParticleAtlas.stereo (coords (Γ z)).2).comp (ContinuousLinearMap.snd ℝ ℝ 𝔼))) (coords (Γ z)) :=
    HasFDerivAt.comp (g := branch c φ₀) _ hb.hasFDerivAt (HasFDerivAt.comp (g := ParticleAtlas.stereo) _
      ((contDiff_stereo.differentiable infty_ne) _).hasFDerivAt hasFDerivAt_snd)
  have hb1 : HasFDerivAt (fun p : ℝ × 𝔼 => p.1) (ContinuousLinearMap.fst ℝ ℝ 𝔼) (coords (Γ z)) := hasFDerivAt_fst
  have h1 := hb1.prodMk hb2
  rw [heq.fderiv_eq, h1.fderiv]
  refine ⟨rfl, ?_⟩
  show ‖fderiv ℝ (branch c φ₀) (ParticleAtlas.stereo (coords (Γ z)).2) (fderiv ℝ ParticleAtlas.stereo (Γ z).space v.2)‖ ^ 2 = _
  have hn : ‖(zetaChart θ z).2‖ = Real.tan (rad z.2 / 2) ^ c := norm_zetaMap z.2
  rw [hstereo, norm_fderiv_branch c hc0.le (hpos z hz) (hs1 z hz), mul_pow, norm_fderiv_stereo, hn, mul_div_assoc,
    rpow_mass (hpos z hz)]

/-- **The same for `(t, ζ)` with any exponent `β`**, `|ζ| = tan(σ/2)^{β(θ)}`: with `k = |ζ|^{1 − 1/β(θ)}`, `|dζ|` is between
`min(β(θ), 2π/θ)` and `max(β(θ), 2π/θ)` times `k |dy|_y/(1 + r)`. -/
theorem fderiv_zetaB_sector (β : Exponent) (φ₀ : ℝ) {z : ParticleSpace θ} (hz : z ∈ (particleChart θ φ₀).source) (v : ℝ × 𝔼) :
    (fderiv ℝ (fun p : ℝ × 𝔼 => zetaChartB β θ ((particleChart θ φ₀).symm (mk p.1 p.2))) (coords (particleChart θ φ₀ z)) v).1 =
        v.1 ∧
      (min (β θ) (2 * Real.pi / θ) * ‖(zetaChartB β θ z).2‖ ^ (1 - 1 / β θ)) ^ 2 *
          (spQ (particleChart θ φ₀ z).space v.2 / (1 + adsRad (particleChart θ φ₀ z).space) ^ 2) ≤
        ‖(fderiv ℝ (fun p : ℝ × 𝔼 => zetaChartB β θ ((particleChart θ φ₀).symm (mk p.1 p.2)))
          (coords (particleChart θ φ₀ z)) v).2‖ ^ 2 ∧
      ‖(fderiv ℝ (fun p : ℝ × 𝔼 => zetaChartB β θ ((particleChart θ φ₀).symm (mk p.1 p.2)))
          (coords (particleChart θ φ₀ z)) v).2‖ ^ 2 ≤
        (max (β θ) (2 * Real.pi / θ) * ‖(zetaChartB β θ z).2‖ ^ (1 - 1 / β θ)) ^ 2 *
          (spQ (particleChart θ φ₀ z).space v.2 / (1 + adsRad (particleChart θ φ₀ z).space) ^ 2) := by
  obtain ⟨e1, e2⟩ := fderiv_zeta_sector φ₀ hz v
  have hθ0 := hθ.out
  have hπ := Real.pi_pos
  have hβ := β.pos θ hθ0
  set H : ℝ × 𝔼 → ℝ × ℂ := fun p => zetaChart θ ((particleChart θ φ₀).symm (mk p.1 p.2)) with hH
  set p₀ := coords (particleChart θ φ₀ z) with hp₀
  set s := β θ * θ / (2 * Real.pi) with hs
  have hs0 : 0 < s := by positivity
  have hH0 : H p₀ = zetaChart θ z := congrArg (zetaChart θ) ((particleChart θ φ₀).left_inv hz)
  have hN : 0 < ‖(zetaChart θ z).2‖ := by
    show 0 < ‖zetaMap θ z.2‖
    rw [norm_zetaMap]
    exact Real.rpow_pos_of_pos ((tan_half_mem (rad_nonneg _) (rad_lt _)).2.2 (mem_particleChart_source.1 hz).1) _
  have h0 : (H p₀).2 ≠ 0 := by rw [hH0]; exact norm_pos_iff.1 hN
  have h1 : HasFDerivAt H (fderiv ℝ H p₀) p₀ := ((contDiffAt_zeta_sector φ₀ hz).1.differentiableAt infty_ne).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => (q.1, powMod s q.2)) _ (H p₀) :=
    hasFDerivAt_fst.prodMk ((((contDiffAt_powMod s h0).differentiableAt infty_ne).hasFDerivAt).comp (H p₀) hasFDerivAt_snd)
  have h3 : fderiv ℝ (fun p : ℝ × 𝔼 => zetaChartB β θ ((particleChart θ φ₀).symm (mk p.1 p.2))) p₀ v =
      ((fderiv ℝ H p₀ v).1, fderiv ℝ (powMod s) (H p₀).2 (fderiv ℝ H p₀ v).2) :=
    congrArg (fun L : ℝ × 𝔼 →L[ℝ] ℝ × ℂ => L v) (h2.comp p₀ h1).fderiv
  rw [h3]
  refine ⟨e1, ?_⟩
  obtain ⟨k1, k2⟩ := norm_fderiv_powMod hs0 h0 (fderiv ℝ H p₀ v).2
  rw [e2, hH0] at k1 k2
  rw [hH0]
  set N := ‖(zetaChart θ z).2‖
  set Q := spQ (particleChart θ φ₀ z).space v.2 / (1 + adsRad (particleChart θ φ₀ z).space) ^ 2
  set c := 2 * Real.pi / θ with hc
  have hc0 : 0 < c := exponent_pos
  have hsc : s * c = β θ := by rw [hs, hc]; field_simp
  have hk : ‖(zetaChartB β θ z).2‖ ^ (1 - 1 / β θ) = N ^ (s - 1) * N ^ (1 - θ / (2 * Real.pi)) := by
    have : ‖(zetaChartB β θ z).2‖ = N ^ s := norm_powMod hs0 _
    rw [this, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
    congr 1
    rw [hs]; field_simp; ring
  have e3 : min (β θ) c = min s 1 * c := by rw [min_mul_of_nonneg _ _ hc0.le, hsc, one_mul]
  have e4 : max (β θ) c = max s 1 * c := by rw [max_mul_of_nonneg _ _ hc0.le, hsc, one_mul]
  rw [hk, e3, e4]
  constructor
  · refine le_of_eq_of_le ?_ k1; ring
  · refine k2.trans_eq ?_; ring

end Cone

/-! ## 2. The causal vectors of `g₀` on `M`, the lines included -/

section Vectors

local notation "𝓜" => 𝓘(ℝ, ℝ × ℂ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M] {A : SingularKStructure (-1) M} {β : Exponent} {x : M}

/-- The differential at `x` of a chart `f` to `ℝ × ℂ`. -/
def dC (f : OpenPartialHomeomorph M (ℝ × ℂ)) (x : M) : TangentSpace 𝓜 x →L[ℝ] ℝ × ℂ := mfderiv 𝓜 𝓘(ℝ, ℝ × ℂ) f x

/-- The differential at `x` of the coordinates `(t, y)` of a chart `Γ` to `ũAdS₃`. -/
def dA (Γ : OpenPartialHomeomorph M (AdSCover 2)) (x : M) : TangentSpace 𝓜 x →L[ℝ] ℝ × 𝔼 :=
  mfderiv 𝓜 𝓘(ℝ, ℝ × 𝔼) (toC Γ) x

/-- **The future causal vectors of `g₀` at `x`** (`0` is one). At a regular point: those of `ũAdS₃` (`GX.TimeStep.IsFutureCausal`) in
every chart of record. At a point of a line (l.2405–2406): the half-line of `∂_t`, that is `dt(v) ≥ 0`, `dζ(v) = 0` in every chart
into a `𝒫_θ`. One chart is enough (`isFutureVec_iff_ads`, `isFutureVec_iff_line`). -/
structure IsFutureVec (β : Exponent) (A : SingularKStructure (-1) M) (x : M) (v : TangentSpace 𝓜 x) : Prop where
  regular : ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ → x ∈ Γ.source →
    TimeStep.IsFutureCausal (Γ x).space (dA Γ x v)
  line : x ∈ A.sing → ∀ (θ : ℝ) [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)),
    A.IsIso (particleStructure θ) g → x ∈ g.source →
      0 ≤ (dC (g.trans (zetaChartB β θ)) x v).1 ∧ (dC (g.trans (zetaChartB β θ)) x v).2 = 0

/-- **The causal vectors of `g₀`**: `v ≠ 0`, and `v` or `−v` is future causal. -/
def IsCausalVec (β : Exponent) (A : SingularKStructure (-1) M) (x : M) (v : TangentSpace 𝓜 x) : Prop :=
  v ≠ 0 ∧ (IsFutureVec β A x v ∨ IsFutureVec β A x (-v))

/-- The future time-like vectors of `g₀` at the regular points, the positive multiples of `∂_t` on the lines. -/
structure IsOrientVec (β : Exponent) (A : SingularKStructure (-1) M) (x : M) (v : TangentSpace 𝓜 x) : Prop where
  regular : ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ → x ∈ Γ.source →
    IsFutureTimelike (Γ x).space (dA Γ x v)
  line : x ∈ A.sing → ∀ (θ : ℝ) [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)),
    A.IsIso (particleStructure θ) g → x ∈ g.source →
      0 < (dC (g.trans (zetaChartB β θ)) x v).1 ∧ (dC (g.trans (zetaChartB β θ)) x v).2 = 0

/-- The chain rule for a function of coordinates. -/
theorem mfderiv_comp_normed {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {φ : M → F} {ψ : M → G} {H : F → G} (hφ : MDifferentiableAt 𝓜 𝓘(ℝ, F) φ x)
    (hH : DifferentiableAt ℝ H (φ x)) (h : ψ =ᶠ[𝓝 x] H ∘ φ) (v : TangentSpace 𝓜 x) :
    (mfderiv 𝓜 𝓘(ℝ, G) ψ x v : G) = fderiv ℝ H (φ x) (mfderiv 𝓜 𝓘(ℝ, F) φ x v) := by
  rw [h.mfderiv_eq]
  exact congrArg (fun Λ : TangentSpace 𝓜 x →L[ℝ] G => Λ v) (hH.hasFDerivAt.hasMFDerivAt.comp x hφ.hasMFDerivAt).mfderiv

variable [IsManifold 𝓜 ∞ M]

theorem mem_maximalAtlas (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) {f : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ smoothAtlasB β A) : f ∈ IsManifold.maximalAtlas 𝓜 ∞ M := IsManifold.subset_maximalAtlas (hat ▸ hf)

theorem contMDiffAt_chart (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) {f : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ smoothAtlasB β A) (hx : x ∈ f.source) : ContMDiffAt 𝓜 𝓘(ℝ, ℝ × ℂ) ∞ f x :=
  contMDiffAt_of_mem_maximalAtlas (mem_maximalAtlas hat hf) hx

theorem mdiffAt_chart (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) {f : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ smoothAtlasB β A) (hx : x ∈ f.source) : MDifferentiableAt 𝓜 𝓘(ℝ, ℝ × ℂ) f x :=
  (contMDiffAt_chart hat hf hx).mdifferentiableAt (by simp)

/-- The differential of a chart is bijective. -/
theorem exists_dC_equiv (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) {f : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ smoothAtlasB β A) (hx : x ∈ f.source) : ∃ e : TangentSpace 𝓜 x ≃L[ℝ] ℝ × ℂ, ∀ v, e v = dC f x v := by
  have hm := mem_maximalAtlas hat hf
  have h : f.MDifferentiable 𝓜 𝓘(ℝ, ℝ × ℂ) :=
    ⟨fun y hy => ((contMDiffAt_of_mem_maximalAtlas hm hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
      fun y hy => ((contMDiffAt_symm_of_mem_maximalAtlas hm hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  exact ⟨h.mfderiv hx, fun _ => rfl⟩

theorem dC_ne_zero (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) {f : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ smoothAtlasB β A) (hx : x ∈ f.source) {v : TangentSpace 𝓜 x} (hv : v ≠ 0) : dC f x v ≠ 0 := by
  obtain ⟨e, he⟩ := exists_dC_equiv hat hf hx
  rw [← he]; exact fun h => hv (e.map_eq_zero_iff.1 h)

section Regular

variable {Γ Γ' : OpenPartialHomeomorph M (AdSCover 2)}

omit [ChartedSpace (ℝ × ℂ) M] [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] in
theorem mem_source_ads (hx : x ∈ Γ.source) : x ∈ (Γ.trans adsHomeo.toOpenPartialHomeomorph).source := by
  rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, trivial⟩

theorem contMDiffAt_toC (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) :
    ContMDiffAt 𝓜 𝓘(ℝ, ℝ × 𝔼) ∞ (toC Γ) x :=
  ((planeC.symm.contDiff.contMDiff.contMDiffAt).comp x (contMDiffAt_chart hat (trans_adsHomeo_memB hΓ)
    (mem_source_ads hx))).congr_of_eventuallyEq (Eventually.of_forall fun y => (planeC.symm_apply_apply (toC Γ y)).symm)

theorem dC_ads (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source)
    (v : TangentSpace 𝓜 x) : dC (Γ.trans adsHomeo.toOpenPartialHomeomorph) x v = planeC (dA Γ x v) := by
  have h := mfderiv_comp_normed (φ := toC Γ) (ψ := Γ.trans adsHomeo.toOpenPartialHomeomorph) (H := planeC)
    ((contMDiffAt_toC hat hΓ hx).mdifferentiableAt (by simp)) planeC.differentiable.differentiableAt
    (Eventually.of_forall fun y => rfl) v
  rw [planeC.fderiv] at h
  exact h

theorem dA_change (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hΓ : A.IsIso adsCoverStructure Γ)
    (hΓ' : A.IsIso adsCoverStructure Γ') (hx : x ∈ Γ.source) (hx' : x ∈ Γ'.source) (v : TangentSpace 𝓜 x) :
    dA Γ' x v = fderiv ℝ (ParticleSplitting.trans Γ Γ') (toC Γ x) (dA Γ x v) :=
  mfderiv_comp_normed ((contMDiffAt_toC hat hΓ hx).mdifferentiableAt (by simp))
    ((trans_spec hΓ hΓ' hx hx').1.differentiableAt infty_ne)
    (by filter_upwards [Γ.open_source.mem_nhds hx] with y hy using (trans_toC hy).symm) v

/-- **At a regular point one chart is enough.** -/
theorem isFutureVec_iff_ads (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hΓ : A.IsIso adsCoverStructure Γ)
    (hx : x ∈ Γ.source) {v : TangentSpace 𝓜 x} : IsFutureVec β A x v ↔ TimeStep.IsFutureCausal (Γ x).space (dA Γ x v) := by
  refine ⟨fun h => h.regular Γ hΓ hx, fun h => ⟨fun Γ' hΓ' hx' => ?_, fun hs => absurd hs (notMem_sing_of_ads hΓ hx)⟩⟩
  rw [dA_change hat hΓ hΓ' hx hx']
  exact (trans_spec hΓ hΓ' hx hx').2 _ h

theorem isOrientVec_iff_ads (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hΓ : A.IsIso adsCoverStructure Γ)
    (hx : x ∈ Γ.source) {v : TangentSpace 𝓜 x} : IsOrientVec β A x v ↔ IsFutureTimelike (Γ x).space (dA Γ x v) := by
  refine ⟨fun h => h.regular Γ hΓ hx, fun h => ⟨fun Γ' hΓ' hx' => ?_, fun hs => absurd hs (notMem_sing_of_ads hΓ hx)⟩⟩
  rw [dA_change hat hΓ hΓ' hx hx']
  exact trans_timelike hΓ hΓ' hx hx' h

end Regular

section Line

variable {θ : ℝ} [hθ : Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)}

omit [ChartedSpace (ℝ × ℂ) M] [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] in
theorem mem_source_zeta (hx : x ∈ g.source) : x ∈ (g.trans (zetaChartB β θ)).source := by rwa [trans_zetaChartB_source]

/-- At a point of a line the change of charts keeps `dt` and turns `dζ`. -/
theorem dC_change (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure)
    (hg : A.IsIso (particleStructure θ) g) (hx : x ∈ g.source) (hxs : x ∈ A.sing) {θ' : ℝ} [Fact (0 < θ')]
    {g' : OpenPartialHomeomorph M (ParticleSpace θ')} (hg' : A.IsIso (particleStructure θ') g') (hx' : x ∈ g'.source) :
    ∃ u : Circle, ∀ v : TangentSpace 𝓜 x, dC (g'.trans (zetaChartB β θ')) x v =
      ((dC (g.trans (zetaChartB β θ)) x v).1, (u : ℂ) * (dC (g.trans (zetaChartB β θ)) x v).2) := by
  obtain ⟨L, _, D, Δ, hv, -⟩ := hA x hxs
  obtain rfl : θ' = θ := (coneAngle_eq_of_isIso hg' hx' hxs hv).1.symm.trans (coneAngle_eq_of_isIso hg hx hxs hv).1
  obtain ⟨k, u, h⟩ := exists_affineB β hA hg hg' hx hx' hxs
  refine ⟨u, fun v => ?_⟩
  set q₀ := (g.trans (zetaChartB β θ')) x
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => (q.1 + k, (u : ℂ) * q.2)) ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((u : ℂ) • ContinuousLinearMap.snd ℝ ℝ ℂ)) q₀ :=
    (hasFDerivAt_fst.add_const k).prodMk (hasFDerivAt_snd.const_mul (u : ℂ))
  have h2 := mfderiv_comp_normed (φ := g.trans (zetaChartB β θ')) (ψ := g'.trans (zetaChartB β θ'))
    (H := fun q : ℝ × ℂ => (q.1 + k, (u : ℂ) * q.2)) (mdiffAt_chart hat (trans_zetaChartB_mem hg) (mem_source_zeta hx))
    h1.differentiableAt h v
  rw [h1.fderiv] at h2
  exact h2

/-- **At a point of a line one chart into a `𝒫_θ` is enough.** -/
theorem isFutureVec_iff_line (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure)
    (hg : A.IsIso (particleStructure θ) g) (hx : x ∈ g.source) (hxs : x ∈ A.sing) {v : TangentSpace 𝓜 x} :
    IsFutureVec β A x v ↔ 0 ≤ (dC (g.trans (zetaChartB β θ)) x v).1 ∧ (dC (g.trans (zetaChartB β θ)) x v).2 = 0 := by
  refine ⟨fun h => h.line hxs θ g hg hx, fun h => ⟨fun Γ hΓ hx' => absurd hxs (notMem_sing_of_ads hΓ hx'),
    fun _ θ' _ g' hg' hx' => ?_⟩⟩
  obtain ⟨u, hu⟩ := dC_change hat hA hg hx hxs hg' hx'
  rw [hu, h.2, mul_zero]; exact ⟨h.1, rfl⟩

theorem isOrientVec_iff_line (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure)
    (hg : A.IsIso (particleStructure θ) g) (hx : x ∈ g.source) (hxs : x ∈ A.sing) {v : TangentSpace 𝓜 x} :
    IsOrientVec β A x v ↔ 0 < (dC (g.trans (zetaChartB β θ)) x v).1 ∧ (dC (g.trans (zetaChartB β θ)) x v).2 = 0 := by
  refine ⟨fun h => h.line hxs θ g hg hx, fun h => ⟨fun Γ hΓ hx' => absurd hxs (notMem_sing_of_ads hΓ hx'),
    fun _ θ' _ g' hg' hx' => ?_⟩⟩
  obtain ⟨u, hu⟩ := dC_change hat hA hg hx hxs hg' hx'
  rw [hu, h.2, mul_zero]; exact ⟨h.1, rfl⟩

/-- Near a line, at a regular point `z`, a sector chart `Γ` and the differential of `(t, ζ)` in terms of that of `Γ`. -/
theorem exists_sector_dC (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hg : A.IsIso (particleStructure θ) g)
    (hx : x ∈ g.source) (hxs : x ∉ A.sing) : ∃ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ ∧
      x ∈ Γ.source ∧ ∀ v : TangentSpace 𝓜 x, (dC (g.trans (zetaChartB β θ)) x v).1 = (dA Γ x v).1 ∧
        (min (β θ) (2 * Real.pi / θ) * ‖((g.trans (zetaChartB β θ)) x).2‖ ^ (1 - 1 / β θ)) ^ 2 *
            (spQ (Γ x).space (dA Γ x v).2 / (1 + adsRad (Γ x).space) ^ 2) ≤ ‖(dC (g.trans (zetaChartB β θ)) x v).2‖ ^ 2 ∧
        ‖(dC (g.trans (zetaChartB β θ)) x v).2‖ ^ 2 ≤
          (max (β θ) (2 * Real.pi / θ) * ‖((g.trans (zetaChartB β θ)) x).2‖ ^ (1 - 1 / β θ)) ^ 2 *
            (spQ (Γ x).space (dA Γ x v).2 / (1 + adsRad (Γ x).space) ^ 2) := by
  obtain ⟨φ₀, hφ₀⟩ := exists_mem_particleChart_source fun h => hxs ((hg.1 x hx).1 h)
  set Γ := g.trans (particleChart θ φ₀) with hΓd
  have hΓ : A.IsIso adsCoverStructure Γ := hg.trans (isIso_particleChart φ₀)
  have hxΓ : x ∈ Γ.source := by rw [hΓd, OpenPartialHomeomorph.trans_source]; exact ⟨hx, hφ₀⟩
  refine ⟨Γ, hΓ, hxΓ, fun v => ?_⟩
  have hz : ((zetaChart θ) (g x)).2 ≠ 0 := fun h => hxs ((snd_eq_zero_iff hg hx).1 h)
  have hd : DifferentiableAt ℝ (fun p : ℝ × 𝔼 => zetaChartB β θ ((particleChart θ φ₀).symm (mk p.1 p.2)))
      (coords (particleChart θ φ₀ (g x))) := by
    have k1 := (contDiffAt_zeta_sector φ₀ hφ₀).1.differentiableAt infty_ne
    have k2 : DifferentiableAt ℝ (fun q : ℝ × ℂ => (q.1, powMod (β θ * θ / (2 * Real.pi)) q.2)) (zetaChart θ (g x)) :=
      differentiableAt_fst.prodMk (((contDiffAt_powMod _ hz).differentiableAt infty_ne).comp _ differentiableAt_snd)
    exact DifferentiableAt.comp (g := fun q : ℝ × ℂ => (q.1, powMod (β θ * θ / (2 * Real.pi)) q.2)) _
      (by show DifferentiableAt ℝ _ (zetaChart θ ((particleChart θ φ₀).symm (particleChart θ φ₀ (g x))))
          rwa [(particleChart θ φ₀).left_inv hφ₀]) k1
  have h1 := mfderiv_comp_normed (φ := toC Γ) (ψ := g.trans (zetaChartB β θ))
    (H := fun p : ℝ × 𝔼 => zetaChartB β θ ((particleChart θ φ₀).symm (mk p.1 p.2)))
    ((contMDiffAt_toC hat hΓ hxΓ).mdifferentiableAt (by simp)) hd
    (by
      filter_upwards [Γ.open_source.mem_nhds hxΓ] with y hy
      rw [hΓd, OpenPartialHomeomorph.trans_source] at hy
      show zetaChartB β θ (g y) = zetaChartB β θ ((particleChart θ φ₀).symm (particleChart θ φ₀ (g y)))
      rw [(particleChart θ φ₀).left_inv hy.2]) v
  have h2 : dC (g.trans (zetaChartB β θ)) x v = _ := h1
  rw [h2]
  exact fderiv_zetaB_sector β φ₀ hφ₀ (dA Γ x v)

/-- **The cones of `g₀` near a line, in the coordinates `(t, ζ)`**: `|dζ| ≤ max(β(θ), 2π/θ) |ζ|^{1 − 1/β(θ)} dt`. For the printed
exponent this is l.2310, `(1/α) |ζ|^m dt`, `α = θ/2π`, `m = 1 − α`. -/
theorem zeta_estimate (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hg : A.IsIso (particleStructure θ) g)
    (hx : x ∈ g.source) (hxs : x ∉ A.sing) {v : TangentSpace 𝓜 x} (hv : IsFutureVec β A x v) :
    0 ≤ (dC (g.trans (zetaChartB β θ)) x v).1 ∧ ‖(dC (g.trans (zetaChartB β θ)) x v).2‖ ≤
      max (β θ) (2 * Real.pi / θ) * ‖((g.trans (zetaChartB β θ)) x).2‖ ^ (1 - 1 / β θ) *
        (dC (g.trans (zetaChartB β θ)) x v).1 := by
  obtain ⟨Γ, hΓ, hxΓ, h⟩ := exists_sector_dC hat hg hx hxs
  obtain ⟨h1, -, h2⟩ := h v
  obtain ⟨h3, h4⟩ := isFutureCausal_iff_spQ.1 (hv.regular Γ hΓ hxΓ)
  rw [h1]
  refine ⟨h3, ?_⟩
  have hr := adsRad_pos (Γ x).space
  have h5 : 0 ≤ max (β θ) (2 * Real.pi / θ) * ‖((g.trans (zetaChartB β θ)) x).2‖ ^ (1 - 1 / β θ) :=
    mul_nonneg ((β.pos θ hθ.out).le.trans (le_max_left _ _)) (Real.rpow_nonneg (norm_nonneg _) _)
  refine le_of_sq_le_sq ?_ (mul_nonneg h5 h3)
  refine h2.trans ?_
  rw [mul_pow _ (dA Γ x v).1]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (dA Γ x v).1) hr.le, sq_nonneg (dA Γ x v).1]

end Line

/-! ### Continuity, and the closed cones -/

section Closed

/-- The tangent vector at `y` of coordinates `w` in the chart `f`, as a point of the tangent bundle. -/
def iT (f : OpenPartialHomeomorph M (ℝ × ℂ)) (y : M) (w : ℝ × ℂ) : TangentBundle 𝓜 M :=
  tangentMap 𝓘(ℝ, ℝ × ℂ) 𝓜 f.symm ⟨f y, w⟩

omit [IsManifold 𝓜 ∞ M] in
theorem mk_congr {a b : M} (h : a = b) (w : ℝ × ℂ) :
    (⟨a, (w : TangentSpace 𝓜 a)⟩ : TangentBundle 𝓜 M) = ⟨b, (w : TangentSpace 𝓜 b)⟩ := by subst h; rfl

theorem mdiff_chart (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) {f : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ smoothAtlasB β A) : f.MDifferentiable 𝓜 𝓘(ℝ, ℝ × ℂ) := by
  have hm := mem_maximalAtlas hat hf
  exact ⟨fun y hy => ((contMDiffAt_of_mem_maximalAtlas hm hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    fun y hy => ((contMDiffAt_symm_of_mem_maximalAtlas hm hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩

theorem iT_dC (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) {f : OpenPartialHomeomorph M (ℝ × ℂ)} (hf : f ∈ smoothAtlasB β A)
    (hx : x ∈ f.source) (v : TangentSpace 𝓜 x) : iT f x (dC f x v) = ⟨x, v⟩ := by
  have h := congrArg (fun L : TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x => L v) ((mdiff_chart hat hf).symm_comp_deriv hx)
  have h' : (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓜 f.symm (f x) (dC f x v) : ℝ × ℂ) = v := h
  show (⟨f.symm (f x), mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓜 f.symm (f x) (dC f x v)⟩ : TangentBundle 𝓜 M) = _
  exact (mk_congr (f.left_inv hx) _).trans (congrArg (fun w : ℝ × ℂ => (⟨x, w⟩ : TangentBundle 𝓜 M)) h')

/-- The vector at `x` of coordinates `w` in the chart `f`. -/
theorem exists_dC_eq (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) {f : OpenPartialHomeomorph M (ℝ × ℂ)} (hf : f ∈ smoothAtlasB β A)
    (hx : x ∈ f.source) (w : ℝ × ℂ) : ∃ v : TangentSpace 𝓜 x, dC f x v = w := by
  obtain ⟨e, he⟩ := exists_dC_equiv hat hf hx
  exact ⟨e.symm w, by rw [← he, e.apply_symm_apply]⟩

theorem contMDiffOn_tangentMap_symm (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) {f : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ smoothAtlasB β A) : ContMDiffOn 𝓘(ℝ, ℝ × ℂ).tangent (𝓜).tangent ∞ (tangentMap 𝓘(ℝ, ℝ × ℂ) 𝓜 f.symm)
      (Bundle.TotalSpace.proj ⁻¹' f.target) := by
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas hat hf)).contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) f.open_target.uniqueMDiffOn
  refine h1.congr fun p hp => ?_
  exact (tangentMapWithin_eq_tangentMap (f.open_target.uniqueMDiffOn _ hp) ((mdiff_chart hat hf).mdifferentiableAt_symm hp)).symm

theorem continuous_mk_model : Continuous
    (fun p : (ℝ × ℂ) × (ℝ × ℂ) => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ))) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous

theorem continuousAt_iT (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) {f : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ smoothAtlasB β A) (hx : x ∈ f.source) (w : ℝ × ℂ) :
    ContinuousAt (fun p : M × (ℝ × ℂ) => iT f p.1 p.2) (x, w) := by
  have h1 : ContinuousAt (tangentMap 𝓘(ℝ, ℝ × ℂ) 𝓜 f.symm) (⟨f x, w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :=
    (contMDiffOn_tangentMap_symm hat hf).continuousOn.continuousAt
      ((f.open_target.preimage (FiberBundle.continuous_proj _ _)).mem_nhds (f.map_source hx))
  have h2 : ContinuousAt (fun p : M × (ℝ × ℂ) => (f p.1, p.2)) (x, w) :=
    ((f.continuousAt hx).comp_of_eq continuousAt_fst rfl).prodMk continuousAt_snd
  exact h1.comp_of_eq ((continuous_mk_model.continuousAt (x := (f x, w))).comp_of_eq h2 rfl) rfl

/-- A quadratic form that is a continuous section, on the tangent bundle. -/
theorem continuous_quad {B : ∀ x : M, TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ}
    (hB : ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ) x (B x))) :
    Continuous fun p : TangentBundle 𝓜 M => B p.1 p.2 p.2 := by
  haveI : IsManifold 𝓜 1 M := .of_le (n := ∞) (by simp)
  have h1 : Continuous (fun p : TangentBundle 𝓜 M => p.1) := FiberBundle.continuous_proj _ _
  have h2 := hB.continuous.comp h1
  have h3 := Continuous.clm_bundle_apply₂ (F₁ := ℝ × ℂ) (F₂ := ℝ × ℂ) (F₃ := ℝ) (E₁ := fun x : M => TangentSpace 𝓜 x)
    (E₂ := fun x : M => TangentSpace 𝓜 x) (E₃ := fun _ : M => ℝ) (b := fun p : TangentBundle 𝓜 M => p.1)
    (ψ := fun p => B p.1) (v := fun p => p.2) (w := fun p => p.2) h2 continuous_id continuous_id
  exact continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp h3)

/-- **The cones of `g₀` are closed in the tangent bundle, if `β > 1` at the cone angles**, in one chart about `x`: a vector at `x` that is
not future causal has no future causal vectors near it. -/
theorem exists_chart_closed (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure) (hb : IsDegenerate β A) (x : M) :
    ∃ f ∈ smoothAtlasB β A, x ∈ f.source ∧ ∀ w : ℝ × ℂ, (∀ v : TangentSpace 𝓜 x, dC f x v = w → ¬ IsFutureVec β A x v) →
      ∀ᶠ p in 𝓝 (x, w), ∀ v : TangentSpace 𝓜 p.1, dC f p.1 v = p.2 → ¬ IsFutureVec β A p.1 v := by
  by_cases hxs : x ∈ A.sing
  · obtain ⟨θ, hθ, g, -, hx, -, -, hg, -⟩ := exists_particleChart hA hxs univ_mem 0
    set f := g.trans (zetaChartB β θ) with hf
    have hfA : f ∈ smoothAtlasB β A := trans_zetaChartB_mem hg
    have hxf : x ∈ f.source := mem_source_zeta hx
    refine ⟨f, hfA, hxf, fun w hw => ?_⟩
    set m := 1 - 1 / β θ with hm
    have hm0 : 0 < m := by
      have hβ := hb θ g hg ⟨x, hx, hxs⟩
      have : 1 / β θ < 1 := (div_lt_one (one_pos.trans hβ)).2 hβ
      linarith
    have hx0 : (f x).2 = 0 := (snd_eq_zero_iffB hg hx).2 hxs
    have hnear : ∀ᶠ p : M × (ℝ × ℂ) in 𝓝 (x, w), p.1 ∈ g.source :=
      continuousAt_fst.eventually (g.open_source.mem_nhds hx)
    obtain ⟨v₀, hv₀⟩ := exists_dC_eq hat hfA hxf w
    have hw' : ¬ (0 ≤ w.1 ∧ w.2 = 0) := fun h =>
      hw v₀ hv₀ ((isFutureVec_iff_line hat hA hg hx hxs).2 (by rw [← hf, hv₀]; exact h))
    by_cases h2 : w.2 = 0
    · have h1 : w.1 < 0 := not_le.1 fun h => hw' ⟨h, h2⟩
      filter_upwards [hnear, (continuous_fst.comp continuous_snd).continuousAt.eventually (gt_mem_nhds h1)] with p hp hp1 v hv hF
      have hp1 : p.2.1 < 0 := hp1
      rw [← hv] at hp1
      by_cases hps : p.1 ∈ A.sing
      · exact absurd (hF.line hps θ g hg hp).1 (not_le.2 hp1)
      · exact absurd (zeta_estimate hat hg hp hps hF).1 (not_le.2 hp1)
    · -- `|ω| > K |ζ|^m |τ|` near `(x, w)`
      have h3 : ContinuousAt (fun p : M × (ℝ × ℂ) => max (β θ) (2 * Real.pi / θ) * ‖(f p.1).2‖ ^ m * p.2.1 - ‖p.2.2‖) (x, w) := by
        have k1 : ContinuousAt (fun p : M × (ℝ × ℂ) => (f p.1).2) (x, w) :=
          continuous_snd.continuousAt.comp ((f.continuousAt hxf).comp_of_eq continuousAt_fst rfl)
        exact ((continuousAt_const.mul (k1.norm.rpow_const (Or.inr hm0.le))).mul
          (continuous_fst.comp continuous_snd).continuousAt).sub (continuous_snd.comp continuous_snd).continuousAt.norm
      have h4 : max (β θ) (2 * Real.pi / θ) * ‖(f x).2‖ ^ m * w.1 - ‖w.2‖ < 0 := by
        rw [hx0, norm_zero, Real.zero_rpow hm0.ne']; simpa using h2
      have h5 : ContinuousAt (fun p : M × (ℝ × ℂ) => p.2.2) (x, w) := (continuous_snd.comp continuous_snd).continuousAt
      filter_upwards [hnear, h3.eventually (gt_mem_nhds h4), h5.eventually_ne h2] with p hp hp1 hp2 v hv hF
      by_cases hps : p.1 ∈ A.sing
      · exact hp2 (by rw [← hv]; exact (hF.line hps θ g hg hp).2)
      · have := (zeta_estimate hat hg hp hps hF).2
        rw [← hf, hv] at this
        linarith
  · obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover hxs
    set f := Γ.trans adsHomeo.toOpenPartialHomeomorph with hf
    have hfA : f ∈ smoothAtlasB β A := trans_adsHomeo_memB hΓ
    have hxf : x ∈ f.source := mem_source_ads hxΓ
    refine ⟨f, hfA, hxf, fun w hw => ?_⟩
    obtain ⟨v₀, hv₀⟩ := exists_dC_eq hat hfA hxf w
    have e : ∀ y ∈ Γ.source, ∀ v : TangentSpace 𝓜 y, dA Γ y v = planeC.symm (dC f y v) := fun y hy v => by
      rw [hf, dC_ads hat hΓ hy, planeC.symm_apply_apply]
    have h1 : ¬ TimeStep.IsFutureCausal (Γ x).space (planeC.symm w) := fun h =>
      hw v₀ hv₀ ((isFutureVec_iff_ads hat hΓ hxΓ).2 (by rw [e x hxΓ, hv₀]; exact h))
    have h2 : ContinuousAt (fun p : M × (ℝ × ℂ) => ((Γ p.1).space, planeC.symm p.2)) (x, w) := by
      refine ContinuousAt.prodMk ?_ (planeC.symm.continuous.comp continuous_snd).continuousAt
      exact (continuous_space.continuousAt.comp (Γ.continuousAt hxΓ)).comp_of_eq continuousAt_fst rfl
    filter_upwards [h2.eventually (isClosed_isFutureCausal.isOpen_compl.mem_nhds h1),
      continuousAt_fst.eventually (Γ.open_source.mem_nhds hxΓ)] with p hp hpΓ v hv hF
    refine hp ?_
    have := hF.regular Γ hΓ hpΓ
    rwa [e p.1 hpΓ, hv] at this

/-- A chart gives `C^∞` vector fields with constant coordinates. -/
theorem contMDiffOn_field (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) {f : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ smoothAtlasB β A) (c : ℝ × ℂ) : ∃ s : ∀ y : M, TangentSpace 𝓜 y, (∀ y ∈ f.source, dC f y (s y) = c) ∧
      ContMDiffOn 𝓜 ((𝓜).prod 𝓘(ℝ, ℝ × ℂ)) ∞ (fun y => (⟨y, s y⟩ : TangentBundle 𝓜 M)) f.source := by
  have h0 : ContMDiffOn 𝓜 (𝓘(ℝ, ℝ × ℂ).tangent) ∞ (fun y => (⟨f y, c⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ))) f.source := by
    intro y hy
    refine ContMDiffAt.contMDiffWithinAt (Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_chart hat hf hy, ?_⟩)
    refine contMDiffAt_const (c := c) |>.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    show (trivializationAt (ℝ × ℂ) (TangentSpace 𝓘(ℝ, ℝ × ℂ)) (f y) ⟨f z, c⟩).2 = c
    rw [trivializationAt_model_space_apply]
  have h1 := (contMDiffOn_tangentMap_symm hat hf).comp h0 fun y hy => f.map_source hy
  have key : ∀ y ∈ f.source, ∀ w : ℝ × ℂ, iT f y w = ⟨y, (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓜 f.symm (f y) w : ℝ × ℂ)⟩ :=
    fun y hy w => mk_congr (f.left_inv hy) _
  refine ⟨fun y => (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓜 f.symm (f y) c : ℝ × ℂ), fun y hy => ?_, h1.congr fun y hy => (key y hy c).symm⟩
  obtain ⟨v, hv⟩ := exists_dC_eq hat hf hy c
  have h2 := iT_dC hat hf hy v
  rw [hv, key y hy] at h2
  have h3 := eq_of_heq (Bundle.TotalSpace.mk.inj h2).2
  exact (congrArg (dC f y) h3).trans hv

end Closed

/-! ## 3. A small positive definite form -/

section Form

/-- The Euclidean form of `ℝ × ℂ`. -/
def euc : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℂ) +
    ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))

theorem euc_apply (v w : ℝ × ℂ) : euc v w = v.1 * w.1 + (v.2.re * w.2.re + v.2.im * w.2.im) := by simp [euc]

theorem euc_pos {v : ℝ × ℂ} (hv : v ≠ 0) : 0 < euc v v := by
  rw [euc_apply]
  have h1 := mul_self_nonneg v.1
  have h2 := mul_self_nonneg v.2.re
  have h3 := mul_self_nonneg v.2.im
  refine (by positivity : (0 : ℝ) ≤ _).lt_of_ne fun h => hv ?_
  have e1 : v.1 = 0 := mul_self_eq_zero.1 (by linarith)
  have e2 : v.2.re = 0 := mul_self_eq_zero.1 (by linarith)
  have e3 : v.2.im = 0 := mul_self_eq_zero.1 (by linarith)
  exact Prod.ext e1 (Complex.ext e2 e3)

/-- `GX.MetricDomination.contMDiff_pullback` at one point; the proof is the same. -/
theorem contMDiffAt_pullback (B : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ) {φ : M → ℝ × ℂ} {x₀ : M}
    (hφ : ContMDiffAt 𝓜 𝓘(ℝ, ℝ × ℂ) ∞ φ x₀) :
    ContMDiffAt 𝓜 ((𝓜).prod 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ) x (pullbackForm (I := 𝓜) B φ x)) x₀ := by
  rw [contMDiffAt_section]
  have h1 := hφ.mfderiv_const (m := ∞) (by simp)
  set D := inTangentCoordinates 𝓜 𝓘(ℝ, ℝ × ℂ) id φ (mfderiv 𝓜 𝓘(ℝ, ℝ × ℂ) φ) x₀ with hD
  have h2 : ContMDiffAt 𝓜 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ) ∞
      (fun x ↦ ((ContinuousLinearMap.compL ℝ (ℝ × ℂ) (ℝ × ℂ) ℝ).flip (D x)).comp (B.comp (D x))) x₀ :=
    (ContMDiffAt.clm_comp (contMDiffAt_const (c := (ContinuousLinearMap.compL ℝ (ℝ × ℂ) (ℝ × ℂ) ℝ).flip)
      |>.clm_apply h1) (contMDiffAt_const.clm_comp h1))
  have hU : ∀ᶠ x in nhds x₀, x ∈ (chartAt (ℝ × ℂ) x₀).source :=
    (chartAt (ℝ × ℂ) x₀).open_source.mem_nhds (mem_chart_source (ℝ × ℂ) x₀)
  refine h2.congr_of_eventuallyEq (hU.mono fun x hx ↦ ?_)
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  refine (inCoordinates_apply_eq₂ (F₁ := ℝ × ℂ) (E₁ := fun x : M ↦ TangentSpace 𝓜 x) (F₂ := ℝ × ℂ)
    (E₂ := fun x : M ↦ TangentSpace 𝓜 x) (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ)
    (by simpa using hx) (by simpa using hx) (by simp)).trans ?_
  simp [hD, ContinuousLinearMap.inCoordinates, inTangentCoordinates, pullbackForm_apply]
  rfl

/-- The symmetric positive definite forms at `x`, less than `B` on the causal vectors of `g₀`. -/
def smallForms (β : Exponent) (A : SingularKStructure (-1) M) (B : ∀ x : M, TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ) (x : M) :
    Set (TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ) :=
  {φ | (∀ v w, φ v w = φ w v) ∧ (∀ v, v ≠ 0 → 0 < φ v v) ∧ ∀ v, v ≠ 0 → IsFutureVec β A x v → φ v v < B x v v}

omit [IsManifold 𝓜 ∞ M] in
theorem convex_smallForms (B : ∀ x : M, TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ) (x : M) :
    Convex ℝ (smallForms β A B x) := by
  intro φ hφ ψ hψ a b ha hb hab
  have e : ∀ v w : TangentSpace 𝓜 x, (a • φ + b • ψ) v w = a * φ v w + b * ψ v w := fun v w => rfl
  have h4 : 0 < a ∨ 0 < b := by
    by_contra hn
    push Not at hn
    linarith
  have key : ∀ p q r s : ℝ, p < r → q < s → a * p + b * q < a * r + b * s := fun p q r s h1 h2 => by
    have p1 := mul_nonneg ha (sub_pos.2 h1).le
    have p2 := mul_nonneg hb (sub_pos.2 h2).le
    rcases h4 with h | h
    · nlinarith [mul_pos h (sub_pos.2 h1)]
    · nlinarith [mul_pos h (sub_pos.2 h2)]
  refine ⟨fun v w => by rw [e, e, hφ.1 v w, hψ.1 v w], fun v hv => ?_, fun v hv hF => ?_⟩
  · rw [e]; simpa using key 0 0 _ _ (hφ.2.1 v hv) (hψ.2.1 v hv)
  · rw [e]
    have := key _ _ _ _ (hφ.2.2 v hv hF) (hψ.2.2 v hv hF)
    rwa [← add_mul, hab, one_mul] at this

omit [IsManifold 𝓜 ∞ M] in
theorem IsFutureVec.smul {v : TangentSpace 𝓜 x} (h : IsFutureVec β A x v) {c : ℝ}
    (hc : 0 ≤ c) : IsFutureVec β A x (c • v) := by
  refine ⟨fun Γ hΓ hx => ?_, fun hs θ _ g hg hx => ?_⟩
  · rw [map_smul]; exact smul_causal (h.regular Γ hΓ hx) hc
  · obtain ⟨h1, h2⟩ := h.line hs θ g hg hx
    rw [map_smul]
    exact ⟨mul_nonneg hc h1, by rw [Prod.smul_snd, h2, smul_zero]⟩

/-- **Locally there is a small form**, `ε` times a Euclidean one. -/
theorem exists_local_form (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure) (hb : IsDegenerate β A)
    {B : ∀ x : M, TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ}
    (hB : ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ) x (B x)))
    (hpos : ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec β A x v → 0 < B x v v) (x₀ : M) :
    ∃ U ∈ 𝓝 x₀, ∃ s : ∀ x : M, TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ,
      ContMDiffOn 𝓜 ((𝓜).prod 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)) (⊤ : ℕ∞)
        (fun x ↦ TotalSpace.mk' ((ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ) x (s x)) U ∧ ∀ y ∈ U, s y ∈ smallForms β A B y := by
  obtain ⟨f, hf, hx, hcl⟩ := exists_chart_closed hat hA hb x₀
  set Q : TangentBundle 𝓜 M → ℝ := fun p => B p.1 p.2 p.2 with hQ
  have hQc : Continuous Q := continuous_quad hB
  have key : ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), ∀ w ∈ sphere (0 : ℝ × ℂ) 1, ∀ v : TangentSpace 𝓜 p.2, dC f p.2 v = w →
      IsFutureVec β A p.2 v → p.1 * euc w w < Q (iT f p.2 w) := by
    refine (isCompact_sphere (0 : ℝ × ℂ) 1).eventually_forall_of_forall_eventually fun w hw => ?_
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have hpr : ContinuousAt (fun p : (ℝ × M) × (ℝ × ℂ) => (p.1.2, p.2)) ((0, x₀), w) := by fun_prop
    by_cases h : ∀ v : TangentSpace 𝓜 x₀, dC f x₀ v = w → ¬ IsFutureVec β A x₀ v
    · filter_upwards [hpr.eventually (hcl w h)] with p hp v hv hF
      exact absurd hF (hp v hv)
    · push Not at h
      obtain ⟨v, hv, hF⟩ := h
      have h1 : ContinuousAt (fun p : (ℝ × M) × (ℝ × ℂ) => p.1.1 * euc p.2 p.2 - Q (iT f p.1.2 p.2)) ((0, x₀), w) := by
        refine ContinuousAt.sub (by fun_prop) ?_
        exact hQc.continuousAt.comp ((continuousAt_iT hat hf hx w).comp_of_eq hpr rfl)
      have h2 : (0 : ℝ) * euc w w - Q (iT f x₀ w) < 0 := by
        rw [← hv, iT_dC hat hf hx, zero_mul, zero_sub, neg_lt_zero]
        exact hpos x₀ v (by rintro rfl; exact hw0 (by rw [← hv, map_zero])) hF
      filter_upwards [h1.eventually (gt_mem_nhds h2)] with p hp v _ _
      linarith
  rw [nhds_prod_eq] at key
  obtain ⟨ε, h1, hε⟩ := ((key.curry.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  refine ⟨_, inter_mem h1 (f.open_source.mem_nhds hx), fun y => ε • pullbackForm (I := 𝓜) euc f y, fun y hy => ?_, fun y hy => ?_⟩
  · exact ((contMDiffAt_pullback euc (contMDiffAt_chart hat hf hy.2)).const_smul_section).contMDiffWithinAt
  · obtain ⟨hy1, hy2⟩ := hy
    have e : ∀ v w : TangentSpace 𝓜 y, (ε • pullbackForm (I := 𝓜) euc f y) v w = ε * euc (dC f y v) (dC f y w) :=
      fun v w => rfl
    refine ⟨fun v w => ?_, fun v hv => ?_, fun v hv hF => ?_⟩
    · rw [e, e, euc_apply, euc_apply]; ring
    · rw [e]; exact mul_pos hε (euc_pos (dC_ne_zero hat hf hy2 hv))
    · rw [e]
      have hw := dC_ne_zero hat hf hy2 hv
      have hn : 0 < ‖dC f y v‖ := norm_pos_iff.2 hw
      have h2 := hy1 (‖dC f y v‖⁻¹ • dC f y v) (by simp [norm_smul, hn.ne']) (‖dC f y v‖⁻¹ • v) (by rw [map_smul])
        (hF.smul (inv_nonneg.2 hn.le))
      rw [← map_smul, iT_dC hat hf hy2, map_smul] at h2
      have h3 : Q ⟨y, ‖dC f y v‖⁻¹ • v⟩ = ‖dC f y v‖⁻¹ * (‖dC f y v‖⁻¹ * B y v v) := by simp [hQ]
      rw [h3] at h2
      simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h2
      have hi := inv_pos.2 hn
      have h4 : ‖dC f y v‖⁻¹ * (‖dC f y v‖⁻¹ * (ε * euc (dC f y v) (dC f y v))) <
          ‖dC f y v‖⁻¹ * (‖dC f y v‖⁻¹ * B y v v) := by linarith
      exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h4 hi.le) hi.le

/-- **A `C^∞` positive definite form less than `B` on the causal vectors of `g₀`**, when `B` is positive there. -/
theorem exists_small_form [T2Space M] [SigmaCompactSpace M] (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A)
    (hA : A.IsParticleStructure) (hb : IsDegenerate β A) {B : ∀ x : M, TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ}
    (hB : ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ) x (B x)))
    (hpos : ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec β A x v → 0 < B x v v) :
    ∃ q : ∀ x : M, TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ,
      ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' ((ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ) x (q x)) ∧ ∀ x, q x ∈ smallForms β A B x := by
  obtain ⟨σ, hσ⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := 𝓜) (n := ⊤)
    (F_fiber := (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ) (fun x : M => TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ) _
    (convex_smallForms (A := A) B) (exists_local_form hat hA hb hB hpos)
  exact ⟨σ, σ.contMDiff, hσ⟩

end Form

/-! ## 4. The time direction of `g₀` -/

section Orient

omit [IsManifold 𝓜 ∞ M] in
theorem convex_orient (x : M) : Convex ℝ {v : TangentSpace 𝓜 x | IsOrientVec β A x v} := by
  intro v hv w hw a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab; subst hab; simpa using hw
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab; subst hab; simpa using hv
  refine ⟨fun Γ hΓ hx => ?_, fun hs θ _ g hg hx => ?_⟩
  · rw [map_add, map_smul, map_smul]
    exact ((hv.regular Γ hΓ hx).smul ha).add ((hw.regular Γ hΓ hx).smul hb)
  · obtain ⟨h1, h2⟩ := hv.line hs θ g hg hx
    obtain ⟨h3, h4⟩ := hw.line hs θ g hg hx
    rw [map_add, map_smul, map_smul]
    refine ⟨add_pos (mul_pos ha h1) (mul_pos hb h3), ?_⟩
    rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, h2, h4, smul_zero, smul_zero, add_zero]

/-- In a chart of the atlas, any one, the vector `∂_t` is future time-like off the lines, and tangent to the line on them. -/
theorem isOrientVec_of_dC (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure)
    {f : OpenPartialHomeomorph M (ℝ × ℂ)} (hf : f ∈ smoothAtlasB β A) (hx : x ∈ f.source) {v : TangentSpace 𝓜 x}
    (hv : dC f x v = (1, 0)) : IsOrientVec β A x v := by
  rcases hf with ⟨Γ, hΓ, rfl⟩ | ⟨θ, hθ, g, hg, rfl⟩
  · have hxΓ : x ∈ Γ.source := by rw [OpenPartialHomeomorph.trans_source] at hx; exact hx.1
    refine (isOrientVec_iff_ads hat hΓ hxΓ).2 ?_
    rw [dC_ads hat hΓ hxΓ] at hv
    have e : planeC (1, 0) = (1, 0) := Prod.ext rfl (map_zero Complex.orthonormalBasisOneI.repr.symm)
    have : dA Γ x v = (1, 0) := planeC.injective (hv.trans e.symm)
    rw [this]; exact isFutureTimelike_vertical _
  · have hxg : x ∈ g.source := by rwa [trans_zetaChartB_source] at hx
    by_cases hxs : x ∈ A.sing
    · refine (isOrientVec_iff_line hat hA hg hxg hxs).2 ?_
      rw [hv]; exact ⟨one_pos, rfl⟩
    · obtain ⟨Γ, hΓ, hxΓ, h⟩ := exists_sector_dC hat hg hxg hxs
      obtain ⟨h1, h2, -⟩ := h v
      rw [hv] at h1 h2
      have hz : 0 < ‖((g.trans (zetaChartB β θ)) x).2‖ := norm_pos_iff.2 fun h => hxs ((snd_eq_zero_iffB hg hxg).1 h)
      have hr := adsRad_pos (Γ x).space
      have h3 : 0 < (min (β θ) (2 * Real.pi / θ) * ‖((g.trans (zetaChartB β θ)) x).2‖ ^ (1 - 1 / β θ)) ^ 2 :=
        pow_pos (mul_pos (lt_min (β.pos θ hθ.out) exponent_pos) (Real.rpow_pos_of_pos hz _)) 2
      have h4 : spQ (Γ x).space (dA Γ x v).2 = 0 := by
        have h5 := (spQ_nonneg (Γ x).space (dA Γ x v).2).1
        have h6 : 0 ≤ spQ (Γ x).space (dA Γ x v).2 / (1 + adsRad (Γ x).space) ^ 2 := by positivity
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
        have := (mul_eq_zero.1 (h2.antisymm (mul_nonneg h3.le h6))).resolve_left h3.ne'
        exact (div_eq_zero_iff.1 this).resolve_right (by positivity)
      refine (isOrientVec_iff_ads hat hΓ hxΓ).2 ⟨by rw [← h1]; exact one_pos, ?_⟩
      rw [h4, ← h1]
      have := pow_pos hr 2
      simpa using this

omit [IsManifold 𝓜 ∞ M] in
theorem IsOrientVec.isFutureVec {v : TangentSpace 𝓜 x} (h : IsOrientVec β A x v) : IsFutureVec β A x v :=
  ⟨fun Γ hΓ hx => (h.regular Γ hΓ hx).causal, fun hs θ _ g hg hx => ⟨(h.line hs θ g hg hx).1.le, (h.line hs θ g hg hx).2⟩⟩

omit [IsManifold 𝓜 ∞ M] in
theorem IsOrientVec.ne_zero (hA : A.IsParticleStructure) {v : TangentSpace 𝓜 x} (h : IsOrientVec β A x v) : v ≠ 0 := by
  rintro rfl
  by_cases hxs : x ∈ A.sing
  · obtain ⟨θ, hθ, g, -, hx, -, -, hg, -⟩ := exists_particleChart hA hxs univ_mem 0
    have := (h.line hxs θ g hg hx).1
    rw [map_zero] at this; exact lt_irrefl _ this
  · obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover hxs
    have := (h.regular Γ hΓ hxΓ).ne_zero
    exact this (map_zero _)

/-- **A time direction of `g₀`**: a `C^∞` vector field on `M`, future time-like for `g₀` at the regular points, a positive multiple of
`∂_t` on the lines. Any cone angles. -/
theorem exists_orientation [T2Space M] [SigmaCompactSpace M] (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A)
    (hA : A.IsParticleStructure) : ∃ V : ∀ x : M, TangentSpace 𝓜 x,
      ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ, ℝ × ℂ)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) ∧ ∀ x, IsOrientVec β A x (V x) := by
  haveI : IsManifold 𝓜 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨σ, hσ⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := 𝓜) (n := ⊤) (F_fiber := ℝ × ℂ)
    (fun x : M => TangentSpace 𝓜 x) _ (convex_orient (A := A)) fun x₀ => by
      obtain ⟨f, hf, hx⟩ := exists_mem_smoothAtlasB β hA x₀
      obtain ⟨s, h1, h2⟩ := contMDiffOn_field hat hf (1, 0)
      exact ⟨f.source, f.open_source.mem_nhds hx, s, h2, fun y hy => isOrientVec_of_dC hat hA hf hy (h1 y hy)⟩
  exact ⟨σ, σ.contMDiff, hσ⟩

end Orient

/-! ## 5. Domination, stable causality -/

section Domination

/-- **Domination, `g₀ ≺ g`** (l.2408–2410), for the singular `g₀` and a `C^∞` Lorentzian metric `g` on `M`: every causal vector of `g₀`,
at the points of the lines too, is time-like for `g`. -/
def SingDominates (β : Exponent) (A : SingularKStructure (-1) M) (g : LorentzMetric 𝓜 M) : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓜 x), IsCausalVec β A x v → g.IsTimelike v

/-- **`g₀` is stably causal** (l.2411–2412): there is a `C^∞` Lorentzian metric `g′` on `M`, chronological, with `g₀ ≺ g′`. The
`C^∞` structure of `M` is an instance here; it is `GX.ExponentAtlas.smoothStructureB β` in `IsStablyCausalFor`. -/
def IsSingStablyCausal (β : Exponent) (A : SingularKStructure (-1) M) : Prop :=
  ∃ g' : LorentzMetric 𝓜 M, SingDominates β A g' ∧ g'.IsChronological

theorem singDominates_iff {g : LorentzMetric 𝓜 M} :
    SingDominates β A g ↔ ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec β A x v → g.val x v v < 0 := by
  refine ⟨fun h x v h0 hv => h x v ⟨h0, Or.inl hv⟩, fun h x v ⟨h0, hv⟩ => ?_⟩
  rcases hv with hv | hv
  · exact h x v h0 hv
  · have := h x (-v) (neg_ne_zero.2 h0) hv
    simpa [LorentzMetric.IsTimelike] using this

theorem SingDominates.trans {g g' : LorentzMetric 𝓜 M} (h : SingDominates β A g) (h' : g ≺ g') : SingDominates β A g' :=
  fun x v hv => h' x v (h x v hv).isCausal

/-- **Where `g₀` is a `LorentzMetric` `G`**, for instance if there are no lines: domination and stable causality are the printed ones. -/
theorem isSingStablyCausal_iff_metric {G : LorentzMetric 𝓜 M} (hG : ∀ (x : M) (v : TangentSpace 𝓜 x), G.IsCausal v ↔ IsCausalVec β A x v) :
    (∀ g : LorentzMetric 𝓜 M, SingDominates β A g ↔ G ≺ g) ∧ (IsSingStablyCausal β A ↔ G.IsStablyCausal) := by
  have h : ∀ g : LorentzMetric 𝓜 M, SingDominates β A g ↔ G ≺ g := fun g =>
    ⟨fun h x v hv => h x v ((hG x v).1 hv), fun h x v hv => h x v ((hG x v).2 hv)⟩
  exact ⟨h, exists_congr fun g => and_congr_left fun _ => h g⟩

/-- The field of `exists_orientation` is a time orientation of every `g` with `g₀ ≺ g`. -/
theorem SingDominates.isTimeOrientation (hA : A.IsParticleStructure) {g : LorentzMetric 𝓜 M} (h : SingDominates β A g)
    {V : ∀ x : M, TangentSpace 𝓜 x} (hVc : Continuous fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M))
    (hV : ∀ x, IsOrientVec β A x (V x)) : g.IsTimeOrientation V :=
  ⟨hVc, fun x => h x _ ⟨(hV x).ne_zero hA, Or.inl (hV x).isFutureVec⟩⟩

omit [IsManifold 𝓜 ∞ M] in
theorem form_symm_congr {x : M} {φ ψ : TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ} (h : ∀ v w, φ v w = φ w v)
    (h' : ∀ v w, ψ v w = ψ w v) (v w : TangentSpace 𝓜 x) : (φ + ψ) v w = (φ + ψ) w v := by
  show φ v w + ψ v w = φ w v + ψ w v
  rw [h, h']

/-- **Interposition** (l.2414–2415): « there is a smooth Lorentzian metric `g` such that `g₀ ≺ g ≺ g′` ». -/
theorem SingDominates.exists_between [T2Space M] [SigmaCompactSpace M] (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A)
    (hA : A.IsParticleStructure) (hb : IsDegenerate β A) {g' : LorentzMetric 𝓜 M} (h : SingDominates β A g') :
    ∃ g : LorentzMetric 𝓜 M, SingDominates β A g ∧ g ≺ g' := by
  have hd := singDominates_iff.1 h
  obtain ⟨q, hq, hqs⟩ := exists_small_form hat hA hb (B := fun x => -g'.val x) g'.smooth.neg_section fun x v h0 hv => by
    show 0 < -(g'.val x v v)
    linarith [hd x v h0 hv]
  obtain ⟨V, -, hV⟩ := exists_orientation hat hA
  have hlt : ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec β A x v → (g'.val x + q x) v v < 0 := fun x v h0 hv => by
    have h1 : q x v v < -(g'.val x v v) := (hqs x).2.2 v h0 hv
    show g'.val x v v + q x v v < 0
    linarith
  let g : LorentzMetric 𝓜 M :=
    { val := fun x => g'.val x + q x
      symm := fun x => form_symm_congr (g'.symm x) (hqs x).1
      signature := fun x => by
        have h0 := (hV x).ne_zero hA
        have ht := hlt x (V x) h0 (hV x).isFutureVec
        have ht' := hd x (V x) h0 (hV x).isFutureVec
        refine ⟨V x, ht, fun v hv hv0 => ?_⟩
        refine pos_of_hyperplane (B := ContinuousLinearMap.coeLM ℝ ∘ₗ (g'.val x + q x).toLinearMap)
          (form_symm_congr (g'.symm x) (hqs x).1) ht (ℓ := (g'.val x (V x)).toLinearMap) ht'.ne (fun w hw hw0 => ?_) hv hv0
        have h1 : 0 < g'.val x w w := LorentzMetric.IsTimelike.pos_of_orthogonal (g := g') ht' hw hw0
        exact add_pos h1 ((hqs x).2.1 w hw0)
      smooth := g'.smooth.add_section hq }
  refine ⟨g, singDominates_iff.2 hlt, fun x v hv => ?_⟩
  have h1 : g'.val x v v + q x v v ≤ 0 := hv.2
  show g'.val x v v < 0
  linarith [(hqs x).2.1 v hv.1]

/-- **A `C^∞` function increasing on the causal vectors of `g₀`, the lines included, makes `g₀` stably causal**: the witness is
`q − dT²`, `q` a small positive definite form. -/
theorem isSingStablyCausal_of_temporal [T2Space M] [SigmaCompactSpace M] (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A)
    (hA : A.IsParticleStructure) (hb : IsDegenerate β A) {T : M → ℝ} (hT : ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ T)
    (hd : ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec β A x v → 0 < LorentzMetric.dreal T x v) :
    IsSingStablyCausal β A := by
  set ℓ : ∀ x : M, TangentSpace 𝓜 x →L[ℝ] ℝ := LorentzMetric.dreal T with hℓ
  have hB := LorentzMetric.contMDiff_sq_dreal (I := 𝓜) hT
  obtain ⟨q, hq, hqs⟩ := exists_small_form hat hA hb (B := fun x => (ℓ x).smulRight (ℓ x)) hB fun x v h0 hv =>
    mul_pos (hd x v h0 hv) (hd x v h0 hv)
  obtain ⟨V, -, hV⟩ := exists_orientation hat hA
  have hlt : ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec β A x v → q x v v - ℓ x v * ℓ x v < 0 := fun x v h0 hv =>
    sub_neg.2 ((hqs x).2.2 v h0 hv)
  have hs : ∀ (x : M) (v w : TangentSpace 𝓜 x), q x v w - ℓ x v * ℓ x w = q x w v - ℓ x w * ℓ x v := fun x v w => by
    rw [(hqs x).1 v w, mul_comm]
  let g : LorentzMetric 𝓜 M :=
    { val := fun x => q x - (ℓ x).smulRight (ℓ x)
      symm := hs
      signature := fun x => by
        have h0 := (hV x).ne_zero hA
        have ht := hlt x (V x) h0 (hV x).isFutureVec
        refine ⟨V x, ht, fun v hv hv0 => ?_⟩
        refine pos_of_hyperplane (B := ContinuousLinearMap.coeLM ℝ ∘ₗ (q x - (ℓ x).smulRight (ℓ x)).toLinearMap)
          (hs x) ht (ℓ := (ℓ x).toLinearMap) (hd x (V x) h0 (hV x).isFutureVec).ne' (fun w hw hw0 => ?_) hv hv0
        have hw' : ℓ x w = 0 := hw
        show 0 < q x w w - ℓ x w * ℓ x w
        rw [hw', mul_zero, sub_zero]
        exact (hqs x).2.1 w hw0
      smooth := hq.sub_section hB }
  refine ⟨g, singDominates_iff.2 hlt, LorentzMetric.isChronological_of_mfderiv_ne_zero (f := T)
    (hT.mdifferentiable (by simp)) fun x v hv h0 => ?_⟩
  have h0' : ℓ x v = 0 := h0
  have h1 : q x v v - ℓ x v * ℓ x v < 0 := hv
  rw [h0', mul_zero, sub_zero] at h1
  exact absurd ((hqs x).2.1 v (LorentzMetric.IsTimelike.ne_zero hv)) (not_lt.2 h1.le)

end Domination

end Vectors

/-! ## 6. From the differential to the causal curves of `g₀` -/

section OfDifferential
variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {T : M → ℝ}

/-- **A continuous function on `M` which is a time function of `M*` is a time function of `M`.** -/
theorem isTimeFunctionFor_of_reg [T2Space M] (hA : A.IsParticleStructure) (hTc : Continuous T)
    (h : IsTimeFunctionFor (A.restrictOpens A.regOpens) fun x : A.regOpens => T x) : IsTimeFunctionFor A T := by
  have hC := A.adsParticleCausality_toPrecausality hA
  have hR := (isTimeFunctionFor_reg_iff hC).1 h
  set C := A.adsParticleCausality hA
  refine (isTimeFunctionFor_iff (by norm_num) hC).2 ⟨hTc, fun x y hxy hne => ?_⟩
  -- along `≪`, for a regular end, by density of the regular points
  have h1 : ∀ {u v : M}, v ∉ A.sing → C.lt ⊤ u v → T u ≤ T v := fun {u v} hv huv => by
    by_contra hlt
    obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := hA.dense_compl_sing.inter_open_nonempty _ ((C.isOpen_lt_left ⊤ v).inter
      (isOpen_lt continuous_const hTc)) ⟨u, huv, not_le.1 hlt⟩
    exact absurd (reg_lt hA hC hR hz hv hz1) (not_lt.2 (le_of_lt hz2))
  have h2 : ∀ {u v : M}, u ∉ A.sing → C.lt ⊤ u v → T u ≤ T v := fun {u v} hu huv => by
    by_contra hlt
    obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := hA.dense_compl_sing.inter_open_nonempty _ ((C.isOpen_lt_right ⊤ u).inter
      (isOpen_lt hTc continuous_const)) ⟨v, huv, not_le.1 hlt⟩
    exact absurd (reg_lt hA hC hR hu hz hz1) (not_lt.2 (le_of_lt hz2))
  obtain ⟨w, hw, h3, h4⟩ := mem_aboveValue_of_le hA hC hR (a := T x)
    (fun ⟨w, hw, h3, h4⟩ => (h1 hw h4).not_gt h3) hxy hne
  exact h3.trans_le (h2 hw h4)

/-- The first step of a causal curve, inside an open set `W`. -/
theorem exists_first_step_in [T2Space M] {W : Opens M} (hC : C.CausallyArcConnected) {x y : M} (h : C.le W x y) (hne : x ≠ y) {V : Opens M}
    (hVW : V ≤ W) (hxV : x ∈ V) : ∃ w, w ≠ x ∧ C.le V x w ∧ C.le W w y := by
  obtain ⟨c, hc, h0, h1⟩ := (hC W le_top x y).1.1 h
  have hcc : ContinuousOn c (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_le hc
  set K : Set ℝ := {s | s ∈ Icc (0 : ℝ) 1 ∧ c s ≠ x} with hK
  have hK1 : (1 : ℝ) ∈ K := ⟨⟨zero_le_one, le_rfl⟩, by rw [h1]; exact hne.symm⟩
  have hKb : BddBelow K := ⟨0, fun s hs => hs.1.1⟩
  set s₁ := sInf K with hs₁
  have hs01 : s₁ ∈ Icc (0 : ℝ) 1 := ⟨le_csInf ⟨1, hK1⟩ fun s hs => hs.1.1, csInf_le hKb hK1⟩
  have hcs : c s₁ = x := by
    by_contra hn
    have hpos : 0 < s₁ := hs01.1.lt_of_ne fun h => hn (by rw [← h, h0])
    have h2 : ∀ᶠ s in 𝓝[Icc 0 1] s₁, c s ≠ x := (hcc s₁ hs01).eventually_ne hn
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h2
    set t := max 0 (s₁ - δ / 2) with ht
    have ht1 : t < s₁ := max_lt hpos (by linarith)
    have ht0 : t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht1.le.trans hs01.2⟩
    have h3 : c t ≠ x := hsub ⟨by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 (s₁ - δ / 2)], ht0⟩
    exact absurd (csInf_le hKb ⟨ht0, h3⟩) (not_le.2 ht1)
  obtain ⟨l, u, hl, hu, hr⟩ := hc.rel s₁ hs01 V hVW (by rw [hcs]; exact hxV)
  obtain ⟨s, hsK, hsu⟩ := exists_lt_of_csInf_lt ⟨1, hK1⟩ hu
  have h4 : s₁ < s := (csInf_le hKb hsK).lt_of_ne fun h => hsK.2 (by rw [← h, hcs])
  refine ⟨c s, hsK.2, hcs ▸ hr s₁ hs01 s hsK.1 hl h4 hsu, ?_⟩
  exact h1 ▸ hc.le_of_le hsK.1.1 hsK.1.2 le_rfl

/-- `C^∞` near a regular point with `dT > 0` on the future causal vectors: `T` increases strictly from this point. -/
theorem exists_strict_of_inc (hC : C.toPrecausality = A.precausality) (hs : IsSmoothOffLines A T)
    (hi : ∀ x ∉ A.sing, IsIncAt A T x) {x : M} (hx : x ∉ A.sing) :
    ∃ V : Opens M, x ∈ V ∧ ∀ q, C.le V x q → x ≠ q → T x < T q := by
  obtain ⟨e, ν, w₀, hxe, hchart, -⟩ := exists_isStaticChart_regular hx
  obtain ⟨Γ, U, i, hsec, hxU⟩ := hchart.sector x hxe hx
  obtain ⟨hxΓ, hΓx⟩ := hsec.chart x hxe hxU
  set F := readIn T Γ with hF
  set p := coords (Γ x) with hp
  have hp2 : p.2 = (i (e x).2).coord := by rw [hp, hΓx]; rfl
  have hp1 : p.1 = (e x).1 := by rw [hp, hΓx]; rfl
  have hFs : ContDiffAt ℝ ∞ F p := hs x hx Γ hsec.isIso hxΓ
  obtain ⟨u, h1, h2, h3, h4⟩ := exists_implicit hFs (hi x hx Γ hsec.isIso hxΓ)
  have h5 := eventually_abs_sub_lt (h2.of_le (by simp)) h3
  -- a ball where `F` increases with the time
  have h6 : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q ∧ 0 < fderiv ℝ F q (1, 0) := by
    refine ((((hFs.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun q hq =>
      hq.differentiableAt (by simp))).and ?_
    refine ((hFs.continuousAt_fderiv infty_ne).clm_apply continuousAt_const).eventually (lt_mem_nhds ?_)
    exact hi x hx Γ hsec.isIso hxΓ _ (isFutureTimelike_vertical _).causal (isFutureTimelike_vertical (Γ x).space).ne_zero
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h6.and h4)
  have hgr : Tendsto (fun q : ℝ × 𝔼 => (u q.2, q.2)) (𝓝 p) (𝓝 p) := by
    have : ContinuousAt (fun q : ℝ × 𝔼 => (u q.2, q.2)) p :=
      (ContinuousAt.comp (f := Prod.snd) (g := u) h2.continuousAt continuousAt_snd).prodMk continuousAt_snd
    rwa [ContinuousAt, h1] at this
  have hc : Tendsto (fun z => coords (Γ z)) (𝓝 x) (𝓝 p) :=
    (continuous_angle.prodMk continuous_space).continuousAt.comp (Γ.continuousAt hxΓ)
  have h5' : ∀ᶠ q : ℝ × 𝔼 in 𝓝 p, q.2 ≠ p.2 → |u q.2 - u p.2| < dist (AdSHemi.of q.2) (AdSHemi.of p.2) := by
    have : Tendsto (fun q : ℝ × 𝔼 => (q.2, p.2)) (𝓝 p) (𝓝 (p.2, p.2)) :=
      (continuous_snd.prodMk continuous_const).tendsto p
    exact this.eventually h5
  have h7 : ∀ᶠ z in 𝓝 x, (z ∈ e.source ∧ (e z).2 ∈ U) ∧ (coords (Γ z) ∈ ball p r ∧
      (u (coords (Γ z)).2, (coords (Γ z)).2) ∈ ball p r) ∧ ((coords (Γ z)).2 ≠ p.2 →
        |u (coords (Γ z)).2 - u p.2| < dist (AdSHemi.of (coords (Γ z)).2) (AdSHemi.of p.2)) :=
    (Filter.Eventually.and (e.open_source.mem_nhds hxe) ((continuous_snd.continuousAt.comp (e.continuousAt hxe)).eventually
      (hsec.isOpen.mem_nhds hxU))).and (((hc.eventually (ball_mem_nhds _ hr)).and
        ((hgr.comp hc).eventually (ball_mem_nhds _ hr))).and (hc.eventually h5'))
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1 h7
  refine ⟨⟨V, hVo⟩, hxV, fun z hz hne => ?_⟩
  obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5⟩ := hV (C.le_mem_right hz)
  obtain ⟨hzΓ, hΓz⟩ := hsec.chart z k1 k2
  set q := coords (Γ z) with hq
  have hq2 : q.2 = (i (e z).2).coord := by rw [hq, hΓz]; rfl
  have hq1 : q.1 = (e z).1 := by rw [hq, hΓz]; rfl
  have hd : dist (e x).2 (e z).2 ≤ (e z).1 - (e x).1 :=
    ((hchart.iso C hC ⟨V, hVo⟩ (fun z hz => (hV hz).1.1) _ hxV _ (C.le_mem_right hz)).1.1 hz).dist_le
  have hlt : u q.2 < q.1 := by
    by_cases h : q.2 = p.2
    · have e2 : (e z).2 = (e x).2 := hsec.injOn k2 hxU (by rw [← hq2, ← hp2, h])
      rw [e2, dist_self] at hd
      rw [h, h1, hp1, hq1]
      exact (sub_nonneg.1 hd).lt_of_ne fun h' => hne (e.injOn hxe k1 (Prod.ext h' e2.symm))
    · have k6 := (abs_lt.1 (k5 h)).2
      have k7 : dist (AdSHemi.of q.2) (AdSHemi.of p.2) = dist (e x).2 (e z).2 := by
        rw [hq2, hp2, dist_comm]; exact hsec.dist_eq _ hxU _ k2
      rw [k7, h1, hp1] at k6
      rw [hq1]; linarith
  have hseg : ∀ t ∈ Icc (u q.2) q.1, (t, q.2) ∈ ball p r := fun t ht => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at k3 k4 ⊢
    refine ⟨?_, k3.2⟩
    have a1 := abs_lt.1 (by simpa only [Real.dist_eq] using k3.1)
    have a2 := abs_lt.1 (by simpa only [Real.dist_eq] using k4.1)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hder : ∀ t ∈ Icc (u q.2) q.1, HasDerivAt (fun t => F (t, q.2)) (fderiv ℝ F (t, q.2) (1, 0)) t := fun t ht => by
    have a1 : HasFDerivAt F (fderiv ℝ F (t, q.2)) (t, q.2) := (hb _ (hseg t ht)).1.1.hasFDerivAt
    exact a1.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t q.2))
  have hmono : StrictMonoOn (fun t => F (t, q.2)) (Icc (u q.2) q.1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hder t ht').deriv]; exact (hb _ (hseg t ht')).1.2
  have e1 : F (u q.2, q.2) = F p := (hb _ k4).2.2 rfl
  have e2 := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  have e3 : F (u q.2, q.2) < F q := e2
  rw [e1] at e3
  rwa [hF, hp, hq, readIn_coords hxΓ, readIn_coords hzΓ] at e3

/-- **A continuous function on `M`, `C^∞` off the lines with `dT(v) > 0` for `v ≠ 0` future causal, is a time function**,
across the lines too. -/
theorem isTimeFunctionFor_of_inc [T2Space M] (hA : A.IsParticleStructure) (hTc : Continuous T)
    (hs : IsSmoothOffLines A T) (hi : ∀ x ∉ A.sing, IsIncAt A T x) : IsTimeFunctionFor A T := by
  have hC := A.adsParticleCausality_toPrecausality hA
  refine isTimeFunctionFor_of_reg hA hTc ((isTimeFunctionFor_reg_iff hC).2 ⟨hTc.continuousOn, fun x y hxy hne => ?_⟩)
  set C := A.adsParticleCausality hA
  have harc := causallyArcConnected hC
  have hmono : ∀ x y, C.le A.regOpens x y → T x ≤ T y := fun x y hxy => by
    obtain ⟨c, hc, h0, h1⟩ := (harc A.regOpens le_top x y).1.1 hxy
    have hcc : ContinuousOn (fun s => T (c s)) (Icc 0 1) :=
      hTc.comp_continuousOn (Causal.CurveOn.continuousOn C.isRelFamily_le hc)
    have hall : Icc (0 : ℝ) 1 ⊆ (fun s => T (c s)) ⁻¹' Ici (T x) := by
      refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
      · rw [inter_comm]; exact hcc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      · show T x ≤ T (c 0); rw [h0]
      · rintro s ⟨hsZ, hs1⟩ y hy
        have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs1
        have hreg : c s ∈ A.regOpens := hc.mem s hs'
        obtain ⟨V, hsV, hV⟩ := exists_strict_of_inc hC hs hi hreg
        obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel s hs' (V ⊓ A.regOpens) inf_le_right ⟨hsV, hreg⟩
        obtain ⟨s', k1, k2⟩ := exists_between (lt_min (show s < y from hy) (lt_min hu hs1.2))
        have k3 := k2.trans_le (min_le_left _ _)
        have k4 := k2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have k5 := k2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hle := hrel s hs' s' ⟨hs1.1.trans k1.le, k5.le⟩ hl k1 k4
        refine ⟨s', le_trans (show T x ≤ T (c s) from hsZ) ?_, k1, k3.le⟩
        by_cases hne : c s = c s'
        · exact (congrArg T hne).le
        · exact (hV _ (C.le_mono inf_le_left hle) hne).le
    have := hall (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    rwa [mem_preimage, h1] at this
  have hx : x ∈ A.regOpens := C.le_mem_left hxy
  obtain ⟨V, hxV, hV⟩ := exists_strict_of_inc hC hs hi hx
  obtain ⟨w, hwx, h1, h2⟩ := exists_first_step_in harc hxy hne (V := V ⊓ A.regOpens) inf_le_right ⟨hxV, hx⟩
  exact (hV _ (C.le_mono inf_le_left h1) hwx.symm).trans_le (hmono _ _ h2)

end OfDifferential


/-! ## 7. Time functions of `g ≻ g₀` and of `g₀` -/

section Time

local notation "𝓜" => 𝓘(ℝ, ℝ × ℂ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M] [IsManifold 𝓜 ∞ M] {A : SingularKStructure (-1) M} {β : Exponent}
  {x : M} {T : M → ℝ}

theorem isSmoothAt_of_contMDiffAt (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hT : ContMDiffAt 𝓜 𝓘(ℝ, ℝ) ∞ T x) :
    IsSmoothAt A T x := fun Γ hΓ hx => by
  set f := Γ.trans adsHomeo.toOpenPartialHomeomorph with hf
  have hxf : x ∈ f.source := mem_source_ads hx
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓜 ∞ f.symm (f x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (mem_maximalAtlas hat (trans_adsHomeo_memB hΓ)) (f.map_source hxf)
  have h2 : ContDiffAt ℝ ∞ (T ∘ f.symm) (planeC (coords (Γ x))) :=
    (ContMDiffAt.comp (f x) (by rw [f.left_inv hxf]; exact hT) h1).contDiffAt
  have h3 : ContDiffAt ℝ ∞ ((T ∘ f.symm) ∘ planeC) (coords (Γ x)) := h2.comp _ planeC.contDiff.contDiffAt
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  show T (Γ.symm (mk p.1 p.2)) = T (Γ.symm (mk (planeC.symm (planeC p)).1 (planeC.symm (planeC p)).2))
  rw [planeC.symm_apply_apply]

theorem dreal_eq_readIn (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hT : IsSmoothAt A T x)
    {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) (v : TangentSpace 𝓜 x) :
    LorentzMetric.dreal T x v = fderiv ℝ (readIn T Γ) (coords (Γ x)) (dA Γ x v) :=
  mfderiv_comp_normed (φ := toC Γ) ((contMDiffAt_toC hat hΓ hx).mdifferentiableAt (by simp))
    ((hT Γ hΓ hx).differentiableAt infty_ne)
    (by filter_upwards [Γ.open_source.mem_nhds hx] with y hy using (readIn_coords hy).symm) v

/-- **`dT(v) > 0` for the future causal `v ≠ 0` of `g₀`**, in the library (`GX.TimeStep.IsIncAt`) and on tangent vectors. -/
theorem isIncAt_iff (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hxs : x ∉ A.sing) (hT : IsSmoothAt A T x) :
    IsIncAt A T x ↔ ∀ v : TangentSpace 𝓜 x, v ≠ 0 → IsFutureVec β A x v → 0 < LorentzMetric.dreal T x v := by
  have key : ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ → x ∈ Γ.source →
      ∃ e : TangentSpace 𝓜 x ≃L[ℝ] ℝ × 𝔼, ∀ v, e v = dA Γ x v := fun Γ hΓ hx => by
    obtain ⟨e, he⟩ := exists_dC_equiv hat (trans_adsHomeo_memB hΓ) (mem_source_ads hx)
    exact ⟨e.trans planeC.symm, fun v => by
      rw [ContinuousLinearEquiv.trans_apply, he, dC_ads hat hΓ hx, planeC.symm_apply_apply]⟩
  constructor
  · intro h v h0 hv
    obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover hxs
    obtain ⟨e, he⟩ := key Γ hΓ hxΓ
    rw [dreal_eq_readIn hat hT hΓ hxΓ]
    exact h Γ hΓ hxΓ _ (hv.regular Γ hΓ hxΓ) (by rw [← he]; exact fun h => h0 (e.map_eq_zero_iff.1 h))
  · intro h Γ hΓ hxΓ w hw hw0
    obtain ⟨e, he⟩ := key Γ hΓ hxΓ
    have h1 : dA Γ x (e.symm w) = w := by rw [← he, e.apply_symm_apply]
    have h2 := h (e.symm w) (fun h => hw0 (e.symm.map_eq_zero_iff.1 h)) ((isFutureVec_iff_ads hat hΓ hxΓ).2 (by rwa [h1]))
    rwa [dreal_eq_readIn hat hT hΓ hxΓ, h1] at h2

/-- A `C^∞` function of the time alone near a point of a line increases on the causal vectors of `g₀` there. -/
theorem dreal_pos_of_isTimeAt (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hxs : x ∈ A.sing) (hT : IsTimeAt A T x)
    {v : TangentSpace 𝓜 x} (h0 : v ≠ 0) (hv : IsFutureVec β A x v) : 0 < LorentzMetric.dreal T x v := by
  obtain ⟨θ, hθ, g, hg, hx, u, h1, h2, h3⟩ := hT
  set f := g.trans (zetaChartB β θ) with hf
  obtain ⟨h4, h5⟩ := hv.line hxs θ g hg hx
  have h6 : (dC f x v).1 ≠ 0 := fun h => dC_ne_zero hat (trans_zetaChartB_mem hg) (mem_source_zeta hx) h0 (Prod.ext h h5)
  have k1 : HasFDerivAt (fun q : ℝ × ℂ => u q.1) _ (f x) :=
    ((h1.differentiableAt infty_ne).hasDerivAt.hasFDerivAt).comp (f x) hasFDerivAt_fst
  have k2 : LorentzMetric.dreal T x v = _ := mfderiv_comp_normed (φ := f) (ψ := T) (H := fun q : ℝ × ℂ => u q.1)
    (mdiffAt_chart hat (trans_zetaChartB_mem hg) (mem_source_zeta hx)) k1.differentiableAt h3 v
  rw [k2, k1.fderiv]
  have h7 := mul_pos (lt_of_le_of_ne h4 (Ne.symm h6)) h2
  show 0 < (dC f x v).1 * deriv u (g x).1
  exact h7

omit [IsManifold 𝓜 ∞ M] in
/-- The closed cone of `g₀`, plus a positive multiple of the time direction. -/
theorem IsFutureVec.add_orient (hA : A.IsParticleStructure) {u v : TangentSpace 𝓜 x} (hu : IsOrientVec β A x u)
    (hv : IsFutureVec β A x v) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : IsFutureVec β A x (b • v + a • u) ∧ b • v + a • u ≠ 0 := by
  have h1 : ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ → x ∈ Γ.source →
      TimeStep.IsFutureCausal (Γ x).space (dA Γ x (b • v + a • u)) ∧ 0 < (dA Γ x (b • v + a • u)).1 := fun Γ hΓ hx => by
    have k1 := (hu.regular Γ hΓ hx).smul ha
    have k2 := smul_causal (hv.regular Γ hΓ hx) hb
    rw [map_add, map_smul, map_smul]
    exact ⟨add_causal k2 k1.causal, add_pos_of_nonneg_of_pos k2.1 k1.1⟩
  have h2 : x ∈ A.sing → ∀ (θ : ℝ) [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)),
      A.IsIso (particleStructure θ) g → x ∈ g.source → 0 < (dC (g.trans (zetaChartB β θ)) x (b • v + a • u)).1 ∧
        (dC (g.trans (zetaChartB β θ)) x (b • v + a • u)).2 = 0 := fun hs θ _ g hg hx => by
    obtain ⟨k1, k2⟩ := hu.line hs θ g hg hx
    obtain ⟨k3, k4⟩ := hv.line hs θ g hg hx
    rw [map_add, map_smul, map_smul]
    refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg hb k3) (mul_pos ha k1), ?_⟩
    rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, k2, k4, smul_zero, smul_zero, add_zero]
  refine ⟨⟨fun Γ hΓ hx => (h1 Γ hΓ hx).1, fun hs θ _ g hg hx => ⟨(h2 hs θ g hg hx).1.le, (h2 hs θ g hg hx).2⟩⟩, fun h0 => ?_⟩
  by_cases hxs : x ∈ A.sing
  · obtain ⟨θ, hθ, g, -, hx, -, -, hg, -⟩ := exists_particleChart hA hxs univ_mem 0
    have := (h2 hxs θ g hg hx).1
    rw [h0, map_zero] at this; exact lt_irrefl _ this
  · obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover hxs
    have := (h1 Γ hΓ hxΓ).2
    rw [h0, map_zero] at this; exact lt_irrefl _ this

/-- **If `g₀ ≺ g`, the future causal vectors of `g₀` are future time-like for `g`**, for the time direction `u` of `g₀`. -/
theorem SingDominates.future (hA : A.IsParticleStructure) {g : LorentzMetric 𝓜 M} (h : SingDominates β A g)
    {u v : TangentSpace 𝓜 x} (hu : IsOrientVec β A x u) (hv : IsFutureVec β A x v) (h0 : v ≠ 0) :
    g.IsTimelike v ∧ g.val x u v < 0 := by
  have hd := singDominates_iff.1 h
  have huu : g.IsTimelike u := hd x u (hu.ne_zero hA) hu.isFutureVec
  have huu' : g.val x u u < 0 := huu
  have hvv : g.IsTimelike v := hd x v h0 hv
  refine ⟨hvv, ?_⟩
  by_contra hn
  push Not at hn
  rcases hn.eq_or_lt with h1 | h1
  · exact huu.val_ne_zero hvv.isCausal h1.symm
  · obtain ⟨k1, k2⟩ := hv.add_orient hA hu h1 (neg_pos.2 huu').le
    have k3 : g.IsTimelike (-(g.val x u u) • v + g.val x u v • u) := hd x _ k2 k1
    refine huu.val_ne_zero k3.isCausal ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

/-- **A function increasing for `g ≻ g₀` is a time function of `g₀`** (l.2416–2418): `S` is `C^∞` on `M` with `dS(v) > 0` for every
future causal `v` of `g`, `V` being a time direction of `g₀`. -/
theorem SingDominates.isTimeFunctionFor [T2Space M] (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure)
    {g : LorentzMetric 𝓜 M} (h : SingDominates β A g) {V : ∀ x : M, TangentSpace 𝓜 x} (hV : ∀ x, IsOrientVec β A x (V x))
    {S : M → ℝ} (hS : ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ S)
    (hd : ∀ (x : M) (v : TangentSpace 𝓜 x), g.IsCausal v → g.val x (V x) v < 0 → 0 < LorentzMetric.dreal S x v) :
    IsTimeFunctionFor A S ∧ (∀ x ∉ A.sing, IsIncAt A S x) ∧
      ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec β A x v → 0 < LorentzMetric.dreal S x v := by
  have h1 : ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec β A x v → 0 < LorentzMetric.dreal S x v := fun x v h0 hv => by
    obtain ⟨k1, k2⟩ := h.future hA (hV x) hv h0
    exact hd x v k1.isCausal k2
  have h2 : IsSmoothOffLines A S := fun x _ => isSmoothAt_of_contMDiffAt hat (hS x)
  have h3 : ∀ x ∉ A.sing, IsIncAt A S x := fun x hx => (isIncAt_iff hat hx (h2 x hx)).2 (h1 x)
  exact ⟨isTimeFunctionFor_of_inc hA hS.continuous h2 h3, h3, h1⟩

/-- **« Stably causal » gives a `C^∞` time function** (l.2414–2418), as in the text: interposition, the theorem for a smooth metric,
domination. -/
theorem IsSingStablyCausal.exists_timeFunction [T2Space M] [SecondCountableTopology M]
    (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure) (hb : IsDegenerate β A) (h : IsSingStablyCausal β A) :
    ∃ S : M → ℝ, ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ S ∧ IsTimeFunctionFor A S ∧ (∀ x ∉ A.sing, IsIncAt A S x) ∧
      ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec β A x v → 0 < LorentzMetric.dreal S x v := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  obtain ⟨g', h1, h2⟩ := h
  obtain ⟨g, h3, h4⟩ := h1.exists_between hat hA hb
  obtain ⟨V, hVs, hV⟩ := exists_orientation hat hA
  have hVo := h3.isTimeOrientation hA hVs.continuous hV
  have hthm := LorentzMetric.bbsthm_stabletime hVo
  obtain ⟨S, -, hS, hd⟩ := hthm.2 (hthm.1.1 ⟨g', h4, h2⟩)
  exact ⟨S, hS, h3.isTimeFunctionFor hat hA hV hS hd⟩

end Time

/-! ## 7 bis. The causal curves of `g₀` are causal curves of `g ≻ g₀` -/

section CurvesOfG

local notation "𝓜" => 𝓘(ℝ, ℝ × ℂ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M] [IsManifold 𝓜 ∞ M] {A : SingularKStructure (-1) M} {β : Exponent}

/-- A function `C^∞` on an open set `W`, with `dF(v) > 0` on the future causal vectors of `g₀` at the points of `W`, increases
strictly along the causal relation of `g₀` in `W`. -/
theorem lt_of_le_of_dreal_pos [T2Space M] (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure) {W : Opens M}
    {F : M → ℝ} (hF : ∀ x ∈ W, ContMDiffAt 𝓜 𝓘(ℝ, ℝ) ∞ F x)
    (hd : ∀ x ∈ W, ∀ v : TangentSpace 𝓜 x, v ≠ 0 → IsFutureVec β A x v → 0 < LorentzMetric.dreal F x v) {a b : M}
    (hab : (A.adsParticleCausality hA).le W a b) (hne : a ≠ b) : F a < F b := by
  have hC := A.adsParticleCausality_toPrecausality hA
  have haW : a ∈ W := (A.adsParticleCausality hA).le_mem_left hab
  have hbW : b ∈ W := (A.adsParticleCausality hA).le_mem_right hab
  have hWne : Nonempty W := ⟨⟨a, haW⟩⟩
  set ψ := W.openPartialHomeomorphSubtypeCoe hWne with hψ
  have hψA : (A.restrictOpens W).IsIso A ψ := A.isIso_restrictOpens_incl W hWne
  have hcoe : ∀ x : W, ψ x = (x : M) := fun x => congrFun (W.openPartialHomeomorphSubtypeCoe_coe hWne) x
  have hsrc : ∀ x : W, x ∈ ψ.source := fun x => by rw [hψ, W.openPartialHomeomorphSubtypeCoe_source]; trivial
  -- a chart of the restriction is one of `M`
  have key : ∀ (x : W) (Γ : OpenPartialHomeomorph W (AdSCover 2)), (A.restrictOpens W).IsIso adsCoverStructure Γ → x ∈ Γ.source →
      ∃ Γ' : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ' ∧ (x : M) ∈ Γ'.source ∧ Γ' x = Γ x ∧
        readIn (fun y : W => F y) Γ = readIn F Γ' := fun x Γ hΓ hx => by
    have e : ψ.symm (x : M) = x := by
      have := ψ.left_inv (hsrc x)
      rwa [hcoe] at this
    refine ⟨ψ.symm.trans Γ, hψA.symm.trans hΓ, ?_, ?_, funext fun p => ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨?_, ?_⟩
      · have := ψ.map_source (hsrc x)
        rwa [hcoe] at this
      · show ψ.symm (x : M) ∈ Γ.source
        rwa [e]
    · show Γ (ψ.symm (x : M)) = Γ x
      rw [e]
    · show F (Γ.symm (mk p.1 p.2) : W) = F (ψ (Γ.symm (mk p.1 p.2)))
      rw [hcoe]
  have hT : IsTimeFunctionFor (A.restrictOpens W) (fun y : W => F y) := by
    refine isTimeFunctionFor_of_inc hA.restrictOpens ?_ ?_ ?_
    · exact continuous_iff_continuousAt.2 fun x => (hF x x.2).continuousAt.comp continuous_subtype_val.continuousAt
    · intro x hx Γ hΓ hxΓ
      obtain ⟨Γ', h1, h2, h3, h4⟩ := key x Γ hΓ hxΓ
      rw [h4, ← h3]
      exact isSmoothAt_of_contMDiffAt hat (hF x x.2) Γ' h1 h2
    · intro x hx Γ hΓ hxΓ
      obtain ⟨Γ', h1, h2, h3, h4⟩ := key x Γ hΓ hxΓ
      rw [h4, ← h3]
      exact (isIncAt_iff hat hx (isSmoothAt_of_contMDiffAt hat (hF x x.2))).2 (hd x x.2) Γ' h1 h2
  have h1 := (isTimeFunctionFor_iff (by norm_num) (toPrecausality_restrict_toSubtype (U := W) hC)).1 hT
  exact h1.2 ⟨a, haW⟩ ⟨b, hbW⟩ ((le_restrict_iff _ _).2 hab) fun e => hne (congrArg Subtype.val e)

/-- **Local comparison**: if `g₀ ≺ g ≺ g′`, near `p` two points `a ≤ b` of `g₀` are equal or `a ≪ b` for `g′`. -/
theorem SingDominates.exists_local [T2Space M] (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure)
    {g g' : LorentzMetric 𝓜 M} (h : SingDominates β A g) (hg : g ≺ g') {V : ∀ x : M, TangentSpace 𝓜 x}
    (hVc : Continuous fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) (hV : ∀ x, IsOrientVec β A x (V x)) (p : M) {U : Set M}
    (hU : U ∈ 𝓝 p) : ∃ W : Opens M, p ∈ W ∧ ∀ a b, (A.adsParticleCausality hA).le W a b → a = b ∨ g'.Chron V U a b := by
  haveI : IsManifold 𝓜 1 M := .of_le (n := ∞) (by simp)
  have hVo := h.isTimeOrientation hA hVc hV
  obtain ⟨m, h1, h2⟩ := hg.exists_between
  have hVm := h1.isTimeOrientation hVo
  have e1 : ∀ᶠ x in 𝓝 p, ∀ u : ℝ × ℂ, u ≠ 0 → g.InClosedCone V p x u → m.InCone V p p u :=
    (Continuous.tendsto (f := fun x : M => (x, p)) (by fun_prop) p).eventually (LorentzMetric.eventually_cone_subset hVo h1 p)
  have e2 : ∀ᶠ x in 𝓝 p, ∀ u : ℝ × ℂ, u ≠ 0 → m.InClosedCone V p p u → g'.InCone V p x u :=
    (Continuous.tendsto (f := fun x : M => (p, x)) (by fun_prop) p).eventually (LorentzMetric.eventually_cone_subset hVm h2 p)
  obtain ⟨r, hr, hrt, hrP⟩ := LorentzMetric.exists_chart_ball (I := 𝓜) (e1.and (e2.and (eventually_mem_set.2 hU)))
  set φ := extChartAt 𝓜 p with hφ
  have hWo : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (φ p) r) :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball
  set W : Opens M := ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ p) r, hWo⟩ with hW
  have hWP : ∀ x ∈ W, _ := fun x (hx : x ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ p) r) => by
    have := hrP _ hx.2
    rwa [φ.left_inv hx.1] at this
  refine ⟨W, ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩, fun a b hab => or_iff_not_imp_left.2 fun hne => ?_⟩
  have ha : a ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ p) r := (A.adsParticleCausality hA).le_mem_left hab
  have hb : b ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ p) r := (A.adsParticleCausality hA).le_mem_right hab
  have hsub : φ b - φ a ≠ 0 := sub_ne_zero.2 fun h0 => hne (φ.injOn hb.1 ha.1 h0).symm
  -- the chord is in the closed cone of `m` at `p`
  have key : ∀ w : TangentSpace 𝓜 p, m.form p w w < 0 → m.form p (V p) w < 0 →
      m.form p w (LorentzMetric.ofE p p (φ b - φ a)) ≤ 0 := fun w hw hVw => by
    set L : (ℝ × ℂ) →L[ℝ] ℝ := -(m.val p w).comp (LorentzMetric.ofE p p) with hL
    have hd : ∀ x ∈ W, HasMFDerivAt 𝓜 𝓘(ℝ, ℝ) (fun x => L (φ x)) x (L.comp (LorentzMetric.toE p x)) := fun x hx => by
      have hx' : x ∈ (chartAt (ℝ × ℂ) p).source := by rw [← extChartAt_source 𝓜 p]; exact hx.1
      have h1 := (mdifferentiableAt_extChartAt (I := 𝓜) hx').hasMFDerivAt
      rw [LorentzMetric.toE, TangentBundle.continuousLinearMapAt_trivializationAt hx']
      exact L.hasMFDerivAt.comp x h1
    have h3 := lt_of_le_of_dreal_pos hat hA (W := W) (F := fun x => L (φ x)) (fun x hx => by
        have hx' : x ∈ (chartAt (ℝ × ℂ) p).source := by rw [← extChartAt_source 𝓜 p]; exact hx.1
        exact L.contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' hx')) (fun x hx v hv0 hv => by
      rw [LorentzMetric.dreal, (hd x hx).mfderiv]
      show 0 < -(m.val p w (LorentzMetric.ofE p p (LorentzMetric.toE p x v)))
      have hv1 : LorentzMetric.toE p x v ≠ 0 := fun h0 => by
        have := LorentzMetric.ofE_toE hx.1 v
        rw [h0, map_zero] at this
        exact hv0 this.symm
      obtain ⟨k1, k2⟩ := h.future hA (hV x) hv hv0
      have h2 := (hWP x hx).1 (LorentzMetric.toE p x v) hv1 ⟨by rw [LorentzMetric.ofE_toE hx.1]; exact le_of_lt k1, by
        rw [LorentzMetric.ofE_toE hx.1]; exact k2.le⟩
      exact neg_pos.2 (LorentzMetric.neg_of_same_side (hVm.timelike p) hw h2.1.isCausal hVw h2.2)) hab hne
    have h4 : 0 < L (φ b - φ a) := by rw [map_sub]; exact sub_pos.2 h3
    have h5 : L (φ b - φ a) = -(m.val p w (LorentzMetric.ofE p p (φ b - φ a))) := rfl
    rw [h5] at h4
    exact (neg_pos.1 h4).le
  have hcone : m.InClosedCone V p p (φ b - φ a) := by
    rcases form_dual (B := m.form p) (m.symm p) (m.signature p) (hVm.timelike p) key with h0 | ⟨h1, h2⟩
    · refine ⟨?_, ?_⟩ <;> rw [h0, map_zero]
    · exact ⟨h1, h2.le⟩
  refine .single (LorentzMetric.isTimelikeArc_segment (p := p) ha.1 hb.1 fun y hy => ?_)
  have hy' : y ∈ Metric.ball (φ p) r := (convex_ball _ _).segment_subset ha.2 hb.2 hy
  exact ⟨hrt hy', (hrP y hy').2.2, (hrP y hy').2.1 _ hsub hcone⟩

/-- **« Causal curves for `g₀` are causal curves for `g` »** (l.2418), if `g₀ ≺ g`: the causal curves of record of the singular
structure, across the lines too. Any cone angles. -/
theorem SingDominates.isCausalCurveOn [T2Space M] (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure)
    {g : LorentzMetric 𝓜 M} (h : SingDominates β A g) {V : ∀ x : M, TangentSpace 𝓜 x}
    (hVc : Continuous fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) (hV : ∀ x, IsOrientVec β A x (V x)) {J : Set ℝ} {c : ℝ → M}
    (hc : IsCausalCurveOver A J c) : g.IsCausalCurveOn V J c := by
  have hC := A.adsParticleCausality_toPrecausality hA
  set C := A.adsParticleCausality hA
  have hc' : C.CausalCurveIn ⊤ J c := (causalCurveIn_iff (by norm_num) hC).2 hc
  -- near a parameter, one segment of `J`
  have hseg : ∀ s₀ ∈ J, ∃ a ∈ J, ∃ b ∈ J, s₀ ∈ Icc a b ∧ ∃ N ∈ 𝓝 s₀, J ∩ N ⊆ Icc a b := fun s₀ hs₀ => by
    have h1 : ∃ a ∈ J, a ≤ s₀ ∧ ∃ N ∈ 𝓝 s₀, ∀ s ∈ J ∩ N, a ≤ s := by
      by_cases h : ∃ a ∈ J, a < s₀
      · obtain ⟨a, ha, h⟩ := h
        exact ⟨a, ha, h.le, _, Ioi_mem_nhds h, fun s hs => le_of_lt hs.2⟩
      · push Not at h
        exact ⟨s₀, hs₀, le_rfl, _, univ_mem, fun s hs => h s hs.1⟩
    have h2 : ∃ b ∈ J, s₀ ≤ b ∧ ∃ N ∈ 𝓝 s₀, ∀ s ∈ J ∩ N, s ≤ b := by
      by_cases h : ∃ b ∈ J, s₀ < b
      · obtain ⟨b, hb, h⟩ := h
        exact ⟨b, hb, h.le, _, Iio_mem_nhds h, fun s hs => le_of_lt hs.2⟩
      · push Not at h
        exact ⟨s₀, hs₀, le_rfl, _, univ_mem, fun s hs => h s hs.1⟩
    obtain ⟨a, ha, h1, N, hN, h3⟩ := h1
    obtain ⟨b, hb, h2, N', hN', h4⟩ := h2
    exact ⟨a, ha, b, hb, ⟨h1, h2⟩, _, inter_mem hN hN', fun s hs => ⟨h3 s ⟨hs.1, hs.2.1⟩, h4 s ⟨hs.1, hs.2.2⟩⟩⟩
  refine ⟨hc'.ordConnected, fun s₀ hs₀ => ?_, fun g' hg' s₀ hs₀ U hU => ?_⟩
  · obtain ⟨a, ha, b, hb, hs, N, hN, hsub⟩ := hseg s₀ hs₀
    have h1 : ContinuousOn c (Icc a b) := Causal.CurveOn.continuousOn C.isRelFamily_le (hc'.curve a ha b hb)
    exact ((h1 s₀ hs).mono hsub).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hN))
  · obtain ⟨a, ha, b, hb, hs, N, hN, hsub⟩ := hseg s₀ hs₀
    obtain ⟨W, hpW, hW⟩ := h.exists_local hat hA hg' hVc hV (c s₀) hU
    obtain ⟨l, u, hl, hu, hr⟩ := (hc'.curve a ha b hb).rel s₀ hs W le_top hpW
    refine ⟨N ∩ Ioo l u, inter_mem hN (Ioo_mem_nhds hl hu), fun s hs t ht hst => hW _ _ ?_⟩
    exact hr s (hsub ⟨hs.1, hs.2.1⟩) t (hsub ⟨ht.1, ht.2.1⟩) hs.2.2.1 hst ht.2.2.2

/-- **« a time function `T` for the metric `g`, which is still a time function for `g₀` since `g₀ ≺ g` »** (l.2416–2417): every
time function of `g`, only continuous. Any cone angles. -/
theorem SingDominates.isTimeFunctionFor_of_isTimeFunction [T2Space M] (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A)
    (hA : A.IsParticleStructure) {g : LorentzMetric 𝓜 M} (h : SingDominates β A g) {V : ∀ x : M, TangentSpace 𝓜 x}
    (hVc : Continuous fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) (hV : ∀ x, IsOrientVec β A x (V x)) {T : M → ℝ}
    (hT : g.IsTimeFunction V T) : IsTimeFunctionFor A T :=
  ⟨hT.1, fun J c hc => hT.2 J c (h.isCausalCurveOn hat hA hVc hV hc)⟩

end CurvesOfG

/-! ## 8. At the lines: the half-line of `∂_t`, and the limits of the regular cones -/

section AtLines

local notation "𝓜" => 𝓘(ℝ, ℝ × ℂ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M] [IsManifold 𝓜 ∞ M] {A : SingularKStructure (-1) M} {β : Exponent} {x : M}

/-- **On a line the cone of `g₀` is the half-line tangent to the line** (l.2405–2406): the multiples `c ≥ 0` of the velocity of the
line, in any chart into a `𝒫_θ`. -/
theorem isFutureVec_iff_velocity (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure) {θ : ℝ}
    [Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g) {s : ℝ}
    (hs : (s, apex) ∈ g.target) (v : TangentSpace 𝓜 (g.symm (s, apex))) :
    IsFutureVec β A (g.symm (s, apex)) v ↔
      ∃ c : ℝ, 0 ≤ c ∧ v = c • (mfderiv 𝓘(ℝ, ℝ) 𝓜 (fun r : ℝ => g.symm (r, apex)) s (1 : ℝ) : ℝ × ℂ) := by
  set f := g.trans (zetaChartB β θ) with hf
  have hfA : f ∈ smoothAtlasB β A := trans_zetaChartB_mem hg
  have hx : g.symm (s, apex) ∈ g.source := g.map_target hs
  have hxf : g.symm (s, apex) ∈ f.source := mem_source_zeta hx
  have hxs : g.symm (s, apex) ∈ A.sing := (mem_sing_iff_of_isIso hg hx).1 (by rw [g.right_inv hs])
  have hfx : ∀ r, (r, apex) ∈ g.target → f (g.symm (r, apex)) = (r, 0) := fun r hr => by
    show zetaChartB β θ (g (g.symm (r, apex))) = (r, 0)
    rw [g.right_inv hr, zetaChartB_apply, zetaMap_eq_zero.2 rfl, powMod_zero]
  have hcp : Continuous fun r : ℝ => ((r, apex) : ParticleSpace θ) := by fun_prop
  have hev : ∀ᶠ r in 𝓝 s, (r, (apex : SphHemiCone θ)) ∈ g.target := hcp.continuousAt.eventually (g.open_target.mem_nhds hs)
  have h1 : HasFDerivAt (fun r : ℝ => ((r, 0) : ℝ × ℂ)) (ContinuousLinearMap.inl ℝ ℝ ℂ) s :=
    (ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓜 (fun r : ℝ => g.symm (r, apex)) s := by
    have k1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓜 f.symm (s, 0) :=
      (mdiff_chart hat hfA).mdifferentiableAt_symm (by rw [← hfx s hs]; exact f.map_source hxf)
    refine (MDifferentiableAt.comp s k1 h1.hasMFDerivAt.mdifferentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [hev] with r hr
    show g.symm (r, apex) = f.symm (r, 0)
    rw [← hfx r hr, f.left_inv (mem_source_zeta (g.map_target hr))]
  have h3 : dC f (g.symm (s, apex)) (mfderiv 𝓘(ℝ, ℝ) 𝓜 (fun r : ℝ => g.symm (r, apex)) s (1 : ℝ)) = (1, 0) := by
    have k1 := (mdiffAt_chart hat hfA hxf).hasMFDerivAt.comp s h2.hasMFDerivAt
    have k2 : f ∘ (fun r : ℝ => g.symm (r, apex)) =ᶠ[𝓝 s] fun r : ℝ => ((r, 0) : ℝ × ℂ) := hev.mono fun r hr => hfx r hr
    have k3 := (k1.congr_of_eventuallyEq k2.symm).mfderiv
    rw [h1.hasMFDerivAt.mfderiv] at k3
    exact (congrArg (fun L : ℝ →L[ℝ] ℝ × ℂ => L 1) k3).symm
  rw [isFutureVec_iff_line hat hA hg hx hxs]
  constructor
  · rintro ⟨k1, k2⟩
    refine ⟨(dC f _ v).1, k1, ?_⟩
    obtain ⟨e, he⟩ := exists_dC_equiv hat hfA hxf
    refine e.injective ?_
    have k4 : e ((dC f (g.symm (s, apex)) v).1 • (mfderiv 𝓘(ℝ, ℝ) 𝓜 (fun r : ℝ => g.symm (r, apex)) s (1 : ℝ))) =
        (dC f (g.symm (s, apex)) v).1 • ((1, 0) : ℝ × ℂ) := by rw [map_smul, he, h3]
    refine Eq.trans ?_ k4.symm
    rw [he]
    exact Prod.ext (by simp) (by simpa using k2)
  · rintro ⟨c, hc, rfl⟩
    have k4 : dC f (g.symm (s, apex)) (c • (mfderiv 𝓘(ℝ, ℝ) 𝓜 (fun r : ℝ => g.symm (r, apex)) s (1 : ℝ))) =
        c • ((1, 0) : ℝ × ℂ) := by rw [map_smul, h3]
    have k5 : dC f (g.symm (s, apex)) (c • (mfderiv 𝓘(ℝ, ℝ) 𝓜 (fun r : ℝ => g.symm (r, apex)) s (1 : ℝ) : ℝ × ℂ)) =
        c • ((1, 0) : ℝ × ℂ) := k4
    rw [k5]
    exact ⟨by simpa using hc, by simp⟩

/-- **The cones of `g₀` degenerate along the lines to these half-lines** (l.2405–2406), if `β > 1` at the cone angles: at a point `x` of a
line the future causal vectors are the limits, in the tangent bundle, of the future causal vectors at the regular points. -/
theorem isFutureVec_iff_mem_closure (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure) (hb : IsDegenerate β A)
    (hxs : x ∈ A.sing) (v : TangentSpace 𝓜 x) : IsFutureVec β A x v ↔
      (⟨x, v⟩ : TangentBundle 𝓜 M) ∈ closure {p : TangentBundle 𝓜 M | p.1 ∉ A.sing ∧ IsFutureVec β A p.1 p.2} := by
  haveI : IsManifold 𝓜 1 M := .of_le (n := ∞) (by simp)
  constructor
  · intro hv
    obtain ⟨θ, hθ, g, -, hx, -, -, hg, -⟩ := exists_particleChart hA hxs univ_mem 0
    set f := g.trans (zetaChartB β θ) with hf
    have hfA : f ∈ smoothAtlasB β A := trans_zetaChartB_mem hg
    have hxf : x ∈ f.source := mem_source_zeta hx
    obtain ⟨h1, h2⟩ := hv.line hxs θ g hg hx
    have h3 : ContinuousAt (fun y => iT f y (dC f x v)) x :=
      (continuousAt_iT hat hfA hxf (dC f x v)).comp_of_eq (f := fun y : M => (y, dC f x v)) (by fun_prop) rfl
    rw [← iT_dC hat hfA hxf v]
    haveI : (𝓝[A.singᶜ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hA.dense_compl_sing x)
    refine mem_closure_of_tendsto (h3.tendsto.mono_left (nhdsWithin_le_nhds (s := A.singᶜ))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (f.open_source.mem_nhds hxf)] with y hy hyf
    obtain ⟨s, hs⟩ := exists_dC_eq hat hfA hyf (1, 0)
    have h4 : dC f y ((dC f x v).1 • s) = dC f x v := by
      rw [map_smul, hs]; exact Prod.ext (by simp) (by simpa using h2.symm)
    rw [← h4, iT_dC hat hfA hyf]
    exact ⟨hy, (isOrientVec_of_dC hat hA hfA hyf hs).isFutureVec.smul h1⟩
  · intro h
    by_contra hn
    obtain ⟨f, hfA, hxf, hcl⟩ := exists_chart_closed hat hA hb x
    obtain ⟨e, he⟩ := exists_dC_equiv hat hfA hxf
    have h1 := hcl (dC f x v) fun v' hv' hF => hn (by
      have : v' = v := e.injective (by rw [he, he, hv'])
      rwa [← this])
    have h2 : ContinuousAt (fun p : TangentBundle 𝓜 M => (p.1, dC f p.1 p.2)) ⟨x, v⟩ := by
      refine ContinuousAt.prodMk (FiberBundle.continuous_proj _ _).continuousAt ?_
      have k1 := (contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas hat hfA)).continuousOn_tangentMapWithin (by simp)
        f.open_source.uniqueMDiffOn
      have ho : IsOpen (Bundle.TotalSpace.proj ⁻¹' f.source : Set (TangentBundle 𝓜 M)) :=
        f.open_source.preimage (FiberBundle.continuous_proj _ _)
      have k2 := k1.continuousAt (ho.mem_nhds (show (⟨x, v⟩ : TangentBundle 𝓜 M) ∈ _ from hxf))
      have k3 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) => p.2 :=
        continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).continuous
      refine (k3.continuousAt.comp k2).congr ?_
      filter_upwards [ho.mem_nhds (show (⟨x, v⟩ : TangentBundle 𝓜 M) ∈ _ from hxf)] with p hp
      show mfderivWithin 𝓜 𝓘(ℝ, ℝ × ℂ) f f.source p.1 p.2 = mfderiv 𝓜 𝓘(ℝ, ℝ × ℂ) f p.1 p.2
      rw [mfderivWithin_of_isOpen f.open_source hp]
    obtain ⟨p, hp1, hp2⟩ := (mem_closure_iff_frequently.1 h).and_eventually (h2.eventually h1) |>.exists
    exact hp2 p.2 rfl hp1.2

/-- **Wide causal vectors near a line**: `(2/(min(β(θ), 2π/θ) k), η)`, `|η| = 1`, `k = |ζ|^{1 − 1/β(θ)}`, is future causal for `g₀`. -/
theorem isFutureVec_wide (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) {θ : ℝ} [hθ : Fact (0 < θ)]
    {g : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g) (hx : x ∈ g.source) (hxs : x ∉ A.sing)
    {η : ℂ} (hη : ‖η‖ = 1) {v : TangentSpace 𝓜 x} (hv : dC (g.trans (zetaChartB β θ)) x v =
      (2 / min (β θ) (2 * Real.pi / θ) * ‖((g.trans (zetaChartB β θ)) x).2‖ ^ (-(1 - 1 / β θ)), η)) : IsFutureVec β A x v := by
  obtain ⟨Γ, hΓ, hxΓ, h⟩ := exists_sector_dC hat hg hx hxs
  obtain ⟨h1, h2, -⟩ := h v
  rw [hv] at h1 h2
  have hz : 0 < ‖((g.trans (zetaChartB β θ)) x).2‖ := norm_pos_iff.2 fun h => hxs ((snd_eq_zero_iffB hg hx).1 h)
  set c := min (β θ) (2 * Real.pi / θ) with hc
  have hc0 : 0 < c := lt_min (β.pos θ hθ.out) exponent_pos
  set k := ‖((g.trans (zetaChartB β θ)) x).2‖ ^ (1 - 1 / β θ) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hz _
  rw [Real.rpow_neg hz.le, ← hk] at h1
  have h1 : 2 / c * k⁻¹ = (dA Γ x v).1 := h1
  have hk1 : 2 / c * k⁻¹ * (c * k) = 2 := by field_simp
  have hr := adsRad_pos (Γ x).space
  have hr1 : 1 ≤ adsRad (Γ x).space ^ 2 := by rw [adsRad_sq]; nlinarith [sq_nonneg ‖(Γ x).space‖]
  refine (isFutureVec_iff_ads hat hΓ hxΓ).2 (isFutureCausal_iff_spQ.2 ⟨?_, ?_⟩)
  · rw [← h1]; positivity
  · rw [← h1]
    set R := adsRad (Γ x).space with hR
    have hR1 : 1 ≤ R := by nlinarith
    set q := spQ (Γ x).space (dA Γ x v).2 with hq
    have e1 : (c * k) ^ 2 * q ≤ (1 + R) ^ 2 := by
      simp only [hη, one_pow] at h2
      have h2' : (c * k) ^ 2 * (q / (1 + R) ^ 2) ≤ 1 := h2
      rwa [← mul_div_assoc, div_le_one (by positivity)] at h2'
    have e2 : (c * k) ^ 2 * q ≤ (c * k) ^ 2 * (R ^ 2 * (2 / c * k⁻¹) ^ 2) := by
      have : (c * k) ^ 2 * (R ^ 2 * (2 / c * k⁻¹) ^ 2) = R ^ 2 * (2 / c * k⁻¹ * (c * k)) ^ 2 := by ring
      rw [this, hk1]; nlinarith
    exact le_of_mul_le_mul_left e2 (by positivity)

/-- **If `β(θ) ≤ 1` the regular cones have limits off the half-line at the points of the lines of angle `θ`.** -/
theorem mem_closure_wide (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure) {θ : ℝ} [hθ : Fact (0 < θ)]
    (hβ1 : β θ ≤ 1) {g : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g)
    (hx : x ∈ g.source) (hxs : x ∈ A.sing) {η : ℂ} (hη : ‖η‖ = 1) {v : TangentSpace 𝓜 x}
    (hv : dC (g.trans (zetaChartB β θ)) x v = (2 / min (β θ) (2 * Real.pi / θ) * 0 ^ (-(1 - 1 / β θ)), η)) :
    (⟨x, v⟩ : TangentBundle 𝓜 M) ∈ closure {p : TangentBundle 𝓜 M | p.1 ∉ A.sing ∧ IsFutureVec β A p.1 p.2} := by
  set f := g.trans (zetaChartB β θ) with hf
  have hfA : f ∈ smoothAtlasB β A := trans_zetaChartB_mem hg
  have hxf : x ∈ f.source := mem_source_zeta hx
  have hm0 : 0 ≤ -(1 - 1 / β θ) := by
    have : 1 ≤ 1 / β θ := (one_le_div (β.pos θ hθ.out)).2 hβ1
    linarith
  set τ : M → ℝ := fun y => 2 / min (β θ) (2 * Real.pi / θ) * ‖(f y).2‖ ^ (-(1 - 1 / β θ)) with hτ
  have hx0 : (f x).2 = 0 := (snd_eq_zero_iffB hg hx).2 hxs
  have hv' : dC f x v = (τ x, η) := by rw [hv, hτ]; simp only [hx0, norm_zero]
  have hτc : ContinuousAt τ x :=
    continuousAt_const.mul (((continuous_snd.continuousAt.comp (f.continuousAt hxf)).norm).rpow_const (Or.inr hm0))
  have h3 : ContinuousAt (fun y => iT f y (τ y, η)) x :=
    (continuousAt_iT hat hfA hxf (τ x, η)).comp_of_eq (f := fun y : M => (y, (τ y, η)))
      (continuousAt_id.prodMk (hτc.prodMk continuousAt_const)) rfl
  rw [← iT_dC hat hfA hxf v, hv']
  haveI : (𝓝[A.singᶜ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hA.dense_compl_sing x)
  refine mem_closure_of_tendsto (h3.tendsto.mono_left (nhdsWithin_le_nhds (s := A.singᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (g.open_source.mem_nhds hx)] with y hy hyg
  have hyf : y ∈ f.source := mem_source_zeta hyg
  obtain ⟨s, hs⟩ := exists_dC_eq hat hfA hyf (τ y, η)
  rw [← hs, iT_dC hat hfA hyf]
  exact ⟨hy, isFutureVec_wide hat hg hyg hy hη hs⟩

/-- **If `β(θ) < 1` at a line of angle `θ`, no smooth metric dominates `g₀`**: near the line the cones of `g₀`, in the coordinates
`(t, ζ)`, open to the half-space `dt ≥ 0`. For the printed exponent this is the case of an angle `> 2π`. -/
theorem singDominates_false (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure) {θ : ℝ} [hθ : Fact (0 < θ)]
    (hβ1 : β θ < 1) {g : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g)
    (hx : x ∈ g.source) (hxs : x ∈ A.sing) (G : LorentzMetric 𝓜 M) : ¬ SingDominates β A G := by
  intro hd
  set f := g.trans (zetaChartB β θ) with hf
  have hfA : f ∈ smoothAtlasB β A := trans_zetaChartB_mem hg
  have hxf : x ∈ f.source := mem_source_zeta hx
  -- in the limit `G ≤ 0` on the plane `dt = 0`
  have hlim : ∀ η : ℂ, ‖η‖ = 1 → ∀ v : TangentSpace 𝓜 x, dC f x v = (0, η) → G.val x v v ≤ 0 := fun η hη v hv => by
    have hm : 0 < -(1 - 1 / β θ) := by
      have : 1 < 1 / β θ := (one_lt_div (β.pos θ hθ.out)).2 hβ1
      linarith
    have h1 := mem_closure_wide hat hA hβ1.le hg hx hxs hη (v := v) (by rw [← hf, hv, Real.zero_rpow hm.ne', mul_zero])
    refine closure_minimal (fun p hp => ?_) (isClosed_le (continuous_quad G.smooth) continuous_const) h1
    by_cases h0 : p.2 = 0
    · show G.val p.1 p.2 p.2 ≤ 0
      rw [h0]; simp
    · exact (singDominates_iff.1 hd p.1 p.2 h0 hp.2).le
  -- but the orthogonal of a time-like vector meets this plane
  obtain ⟨e, he⟩ := exists_dC_equiv hat hfA hxf
  obtain ⟨t, -, hpos⟩ := G.signature x
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℂ, η ≠ 0 ∧ G.val x t (e.symm (0, η)) = 0 := by
    set a := G.val x t (e.symm (0, 1)) with ha
    set b := G.val x t (e.symm (0, Complex.I)) with hb
    by_cases h0 : a = 0
    · exact ⟨1, one_ne_zero, h0⟩
    · refine ⟨b • (1 : ℂ) - a • Complex.I, fun h => h0 ?_, ?_⟩
      · simpa using congrArg Complex.im h
      · have k1 : ((0, b • (1 : ℂ) - a • Complex.I) : ℝ × ℂ) = b • ((0, 1) : ℝ × ℂ) - a • ((0, Complex.I) : ℝ × ℂ) := by
          refine Prod.ext (by simp) rfl
        rw [k1, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, ← ha, ← hb, smul_eq_mul, smul_eq_mul]; ring
  have hn : 0 < ‖η‖ := norm_pos_iff.2 hη0
  have k2 := hlim ((‖η‖⁻¹ : ℝ) • η) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn.le), inv_mul_cancel₀ hn.ne'])
    ((‖η‖⁻¹ : ℝ) • e.symm (0, η)) (by rw [map_smul, ← he, e.apply_symm_apply]; exact Prod.ext (by simp) rfl)
  have k3 : G.val x ((‖η‖⁻¹ : ℝ) • e.symm (0, η)) ((‖η‖⁻¹ : ℝ) • e.symm (0, η)) =
      ‖η‖⁻¹ * (‖η‖⁻¹ * G.val x (e.symm (0, η)) (e.symm (0, η))) := by simp
  have k4 := hpos _ hη fun h => hη0 (congrArg Prod.snd (e.symm.map_eq_zero_iff.1 h))
  rw [k3] at k2
  have := mul_pos (inv_pos.2 hn) (mul_pos (inv_pos.2 hn) k4)
  linarith

/-- **The cones of `g₀` degenerate at the lines to the half-lines tangent to them (l.2405–2406) if and only if `β(θ) > 1` at every cone
angle `θ`.** -/
theorem isDegenerate_iff_closure (hat : atlas (ℝ × ℂ) M = smoothAtlasB β A) (hA : A.IsParticleStructure) :
    IsDegenerate β A ↔ ∀ x ∈ A.sing, ∀ v : TangentSpace 𝓜 x, IsFutureVec β A x v ↔
      (⟨x, v⟩ : TangentBundle 𝓜 M) ∈ closure {p : TangentBundle 𝓜 M | p.1 ∉ A.sing ∧ IsFutureVec β A p.1 p.2} := by
  refine ⟨fun hb x hxs v => isFutureVec_iff_mem_closure hat hA hb hxs v, fun h θ hθ g hg ⟨x, hx, hxs⟩ => ?_⟩
  by_contra hβ1
  obtain ⟨v, hv⟩ := exists_dC_eq hat (trans_zetaChartB_mem hg) (mem_source_zeta hx)
    (2 / min (β θ) (2 * Real.pi / θ) * 0 ^ (-(1 - 1 / β θ)), (1 : ℂ))
  have h1 := (h x hxs v).2 (mem_closure_wide hat hA (not_lt.1 hβ1) hg hx hxs norm_one hv)
  have h2 := (h1.line hxs θ g hg hx).2
  rw [hv] at h2
  exact one_ne_zero h2

end AtLines

/-! ## 9. On a singular AdS spacetime with particles -/

section Main

local notation "𝓜" => 𝓘(ℝ, ℝ × ℂ)

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **`g₀` is stably causal** (l.2411–2412: « there is a smooth Lorentzian metric `g′` which is chronological and such that
`g₀ ≺ g′` »), for the `C^∞` structure `GX.ExponentAtlas.smoothStructureB β` of exponent `β`. -/
def IsStablyCausalFor (β : Exponent) (hA : A.IsParticleStructure) : Prop :=
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  IsSingStablyCausal β A

/-- For the printed exponent the `C^∞` structure is `GX.ParticleAtlas.smoothStructure`. -/
theorem isStablyCausalFor_printed (hA : A.IsParticleStructure) : IsStablyCausalFor printed hA ↔
    letI := smoothStructure hA
    haveI := isManifold hA
    IsSingStablyCausal printed A := by
  have key : ∀ (c c' : ChartedSpace (ℝ × ℂ) M) (_ : c = c') (h : @IsManifold ℝ _ _ _ _ _ _ 𝓜 ∞ M _ c)
      (h' : @IsManifold ℝ _ _ _ _ _ _ 𝓜 ∞ M _ c'),
      @IsSingStablyCausal M _ c h printed A ↔ @IsSingStablyCausal M _ c' h' printed A := by
    rintro c _ rfl h h'; exact Iff.rfl
  exact key _ _ (smoothStructureB_printed hA) _ _

/-- **(1) Interposition**: if `g₀ ≺ g′` there is `g` with `g₀ ≺ g ≺ g′` (l.2414). -/
theorem exists_metric_between [T2Space M] [SecondCountableTopology M] (β : Exponent) (hA : A.IsParticleStructure)
    (hb : IsDegenerate β A) :
    letI := smoothStructureB β hA
    haveI := isManifoldB β hA
    ∀ g' : LorentzMetric 𝓜 M, SingDominates β A g' → ∃ g : LorentzMetric 𝓜 M, SingDominates β A g ∧ g ≺ g' := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  haveI := locallyCompactSpace_of_isParticleStructure hA
  exact fun g' h => h.exists_between rfl hA hb

/-- **(2)** There is a `C^∞` field `V` which is a time orientation of every `g` with `g₀ ≺ g`, future for `g₀`; and if `S` is `C^∞`
on `M` with `dS(v) > 0` for every future causal `v` of such a `g`, then `S` is a time function of `(M, g₀)`. Any exponent. -/
theorem exists_orientation_timeFunction [T2Space M] [SecondCountableTopology M] (β : Exponent) (hA : A.IsParticleStructure) :
    letI := smoothStructureB β hA
    haveI := isManifoldB β hA
    ∃ V : ∀ x : M, TangentSpace 𝓜 x, ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ, ℝ × ℂ)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) ∧
      (∀ x, IsOrientVec β A x (V x)) ∧ ∀ g : LorentzMetric 𝓜 M, SingDominates β A g → g.IsTimeOrientation V ∧
        ∀ S : M → ℝ, ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ S →
          (∀ (x : M) (v : TangentSpace 𝓜 x), g.IsCausal v → g.val x (V x) v < 0 → 0 < LorentzMetric.dreal S x v) →
            IsTimeFunctionFor A S := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  haveI := locallyCompactSpace_of_isParticleStructure hA
  obtain ⟨V, hVs, hV⟩ := exists_orientation rfl hA
  exact ⟨V, hVs, hV, fun g h => ⟨h.isTimeOrientation hA hVs.continuous hV, fun S hS hd =>
    (h.isTimeFunctionFor rfl hA hV hS hd).1⟩⟩

/-- **(4)** (l.2416–2418): there is a `C^∞` field `V`, a time orientation of every `g` with `g₀ ≺ g`, for which the causal curves of
`g₀` are causal curves of `g`, and the time functions of `g`, only continuous, are time functions of `(M, g₀)`. Any exponent. -/
theorem exists_orientation_causalCurves [T2Space M] [SecondCountableTopology M] (β : Exponent) (hA : A.IsParticleStructure) :
    letI := smoothStructureB β hA
    haveI := isManifoldB β hA
    ∃ V : ∀ x : M, TangentSpace 𝓜 x, ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ, ℝ × ℂ)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) ∧
      (∀ x, IsOrientVec β A x (V x)) ∧ ∀ g : LorentzMetric 𝓜 M, SingDominates β A g → g.IsTimeOrientation V ∧
        (∀ (J : Set ℝ) (c : ℝ → M), IsCausalCurveOver A J c → g.IsCausalCurveOn V J c) ∧
          ∀ T : M → ℝ, g.IsTimeFunction V T → IsTimeFunctionFor A T := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  haveI := locallyCompactSpace_of_isParticleStructure hA
  obtain ⟨V, hVs, hV⟩ := exists_orientation rfl hA
  exact ⟨V, hVs, hV, fun g h => ⟨h.isTimeOrientation hA hVs.continuous hV,
    fun J c hc => h.isCausalCurveOn rfl hA hVs.continuous hV hc,
    fun T hT => h.isTimeFunctionFor_of_isTimeFunction rfl hA hVs.continuous hV hT⟩⟩

/-- The time functions of `GX.TimeSmoothLines` increase on the causal vectors of `g₀`, the lines included, for every exponent. -/
theorem dreal_pos (β : Exponent) (hA : A.IsParticleStructure) {T : M → ℝ} (hT : IsSmoothTimeFunctionOn hA T) :
    letI := smoothStructureB β hA
    ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec β A x v → 0 < LorentzMetric.dreal T x v := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  intro x v h0 hv
  by_cases hx : x ∈ A.sing
  · exact dreal_pos_of_isTimeAt rfl hx (hT.time x hx) h0 hv
  · exact (isIncAt_iff rfl hx ((isSmoothAt_iffB β hA hx).2 (hT.contMDiffB β x))).1 (hT.inc x hx) v h0 hv

/-- **(3)** A `C^∞` time function on `M` as in `GX.TimeSmoothLines` makes `g₀` stably causal. -/
theorem isStablyCausalFor_of_isSmoothTimeFunctionOn [T2Space M] [SecondCountableTopology M] (β : Exponent)
    (hA : A.IsParticleStructure) (hb : IsDegenerate β A) {T : M → ℝ} (hT : IsSmoothTimeFunctionOn hA T) :
    IsStablyCausalFor β hA := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  haveI := locallyCompactSpace_of_isParticleStructure hA
  exact isSingStablyCausal_of_temporal rfl hA hb (hT.contMDiffB β) (dreal_pos β hA hT)

/-- **The theorem of l.2394–2398 for the singular `g₀`** (l.2411–2418), any cone angles, for every exponent `β > 1` at them: `g₀` is
stably causal if and only if `(M, g₀)` has a time function; and if it has one, it has one, `S`, that is `C^∞` on `M`, the lines
included, with `dS(v) > 0` for every future causal `v ≠ 0` of `g₀`. -/
theorem isStablyCausalFor_iff [T2Space M] [SecondCountableTopology M] (β : Exponent) (hA : A.IsParticleStructure)
    (hb : IsDegenerate β A) :
    (IsStablyCausalFor β hA ↔ ∃ T : M → ℝ, IsTimeFunctionFor A T) ∧
      ((∃ T : M → ℝ, IsTimeFunctionFor A T) → ∃ S : M → ℝ, IsSmoothTimeFunctionOn hA S ∧
        letI := smoothStructureB β hA
        ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ S ∧
          ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec β A x v → 0 < LorentzMetric.dreal S x v) := by
  have h2 := (exists_isSmoothTimeFunctionOn_iff hA).2
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => (h2 h).imp fun S hS => ⟨hS, hS.contMDiffB β, dreal_pos β hA hS⟩⟩
  · letI := smoothStructureB β hA
    haveI := isManifoldB β hA
    obtain ⟨S, -, h, -⟩ := IsSingStablyCausal.exists_timeFunction rfl hA hb h
    exact ⟨S, h⟩
  · obtain ⟨S, hS⟩ := h2 h
    exact isStablyCausalFor_of_isSmoothTimeFunctionOn β hA hb hS

/-- **The stable causality of `g₀` does not depend on the exponent**, among those that are `> 1` at the cone angles of `M`. -/
theorem isStablyCausalFor_congr [T2Space M] [SecondCountableTopology M] {β β' : Exponent} (hA : A.IsParticleStructure)
    (hb : IsDegenerate β A) (hb' : IsDegenerate β' A) : IsStablyCausalFor β hA ↔ IsStablyCausalFor β' hA :=
  (isStablyCausalFor_iff β hA hb).1.trans (isStablyCausalFor_iff β' hA hb').1.symm

/-- **Cone angles `< 2π`, the printed exponent**: the same theorem for the `C^∞` structure `GX.ParticleAtlas.smoothStructure`. -/
theorem isStablyCausalFor_iff_of_massive [T2Space M] [SecondCountableTopology M] (hA : A.IsMassiveParticleStructure) :
    ((letI := smoothStructure hA.isParticleStructure
      haveI := isManifold hA.isParticleStructure
      IsSingStablyCausal printed A) ↔ ∃ T : M → ℝ, IsTimeFunctionFor A T) ∧
      ((∃ T : M → ℝ, IsTimeFunctionFor A T) → ∃ S : M → ℝ, IsSmoothTimeFunctionOn hA.isParticleStructure S) := by
  have h := isStablyCausalFor_iff printed hA.isParticleStructure ((isDegenerate_printed_iff hA.isParticleStructure).2 hA)
  exact ⟨(isStablyCausalFor_printed _).symm.trans h.1, fun hT => (h.2 hT).imp fun _ hS => hS.1⟩

/-- **`g₀` is stably causal on `M` if and only if it is on the regular part `M*`** (l.2424–2425), `M*` with its own structure; there
are no lines in `M*`, so any exponent `β'` will do there. -/
theorem isStablyCausalFor_iff_reg [T2Space M] [SecondCountableTopology M] {β β' : Exponent} (hA : A.IsParticleStructure)
    (hb : IsDegenerate β A) :
    IsStablyCausalFor β hA ↔ IsStablyCausalFor β' (hA.restrictOpens (U := A.regOpens)) := by
  have hb' : IsDegenerate β' (A.restrictOpens A.regOpens) := fun θ _ g _ ⟨x, _, hx⟩ => absurd hx x.2
  rw [(isStablyCausalFor_iff β hA hb).1, (isStablyCausalFor_iff β' hA.restrictOpens hb').1]
  exact (timeFunction_tfae hA).out 1 2

/-- **If `β(θ) < 1` at a line of angle `θ`, `g₀` is not stably causal in the structure of exponent `β`**, whether `M` has a time
function or not. For the printed exponent: a cone angle `> 2π`. -/
theorem isStablyCausalFor_false {β : Exponent} (hA : A.IsParticleStructure) {θ : ℝ} [Fact (0 < θ)] (hβ1 : β θ < 1)
    {g : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g) {x : M} (hx : x ∈ g.source)
    (hxs : x ∈ A.sing) : ¬ IsStablyCausalFor β hA := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  rintro ⟨g', h, -⟩
  exact singDominates_false rfl hA hβ1 hg hx hxs g' h

/-- **The remark, for an exponent `β > 1` at the cone angles of `M`**; `bbsrem_stablecausal` is the exponent of record. In order: the lines
are `C^∞` curves with a velocity `≠ 0`, and the cone of `g₀` at their points is the half-line of this velocity (l.2405–2407); it is the
limit of the regular cones (l.2406); interposition, `g` being stably causal if `g′` is chronological (l.2414–2415); the causal curves of `g₀`
are causal curves of every `g` with `g₀ ≺ g`, and the time functions of `g`, only continuous, are time functions of `g₀`
(l.2416–2418); `g₀` is stably causal if and only if it has a time function, and then it has one that is `C^∞` on `M` (l.2411–2413). -/
theorem remark_of_isDegenerate [T2Space M] [SecondCountableTopology M] (β : Exponent) (hA : A.IsParticleStructure)
    (hb : IsDegenerate β A) :
    letI := smoothStructureB β hA
    haveI := isManifoldB β hA
    (∀ (θ : ℝ) [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)), A.IsIso (particleStructure θ) g →
      ∀ s : ℝ, (s, apex) ∈ g.target → ContMDiffAt 𝓘(ℝ, ℝ) 𝓜 ∞ (fun r : ℝ => g.symm (r, apex)) s ∧
        (mfderiv 𝓘(ℝ, ℝ) 𝓜 (fun r : ℝ => g.symm (r, apex)) s (1 : ℝ) : ℝ × ℂ) ≠ 0 ∧
        ∀ v : TangentSpace 𝓜 (g.symm (s, apex)), IsFutureVec β A (g.symm (s, apex)) v ↔
          ∃ c : ℝ, 0 ≤ c ∧ v = c • (mfderiv 𝓘(ℝ, ℝ) 𝓜 (fun r : ℝ => g.symm (r, apex)) s (1 : ℝ) : ℝ × ℂ)) ∧
    (∀ x ∈ A.sing, ∀ v : TangentSpace 𝓜 x, IsFutureVec β A x v ↔
      (⟨x, v⟩ : TangentBundle 𝓜 M) ∈ closure {p : TangentBundle 𝓜 M | p.1 ∉ A.sing ∧ IsFutureVec β A p.1 p.2}) ∧
    (∀ g' : LorentzMetric 𝓜 M, SingDominates β A g' →
      ∃ g : LorentzMetric 𝓜 M, SingDominates β A g ∧ g ≺ g' ∧ (g'.IsChronological → g.IsStablyCausal)) ∧
    (∃ V : ∀ x : M, TangentSpace 𝓜 x, ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ, ℝ × ℂ)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) ∧
      (∀ x, IsOrientVec β A x (V x)) ∧ ∀ g : LorentzMetric 𝓜 M, SingDominates β A g → g.IsTimeOrientation V ∧
        (∀ (J : Set ℝ) (c : ℝ → M), IsCausalCurveOver A J c → g.IsCausalCurveOn V J c) ∧
          ∀ T : M → ℝ, g.IsTimeFunction V T → IsTimeFunctionFor A T) ∧
    (IsStablyCausalFor β hA ↔ ∃ T : M → ℝ, IsTimeFunctionFor A T) ∧
    ((∃ T : M → ℝ, IsTimeFunctionFor A T) → ∃ S : M → ℝ, IsTimeFunctionFor A S ∧ ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ S ∧
      ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec β A x v → 0 < LorentzMetric.dreal S x v) := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  haveI := locallyCompactSpace_of_isParticleStructure hA
  obtain ⟨V, hVs, hV⟩ := exists_orientation (β := β) rfl hA
  have hmain := isStablyCausalFor_iff β hA hb
  refine ⟨fun θ _ g hg s hs => ⟨contMDiffAt_lineCurveB β hA hg hs, fun h0 => ?_, isFutureVec_iff_velocity rfl hA hg hs⟩,
    (isDegenerate_iff_closure rfl hA).1 hb, fun g' h => ?_, exists_orientation_causalCurves β hA, hmain.1,
    fun h => (hmain.2 h).imp fun S hS => ⟨hS.1.isTimeFunctionFor, hS.2⟩⟩
  · obtain ⟨c, -, hc⟩ := (isFutureVec_iff_velocity rfl hA hg hs _).1 (hV (g.symm (s, apex))).isFutureVec
    rw [h0, smul_zero] at hc
    exact (hV _).ne_zero hA hc
  · obtain ⟨g, h1, h2⟩ := exists_metric_between β hA hb g' h
    exact ⟨g, h1, h2, fun h3 => ⟨g', h2, h3⟩⟩

/-- `bbsrem:stablecausal` (l.2402–2419), every cone angle: the statement of `remark_of_isDegenerate` for the exponent of record,
`2π/θ`, the printed one, for `θ < 2π`, and `2` for `θ ≥ 2π`. No hypothesis on the angles. -/
theorem bbsrem_stablecausal [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) :
    letI := smoothStructureB ofRecord hA
    haveI := isManifoldB ofRecord hA
    (∀ (θ : ℝ) [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)), A.IsIso (particleStructure θ) g →
      ∀ s : ℝ, (s, apex) ∈ g.target → ContMDiffAt 𝓘(ℝ, ℝ) 𝓜 ∞ (fun r : ℝ => g.symm (r, apex)) s ∧
        (mfderiv 𝓘(ℝ, ℝ) 𝓜 (fun r : ℝ => g.symm (r, apex)) s (1 : ℝ) : ℝ × ℂ) ≠ 0 ∧
        ∀ v : TangentSpace 𝓜 (g.symm (s, apex)), IsFutureVec ofRecord A (g.symm (s, apex)) v ↔
          ∃ c : ℝ, 0 ≤ c ∧ v = c • (mfderiv 𝓘(ℝ, ℝ) 𝓜 (fun r : ℝ => g.symm (r, apex)) s (1 : ℝ) : ℝ × ℂ)) ∧
    (∀ x ∈ A.sing, ∀ v : TangentSpace 𝓜 x, IsFutureVec ofRecord A x v ↔
      (⟨x, v⟩ : TangentBundle 𝓜 M) ∈ closure {p : TangentBundle 𝓜 M | p.1 ∉ A.sing ∧ IsFutureVec ofRecord A p.1 p.2}) ∧
    (∀ g' : LorentzMetric 𝓜 M, SingDominates ofRecord A g' →
      ∃ g : LorentzMetric 𝓜 M, SingDominates ofRecord A g ∧ g ≺ g' ∧ (g'.IsChronological → g.IsStablyCausal)) ∧
    (∃ V : ∀ x : M, TangentSpace 𝓜 x, ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ, ℝ × ℂ)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) ∧
      (∀ x, IsOrientVec ofRecord A x (V x)) ∧ ∀ g : LorentzMetric 𝓜 M, SingDominates ofRecord A g → g.IsTimeOrientation V ∧
        (∀ (J : Set ℝ) (c : ℝ → M), IsCausalCurveOver A J c → g.IsCausalCurveOn V J c) ∧
          ∀ T : M → ℝ, g.IsTimeFunction V T → IsTimeFunctionFor A T) ∧
    (IsStablyCausalFor ofRecord hA ↔ ∃ T : M → ℝ, IsTimeFunctionFor A T) ∧
    ((∃ T : M → ℝ, IsTimeFunctionFor A T) → ∃ S : M → ℝ, IsTimeFunctionFor A S ∧ ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ S ∧
      ∀ (x : M) (v : TangentSpace 𝓜 x), v ≠ 0 → IsFutureVec ofRecord A x v → 0 < LorentzMetric.dreal S x v) :=
  remark_of_isDegenerate ofRecord hA (isDegenerate_ofRecord A)

/-- For cone angles `< 2π` the stable causality of record is that of the printed exponent, in `GX.ParticleAtlas.smoothStructure`. -/
theorem isStablyCausalFor_ofRecord_iff_printed [T2Space M] [SecondCountableTopology M] (hA : A.IsMassiveParticleStructure) :
    IsStablyCausalFor ofRecord hA.isParticleStructure ↔
      letI := smoothStructure hA.isParticleStructure
      haveI := isManifold hA.isParticleStructure
      IsSingStablyCausal printed A :=
  (isStablyCausalFor_congr _ (isDegenerate_ofRecord A) ((isDegenerate_printed_iff hA.isParticleStructure).2 hA)).trans (isStablyCausalFor_printed _)

end Main

/-! ## 10. Instances -/

section Instance

open HypPlaneCone in
/-- The cone angle of `ℝ × HypPlaneCone θ` without a point is `θ`, at each of its singular points and in each chart. -/
theorem punctured_angle (θ : ℝ) [Fact (0 < θ)] {θ' : ℝ} [Fact (0 < θ')]
    {g : OpenPartialHomeomorph (punctured θ) (ParticleSpace θ')}
    (hg : ((selfConeStructure θ).fuchsK.restrictOpens (punctured θ)).IsIso (particleStructure θ') g) {x : punctured θ}
    (hxg : x ∈ g.source) (hx : x ∈ ((selfConeStructure θ).fuchsK.restrictOpens (punctured θ)).sing) : θ' = θ := by
  obtain ⟨-, hA₀, -, hang, -⟩ := fuchsK_selfConeStructure_particle θ
  obtain ⟨L, _, C, Δ, hv, -⟩ := hA₀ x.1 hx
  exact (coneAngle_eq_of_isIso hg hxg hx hv.restrictOpens).1.symm.trans (hang x.1 hx L C Δ hv).2

open HypPlaneCone in
/-- **Instance, every cone angle `θ > 0`**: `M` is `ℝ × HypPlaneCone θ` without one point of its particle. All the hypotheses are
met, there is a singular line, its cone angle is `θ`, `M` is not globally hyperbolic, `g₀` is stably causal on `M` and on `M*`, and
there are `g₀ ≺ g ≺ g′`, `g′` chronological. -/
theorem isStablyCausalFor_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK.restrictOpens (punctured θ)
    T2Space (punctured θ) ∧ SecondCountableTopology (punctured θ) ∧ A.sing.Nonempty ∧
      (∀ (θ' : ℝ) [Fact (0 < θ')] (g : OpenPartialHomeomorph (punctured θ) (ParticleSpace θ')),
        A.IsIso (particleStructure θ') g → ∀ x ∈ g.source, x ∈ A.sing → θ' = θ) ∧
      (∀ C : Causal.Causality (punctured θ), ¬ A.IsGloballyHyperbolicFor C) ∧
      ∃ hA : A.IsParticleStructure, IsStablyCausalFor ofRecord hA ∧
        IsStablyCausalFor ofRecord (hA.restrictOpens (U := A.regOpens)) ∧
        letI := smoothStructureB ofRecord hA
        haveI := isManifoldB ofRecord hA
        ∃ g g' : LorentzMetric 𝓘(ℝ, ℝ × ℂ) (punctured θ), SingDominates ofRecord A g ∧ g ≺ g' ∧ g'.IsChronological := by
  intro A
  obtain ⟨h1, h2, hA, h3, h4, -, T, hT⟩ := exists_smoothTimeFunctionFor_instance θ
  have hb := isDegenerate_ofRecord A
  have h5 := (isStablyCausalFor_iff ofRecord hA hb).1.2 ⟨T, hT.isTimeFunctionFor⟩
  refine ⟨h1, h2, h3, fun θ' _ g hg x hx hxs => punctured_angle θ hg hx hxs, h4, hA, h5, (isStablyCausalFor_iff_reg hA hb).1 h5, ?_⟩
  obtain ⟨g', k1, k2⟩ := h5
  obtain ⟨g, k3, k4⟩ := exists_metric_between ofRecord hA hb g' k1
  exact ⟨g, g', k3, k4, k2⟩

open HypPlaneCone in
/-- **Three angles**: `π`, a positive mass; `2π`, a declared line of angle `2π`; `4π`, a negative mass. Each `M` has a singular line of this
angle, and `g₀` is stably causal; it is not globally hyperbolic. -/
theorem isStablyCausalFor_instance_angles : ∀ θ ∈ ({Real.pi, 2 * Real.pi, 4 * Real.pi} : Set ℝ), ∃ _ : Fact (0 < θ),
    let A := (selfConeStructure θ).fuchsK.restrictOpens (punctured θ)
    A.sing.Nonempty ∧ (∀ (θ' : ℝ) [Fact (0 < θ')] (g : OpenPartialHomeomorph (punctured θ) (ParticleSpace θ')),
      A.IsIso (particleStructure θ') g → ∀ x ∈ g.source, x ∈ A.sing → θ' = θ) ∧
      (∀ C : Causal.Causality (punctured θ), ¬ A.IsGloballyHyperbolicFor C) ∧
        ∃ hA : A.IsParticleStructure, IsStablyCausalFor ofRecord hA := by
  have hπ := Real.pi_pos
  intro θ hθ
  have h0 : 0 < θ := by
    rcases hθ with rfl | rfl | rfl <;> positivity
  haveI : Fact (0 < θ) := ⟨h0⟩
  obtain ⟨-, -, h1, h1', h2, hA, h3, -⟩ := isStablyCausalFor_instance θ
  exact ⟨⟨h0⟩, h1, h1', h2, hA, h3⟩

/-- **Both sides can be false**: `AdS₃` itself, the quadric, has no line, and `g₀` is not stably causal. -/
theorem adsQuadric_isStablyCausalFor_false :
    ∃ hA : GX.AcausalSlice.adsQuadricStructure.IsParticleStructure, ¬ IsStablyCausalFor ofRecord hA := by
  obtain ⟨h1, h2, hA, h3, -⟩ := adsQuadric_no_timeFunction
  exact ⟨hA, fun h => h3 ((isStablyCausalFor_iff ofRecord hA (isDegenerate_ofRecord _)).1.1 h)⟩

open HypPlaneCone in
/-- **With a cone angle `θ > 2π` and the printed exponent** (l.2299): the same `M` has a time function and `g₀` is stably causal for the
exponent of record, but not for the printed one. -/
theorem largeAngle_instance (θ : ℝ) [Fact (0 < θ)] (hθ : 2 * Real.pi < θ) :
    let A := (selfConeStructure θ).fuchsK.restrictOpens (punctured θ)
    ∃ hA : A.IsParticleStructure, (∃ T : punctured θ → ℝ, IsTimeFunctionFor A T) ∧ IsStablyCausalFor ofRecord hA ∧
      ¬ IsStablyCausalFor printed hA := by
  intro A
  obtain ⟨h1, h2, hA, ⟨x, hx⟩, h4, -, T, hT⟩ := exists_smoothTimeFunctionFor_instance θ
  refine ⟨hA, ⟨T, hT.isTimeFunctionFor⟩,
    (isStablyCausalFor_iff ofRecord hA (isDegenerate_ofRecord A)).1.2 ⟨T, hT.isTimeFunctionFor⟩, ?_⟩
  obtain ⟨θ', hθ', g, -, hxg, -, -, hg, -⟩ := exists_particleChart hA hx univ_mem 0
  obtain rfl : θ' = θ := punctured_angle θ hg hxg hx
  exact isStablyCausalFor_false hA ((div_lt_one hθ'.out).2 hθ) hg hxg hx

end Instance

end GX.SingularDomination
