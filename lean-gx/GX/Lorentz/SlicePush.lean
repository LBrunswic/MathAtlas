import GX.Lorentz.LocalCylinder
import GX.Lorentz.CauchyLocalRegular
import GX.Lorentz.ParticleCauchyLocal
import GX.Lorentz.ClosureEdgeless
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# BBS § 7.2 and § 6.4, research: the vertical push of a space-like surface of record in one static chart of a particle structure at κ = −1

Target `T-bbs-s7-slice-push` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N68 § 4, « One push »; DEC-257, DEC-269, DEC-292). No ledger label is
marked: this is the first link toward `bbsrem:itemize_spacelike_slice_through` (`colI_v1.tex`
l.3031–3040), `bbscor:hs_sphere_lemma_surgery_key_spacetime` (l.3042) and
`bbsrem:defined_cauchy_surfaces_smooth` (l.2469–2474). **0 `sorry`**, standard axioms only.

> *One push.* In a static chart `ℝ × X` […] let `φ_r(t, x) = (t + r χ(t, x), x)` […] If `S` is a
> slice, near a point of it the graph of `f`, and `χ = 1` in `t` over the range of `f` near the axis,
> then `φ_r(S)` is the graph of `f + rχ` there: near the axis `f` is only shifted […]; away from the
> axis the slope is `≤ L < 1` on the compact support, and `r` small keeps it `< 1`. (N68 § 4)

## Main declarations

* **`GX.SlicePush.exists_isSlicePush`**, the target: `M` Hausdorff, `A` a particle structure, `S` a
  space-like surface of record, `x ∈ S`, `O ∈ 𝓝 x`: a static chart `e : M → ℝ × X` at `x` and a push
  `GX.SlicePush.IsSlicePush A S O x e f β W K V r₀ h` (the fields are listed in its docstring): the
  `h r`, `r ∈ ℝ`, are homeomorphisms of `M`, jointly continuous, `h 0 = id`, the identity off the
  compact `K ⊆ O`, keeping the singular set; `r ↦ h r z` is constant or a future time-like curve of
  record on `[−r₀, r₀]`; `h r (S)` is a space-like surface of record for `|r| ≤ r₀`; on the open window
  `W ⊇ e(K)`, `S = {t = f}` and `h r (S) = {t = f + rβ}`; on `V ∋ x`, `h r` is the translation by `r`.
* Consequences: `GX.SlicePush.IsSlicePush.eq_or_lt` (`h r₁ z = h r₂ z` or `h r₁ z ≪ h r₂ z`),
  `…lt_of_mem` (`≪` on `V`), `…eventually_graph` (near `e x`, the graphs of `f` and `f + r`).
* `GX.SlicePush.exists_isGraphAt`: at every point `S` is a strict graph in a static chart,
  `|f(y) − f(y')| < d(y, y')` for `y ≠ y'`; at a line point through
  `GX.StaticGraph.exists_lipschitz_graph` (`GX.SlicePush.exists_isGraphAt_singular`).
* § 1–2, `ũAdS₃`: `GX.SlicePush.SlopeLT` (slope `< 1` in the gnomonic coordinate),
  `GX.SlicePush.isOpen_slopeLT`, `GX.SlicePush.eventually_abs_sub_lt` (slope `< 1` gives
  `|Δθ| < d` nearby), `GX.SlicePush.exists_graph_of_isSpacelikeC1` (a `C¹` space-like set is locally
  the graph of a `C¹` function of slope `< 1`) and `GX.SlicePush.isSpacelikeC1_graph` (conversely).
* § 3, the charts: `GX.SlicePush.IsStaticChart`, `GX.SlicePush.IsSector` (charts into `ũAdS₃` over
  whole columns `ℝ × U`), `GX.SlicePush.exists_isStaticChart_regular`, `…_singular`.
* § 4: `GX.SlicePush.acausal_edge_of_graph` (a strict graph is locally acausal and edgeless).
* § 6, topology: `GX.SlicePush.pushHomeo` (the push of `ℝ × X`), `GX.SlicePush.conjHomeo` and
  `GX.SlicePush.continuous_conjFun` (transport to a Hausdorff `M`).
* § 7: `GX.SlicePush.hasSlopeLT_push` (the slope of `f + rβ`).
* Instances: `GX.SlicePush.exists_isSlicePush_instance_singular` (the vertex of the elliptic model of
  cone angle `π`, on a slice through it), `GX.SlicePush.exists_isSlicePush_instance_regular`
  (`ũAdS₃`, the slice `θ = 0`).

## Hypothesis checklist

| the target | here |
|---|---|
| `A` a Hausdorff particle structure at κ = −1 | ✓ `T2Space M`, `A.IsParticleStructure` |
| `C` its Causality of record | ✓ not a hypothesis: one push serves every `C` with `C.toPrecausality = A.precausality` |
| `S` a closed space-like surface of record | ✓ `A.IsSpacelikeSurface S` (closed is a clause) |
| `x ∈ S`, `O` a neighbourhood of `x` | ✓ |
| `K ⊆ O` compact, `V` a neighbourhood of `x`, `r₀ > 0` | ✓ `V` open, `V ⊆ K` |
| a continuous family of homeomorphisms, `h₀ = id`, the identity off `K`, keeping the singular set | ✓ jointly continuous on `ℝ × M`, for all `r ∈ ℝ` |
| `r ↦ h_r z` constant or a future time-like curve, not constant on `V` | ✓ `timelike`, `lt_of_mem` |
| `h_r(S)` a space-like surface of record, `r ≤ r₀` | ✓ `|r| ≤ r₀` |
| graph of `f + rχ` near the points of `S`, `χ` constant near the axis | ✓ `graph_push`, `bump_eq_one` |
| dually to the past | ✓ the same family at `r < 0` |

## SCOPE (disclosed)

* **(a) `χ`.** `χ(t, y) = α(t) β(y)`, `α` a Lipschitz cut-off equal to 1 over the range of `f`, `β` a
  smooth function of the radius, equal to 1 near `(e x).2`. The push is this formula, not the flow of
  `χ ∂_t`. It is not claimed to be `C¹` on `M`; only `h r (S)` is `C¹` off the lines.
* **(b) Route.** The slope of `f` is compared on the compact annulus `η ≤ ν ≤ √2 η` only; where
  `ν < η` the graph is translated, so nothing is asked of the slope of `f` at the axis.
* **(c) `h r` for `|r| > r₀`** is a homeomorphism, with no statement on `h r (S)`. The chart, `K`, `V`,
  `h` and `r₀` are chosen after `S`: nothing is said of `h r (S')` for another surface `S'`, so pushes
  at several points cannot be composed from `GX.SlicePush.exists_isSlicePush` alone; for that see
  `GX.SlicePush.exists_isPushBox` (`GX/Lorentz/PushBox.lean`).
* **(d) Not here**: that `h r (S)` is acausal in `M`, or a Cauchy surface, when `S` is; the composition
  of pushes and the push-offs (for `S` compact, `GX.SlicePushOff.exists_slicePushOff`); that `S ∪ h r (S)` bounds a slab.
* **(e) The base `X`** is existential; it is `SphHemiCone α` or `AdSHemi 2` in the proof.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric

namespace GX.SlicePush

/-- `ℝ²`, the gnomonic coordinate plane of the hemisphere. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. Graphs over the hemisphere, in `ũAdS₃` -/

section Graph

open AdSCover

/-- **The slope condition** `|ℓ| < 1` at the point of gnomonic coordinate `y`, for the static metric
of `ũAdS₃` and a covector `ℓ`: `(1 + |y|²) ℓ(v)² < |v|² − ⟨y, v⟩²/(1 + |y|²)` for `v ≠ 0`. -/
def SlopeLT (y : 𝔼) (ℓ : 𝔼 →L[ℝ] ℝ) : Prop :=
  ∀ v : 𝔼, v ≠ 0 → adsRad y ^ 2 * ℓ v ^ 2 + inner ℝ y v ^ 2 / adsRad y ^ 2 < ‖v‖ ^ 2

/-- The graph `y ↦ π(u y, y)` in the quadric. -/
def graphMap (u : 𝔼 → ℝ) (y : 𝔼) : KAmb 2 := adsCoverMap (mk (u y) y)

/-- The differential of `graphMap u` at `y`, `θ = u y`, `ℓ = du(y)`. -/
def graphDeriv (θ : ℝ) (y : 𝔼) (ℓ : 𝔼 →L[ℝ] ℝ) : 𝔼 →L[ℝ] KAmb 2 :=
  (adsRad y • (-Real.sin θ • ℓ) + Real.cos θ • ((1 / (2 * adsRad y)) • (2 • innerSL ℝ y))).prod
    ((adsRad y • (Real.cos θ • ℓ) + Real.sin θ • ((1 / (2 * adsRad y)) • (2 • innerSL ℝ y))).prod
      (ContinuousLinearMap.id ℝ 𝔼))

theorem hasFDerivAt_graphMap {u : 𝔼 → ℝ} {y : 𝔼} {ℓ : 𝔼 →L[ℝ] ℝ} (hu : HasFDerivAt u ℓ y) :
    HasFDerivAt (graphMap u) (graphDeriv (u y) y ℓ) y :=
  ((hasFDerivAt_adsRad y).mul hu.cos).prodMk
    (((hasFDerivAt_adsRad y).mul hu.sin).prodMk (hasFDerivAt_id y))

theorem contDiffAt_graphMap {u : 𝔼 → ℝ} {y : 𝔼} (hu : ContDiffAt ℝ 1 u y) :
    ContDiffAt ℝ 1 (graphMap u) y := by
  have hr : ContDiff ℝ 1 (adsRad (d := 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity
  show ContDiffAt ℝ 1 (fun y => (adsRad y * Real.cos (u y), (adsRad y * Real.sin (u y), y))) y
  exact (hr.contDiffAt.mul hu.cos).prodMk ((hr.contDiffAt.mul hu.sin).prodMk contDiffAt_id)

/-- **The induced metric of a graph.** -/
theorem kMetric_graphDeriv (θ : ℝ) (y : 𝔼) (ℓ : 𝔼 →L[ℝ] ℝ) (v : 𝔼) :
    kMetric (-1) (graphDeriv θ y ℓ v) =
      ‖v‖ ^ 2 - (adsRad y ^ 2 * ℓ v ^ 2 + inner ℝ y v ^ 2 / adsRad y ^ 2) := by
  have hr := (adsRad_pos y).ne'
  have e : graphDeriv θ y ℓ v = (adsRad y * (-Real.sin θ * ℓ v) +
      Real.cos θ * (inner ℝ y v / adsRad y), (adsRad y * (Real.cos θ * ℓ v) +
      Real.sin θ * (inner ℝ y v / adsRad y), v)) := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [graphDeriv] <;> field_simp <;> simp
  rw [e]
  simp only [kMetric, Causal.Flat.minkQ]
  field_simp
  linear_combination (-(adsRad y ^ 4 * ℓ v ^ 2) - (inner ℝ y v) ^ 2) * Real.sin_sq_add_cos_sq θ

theorem kMetric_smul (c : ℝ) (w : KAmb 2) : kMetric (-1) (c • w) = c ^ 2 * kMetric (-1) w := by
  simp only [kMetric, Causal.Flat.minkQ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem continuous_kMetric : Continuous (kMetric (-1) (d := 2)) := by
  unfold kMetric Causal.Flat.minkQ
  fun_prop

/-- The slope condition is read on unit vectors. -/
theorem slopeLT_iff (y : 𝔼) (ℓ : 𝔼 →L[ℝ] ℝ) :
    SlopeLT y ℓ ↔ ∀ v ∈ sphere (0 : 𝔼) 1,
      adsRad y ^ 2 * ℓ v ^ 2 + inner ℝ y v ^ 2 / adsRad y ^ 2 < 1 := by
  constructor
  · intro h v hv
    have hv1 : ‖v‖ = 1 := by simpa using hv
    have := h v (by rintro rfl; simp at hv1)
    rwa [hv1, one_pow] at this
  · intro h v hv
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have := h (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
    rw [map_smul, real_inner_smul_right, smul_eq_mul] at this
    have hr := adsRad_pos y
    have e : adsRad y ^ 2 * (‖v‖⁻¹ * ℓ v) ^ 2 + (‖v‖⁻¹ * inner ℝ y v) ^ 2 / adsRad y ^ 2 =
        (adsRad y ^ 2 * ℓ v ^ 2 + inner ℝ y v ^ 2 / adsRad y ^ 2) / ‖v‖ ^ 2 := by
      field_simp
    rw [e, div_lt_one (by positivity)] at this
    exact this

/-- **The slope condition is open** in the point and the covector. -/
theorem isOpen_slopeLT : IsOpen {p : 𝔼 × (𝔼 →L[ℝ] ℝ) | SlopeLT p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hF : Continuous fun z : (𝔼 × (𝔼 →L[ℝ] ℝ)) × 𝔼 =>
      adsRad z.1.1 ^ 2 * z.1.2 z.2 ^ 2 + inner ℝ z.1.1 z.2 ^ 2 / adsRad z.1.1 ^ 2 := by
    have h1 : Continuous fun z : (𝔼 × (𝔼 →L[ℝ] ℝ)) × 𝔼 => adsRad z.1.1 :=
      continuous_adsRad.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous fun z : (𝔼 × (𝔼 →L[ℝ] ℝ)) × 𝔼 => z.1.2 z.2 :=
      (continuous_snd.comp continuous_fst).clm_apply continuous_snd
    have h3 : Continuous fun z : (𝔼 × (𝔼 →L[ℝ] ℝ)) × 𝔼 => inner ℝ z.1.1 z.2 :=
      (continuous_fst.comp continuous_fst).inner continuous_snd
    exact ((h1.pow 2).mul (h2.pow 2)).add ((h3.pow 2).div (h1.pow 2) fun z =>
      (pow_pos (adsRad_pos _) 2).ne')
  have hK : IsCompact (sphere (0 : 𝔼) 1) := isCompact_sphere _ _
  have := hK.eventually_forall_of_forall_eventually
    (x₀ := p) (P := fun q v => adsRad q.1 ^ 2 * q.2 v ^ 2 + inner ℝ q.1 v ^ 2 / adsRad q.1 ^ 2 < 1)
    (fun v hv => (isOpen_lt hF continuous_const).mem_nhds ((slopeLT_iff _ _).1 hp v hv))
  filter_upwards [this] with q hq
  exact (slopeLT_iff _ _).2 hq

/-- **The chord of two points of a graph**: `|Δθ| < d` as soon as the chord is space-like in
`ℝ^{2,2}`. -/
theorem abs_sub_lt_of_chord {θ θ' : ℝ} {y y' : 𝔼} (hπ : |θ - θ'| ≤ Real.pi)
    (h : 0 < kMetric (-1) (adsCoverMap (mk θ y) - adsCoverMap (mk θ' y'))) :
    |θ - θ'| < dist (AdSHemi.of y) (AdSHemi.of y') := by
  rw [AdSHemi.dist_eq]
  refine (Real.strictAntiOn_cos.lt_iff_gt ⟨adsSphDist_nonneg _ _, adsSphDist_le_pi _ _⟩
    ⟨abs_nonneg _, hπ⟩).1 ?_
  rw [Real.cos_abs, cos_adsSphDist, space_mk, space_mk,
    div_lt_iff₀ (mul_pos (adsRad_pos _) (adsRad_pos _)), Real.cos_sub]
  have hr := adsRad_sq y
  have hr' := adsRad_sq y'
  have e : kMetric (-1) (adsCoverMap (mk θ y) - adsCoverMap (mk θ' y')) =
      2 * ((Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ') * (adsRad y * adsRad y') -
        (1 + inner ℝ y y')) := by
    simp only [kMetric, Causal.Flat.minkQ, adsCoverMap, angle_mk, space_mk, Prod.fst_sub,
      Prod.snd_sub, norm_sub_sq_real]
    linear_combination (-(adsRad y ^ 2)) * Real.sin_sq_add_cos_sq θ -
      (adsRad y' ^ 2) * Real.sin_sq_add_cos_sq θ' - hr - hr'
  rw [e] at h
  show 1 + inner ℝ y y' < _
  linarith

/-- **A `C¹` graph of slope `< 1` is strictly distance decreasing near each point.** -/
theorem eventually_abs_sub_lt {u : 𝔼 → ℝ} {y : 𝔼} (hu : ContDiffAt ℝ 1 u y)
    (hs : SlopeLT y (fderiv ℝ u y)) :
    ∀ᶠ p : 𝔼 × 𝔼 in 𝓝 (y, y), p.1 ≠ p.2 →
      |u p.1 - u p.2| < dist (AdSHemi.of p.1) (AdSHemi.of p.2) := by
  set L := graphDeriv (u y) y (fderiv ℝ u y) with hL
  have hG : HasStrictFDerivAt (graphMap u) L y := by
    have h1 := (contDiffAt_graphMap hu).hasStrictFDerivAt one_ne_zero
    rwa [(hasFDerivAt_graphMap (hu.differentiableAt one_ne_zero).hasFDerivAt).fderiv] at h1
  have hK : IsCompact (L '' sphere (0 : 𝔼) 1) := (isCompact_sphere _ _).image L.continuous
  have hKsub : L '' sphere (0 : 𝔼) 1 ⊆ {w | 0 < kMetric (-1) w} := by
    rintro _ ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ = 1 := by simpa using hv
    show 0 < kMetric (-1) (L v)
    rw [hL, kMetric_graphDeriv]
    linarith [hs v (by rintro rfl; simp at hv1)]
  obtain ⟨ε, hε, hth⟩ := hK.exists_thickening_subset_open
    (isOpen_lt continuous_const continuous_kMetric) hKsub
  have hc : ContinuousAt (fun p : 𝔼 × 𝔼 => |u p.1 - u p.2|) (y, y) :=
    ((hu.continuousAt.comp (f := Prod.fst) (x := (y, y)) continuousAt_fst).sub
      (hu.continuousAt.comp (f := Prod.snd) (x := (y, y)) continuousAt_snd)).abs
  have hπ : ∀ᶠ p : 𝔼 × 𝔼 in 𝓝 (y, y), |u p.1 - u p.2| < Real.pi :=
    hc.eventually_lt continuousAt_const (by simpa using Real.pi_pos)
  have hb := (Asymptotics.isLittleO_iff.1 hG.isLittleO) (half_pos hε)
  filter_upwards [hπ, hb] with p hp1 hp2 hne
  refine abs_sub_lt_of_chord hp1.le ?_
  have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set v := ‖p.1 - p.2‖⁻¹ • (p.1 - p.2) with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  set w := ‖p.1 - p.2‖⁻¹ • (graphMap u p.1 - graphMap u p.2) with hw
  have hd : dist w (L v) < ε := by
    rw [dist_eq_norm, hw, hv, map_smul, ← smul_sub, norm_smul, norm_inv, norm_norm,
      inv_mul_lt_iff₀ hn]
    have : ‖graphMap u p.1 - graphMap u p.2 - L (p.1 - p.2)‖ ≤ ε / 2 * ‖p.1 - p.2‖ := hp2
    nlinarith
  have hwpos : 0 < kMetric (-1) w :=
    hth (mem_thickening_iff.2 ⟨L v, ⟨v, by simpa using hv1, rfl⟩, hd⟩)
  have e : graphMap u p.1 - graphMap u p.2 = ‖p.1 - p.2‖ • w := by
    rw [hw, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  show 0 < kMetric (-1) (graphMap u p.1 - graphMap u p.2)
  rw [e, kMetric_smul]
  positivity

end Graph

/-! ## 2. `C¹` space-like sets of `ũAdS₃` are graphs, and conversely -/

section C1

open AdSCover SingularChartStructure

/-- A local angle function on the quadric, near the angle `θ₀`. -/
def angleNear (θ₀ : ℝ) (q : KAmb 2) : ℝ :=
  θ₀ + Real.arctan ((Real.cos θ₀ * q.2.1 - Real.sin θ₀ * q.1) /
    (Real.cos θ₀ * q.1 + Real.sin θ₀ * q.2.1))

theorem angleNear_den (θ₀ : ℝ) (w : AdSCover 2) :
    Real.cos θ₀ * (adsCoverMap w).1 + Real.sin θ₀ * (adsCoverMap w).2.1 =
      adsRad w.space * Real.cos (w.angle - θ₀) := by
  simp only [adsCoverMap, Real.cos_sub]; ring

theorem angleNear_adsCoverMap {θ₀ : ℝ} {w : AdSCover 2} (hw : |w.angle - θ₀| < Real.pi / 2) :
    angleNear θ₀ (adsCoverMap w) = w.angle := by
  have hr := (adsRad_pos w.space).ne'
  rw [angleNear, angleNear_den]
  have e : Real.cos θ₀ * (adsCoverMap w).2.1 - Real.sin θ₀ * (adsCoverMap w).1 =
      adsRad w.space * Real.sin (w.angle - θ₀) := by
    simp only [adsCoverMap, Real.sin_sub]; ring
  rw [e, mul_div_mul_left _ _ hr, ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan (abs_lt.1 hw).1 (abs_lt.1 hw).2]
  ring

theorem contDiffAt_angleNear (z : AdSCover 2) :
    ContDiffAt ℝ 1 (angleNear z.angle) (adsCoverMap z) := by
  have h1 : ContDiff ℝ 1 fun q : KAmb 2 => q.1 := contDiff_fst
  have h2 : ContDiff ℝ 1 fun q : KAmb 2 => q.2.1 := contDiff_fst.comp contDiff_snd
  refine contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp _
    (((contDiff_const.mul h2).sub (contDiff_const.mul h1)).contDiffAt.div
      ((contDiff_const.mul h1).add (contDiff_const.mul h2)).contDiffAt ?_))
  rw [angleNear_den, sub_self, Real.cos_zero, mul_one]
  exact (adsRad_pos _).ne'

/-- **A `C¹` space-like set of `ũAdS₃` is, near each of its points, the graph `θ = u(y)` of a `C¹`
function of slope `< 1`** (`y` the gnomonic coordinate): the inverse function theorem for the
`y`-part of the parametrisation, whose differential is injective because the form `kMetric (−1)`
is `≤ 0` on the vectors with no `y`-part. -/
theorem exists_graph_of_isSpacelikeC1 {T : Set (AdSCover 2)}
    (hT : adsCoverStructure.IsSpacelikeC1 T) {z : AdSCover 2} (hz : z ∈ T) :
    ∃ (u : 𝔼 → ℝ) (N : Set 𝔼) (W : Set (AdSCover 2)), IsOpen N ∧ z.space ∈ N ∧ IsOpen W ∧ z ∈ W ∧
      (∀ y ∈ N, ContDiffAt ℝ 1 u y ∧ SlopeLT y (fderiv ℝ u y)) ∧ u z.space = z.angle ∧
      ∀ w ∈ W, w.space ∈ N ∧ (w ∈ T ↔ w.angle = u w.space) := by
  -- restrict to angles within `π/2`
  set O : Set (AdSCover 2) := {w | |w.angle - z.angle| < Real.pi / 2} with hO
  have hOo : IsOpen O := isOpen_lt (continuous_angle.sub continuous_const).abs continuous_const
  have hzO : z ∈ O := by simp [hO, Real.pi_pos]
  have hTO : adsCoverStructure.IsSpacelikeC1 (T ∩ O) :=
    IsSpacelikeC1.of_local fun x hx => ⟨O, hOo, hx.2, T, hT, fun _ h => h.1.1, fun _ h => h⟩
  -- the chart is the covering map
  obtain ⟨h, hzh, hh⟩ := (isCoveringMap_adsCover (d := 2)).isLocalHomeomorph z
  have hhat : h ∈ adsCoverStructure.atlas := by
    show h ∈ (gxGroupoid (kGroup (-1) 2) (kModel (-1) 2)).maximalAtlas (AdSCover 2)
    rw [maximalAtlas_adsCover]
    intro x _
    refine ⟨1, Eventually.of_forall fun y => ?_⟩
    rw [one_smul, ← hh]; rfl
  obtain ⟨V, hV, hVh, D, hDo, F, hF, hemb, himg, hpos⟩ := hTO z ⟨hz, hzO⟩ h hhat hzh
  have himg' : F '' D = adsCoverMap '' (T ∩ O ∩ V) := by
    rw [himg, ← hh]; rfl
  have hmem : ∀ p ∈ D, ∃ w ∈ T ∩ O ∩ V, adsCoverMap w = F p := fun p hp => by
    have : F p ∈ F '' D := ⟨p, hp, rfl⟩
    rwa [himg'] at this
  obtain ⟨p₀, hp₀, hFp₀⟩ : adsCoverMap z ∈ F '' D := by
    rw [himg']; exact ⟨z, ⟨⟨hz, hzO⟩, mem_of_mem_nhds hV⟩, rfl⟩
  have hFat : ContDiffAt ℝ 1 F p₀ := hF.contDiffAt (hDo.mem_nhds hp₀)
  set F' := fderiv ℝ F p₀ with hF'
  have hF'd : HasFDerivAt F F' p₀ := (hFat.differentiableAt one_ne_zero).hasFDerivAt
  let π : KAmb 2 →L[ℝ] 𝔼 := (ContinuousLinearMap.snd ℝ ℝ 𝔼).comp
    (ContinuousLinearMap.snd ℝ ℝ (Causal.Minkowski 2))
  have hπ : ∀ w : AdSCover 2, π (adsCoverMap w) = w.space := fun _ => rfl
  set P : 𝔼 → 𝔼 := fun p => π (F p) with hP
  have hPat : ContDiffAt ℝ 1 P p₀ := π.contDiff.contDiffAt.comp p₀ hFat
  have hP'd : HasFDerivAt P (π.comp F') p₀ := π.hasFDerivAt.comp p₀ hF'd
  have hinj : Function.Injective (π.comp F' : 𝔼 →ₗ[ℝ] 𝔼) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    have h1 := hpos p₀ hp₀ v hv0
    have h2 : (F' v).2.2 = 0 := hv
    rw [← hF', kMetric, Causal.Flat.minkQ, h2, norm_zero] at h1
    nlinarith [sq_nonneg (F' v).1, sq_nonneg (F' v).2.1]
  let P' : 𝔼 ≃L[ℝ] 𝔼 := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have hP'c : (P' : 𝔼 →L[ℝ] 𝔼) = π.comp F' := by ext1 v; rfl
  have hP'd' : HasFDerivAt P (P' : 𝔼 →L[ℝ] 𝔼) p₀ := by rw [hP'c]; exact hP'd
  set Ψ := hPat.toOpenPartialHomeomorph P hP'd' one_ne_zero with hΨ
  have hΨc : ∀ p, Ψ p = P p := fun p => by rw [hΨ, hPat.toOpenPartialHomeomorph_coe]
  have hp₀Ψ : p₀ ∈ Ψ.source := hPat.mem_toOpenPartialHomeomorph_source hP'd' one_ne_zero
  have hPp₀ : P p₀ = z.space := by rw [hP]; simp only [hFp₀, hπ]
  have hzΨ : z.space ∈ Ψ.target := by rw [← hPp₀, ← hΨc]; exact Ψ.map_source hp₀Ψ
  have hσ₀ : Ψ.symm z.space = p₀ := by rw [← hPp₀, ← hΨc]; exact Ψ.left_inv hp₀Ψ
  have hσat : ContDiffAt ℝ 1 Ψ.symm z.space := by
    refine Ψ.contDiffAt_symm hzΨ (f₀' := P') ?_ ?_
    · rw [hσ₀]
      exact hP'd'.congr_of_eventuallyEq (Eventually.of_forall hΨc)
    · rw [hσ₀]
      exact hPat.congr_of_eventuallyEq (Eventually.of_forall hΨc)
  set u : 𝔼 → ℝ := fun y => angleNear z.angle (F (Ψ.symm y)) with hu
  have hFσ : ContDiffAt ℝ 1 (fun y => F (Ψ.symm y)) z.space :=
    ContDiffAt.comp z.space (by rw [hσ₀]; exact hFat) hσat
  have huat : ContDiffAt ℝ 1 u z.space :=
    ContDiffAt.comp (g := angleNear z.angle) z.space
      (by rw [hσ₀, hFp₀]; exact contDiffAt_angleNear z) hFσ
  -- the parametrisation over `y`
  have hkey : ∀ y ∈ Ψ.target, Ψ.symm y ∈ D → F (Ψ.symm y) = graphMap u y ∧
      ∃ w ∈ T ∩ O ∩ V, w.space = y ∧ w.angle = u y := by
    intro y hy hyD
    obtain ⟨w, hw, hwF⟩ := hmem _ hyD
    have h1 : w.space = y := by
      rw [← hπ, hwF]
      show P (Ψ.symm y) = y
      rw [← hΨc, Ψ.right_inv hy]
    have h2 : w.angle = u y := by
      rw [hu]; simp only [← hwF]
      exact (angleNear_adsCoverMap hw.1.2).symm
    refine ⟨?_, w, hw, h1, h2⟩
    rw [← hwF, graphMap, ← h2, ← h1]
    rfl
  have hyD : ∀ᶠ y in 𝓝 z.space, y ∈ Ψ.target ∧ Ψ.symm y ∈ D := by
    have h1 : ∀ᶠ y in 𝓝 z.space, y ∈ Ψ.target := Ψ.open_target.mem_nhds hzΨ
    have h2 : ∀ᶠ y in 𝓝 z.space, Ψ.symm y ∈ D :=
      hσat.continuousAt (by rw [hσ₀]; exact hDo.mem_nhds hp₀)
    exact h1.and h2
  -- the slope at `z.space`
  have hslope : SlopeLT z.space (fderiv ℝ u z.space) := by
    have hσ' : HasFDerivAt Ψ.symm (P'.symm : 𝔼 →L[ℝ] 𝔼) z.space := by
      refine Ψ.hasFDerivAt_symm hzΨ ?_
      rw [hσ₀]
      exact hP'd'.congr_of_eventuallyEq (Eventually.of_forall hΨc)
    have h1 : HasFDerivAt (fun y => F (Ψ.symm y)) (F'.comp (P'.symm : 𝔼 →L[ℝ] 𝔼)) z.space :=
      HasFDerivAt.comp z.space (by rw [hσ₀]; exact hF'd) hσ'
    have h2 := hasFDerivAt_graphMap (huat.differentiableAt one_ne_zero).hasFDerivAt
    have h3 := h1.unique (h2.congr_of_eventuallyEq (hyD.mono fun y hy => (hkey y hy.1 hy.2).1))
    intro v hv
    have h4 := hpos p₀ hp₀ (P'.symm v) (by simpa using hv)
    have h5 := congrArg (fun K : 𝔼 →L[ℝ] KAmb 2 => K v) h3
    simp only [ContinuousLinearMap.comp_apply] at h5
    have h6 : F' (P'.symm v) = graphDeriv (u z.space) z.space (fderiv ℝ u z.space) v := h5
    rw [← hF', h6, kMetric_graphDeriv] at h4
    linarith
  have hgood : ∀ᶠ y in 𝓝 z.space, ContDiffAt ℝ 1 u y ∧ SlopeLT y (fderiv ℝ u y) := by
    refine (huat.eventually (by simp)).and ?_
    have hc : ContinuousAt (fun y => (y, fderiv ℝ u y)) z.space :=
      continuousAt_id.prodMk (huat.continuousAt_fderiv one_ne_zero)
    exact hc (isOpen_slopeLT.mem_nhds hslope)
  obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 (hyD.and hgood)
  -- the embedding: points of `F(D)` near `F p₀` have parameters in `Ψ.source`
  obtain ⟨Ot, hOt, hOteq⟩ := hemb.isInducing.isOpen_iff.1
    (Ψ.open_source.preimage (continuous_subtype_val (p := (· ∈ D))))
  have hOt' : ∀ p ∈ D, F p ∈ Ot ↔ p ∈ Ψ.source := fun p hp => by
    have := congrArg (fun s => (⟨p, hp⟩ : D) ∈ s) hOteq
    simpa using this
  refine ⟨u, N, O ∩ interior V ∩ (space ⁻¹' N ∩ adsCoverMap ⁻¹' Ot), hNo, hzN,
    (hOo.inter isOpen_interior).inter ((hNo.preimage continuous_space).inter
      (hOt.preimage continuous_adsCoverMap)),
    ⟨⟨hzO, mem_interior_iff_mem_nhds.2 hV⟩, hzN, ?_⟩, fun y hy => (hN y hy).2, ?_, ?_⟩
  · show adsCoverMap z ∈ Ot
    rw [← hFp₀]; exact (hOt' _ hp₀).2 hp₀Ψ
  · rw [hu]; simp only [hσ₀, hFp₀]
    exact angleNear_adsCoverMap hzO
  · rintro w ⟨⟨hwO, hwV⟩, hwN, hwOt⟩
    refine ⟨hwN, fun hwT => ?_, fun hw => ?_⟩
    · obtain ⟨p, hp, hpw⟩ : adsCoverMap w ∈ F '' D := by
        rw [himg']; exact ⟨w, ⟨⟨hwT, hwO⟩, interior_subset hwV⟩, rfl⟩
      have hpΨ : p ∈ Ψ.source := (hOt' p hp).1 (by rw [hpw]; exact hwOt)
      have : Ψ.symm w.space = p := by
        have e : w.space = Ψ p := by rw [hΨc, hP]; simp only [hpw, hπ]
        rw [e, Ψ.left_inv hpΨ]
      rw [hu]; simp only [this, hpw]
      exact (angleNear_adsCoverMap hwO).symm
    · obtain ⟨⟨h1, h2⟩, -⟩ := hN _ hwN
      obtain ⟨-, w', hw', hs, ha⟩ := hkey _ h1 h2
      have : w = w' := ext_iff'.2 ⟨by rw [hw, ha], hs.symm⟩
      rw [this]; exact hw'.1.1

/-- **The graph of a `C¹` function of slope `< 1` is a `C¹` space-like set of `ũAdS₃`**, in every
chart of the maximal atlas. -/
theorem isSpacelikeC1_graph {u : 𝔼 → ℝ} {N : Set 𝔼} (hN : IsOpen N)
    (hu : ∀ y ∈ N, ContDiffAt ℝ 1 u y ∧ SlopeLT y (fderiv ℝ u y)) :
    adsCoverStructure.IsSpacelikeC1 {w : AdSCover 2 | w.space ∈ N ∧ w.angle = u w.space} := by
  intro x hx e he hxe
  have he' : e ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact he
  obtain ⟨g, hg⟩ := he' x hxe
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.1 (hg.and (e.open_source.mem_nhds hxe))
  have hVe : ∀ y ∈ V, (e y : KAmb 2) =
      ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCoverMap y) := by
    intro y hy
    have h1 : adsCover y = g • e y := by simpa [chartAt_self_eq] using (hVsub hy).1
    have h2 := congrArg (fun q => g⁻¹ • q) h1
    simp only [inv_smul_smul] at h2
    exact (congrArg Subtype.val h2).symm
  set L : KAmb 2 →L[ℝ] KAmb 2 := LinearMap.toContinuousLinearMap
    (((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2) with hL
  set f : 𝔼 → KAmb 2 := fun y => L (graphMap u y) with hf
  have huc : ContinuousOn u N := fun y hy => (hu y hy).1.continuousAt.continuousWithinAt
  have hmk : ContinuousOn (fun y : 𝔼 => (mk (u y) y : AdSCover 2)) N :=
    continuous_mk.comp_continuousOn (huc.prodMk continuousOn_id)
  set D := N ∩ (fun y : 𝔼 => (mk (u y) y : AdSCover 2)) ⁻¹' V with hD
  have hDo : IsOpen D := hmk.isOpen_inter_preimage hN hVo
  have hfC : ContDiffOn ℝ 1 f D := fun y hy =>
    (L.contDiff.contDiffAt.comp y (contDiffAt_graphMap (hu y hy.1).1)).contDiffWithinAt
  refine ⟨V, hVo.mem_nhds hxV, fun y hy => (hVsub hy).2, D, hDo, f, hfC, ?_, ?_, ?_⟩
  · have hinv : ∀ y, ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2)) (f y) = graphMap u y := by
      intro y
      show ((g * g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (graphMap u y) = _
      rw [mul_inv_cancel]; rfl
    have hback : Continuous fun q : KAmb 2 => (((g : KAmb 2 ≃ₗ[ℝ] KAmb 2)) q).2.2 :=
      continuous_snd.comp (continuous_snd.comp
        (LinearMap.continuous_of_finiteDimensional ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) :
          KAmb 2 →ₗ[ℝ] KAmb 2)))
    refine Topology.IsEmbedding.of_comp hfC.continuousOn.restrict hback ?_
    have : (fun q : KAmb 2 => (((g : KAmb 2 ≃ₗ[ℝ] KAmb 2)) q).2.2) ∘ D.restrict f =
        Subtype.val := by
      funext y
      show (((g : KAmb 2 ≃ₗ[ℝ] KAmb 2)) (f y)).2.2 = y
      rw [hinv]; rfl
    rw [this]
    exact Topology.IsEmbedding.subtypeVal
  · ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mk (u y) y, ⟨⟨hy.1, rfl⟩, hy.2⟩, hVe _ hy.2⟩
    · rintro ⟨w, ⟨⟨hwN, hw⟩, hwV⟩, rfl⟩
      have hw' : mk (u w.space) w.space = w := by rw [← hw]; rfl
      refine ⟨w.space, ⟨hwN, by show mk (u w.space) w.space ∈ V; rw [hw']; exact hwV⟩, ?_⟩
      show L (adsCoverMap (mk (u w.space) w.space)) = (e w : KAmb 2)
      rw [hw', hVe w hwV]; rfl
  · intro y hy v hv
    obtain ⟨h1, h2⟩ := hu y hy.1
    have hd := hasFDerivAt_graphMap (h1.differentiableAt one_ne_zero).hasFDerivAt
    have hfd : HasFDerivAt f (L.comp (graphDeriv (u y) y (fderiv ℝ u y))) y :=
      L.hasFDerivAt.comp y hd
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
    have hmem : ∀ y' ∈ N, graphMap u y' ∈ kModel (-1) 2 := fun y' _ => adsCoverMap_mem _
    have htan := kPolar_fderiv_eq_zero hN (fun y' hy' =>
      ((contDiffAt_graphMap (hu y' hy').1).differentiableAt one_ne_zero).differentiableWithinAt)
      hmem hy.1 v
    rw [hd.fderiv] at htan
    have := (g⁻¹).2.2.1 _ (hmem y hy.1) _ htan
    rw [show L (graphDeriv (u y) y (fderiv ℝ u y) v) = ((g⁻¹ : kGroup (-1) 2) :
      KAmb 2 ≃ₗ[ℝ] KAmb 2) (graphDeriv (u y) y (fderiv ℝ u y) v) from rfl, this,
      kMetric_graphDeriv]
    linarith [h2 v hv]

end C1

/-! ## 3. Static charts with their sector charts -/

section Charts

open AdSCover SingularChartStructure NNReal

variable {M : Type*} [TopologicalSpace M] {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]

/-- **A sector chart** `(Γ, U, i)` of a static chart `e : M → ℝ × X`: `Γ` is an isomorphism onto its
image in `ũAdS₃`, `U ⊆ X` is open, `i : X → AdSHemi 2` preserves the distances of `U`, and over the
whole column `ℝ × U` the chart `Γ` is `(t, x) ↦ mk t (i x)`; `ν x` is the Euclidean distance of the
gnomonic coordinate of `i x` to `w₀`. -/
structure IsSector (A : SingularKStructure (-1) M) (e : OpenPartialHomeomorph M (ℝ × X)) (ν : X → ℝ)
    (w₀ : 𝔼) (Γ : OpenPartialHomeomorph M (AdSCover 2)) (U : Set X) (i : X → AdSHemi 2) : Prop where
  isIso : A.IsIso adsCoverStructure Γ
  isOpen : IsOpen U
  dist_eq : ∀ x ∈ U, ∀ x' ∈ U, dist (i x) (i x') = dist x x'
  norm_eq : ∀ x ∈ U, ‖(i x).coord - w₀‖ = ν x
  chart : ∀ z ∈ e.source, (e z).2 ∈ U → z ∈ Γ.source ∧ Γ z = mk (e z).1 (i (e z).2).coord

/-- **A static chart** `e : M → ℝ × X` of a particle structure about the vertical line over `a`,
with a radius function `ν` on `X`: a `Causal.ChartIso` from every Causality of record, with a sector
chart at every regular point, no singular point off the line over `a`, the singular points of the
source a union of vertical lines of the source, and the vertical segments time-like curves of record;
`ν` is continuous, `≥ 0`, zero at `a`, and small only near `a`. -/
structure IsStaticChart (A : SingularKStructure (-1) M) (e : OpenPartialHomeomorph M (ℝ × X)) (a : X)
    (ν : X → ℝ) (w₀ : 𝔼) : Prop where
  iso : ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
    Causal.ChartIso C (Causal.staticCausality X) e
  sector : ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ U i, IsSector A e ν w₀ Γ U i ∧ (e y).2 ∈ U
  snd_eq : ∀ y ∈ e.source, y ∈ A.sing → (e y).2 = a
  mem_sing : ∀ y ∈ e.source, ∀ y' ∈ e.source, (e y).2 = (e y').2 → y ∈ A.sing → y' ∈ A.sing
  vert : ∀ (p : X) (t₀ t₁ : ℝ), t₀ < t₁ → (∀ τ ∈ Icc t₀ t₁, (τ, p) ∈ e.target) →
    A.IsCurve (KLt (-1)) fun u => e.symm (t₀ + (t₁ - t₀) * u, p)
  continuous_rad : Continuous ν
  rad_nonneg : ∀ x, 0 ≤ ν x
  rad_centre : ν a = 0
  small : ∀ ε > 0, ∃ η > 0, ∀ x, ν x < η → dist x a < ε

namespace IsSector

variable {A : SingularKStructure (-1) M} {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ} {w₀ : 𝔼}
  {Γ : OpenPartialHomeomorph M (AdSCover 2)} {U : Set X} {i : X → AdSHemi 2}

omit [Causal.GeodesicSpace X] in
theorem continuousOn (h : IsSector A e ν w₀ Γ U i) : ContinuousOn (fun x => (i x).coord) U := by
  have h1 : ContinuousOn i U := by
    refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.mk_one fun x hx x' hx' => ?_)
    exact (h.dist_eq x hx x' hx').le
  exact AdSHemi.continuous_coord.comp_continuousOn h1

omit [Causal.GeodesicSpace X] in
theorem injOn (h : IsSector A e ν w₀ Γ U i) {x x' : X} (hx : x ∈ U) (hx' : x' ∈ U)
    (hi : (i x).coord = (i x').coord) : x = x' := by
  rw [← dist_eq_zero, ← h.dist_eq x hx x' hx', AdSHemi.ext hi, dist_self]

omit [Causal.GeodesicSpace X] in
theorem notMem_sing (h : IsSector A e ν w₀ Γ U i) {z : M} (hz : z ∈ e.source) (hU : (e z).2 ∈ U) :
    z ∉ A.sing := fun hs => by
  have := (h.isIso.1 z (h.chart z hz hU).1).2 hs
  simp at this

omit [Causal.GeodesicSpace X] in
theorem mono (h : IsSector A e ν w₀ Γ U i) {U' : Set X} (hU' : IsOpen U') (hs : U' ⊆ U) :
    IsSector A e ν w₀ Γ U' i :=
  ⟨h.isIso, hU', fun x hx x' hx' => h.dist_eq x (hs hx) x' (hs hx'), fun x hx => h.norm_eq x (hs hx),
    fun z hz hU => h.chart z hz (hs hU)⟩

end IsSector

/-- **A vertical segment is a time-like curve of `ũAdS₃`.** -/
theorem isCurve_vertical (y : 𝔼) {t₀ t₁ : ℝ} (h : t₀ < t₁) :
    adsCoverStructure.IsCurve (KLt (-1)) fun u => (mk (t₀ + (t₁ - t₀) * u) y : AdSCover 2) := by
  rw [adsCoverStructure_isCurve_iff (isKInvariant_klt (-1))]
  have hc : Continuous fun u : ℝ => (mk (t₀ + (t₁ - t₀) * u) y : AdSCover 2) :=
    continuous_mk.comp ((by fun_prop : Continuous fun u : ℝ => t₀ + (t₁ - t₀) * u).prodMk
      continuous_const)
  refine ⟨hc.continuousOn, fun s hs => ?_⟩
  set S : Set (AdSCover 2 × AdSCover 2) :=
    {p | -1 < kPolar (-1) (adsCover p.1 : KAmb 2) (adsCover p.2 : KAmb 2) ∧
      |p.2.angle - p.1.angle| < Real.pi}
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_kPolar_adsCover).inter
    (isOpen_lt ((continuous_angle.comp continuous_snd).sub
      (continuous_angle.comp continuous_fst)).abs continuous_const)
  set x : AdSCover 2 := mk (t₀ + (t₁ - t₀) * s) y
  have hmem : (x, x) ∈ S := by
    refine ⟨?_, by simp [Real.pi_pos]⟩
    show -1 < kPolar (-1) (adsCover x : KAmb 2) (adsCover x : KAmb 2)
    rw [kPolar_adsCover, sub_self, adsSphDist_self]
    norm_num
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hS.mem_nhds hmem)
  obtain ⟨δ, hδ, hδN⟩ := exists_parWin_mapsTo hc.continuousOn hs (inter_mem hu hv)
  refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  obtain ⟨hP, hπ⟩ := huv (show ((mk (t₀ + (t₁ - t₀) * s₁) y : AdSCover 2),
    (mk (t₀ + (t₁ - t₀) * s₂) y : AdSCover 2)) ∈ u ×ˢ v from ⟨(hδN s₁ h₁).1, (hδN s₂ h₂).2⟩)
  have hlt : t₀ + (t₁ - t₀) * s₁ < t₀ + (t₁ - t₀) * s₂ := by nlinarith
  refine (klt_adsCover_iff hP (by simp only [angle_mk]; linarith) (abs_lt.1 hπ).2).2 ?_
  have hd : adsSphDist (mk (t₀ + (t₁ - t₀) * s₁) y : AdSCover 2) (mk (t₀ + (t₁ - t₀) * s₂) y) = 0 :=
    (AdSHemi.adsSphDist_eq_zero_iff y y).2 rfl
  rw [hd]
  simp only [angle_mk]; linarith

variable {A : SingularKStructure (-1) M}

/-- **The static chart at a regular point** of any singular structure at κ = −1, its source regular:
one sector chart, over all of `AdSHemi 2`. -/
theorem exists_isStaticChart_regular {x : M} (hx : x ∉ A.sing) :
    ∃ (e : OpenPartialHomeomorph M (ℝ × AdSHemi 2)) (ν : AdSHemi 2 → ℝ) (w₀ : 𝔼), x ∈ e.source ∧
      IsStaticChart A e (e x).2 ν w₀ ∧ e.source ⊆ A.singᶜ := by
  obtain ⟨ψ, hxψ, hψs, hψ⟩ := exists_isIso_adsCover hx
  set e : OpenPartialHomeomorph M (ℝ × AdSHemi 2) :=
    ψ.trans adsStaticHomeo.toOpenPartialHomeomorph with he
  have hes : e.source = ψ.source := by simp [he]
  have hea : ∀ z, e z = ((ψ z).angle, AdSHemi.of (ψ z).space) := fun z => rfl
  have hsy : ∀ p, e.symm p = ψ.symm (mk p.1 p.2.coord) := fun p => rfl
  set a := (e x).2 with ha
  refine ⟨e, fun y => ‖y.coord - a.coord‖, a.coord, hes ▸ hxψ, ⟨fun C hC =>
    ChartIso.trans_isCausalIso (hψ.chartIso hC rfl) isCausalIso_adsStaticHomeo,
    fun y hy _ => ⟨ψ, univ, id, ⟨hψ, isOpen_univ, fun _ _ _ _ => rfl, fun _ _ => rfl,
      fun z hz _ => ⟨hes ▸ hz, by rw [hea]; rfl⟩⟩, trivial⟩,
    fun y hy hs => absurd hs (hψs (hes ▸ hy)),
    fun y hy _ _ _ hs => absurd hs (hψs (hes ▸ hy)), fun p t₀ t₁ ht hseg => ?_,
    (AdSHemi.continuous_coord.sub continuous_const).norm, fun _ => norm_nonneg _,
    by rw [← ha, sub_self, norm_zero],
    fun ε hε => ?_⟩, hes ▸ hψs⟩
  · refine hψ.symm.isCurve (isKInvariant_klt (-1)) (isCurve_vertical p.coord ht) fun s hs => ?_
    have h1 := hseg (t₀ + (t₁ - t₀) * s) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have h2 := h1.2
    exact h2
  · have h1 : AdSHemi.coordHomeo '' ball a ε ∈ 𝓝 a.coord :=
      (AdSHemi.coordHomeo.isOpenMap _ isOpen_ball).mem_nhds ⟨a, mem_ball_self hε, rfl⟩
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨η, hη, fun y hy => ?_⟩
    obtain ⟨y', hy', hyy⟩ := hsub (show y.coord ∈ ball a.coord η by
      rw [mem_ball, dist_eq_norm]; exact hy)
    rw [← AdSHemi.ext (show y'.coord = y.coord from hyy)]
    exact hy'

/-- **The static chart at a line point** of a particle structure: the chart of
`exists_particleStaticChart`, with its sector charts over whole columns. The last clause: a static
Lipschitz graph, `c ≤ 1`, in an open part of the target pulls back to a causal curve of record
there, time-like for `c < 1`. -/
theorem exists_isStaticChart_singular (hA : A.IsParticleStructure) {x : M} (hx : x ∈ A.sing) :
    ∃ (α : ℝ) (_ : Fact (0 < α)) (e : OpenPartialHomeomorph M (ℝ × SphHemiCone α)),
      x ∈ e.source ∧ e x = (0, SphHemiCone.apex) ∧
      IsStaticChart A e SphHemiCone.apex (fun p => Real.tan (SphHemiCone.rad p)) 0 ∧
      (∀ y ∈ e.source, (e y).2 = SphHemiCone.apex ↔ y ∈ A.sing) ∧
      ∀ V : TopologicalSpace.Opens M, (V : Set M) ⊆ e.source →
        ∀ (c t₀ t₁ : ℝ) (g : ℝ → SphHemiCone α), c ≤ 1 → t₀ < t₁ →
        Causal.StaticCurve c (Causal.chartImage e V : Set (ℝ × SphHemiCone α)) g t₀ t₁ →
          A.IsCurve (KLe (-1))
              (fun u => e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u))) ∧
            (c < 1 → A.IsCurve (KLt (-1))
              (fun u => e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u)))) ∧
            ∀ u ∈ Icc (0 : ℝ) 1, e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u)) ∈ V := by
  obtain ⟨L, _, C₀, Δ, ⟨φ, hxφ, hφO, hφ⟩, hp⟩ := hA x hx
  have hp' : Causal.Flat.minkQ (C₀.pt : Causal.Minkowski 2) < 0 := hp
  haveI hα : Fact (0 < C₀.coneAngle) := ⟨C₀.coneAngle_pos_of_timelike hp'⟩
  haveI := C₀.nonempty
  obtain ⟨P⟩ := Δ.nonempty_pushAngle hp'
  obtain ⟨ε₀, hε₀, hgood⟩ := P.exists_lineStatic_radius'
  obtain ⟨h, hT, hcos⟩ := hgood ε₀ le_rfl
  set ls := P.lineStaticChart h hT with hls
  set W := P.lineWin h hT (φ x) (Real.pi / 4) with hW
  have hφxb : φ x ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) := Susp.O_subset_ball hε₀ hφO
  have hφxW : φ x ∈ W := P.mem_lineWin_self h hT hφxb (by positivity)
  have hWb : (W : Set (Susp (BiSusp L))) ⊆ ls.source := P.lineWin_subset_ball h hT _ _
  set s : Set M := φ.source ∩ φ ⁻¹' W with hsdef
  have hs : IsOpen s := φ.isOpen_inter_preimage W.isOpen
  set e := (φ.trans ls).restrOpen s hs with hedef
  have hes : e.source = s := by
    rw [hedef, OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source]
    ext y
    constructor
    · rintro ⟨-, hy⟩; exact hy
    · intro hy; exact ⟨⟨hy.1, hWb hy.2⟩, hy⟩
  have happ : ∀ y, e y = ls (φ y) := fun _ => rfl
  have hsφ : ∀ y ∈ e.source, y ∈ φ.source ∧ φ y ∈ W := fun y hy => by
    rw [hes] at hy; exact hy
  have hsing : ∀ y ∈ e.source, (e y).2 = SphHemiCone.apex ↔ y ∈ A.sing := fun y hy => by
    obtain ⟨hyφ, hyW⟩ := hsφ y hy
    rw [happ, hls, P.lineStaticChart_apply h hT (hWb hyW)]
    rw [P.lineStaticHomeo_snd_eq_apex_iff h hT (-1) ⟨φ y, hWb hyW⟩]
    exact hφ.1 y hyφ
  have hTL : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, inferInstance, C₀, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hp'⟩
  have hiso : ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
      Causal.ChartIso C (Causal.staticCausality (SphHemiCone C₀.coneAngle)) e := fun C hC =>
    chartIso_restrOpen (E0.chartIso_trans
      (hφ.chartIso (D := (Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hTL) hC rfl)
      (P.chartIso_lineStaticChart h hT rfl)) hs
  have hxs : x ∈ e.source := by rw [hes]; exact ⟨hxφ, hφxW⟩
  have hconv : ∀ V : TopologicalSpace.Opens M, (V : Set M) ⊆ e.source →
      ∀ (c t₀ t₁ : ℝ) (g : ℝ → SphHemiCone C₀.coneAngle), c ≤ 1 → t₀ < t₁ →
      Causal.StaticCurve c (Causal.chartImage e V : Set (ℝ × SphHemiCone C₀.coneAngle)) g t₀ t₁ →
        A.IsCurve (KLe (-1))
            (fun u => e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u))) ∧
          (c < 1 → A.IsCurve (KLt (-1))
            (fun u => e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u)))) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u)) ∈ V := by
    intro V hV c t₀ t₁ g hc ht hg
    have hVφ : (V : Set M) ⊆ φ.source := fun y hy => (hsφ y (hV hy)).1
    set WV := Causal.chartImage φ V with hWV
    have hWVW : WV ≤ W := by
      intro z hz
      obtain ⟨y, -, hyV, rfl, -⟩ := Causal.exists_of_mem_chartImage hz
      exact (hsφ y (hV hyV)).2
    have hsub : (Causal.chartImage e V : Set (ℝ × SphHemiCone C₀.coneAngle)) ⊆
        Causal.chartImage ls WV := by
      rintro _ ⟨y, ⟨-, hyV⟩, rfl⟩
      exact ⟨φ y, ⟨hWb (hsφ y (hV hyV)).2, ⟨y, ⟨hVφ hyV, hyV⟩, rfl⟩⟩, rfl⟩
    have hg' : Causal.StaticCurve c (Causal.chartImage ls WV : Set _) g t₀ t₁ :=
      ⟨hg.lip, fun τ hτ => hsub (hg.mem τ hτ)⟩
    obtain ⟨hle, hlt⟩ := P.isCurve_lineStaticGraph h hT hcos (le_refl (Real.pi / 4)) hWVW hc ht hg'
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, P.lineStaticGraph h hT t₀ t₁ g u ∈ φ '' V := by
      intro u hu
      have hτ : t₀ + (t₁ - t₀) * u ∈ Icc t₀ t₁ := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      obtain ⟨y, ⟨hys, hyV⟩, hye⟩ := hg.mem _ hτ
      refine ⟨y, hyV, ?_⟩
      show φ y = ls.symm _
      rw [← hye, happ, ls.left_inv (hWb (hsφ y hys).2)]
    have hR := fun (R : KAmb 2 → KAmb 2 → Prop) (hRi : IsKInvariant (-1) R)
        (hγ : Δ.IsCurve (-1) R (P.lineStaticGraph h hT t₀ t₁ g)) =>
      hφ.isCurve_symm_comp hRi hVφ ((Δ.isCurve_kSuspStructure_iff hRi).2 hγ) hmem
    refine ⟨(hR _ (isKInvariant_kle (-1)) hle).1, fun hc1 => (hR _ (isKInvariant_klt (-1))
      (hlt hc1)).1, fun u hu => ((hR _ (isKInvariant_kle (-1)) hle).2 u hu).1⟩
  have hrad : ∀ p : SphHemiCone C₀.coneAngle, SphHemiCone.rad p < Real.pi / 2 := SphHemiCone.rad_lt
  refine ⟨C₀.coneAngle, hα, e, hxs, ?_, ⟨hiso, ?_, fun y hy => (hsing y hy).2,
    fun y hy y' hy' he hs => (hsing y' hy').1 (he ▸ (hsing y hy).2 hs), ?_, ?_, fun p =>
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (SphHemiCone.rad_nonneg p) (hrad p).le, ?_, ?_⟩,
    hsing, hconv⟩
  · rw [happ, hls, P.lineStaticChart_apply h hT (hWb hφxW)]
    exact P.lineStaticHomeo_of_mem_O h hT ⟨φ x, hWb hφxW⟩ hφO
  · -- the sector charts
    intro y hy hys
    obtain ⟨hyφ, hyW⟩ := hsφ y hy
    have hyb : φ y ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) := hWb hyW
    have hys' : φ y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun h' => hys ((hφ.1 y hyφ).1 h')
    obtain ⟨φ₀, δ, hδα, hδ2, hyΓ⟩ := P.exists_mem_regChart_source h hT hyb hys'
    refine ⟨φ.trans (P.regChart h hT φ₀ δ hδα hδ2), SphHemiCone.sector C₀.coneAngle φ₀ δ,
      fun p => sphHemiConeTwoPiIso (SphHemiCone.sectorMap C₀.coneAngle (2 * Real.pi) φ₀ p),
      ⟨hφ.trans (P.isIso_regChart h hT φ₀ δ hδα hδ2), SphHemiCone.isOpen_sector _ _,
        fun p hp q hq => ?_, fun p _ => ?_, fun z hz hzU => ?_⟩,
      ((P.mem_regChart_source h hT φ₀ δ hδα hδ2).1 hyΓ).2⟩
    · rw [sphHemiConeTwoPiIso.dist_eq]
      exact SphHemiCone.dist_sectorMap hδα hδ2 hp hq
    · rw [sub_zero]
      exact SphHemiConePoint.norm_gnomonic _
    · obtain ⟨hzφ, hzW⟩ := hsφ z hz
      refine ⟨⟨hzφ, (P.mem_regChart_source h hT φ₀ δ hδα hδ2).2 ⟨hWb hzW, hzU⟩⟩, ?_⟩
      have := P.adsStaticHomeo_regChart h hT (φ₀ := φ₀) hδα hδ2 (φ z)
      have h2 := congrArg adsStaticHomeo.symm this
      rw [Homeomorph.symm_apply_apply] at h2
      exact h2
  · -- vertical segments
    intro p t₀ t₁ ht hseg
    have hg : Causal.StaticCurve 0 (Causal.chartImage e (Causal.chartSource e) : Set _)
        (fun _ => p) t₀ t₁ :=
      ⟨fun τ _ τ' _ => by simp, fun τ hτ => ⟨e.symm (τ, p), ⟨e.map_target (hseg τ hτ),
        e.map_target (hseg τ hτ)⟩, e.right_inv (hseg τ hτ)⟩⟩
    exact (hconv (Causal.chartSource e) subset_rfl 0 t₀ t₁ (fun _ => p) zero_le_one ht hg).2.1
      zero_lt_one
  · refine continuous_iff_continuousAt.2 fun p => ?_
    have hc : Real.cos (SphHemiCone.rad p) ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, SphHemiCone.rad_nonneg p], hrad p⟩).ne'
    exact ContinuousAt.comp (f := SphHemiCone.rad) (Real.continuousAt_tan.2 hc)
      SphHemiCone.continuous_rad.continuousAt
  · show Real.tan (SphHemiCone.rad SphHemiCone.apex) = 0
    rw [SphHemiCone.rad_eq_zero.2 rfl, Real.tan_zero]
  · refine fun ε hε => ⟨ε, hε, fun p hp => ?_⟩
    rw [dist_comm]
    exact (Real.le_tan (SphHemiCone.rad_nonneg p) (hrad p)).trans_lt hp

end Charts

/-! ## 4. Local graphs in a static chart -/

section Local

open AdSCover SingularChartStructure TopologicalSpace

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}

/-- The windows of the curve clauses lie in `[0, 1]`: a curve of record depends only on its values
there. -/
theorem isCurve_congr_Icc {R : KAmb 2 → KAmb 2 → Prop} {γ γ' : ℝ → M} (hγ : A.IsCurve R γ)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, γ' s = γ s) : A.IsCurve R γ' := by
  obtain ⟨hc, hreg, hline⟩ := hγ
  refine ⟨hc.congr h, fun s hs hsr => ?_, fun s hs hl => ?_⟩
  · rw [h s hs] at hsr
    obtain ⟨e, he, ε, hε, hw⟩ := hreg s hs hsr
    refine ⟨e, he, ε, hε, fun s₁ h₁ => ?_⟩
    rw [h s₁ h₁.2]
    refine ⟨(hw s₁ h₁).1, fun s₂ h₂ h12 => ?_⟩
    rw [h s₂ h₂.2]
    exact (hw s₁ h₁).2 s₂ h₂ h12
  · rw [h s hs] at hl
    obtain ⟨L, tL, C, Δ, φ, hφ, ε, hε, hsrc, hw⟩ := hline s hs hl
    refine ⟨L, tL, C, Δ, φ, hφ, ε, hε, fun s₁ h₁ => by rw [h s₁ h₁.2]; exact hsrc s₁ h₁,
      fun s₁ h₁ s₂ h₂ h12 => ?_⟩
    rw [h s₁ h₁.2, h s₂ h₂.2]
    exact hw s₁ h₁ s₂ h₂ h12

/-- A causal curve of record in the source of a static chart is a static causal curve. -/
theorem dist_le_of_isCurve {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality)
    (he : Causal.ChartIso C (Causal.staticCausality X) e) {γ : ℝ → M}
    (hγ : A.IsCurve (KLe (-1)) γ) (hγs : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ e.source) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    dist (e (γ u)).2 (e (γ v)).2 ≤ (e (γ v)).1 - (e (γ u)).1 := by
  rcases huv.eq_or_lt with rfl | huv
  · simp
  have hj : CurveJoin (A.IsCurve (KLe (-1))) (Causal.chartSource e : Set M) (γ u) (γ v) :=
    ⟨fun r => γ (u + (v - u) * r), hγ.comp_affine hu huv hv, fun r hr =>
      hγs _ (affine_mem_Icc hu huv hv hr), by simp, by simp⟩
  have hle : C.le (Causal.chartSource e) (γ u) (γ v) :=
    (le_iff_of_toPrecausality hC _ _ _).2 (Relation.TransGen.single hj)
  exact Causal.staticLe.dist_le
    ((he _ le_rfl _ (curveJoin_mem_left hj) _ (curveJoin_mem_right hj)).1.1 hle)

/-- **A strict graph near `x` is locally acausal and edgeless at `x`**: if, on a ball
about `e x`, `S` is the graph of `f` with `|f(y) − f(y')| < d(y, y')` for `y ≠ y'`, then `x` has a
neighbourhood in which no causal curve of record joins two distinct points of `S`, and one with
the edge condition of record. -/
theorem acausal_edge_of_graph {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality)
    (he : Causal.ChartIso C (Causal.staticCausality X) e) {S : Set M} {x : M} (hx : x ∈ e.source)
    (hxS : x ∈ S) {f : X → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ p ∈ ball (e x) ρ, e.symm p ∈ S ↔ p.1 = f p.2)
    (hf : ∀ y ∈ ball (e x).2 ρ, ∀ y' ∈ ball (e x).2 ρ, y ≠ y' → |f y - f y'| < dist y y') :
    (∃ U ∈ 𝓝 x, IsAchronalFor (A.IsCurve (KLe (-1))) U (U ∩ S)) ∧
      ∃ U ∈ 𝓝 x, IsEdgeCond (A.IsCurve (KLt (-1))) (A.IsCurve (KLe (-1))) S U x := by
  set U : Set M := e.source ∩ e ⁻¹' ball (e x) ρ with hU
  have hUo : IsOpen U := e.isOpen_inter_preimage isOpen_ball
  have hxU : x ∈ U := ⟨hx, mem_ball_self hρ⟩
  have h2 : ∀ z ∈ U, (e z).2 ∈ ball (e x).2 ρ := fun z hz =>
    (le_max_right (dist (e z).1 (e x).1) _).trans_lt (hz.2 : dist (e z) (e x) < ρ)
  have hSU : ∀ z ∈ U, z ∈ S ↔ (e z).1 = f (e z).2 := fun z hz => by
    rw [← hS _ hz.2, e.left_inv hz.1]
  have hxf := (hSU x hxU).1 hxS
  have hf1 : ∀ y ∈ ball (e x).2 ρ, ∀ y' ∈ ball (e x).2 ρ, |f y - f y'| ≤ dist y y' := by
    intro y hy y' hy'
    by_cases h : y = y'
    · subst h; simp
    · exact (hf y hy y' hy' h).le
  have hfc : ContinuousOn f (ball (e x).2 ρ) :=
    (LipschitzOnWith.mk_one fun y hy y' hy' => by
      rw [Real.dist_eq]; exact hf1 y hy y' hy').continuousOn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨U, hUo.mem_nhds hxU, ?_⟩, ⟨U, hUo.mem_nhds hxU, ?_⟩⟩
  · rintro γ hγ hγU ⟨-, hS0⟩ ⟨-, hS1⟩ ⟨s, hs, hne⟩
    have hγs : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ e.source := fun s hs => (hγU s hs).1
    have e0 := (hSU _ (hγU 0 h0)).1 hS0
    have e1 := (hSU _ (hγU 1 h1)).1 hS1
    have d01 := dist_le_of_isCurve hC he hγ hγs le_rfl zero_le_one le_rfl
    have d0 := dist_le_of_isCurve hC he hγ hγs le_rfl hs.1 hs.2
    have d1 := dist_le_of_isCurve hC he hγ hγs hs.1 hs.2 le_rfl
    have h01 : (e (γ 0)).2 = (e (γ 1)).2 := by
      by_contra hn
      have := hf _ (h2 _ (hγU 0 h0)) _ (h2 _ (hγU 1 h1)) hn
      rw [← e0, ← e1] at this
      linarith [neg_abs_le ((e (γ 0)).1 - (e (γ 1)).1)]
    have ht : (e (γ 1)).1 = (e (γ 0)).1 := by rw [e0, e1, h01]
    have p0 := dist_nonneg (x := (e (γ 0)).2) (y := (e (γ s)).2)
    have p1 := dist_nonneg (x := (e (γ s)).2) (y := (e (γ 1)).2)
    refine hne (e.injOn (hγs s hs) (hγs 0 h0) (Prod.ext (by linarith) ?_))
    exact (dist_le_zero.1 (by linarith : dist (e (γ 0)).2 (e (γ s)).2 ≤ 0)).symm
  · rintro γ hγ hγU ⟨β₀, hβ₀, hβ₀U, a0, a1⟩ ⟨β₁, hβ₁, hβ₁U, b0, b1⟩
    have d0 := dist_le_of_isCurve hC he (hβ₀.mono fun _ _ h => KLt.kle h)
      (fun s hs => (hβ₀U s hs).1) le_rfl zero_le_one le_rfl
    have d1 := dist_le_of_isCurve hC he (hβ₁.mono fun _ _ h => KLt.kle h)
      (fun s hs => (hβ₁U s hs).1) le_rfl zero_le_one le_rfl
    rw [a0, a1] at d0
    rw [b0, b1] at d1
    have l0 := abs_le.1 (hf1 _ (h2 _ (hγU 0 h0)) _ (h2 _ hxU))
    have l1 := abs_le.1 (hf1 _ (h2 _ hxU) _ (h2 _ (hγU 1 h1)))
    have hc : ContinuousOn (fun s => (e (γ s)).1 - f (e (γ s)).2) (Icc 0 1) := by
      have hce : ContinuousOn (fun s => e (γ s)) (Icc 0 1) :=
        e.continuousOn.comp hγ.1 fun s hs => (hγU s hs).1
      exact (continuous_fst.comp_continuousOn hce).sub
        (hfc.comp (continuous_snd.comp_continuousOn hce) fun s hs => h2 _ (hγU s hs))
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one hc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [l0.1], by linarith [l1.2]⟩)
    exact ⟨s, hs, (hSU _ (hγU s hs)).2 (sub_eq_zero.1 hs0)⟩

variable {ν : X → ℝ} {w₀ : 𝔼} {Γ : OpenPartialHomeomorph M (AdSCover 2)} {U : Set X}
  {i : X → AdSHemi 2}

omit [Causal.GeodesicSpace X] in
/-- **A space-like surface is a `C¹` graph of slope `< 1` in a sector chart**, near each of its
regular points. -/
theorem exists_sector_graph (h : IsSector A e ν w₀ Γ U i) {S : Set M}
    (hS : A.IsSpacelikeC1 (S ∩ A.singᶜ)) {z : M} (hz : z ∈ e.source) (hzU : (e z).2 ∈ U)
    (hzS : z ∈ S) :
    ∃ (u : 𝔼 → ℝ) (N : Set 𝔼) (P : Set (ℝ × X)), IsOpen N ∧
      (∀ y ∈ N, ContDiffAt ℝ 1 u y ∧ SlopeLT y (fderiv ℝ u y)) ∧ IsOpen P ∧ e z ∈ P ∧
      P ⊆ e.target ∧ ∀ p ∈ P, p.2 ∈ U ∧ (i p.2).coord ∈ N ∧
        (e.symm p ∈ S ↔ p.1 = u (i p.2).coord) := by
  set O : Set M := e.source ∩ e ⁻¹' (Prod.snd ⁻¹' U) with hO
  have hOo : IsOpen O := e.isOpen_inter_preimage (h.isOpen.preimage continuous_snd)
  have hOs : O ⊆ Γ.source := fun w hw => (h.chart w hw.1 hw.2).1
  have hOr : O ⊆ A.singᶜ := fun w hw => h.notMem_sing hw.1 hw.2
  have hSO : A.IsSpacelikeC1 (S ∩ O) := IsSpacelikeC1.of_local fun w hw =>
    ⟨O, hOo, hw.2, _, hS, fun _ hv => ⟨hv.1.1, hOr hv.2⟩, fun _ hv => ⟨hv.1.1, hv.2⟩⟩
  have hT := h.isIso.isSpacelikeC1_image (inter_subset_right.trans hOs)
    (inter_subset_right.trans hOr) hSO
  obtain ⟨u, N, W, hN, -, hW, hzW, hu, -, hgr⟩ :=
    exists_graph_of_isSpacelikeC1 hT ⟨z, ⟨hzS, hz, hzU⟩, rfl⟩
  have hQo : IsOpen (e.target ∩ Prod.snd ⁻¹' U) :=
    e.open_target.inter (h.isOpen.preimage continuous_snd)
  have hQc : ContinuousOn (fun p : ℝ × X => (mk p.1 (i p.2).coord : AdSCover 2))
      (e.target ∩ Prod.snd ⁻¹' U) :=
    continuous_mk.comp_continuousOn (continuous_fst.continuousOn.prodMk
      (h.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2))
  refine ⟨u, N, _, hN, hu, hQc.isOpen_inter_preimage hQo hW, ⟨⟨e.map_source hz, hzU⟩, ?_⟩,
    fun p hp => hp.1.1, fun p hp => ?_⟩
  · show (mk (e z).1 (i (e z).2).coord : AdSCover 2) ∈ W
    rw [← (h.chart z hz hzU).2]; exact hzW
  · obtain ⟨⟨hpt, hpU⟩, hpW⟩ := hp
    have hpW' : (mk p.1 (i p.2).coord : AdSCover 2) ∈ W := hpW
    obtain ⟨hpN, hiff⟩ := hgr _ hpW'
    have hsO : e.symm p ∈ O := ⟨e.map_target hpt, by
      show (e (e.symm p)).2 ∈ U
      rw [e.right_inv hpt]; exact hpU⟩
    have hΓ : Γ (e.symm p) = mk p.1 (i p.2).coord := by
      rw [(h.chart _ hsO.1 hsO.2).2, e.right_inv hpt]
    refine ⟨hpU, hpN, ⟨fun hs => hiff.1 ⟨_, ⟨hs, hsO⟩, hΓ⟩, fun hs => ?_⟩⟩
    obtain ⟨w, hw, hwe⟩ := hiff.2 hs
    rw [← Γ.injOn (hOs hw.2) (hOs hsO) (hwe.trans hΓ.symm)]
    exact hw.1

omit [Causal.GeodesicSpace X] in
/-- **Conversely, a set that is a `C¹` graph of slope `< 1` over an open part of a sector chart is
`C¹` space-like there.** -/
theorem isSpacelikeC1_of_sector_graph (h : IsSector A e ν w₀ Γ U i) {S : Set M} {u : 𝔼 → ℝ}
    {N : Set 𝔼} {P : Set (ℝ × X)} (hN : IsOpen N)
    (hu : ∀ y ∈ N, ContDiffAt ℝ 1 u y ∧ SlopeLT y (fderiv ℝ u y)) (hP : IsOpen P)
    (hS : ∀ p ∈ P, p.2 ∈ U ∧ (i p.2).coord ∈ N ∧ (e.symm p ∈ S ↔ p.1 = u (i p.2).coord)) :
    A.IsSpacelikeC1 (S ∩ (e.source ∩ e ⁻¹' P)) := by
  set O : Set M := e.source ∩ e ⁻¹' P with hO
  have hOo : IsOpen O := e.isOpen_inter_preimage hP
  have hOs : O ⊆ Γ.source := fun w hw => (h.chart w hw.1 (hS _ hw.2).1).1
  have hΓO : IsOpen (Γ '' O) := Γ.isOpen_image_of_subset_source hOo hOs
  set G : Set (AdSCover 2) := {w | w.space ∈ N ∧ w.angle = u w.space} with hG
  have hGO : adsCoverStructure.IsSpacelikeC1 (G ∩ Γ '' O) := IsSpacelikeC1.of_local fun w hw =>
    ⟨Γ '' O, hΓO, hw.2, G, isSpacelikeC1_graph hN hu, fun _ hv => hv.1.1, fun _ hv => hv⟩
  have hsub : G ∩ Γ '' O ⊆ Γ.symm.source := by
    rintro _ ⟨-, w, hw, rfl⟩
    exact Γ.map_source (hOs hw)
  have h3 := h.isIso.symm.isSpacelikeC1_image hsub (fun w _ => by simp) hGO
  have heq : Γ.symm '' (G ∩ Γ '' O) = S ∩ O := by
    have key : ∀ w ∈ O, (Γ w ∈ G ↔ w ∈ S) := fun w hw => by
      obtain ⟨hU, hNw, hiff⟩ := hS _ hw.2
      rw [e.left_inv hw.1] at hiff
      rw [(h.chart w hw.1 hU).2, hiff]
      exact ⟨fun hh => hh.2, fun hh => ⟨hNw, hh⟩⟩
    ext w
    constructor
    · rintro ⟨_, ⟨hg, w', hw', rfl⟩, rfl⟩
      rw [Γ.left_inv (hOs hw')]
      exact ⟨(key w' hw').1 hg, hw'⟩
    · rintro ⟨hwS, hwO⟩
      exact ⟨Γ w, ⟨(key w hwO).2 hwS, w, hwO, rfl⟩, Γ.left_inv (hOs hwO)⟩
  rwa [heq] at h3

end Local

/-! ## 5. A space-like surface of record is a strict graph near each of its points -/

section GraphAt

open AdSCover SingularChartStructure TopologicalSpace

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **`S` is a strict graph at `z` in the chart `e`**: on a ball of the target about `e z`, `S` is
`{t = f(x)}`, with `|f(x) − f(x')| < d(x, x')` for `x ≠ x'`. -/
def IsGraphAt {X : Type} [MetricSpace X] (e : OpenPartialHomeomorph M (ℝ × X)) (S : Set M) (z : M)
    (f : X → ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ball (e z) ρ ⊆ e.target ∧ (∀ p ∈ ball (e z) ρ, e.symm p ∈ S ↔ p.1 = f p.2) ∧
    ∀ y ∈ ball (e z).2 ρ, ∀ y' ∈ ball (e z).2 ρ, y ≠ y' → |f y - f y'| < dist y y'

/-- **A strict graph from a sector graph.** -/
theorem isGraphAt_of_sector {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
    {ν : X → ℝ} {w₀ : 𝔼} {Γ : OpenPartialHomeomorph M (AdSCover 2)} {U : Set X}
    {i : X → AdSHemi 2} (h : IsSector A e ν w₀ Γ U i) {S : Set M} {z : M} {u : 𝔼 → ℝ}
    {P : Set (ℝ × X)} (hu : ContDiffAt ℝ 1 u (i (e z).2).coord)
    (hs : SlopeLT (i (e z).2).coord (fderiv ℝ u (i (e z).2).coord)) (hP : IsOpen P) (hzP : e z ∈ P)
    (hPt : P ⊆ e.target) (hzU : (e z).2 ∈ U)
    (hS : ∀ p ∈ P, e.symm p ∈ S ↔ p.1 = u (i p.2).coord) :
    ∃ ρ, IsGraphAt e S z (fun x => u (i x).coord) ρ := by
  obtain ⟨n₁, hn₁, n₂, hn₂, hn⟩ := mem_nhds_prod_iff.1 (eventually_abs_sub_lt hu hs)
  have hc : ContinuousAt (fun x => (i x).coord) (e z).2 :=
    h.continuousOn.continuousAt (h.isOpen.mem_nhds hzU)
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 (hP.mem_nhds hzP)
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.1
    (inter_mem (h.isOpen.mem_nhds hzU) (inter_mem (hc hn₁) (hc hn₂)))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
    (ball_subset_ball (min_le_left _ _)).trans (hb₁.trans hPt),
    fun p hp => hS p (hb₁ (ball_subset_ball (min_le_left _ _) hp)), fun y hy y' hy' hne => ?_⟩
  obtain ⟨hyU, hy1, -⟩ := hb₂ (ball_subset_ball (min_le_right _ _) hy)
  obtain ⟨hyU', -, hy2⟩ := hb₂ (ball_subset_ball (min_le_right _ _) hy')
  rw [← h.dist_eq y hyU y' hyU']
  exact hn (show ((i y).coord, (i y').coord) ∈ n₁ ×ˢ n₂ from ⟨hy1, hy2⟩)
    fun hh => hne (h.injOn hyU hyU' hh)

/-- **At a line point a space-like surface of record is a strict graph over a ball about the
apex**: the graph lemma `StaticGraph.exists_lipschitz_graph` for the regular part of `S` in a small
static diamond. (L) is strict by the local acausality of `S`; the projection is open by the sector
graphs; the line point is not isolated in `S` by the edge condition on a vertical segment beside the
line. -/
theorem exists_isGraphAt_singular {α : ℝ} [Fact (0 < α)]
    {e : OpenPartialHomeomorph M (ℝ × SphHemiCone α)} {ν : SphHemiCone α → ℝ} {w₀ : 𝔼} {S : Set M}
    (hS : A.IsSpacelikeSurface S) {x : M} (hxS : x ∈ S) (hxe : x ∈ e.source)
    (hex : e x = (0, SphHemiCone.apex))
    (hchart : IsStaticChart A e SphHemiCone.apex ν w₀)
    (hsing : ∀ y ∈ e.source, (e y).2 = SphHemiCone.apex ↔ y ∈ A.sing)
    (hconv : ∀ V : TopologicalSpace.Opens M, (V : Set M) ⊆ e.source →
        ∀ (c t₀ t₁ : ℝ) (g : ℝ → SphHemiCone α), c ≤ 1 → t₀ < t₁ →
        Causal.StaticCurve c (Causal.chartImage e V : Set (ℝ × SphHemiCone α)) g t₀ t₁ →
          A.IsCurve (KLe (-1))
              (fun u => e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u))) ∧
            (c < 1 → A.IsCurve (KLt (-1))
              (fun u => e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u)))) ∧
            ∀ u ∈ Icc (0 : ℝ) 1, e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u)) ∈ V) :
    ∃ f ρ, IsGraphAt e S x f ρ := by
  obtain ⟨hScl, hSedge, hSac, hSC1⟩ := hS
  set a : SphHemiCone α := SphHemiCone.apex with ha
  obtain ⟨Ua, hUa, hach⟩ := hSac x hxS
  obtain ⟨Ue, hUe, hedge⟩ := hSedge.2 x hxS
  -- preimages of open sets of the target
  have hpre : ∀ B : Set (ℝ × SphHemiCone α), ∀ hB : IsOpen B, B ⊆ e.target →
      ∃ V : Opens M, (V : Set M) = e.source ∩ e ⁻¹' B ∧
        (Causal.chartImage e V : Set (ℝ × SphHemiCone α)) = B := by
    intro B hB hBt
    refine ⟨⟨_, e.isOpen_inter_preimage hB⟩, rfl, ?_⟩
    rw [Causal.coe_chartImage]
    ext p
    constructor
    · rintro ⟨y, ⟨-, -, hy⟩, rfl⟩; exact hy
    · intro hp
      exact ⟨e.symm p, ⟨e.map_target (hBt hp), e.map_target (hBt hp), by
        show e (e.symm p) ∈ B; rw [e.right_inv (hBt hp)]; exact hp⟩, e.right_inv (hBt hp)⟩
  have hnear : ∀ n ∈ 𝓝 x, ∃ δ > 0, ball ((0 : ℝ), a) δ ⊆ e.target ∧
      ∀ p ∈ ball ((0 : ℝ), a) δ, e.symm p ∈ n := by
    intro n hn
    have h1 : e.target ∩ e.symm ⁻¹' n ∈ 𝓝 ((0 : ℝ), a) := by
      rw [← hex]
      refine inter_mem (e.open_target.mem_nhds (e.map_source hxe)) ?_
      have := e.continuousAt_symm (e.map_source hxe)
      rw [ContinuousAt, e.left_inv hxe] at this
      exact this hn
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨δ, hδ, fun p hp => (hb hp).1, fun p hp => (hb hp).2⟩
  obtain ⟨δ, hδ, hδt, hδU⟩ := hnear Ua hUa
  set D := StaticGraph.staticDiamond a 0 δ with hD
  have hDb : (D : Set (ℝ × SphHemiCone α)) ⊆ ball ((0 : ℝ), a) δ := by
    intro p hp
    rw [SetLike.mem_coe, StaticGraph.mem_staticDiamond, sub_zero] at hp
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_comm]
    exact max_lt (by linarith [dist_nonneg (x := a) (y := p.2)]) (by linarith [abs_nonneg p.1])
  have hDt := hDb.trans hδt
  -- (L), strict
  have hL1 : ∀ p ∈ D, ∀ q ∈ D, e.symm p ∈ S → e.symm q ∈ S → p ≠ q →
      ¬ dist p.2 q.2 ≤ q.1 - p.1 := by
    intro p hp q hq hpS hqS hne hd
    have hle : (Causal.staticCausality (SphHemiCone α)).le D p q :=
      Causal.Causality.le_of_causallyConvexIn Causal.staticCausality.causallyArcConnected
        (StaticDomainCausal.staticDomain_causallyConvexIn (StaticGraph.lipschitzWith_diamondBound a _)
          (StaticGraph.lipschitzWith_diamondBound a _)) subset_rfl hp hq
        (Causal.staticCausality.le_top_iff.2 hd)
    obtain ⟨hpq, g, hg0, hg1, hg⟩ := hle
    have hlt : p.1 < q.1 := by
      refine hpq.lt_of_ne fun h => hne (Prod.ext h ?_)
      rw [h, sub_self] at hd
      exact dist_le_zero.1 hd
    obtain ⟨V, hV, hVi⟩ := hpre D D.isOpen hDt
    obtain ⟨hc, -, hm⟩ := hconv V (by rw [hV]; exact inter_subset_left) 1 p.1 q.1 g le_rfl hlt
      (by rw [hVi]; exact hg)
    have e0 : e.symm (p.1 + (q.1 - p.1) * 0, g (p.1 + (q.1 - p.1) * 0)) = e.symm p := by
      rw [mul_zero, add_zero, hg0]
    have e1 : e.symm (p.1 + (q.1 - p.1) * 1, g (p.1 + (q.1 - p.1) * 1)) = e.symm q := by
      rw [mul_one, add_sub_cancel, hg1]
    refine hach _ hc (fun s hs => ?_) ?_ ?_ ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    · have := hm s hs
      rw [← SetLike.mem_coe, hV] at this
      have h2 := hδU _ (hDb this.2)
      rwa [e.left_inv this.1] at h2
    · simp only [e0]; exact ⟨hδU _ (hDb hp), hpS⟩
    · simp only [e1]; exact ⟨hδU _ (hDb hq), hqS⟩
    · simp only [e0, e1]
      exact fun h => hne (e.symm.injOn (hDt hp) (hDt hq) h.symm)
  have hL : ∀ p ∈ D, ∀ q ∈ D, e.symm p ∈ S → e.symm q ∈ S → p ≠ q →
      |p.1 - q.1| < dist p.2 q.2 := by
    intro p hp q hq hpS hqS hne
    have h1 := not_le.1 (hL1 p hp q hq hpS hqS hne)
    have h2 := not_le.1 (hL1 q hq p hp hqS hpS hne.symm)
    rw [dist_comm] at h2
    exact abs_sub_lt_iff.2 ⟨h2, h1⟩
  -- the graph lemma
  set S' : Set (ℝ × SphHemiCone α) := {p | p ∈ D ∧ e.symm p ∈ S ∧ p.2 ≠ a} with hS'
  have hS'cl : ∀ p ∈ D, p ∈ closure S' → e.symm p ∈ S := by
    intro p hp hpc
    have h1 := mem_closure_image (e.continuousAt_symm (hDt hp)) hpc
    have h2 : e.symm '' S' ⊆ S := by rintro _ ⟨q, hq, rfl⟩; exact hq.2.1
    exact hScl.closure_subset_iff.2 h2 h1
  have hSD : S' ⊆ (D : Set (ℝ × SphHemiCone α)) \ {p | p.2 = a} := fun p hp => ⟨hp.1, hp.2.2⟩
  have hSc : closure S' ∩ ((D : Set (ℝ × SphHemiCone α)) \ {p | p.2 = a}) ⊆ S' :=
    fun p ⟨hpc, hpD, hpa⟩ => ⟨hpD, hS'cl p hpD hpc, hpa⟩
  have hLS : ∀ p ∈ S', ∀ q ∈ S', |p.1 - q.1| ≤ dist p.2 q.2 := by
    intro p hp q hq
    by_cases h : p = q
    · subst h; simp
    · exact (hL p hp.1 q hq.1 hp.2.1 hq.2.1 h).le
  have hO : IsOpen (Prod.snd '' S') := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p, ⟨hpD, hpS, hpa⟩, rfl⟩
    have hpT := hDt hpD
    have hy : e.symm p ∈ e.source := e.map_target hpT
    have hyr : e.symm p ∉ A.sing := fun h => hpa (by
      have := (hsing _ hy).2 h; rwa [e.right_inv hpT] at this)
    obtain ⟨Γ, U, i, hsec, hU⟩ := hchart.sector _ hy hyr
    obtain ⟨u, N, P, hN, hu, hP, hpP, hPt, hgr⟩ := exists_sector_graph hsec hSC1 hy hU hpS
    rw [e.right_inv hpT] at hU hpP
    obtain ⟨-, hpN, hiff⟩ := hgr p hpP
    have hpu := hiff.1 hpS
    have hc : ContinuousAt (fun q => ((u (i q).coord, q) : ℝ × SphHemiCone α)) p.2 :=
      (ContinuousAt.comp (f := fun q => (i q).coord) (hu _ hpN).1.continuousAt
        (hsec.continuousOn.continuousAt (hsec.isOpen.mem_nhds hU))).prodMk continuousAt_id
    have hmem : P ∩ (D ∩ {q | q.2 ≠ a}) ∈ 𝓝 ((u (i p.2).coord, p.2) : ℝ × SphHemiCone α) := by
      rw [← hpu]
      exact inter_mem (hP.mem_nhds hpP) (inter_mem (D.isOpen.mem_nhds hpD)
        ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hpa))
    filter_upwards [hc hmem] with q hq
    exact ⟨_, ⟨hq.2.1, (hgr _ hq.1).2.2.2 rfl, hq.2.2⟩, rfl⟩
  have h0D : ((0 : ℝ), a) ∈ D := by
    rw [StaticGraph.mem_staticDiamond]; simpa using hδ
  have hcl : ((0 : ℝ), a) ∈ closure S' := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁t, hδ₁U⟩ := hnear Ue hUe
    obtain ⟨δ₂, hδ₂, hδ₂D⟩ := Metric.isOpen_iff.1 D.isOpen _ h0D
    set η := min (min ε δ₁) δ₂ with hη
    have hη0 : 0 < η := lt_min (lt_min hε hδ₁) hδ₂
    have hηε : η ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have hη1 : η ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hη2 : η ≤ δ₂ := min_le_right _ _
    set σ := min (η / 4) (Real.pi / 4) with hσ
    have hσ0 : 0 < σ := lt_min (by linarith) (by positivity)
    have hσ1 : σ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have hσ2 : σ ≤ η / 4 := min_le_left _ _
    set y : SphHemiCone α := SphHemiCone.mk ⟨σ, 0, hσ0.le, hσ1⟩ with hy
    have hya : dist a y = σ := SphHemiCone.rad_mk _
    have hyne : y ≠ a := fun h => by rw [h, dist_self] at hya; linarith
    set B := ball ((0 : ℝ), a) η with hB
    obtain ⟨V, hV, hVi⟩ := hpre B isOpen_ball ((ball_subset_ball hη1).trans hδ₁t)
    have hVs : (V : Set M) ⊆ e.source := by rw [hV]; exact inter_subset_left
    have hVU : ∀ z ∈ V, z ∈ Ue := fun z hz => by
      rw [← SetLike.mem_coe, hV] at hz
      have := hδ₁U _ (ball_subset_ball hη1 hz.2)
      rwa [e.left_inv hz.1] at this
    have hBm : ∀ (t : ℝ) (w : SphHemiCone α), |t| < η → dist w a < η → (t, w) ∈ B := by
      intro t w ht hw
      rw [hB, mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]; exact max_lt ht hw
    have hcurve : ∀ p q, Causal.staticLt B p q → ∃ β : ℝ → M, A.IsCurve (KLt (-1)) β ∧
        (∀ s ∈ Icc (0 : ℝ) 1, β s ∈ Ue) ∧ β 0 = e.symm p ∧ β 1 = e.symm q := by
      rintro p q ⟨hpq, c, hc, g, hg0, hg1, hg⟩
      obtain ⟨-, hlt', hmem⟩ := hconv V hVs c p.1 q.1 g hc.le hpq (by rw [hVi]; exact hg)
      refine ⟨_, hlt' hc, fun s hs => hVU _ (hmem s hs), ?_, ?_⟩
      · simp only [mul_zero, add_zero, hg0]
      · simp only [mul_one, add_sub_cancel, hg1]
    have h₀ : Causal.staticLt B (-(η / 3), y) (0, a) := by
      refine Causal.staticLt_of_ball (ρ := η / 2) (fun w hw => ?_) ?_ (by simp; linarith)
      · rw [Prod.dist_eq, Real.dist_eq] at hw
        have h1 := abs_lt.1 (max_lt_iff.1 hw).1
        have h2 := (max_lt_iff.1 hw).2
        simp only at h1 h2
        refine hBm w.1 w.2 (abs_lt.2 ⟨by linarith, by linarith⟩) ?_
        have := dist_triangle w.2 y a
        rw [dist_comm y a] at this
        linarith
      · simp only; rw [dist_comm]; linarith
    have h₁ : Causal.staticLt B (0, a) (η / 3, y) := by
      refine Causal.staticLt_of_ball (ρ := η / 2) (fun w hw => ?_) ?_ (by simp; linarith)
      · rw [Prod.dist_eq, Real.dist_eq] at hw
        have h1 := abs_lt.1 (max_lt_iff.1 hw).1
        have h2 := (max_lt_iff.1 hw).2
        simp only at h1 h2
        exact hBm w.1 w.2 (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
      · simp only; linarith
    obtain ⟨β₀, hβ₀, hβ₀U, e0, e1⟩ := hcurve _ _ h₀
    obtain ⟨β₁, hβ₁, hβ₁U, f0, f1⟩ := hcurve _ _ h₁
    have hseg : Causal.StaticCurve 0 B (fun _ => y) (-(η / 3)) (η / 3) :=
      ⟨fun _ _ _ _ => by simp, fun τ hτ => hBm τ y (abs_lt.2 ⟨by linarith [hτ.1],
        by linarith [hτ.2]⟩) (by rw [dist_comm]; linarith)⟩
    obtain ⟨hγle, -, hγV⟩ := hconv V hVs 0 (-(η / 3)) (η / 3) (fun _ => y) zero_le_one (by linarith)
      (by rw [hVi]; exact hseg)
    have hxs : e.symm ((0 : ℝ), a) = x := by rw [← hex, e.left_inv hxe]
    obtain ⟨s, hs, hsS⟩ := hedge _ hγle (fun s hs => hVU _ (hγV s hs))
      ⟨β₀, hβ₀, hβ₀U, by rw [e0]; simp, by rw [e1, hxs]⟩
      ⟨β₁, hβ₁, hβ₁U, by rw [f0, hxs], by rw [f1]; simp⟩
    set τ := -(η / 3) + (η / 3 - -(η / 3)) * s with hτ
    have hτ' : |τ| < η := abs_lt.2 ⟨by rw [hτ]; nlinarith [hs.1], by rw [hτ]; nlinarith [hs.2]⟩
    have hB' := hBm τ y hτ' (by rw [dist_comm]; linarith)
    refine ⟨(τ, y), ⟨hδ₂D (ball_subset_ball hη2 hB'), hsS, hyne⟩, ?_⟩
    rw [dist_comm]
    exact lt_of_lt_of_le hB' hηε
  obtain ⟨f, hf, hfa, -, h2, -⟩ := StaticGraph.exists_lipschitz_graph hSD hSc hLS hO hcl
    (SphHemiCone.isPreconnected_ball_diff_apex _)
  have hball : ∀ (t : ℝ) (w : SphHemiCone α), |t| < δ / 2 → dist w a < δ / 2 →
      (t, w) ∈ StaticGraph.diamondOverHalfBall a 0 δ := by
    intro t w ht hw
    refine ⟨?_, hw⟩
    rw [StaticGraph.mem_staticDiamond, sub_zero, dist_comm]
    simp only; linarith
  have hiff : ∀ p ∈ StaticGraph.diamondOverHalfBall a 0 δ, e.symm p ∈ S ↔ p.1 = f p.2 := by
    intro p hp
    rw [← h2 p hp]
    refine ⟨fun hpS => ?_, hS'cl p hp.1⟩
    by_cases hpa : p.2 = a
    · have : p = ((0 : ℝ), a) := by
        by_contra hne
        have h3 := hL p hp.1 _ h0D hpS (by rw [← hex, e.left_inv hxe]; exact hxS) hne
        rw [hpa, dist_self] at h3
        exact absurd h3 (not_lt.2 (abs_nonneg _))
      rw [this]; exact hcl
    · exact subset_closure ⟨hp.1, hpS, hpa⟩
  have hfb : ∀ w, dist w a < δ / 2 → (f w, w) ∈ StaticGraph.diamondOverHalfBall a 0 δ := by
    intro w hw
    refine hball _ _ (lt_of_le_of_lt ?_ hw) hw
    have := hf.dist_le_mul w a
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, hfa, sub_zero] at this
  refine ⟨f, δ / 2, half_pos hδ, ?_, fun p hp => ?_, fun y hy y' hy' hne => ?_⟩
  · rw [hex]; exact (ball_subset_ball (by linarith)).trans hδt
  · rw [hex, mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero] at hp
    exact hiff p (hball p.1 p.2 (max_lt_iff.1 hp).1 (max_lt_iff.1 hp).2)
  · rw [hex] at hy hy'
    have h3 := hfb y hy
    have h4 := hfb y' hy'
    exact hL _ h3.1 _ h4.1 ((hiff _ h3).2 rfl) ((hiff _ h4).2 rfl) fun h => hne (congrArg Prod.snd h)

end GraphAt

/-! ## 6. The vertical push of `ℝ × X`, and its transport to `M` -/

section Push

variable {X : Type*} [TopologicalSpace X]

/-- The time cut-off: `1` for `|t − t₀| ≤ c`, `0` for `|t − t₀| ≥ 2c`, affine between. -/
def timeBump (t₀ c t : ℝ) : ℝ := max 0 (min 1 (2 - |t - t₀| / c))

theorem timeBump_nonneg (t₀ c t : ℝ) : 0 ≤ timeBump t₀ c t := le_max_left _ _

theorem timeBump_le_one (t₀ c t : ℝ) : timeBump t₀ c t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem timeBump_eq_one {t₀ c t : ℝ} (hc : 0 < c) (h : |t - t₀| ≤ c) : timeBump t₀ c t = 1 := by
  have : |t - t₀| / c ≤ 1 := (div_le_one hc).2 h
  rw [timeBump, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem timeBump_eq_zero {t₀ c t : ℝ} (hc : 0 < c) (h : 2 * c ≤ |t - t₀|) : timeBump t₀ c t = 0 := by
  have : 2 ≤ |t - t₀| / c := (le_div_iff₀ hc).2 h
  rw [timeBump, max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem continuous_timeBump (t₀ c : ℝ) : Continuous (timeBump t₀ c) := by
  unfold timeBump; fun_prop

theorem abs_timeBump_sub_le {c : ℝ} (hc : 0 < c) (t₀ t t' : ℝ) :
    |timeBump t₀ c t - timeBump t₀ c t'| ≤ |t - t'| / c := by
  have h1 : |timeBump t₀ c t - timeBump t₀ c t'| ≤
      |(2 - |t - t₀| / c) - (2 - |t' - t₀| / c)| := by
    set A := 2 - |t - t₀| / c
    set B := 2 - |t' - t₀| / c
    have k1 := abs_max_sub_max_le_max (0 : ℝ) (min 1 A) 0 (min 1 B)
    have k2 := abs_min_sub_min_le_max (1 : ℝ) A 1 B
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min 1 A - min 1 B))] at k1
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (A - B))] at k2
    exact k1.trans k2
  refine h1.trans ?_
  rw [show (2 - |t - t₀| / c) - (2 - |t' - t₀| / c) = -((|t - t₀| - |t' - t₀|) / c) by ring, abs_neg,
    abs_div, abs_of_pos hc]
  refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le _ _).trans ?_) hc.le
  rw [sub_sub_sub_cancel_right]

/-- The amplitude, clamped to `[−c/2, c/2]`. -/
def clampAmp (c r : ℝ) : ℝ := max (-(c / 2)) (min (c / 2) r)

theorem abs_clampAmp_le {c : ℝ} (hc : 0 < c) (r : ℝ) : |clampAmp c r| ≤ c / 2 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampAmp_eq {c r : ℝ} (hr : |r| ≤ c / 2) : clampAmp c r = r := by
  rw [clampAmp, min_eq_right (abs_le.1 hr).2, max_eq_right (abs_le.1 hr).1]

/-- **The vertical push** `(t, x) ↦ (t + r α(t) β(x), x)`, `α` the time cut-off, `r` clamped. -/
def pushFun (t₀ c : ℝ) (β : X → ℝ) (r : ℝ) (p : ℝ × X) : ℝ × X :=
  (p.1 + clampAmp c r * (timeBump t₀ c p.1 * β p.2), p.2)

variable {t₀ c : ℝ} {β : X → ℝ}

theorem continuous_pushFun (t₀ c : ℝ) (hβ : Continuous β) :
    Continuous fun q : ℝ × (ℝ × X) => pushFun t₀ c β q.1 q.2 := by
  have h1 := continuous_timeBump t₀ c
  have h2 : Continuous (clampAmp c) := by unfold clampAmp; fun_prop
  unfold pushFun
  fun_prop

omit [TopologicalSpace X] in
/-- On each vertical line the push is expanding with constant `1/2`. -/
theorem half_abs_le_pushFun (hc : 0 < c) (h0 : ∀ x, 0 ≤ β x) (h1 : ∀ x, β x ≤ 1) (r t t' : ℝ)
    (x : X) : |t - t'| / 2 ≤ |(pushFun t₀ c β r (t, x)).1 - (pushFun t₀ c β r (t', x)).1| := by
  have e : (pushFun t₀ c β r (t, x)).1 - (pushFun t₀ c β r (t', x)).1 =
      (t - t') + clampAmp c r * ((timeBump t₀ c t - timeBump t₀ c t') * β x) := by
    simp only [pushFun]; ring
  have h2 : |clampAmp c r * ((timeBump t₀ c t - timeBump t₀ c t') * β x)| ≤ |t - t'| / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (h0 x)]
    calc |clampAmp c r| * (|timeBump t₀ c t - timeBump t₀ c t'| * β x)
        ≤ c / 2 * (|t - t'| / c * 1) := by
          refine mul_le_mul (abs_clampAmp_le hc r) (mul_le_mul (abs_timeBump_sub_le hc _ _ _) (h1 x)
            (h0 x) (by positivity)) (mul_nonneg (abs_nonneg _) (h0 x)) (by positivity)
      _ = |t - t'| / 2 := by field_simp
  rw [e]
  have h3 := abs_sub_abs_le_abs_sub (t - t') (-(clampAmp c r *
    ((timeBump t₀ c t - timeBump t₀ c t') * β x)))
  rw [abs_neg, sub_neg_eq_add] at h3
  linarith

omit [TopologicalSpace X] in
theorem abs_pushFun_sub_le (hc : 0 < c) (h0 : ∀ x, 0 ≤ β x) (h1 : ∀ x, β x ≤ 1) (r : ℝ) (p : ℝ × X) :
    |(pushFun t₀ c β r p).1 - p.1| ≤ c / 2 := by
  have e : (pushFun t₀ c β r p).1 - p.1 = clampAmp c r * (timeBump t₀ c p.1 * β p.2) := by
    simp only [pushFun]; ring
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg (timeBump_nonneg _ _ _) (h0 _))]
  have := mul_le_mul (abs_clampAmp_le hc r) (mul_le_one₀ (timeBump_le_one t₀ c p.1) (h0 p.2)
    (h1 p.2)) (mul_nonneg (timeBump_nonneg _ _ _) (h0 _)) (by positivity)
  linarith

theorem bijective_pushFun (hc : 0 < c) (hβ : Continuous β) (h0 : ∀ x, 0 ≤ β x) (h1 : ∀ x, β x ≤ 1)
    (r : ℝ) : Function.Bijective (pushFun t₀ c β r) := by
  constructor
  · rintro ⟨t, x⟩ ⟨t', x'⟩ h
    have hx : x = x' := congrArg Prod.snd h
    subst hx
    have h2 := half_abs_le_pushFun (t₀ := t₀) hc h0 h1 r t t' x
    rw [h, sub_self, abs_zero] at h2
    have h3 : |t - t'| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    rw [sub_eq_zero.1 (abs_eq_zero.1 h3)]
  · rintro ⟨s, x⟩
    have hφ : Continuous fun t => (pushFun t₀ c β r (t, x)).1 := by
      have := (continuous_pushFun t₀ c hβ).comp
        ((continuous_const (y := r)).prodMk (continuous_id.prodMk (continuous_const (y := x))))
      exact continuous_fst.comp this
    have hl := (abs_le.1 (abs_pushFun_sub_le (t₀ := t₀) hc h0 h1 r (s - c, x))).2
    have hu := (abs_le.1 (abs_pushFun_sub_le (t₀ := t₀) hc h0 h1 r (s + c, x))).1
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : s - c ≤ s + c) hφ.continuousOn
      (show s ∈ Icc _ _ from ⟨by simp only at hl ⊢; linarith, by simp only at hu ⊢; linarith⟩)
    exact ⟨(t, x), Prod.ext ht rfl⟩

/-- **The vertical push is a homeomorphism of `ℝ × X`.** -/
def pushHomeo (t₀ : ℝ) (hc : 0 < c) (hβ : Continuous β) (h0 : ∀ x, 0 ≤ β x) (h1 : ∀ x, β x ≤ 1)
    (r : ℝ) : ℝ × X ≃ₜ ℝ × X where
  toEquiv := Equiv.ofBijective _ (bijective_pushFun (t₀ := t₀) hc hβ h0 h1 r)
  continuous_toFun := (continuous_pushFun t₀ c hβ).comp ((continuous_const (y := r)).prodMk
    continuous_id)
  continuous_invFun := by
    set E := Equiv.ofBijective _ (bijective_pushFun (t₀ := t₀) hc hβ h0 h1 r)
    have hE : ∀ q, pushFun t₀ c β r (E.symm q) = q := fun q => E.apply_symm_apply q
    have h2 : ∀ q, (E.symm q).2 = q.2 := fun q => by
      have := congrArg Prod.snd (hE q); exact this
    refine continuous_iff_continuousAt.2 fun q' => ?_
    have hfst : Tendsto (fun q => (E.symm q).1) (𝓝 q') (𝓝 (E.symm q').1) := by
      rw [tendsto_iff_dist_tendsto_zero]
      set t' := (E.symm q').1
      have hb : ∀ q, dist (E.symm q).1 t' ≤ 2 * |q.1 - (pushFun t₀ c β r (t', q.2)).1| := by
        intro q
        have h3 := half_abs_le_pushFun (t₀ := t₀) hc h0 h1 r (E.symm q).1 t' q.2
        have h4 : ((E.symm q).1, q.2) = E.symm q := Prod.ext rfl (h2 q).symm
        rw [h4, hE] at h3
        rw [Real.dist_eq]; linarith
      have hcont : Continuous fun q : ℝ × X => 2 * |q.1 - (pushFun t₀ c β r (t', q.2)).1| := by
        have := (continuous_pushFun t₀ c hβ).comp ((continuous_const (y := r)).prodMk
          ((continuous_const (y := t')).prodMk (continuous_snd (X := ℝ) (Y := X))))
        exact continuous_const.mul (continuous_fst.sub (continuous_fst.comp this)).abs
      have hz : 2 * |q'.1 - (pushFun t₀ c β r (t', q'.2)).1| = 0 := by
        have h4 : (t', q'.2) = E.symm q' := Prod.ext rfl (h2 q').symm
        rw [h4, hE, sub_self, abs_zero, mul_zero]
      refine squeeze_zero (fun _ => dist_nonneg) hb ?_
      have := hcont.tendsto q'
      rwa [hz] at this
    have hsnd : Tendsto (fun q => (E.symm q).2) (𝓝 q') (𝓝 (E.symm q').2) := by
      simp only [h2]; exact continuous_snd.tendsto _
    exact hfst.prodMk_nhds hsnd

theorem pushHomeo_apply (t₀ : ℝ) (hc : 0 < c) (hβ : Continuous β) (h0 : ∀ x, 0 ≤ β x)
    (h1 : ∀ x, β x ≤ 1) (r : ℝ) (p : ℝ × X) : pushHomeo t₀ hc hβ h0 h1 r p = pushFun t₀ c β r p := rfl

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]

open Classical in
/-- A map of `Y` read in the chart `e : M → Y`, and the identity off its source. -/
def conjFun (e : OpenPartialHomeomorph M Y) (F : Y → Y) (z : M) : M :=
  if z ∈ e.source then e.symm (F (e z)) else z

theorem conjFun_of_mem {e : OpenPartialHomeomorph M Y} {F : Y → Y} {z : M} (hz : z ∈ e.source) :
    conjFun e F z = e.symm (F (e z)) := if_pos hz

theorem conjFun_of_notMem {e : OpenPartialHomeomorph M Y} {F : Y → Y} {z : M} (hz : z ∉ e.source) :
    conjFun e F z = z := if_neg hz

/-- **A continuous family of maps, the identity off a compact part `K` of the target, transports to
a continuous family on a Hausdorff `M`.** -/
theorem continuous_conjFun [T2Space M] {R : Type*} [TopologicalSpace R]
    {e : OpenPartialHomeomorph M Y} {F : R → Y → Y} (hF : Continuous fun p : R × Y => F p.1 p.2)
    {K : Set Y} (hK : IsCompact K) (hKt : K ⊆ e.target) (hid : ∀ r, ∀ q ∉ K, F r q = q)
    (hm : ∀ r, ∀ q ∈ K, F r q ∈ K) : Continuous fun p : R × M => conjFun e (F p.1) p.2 := by
  have hKc : IsClosed (e.symm '' K) :=
    (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2 ∈ e.source
  · have hnhds : ∀ᶠ q : R × M in 𝓝 p, q.2 ∈ e.source :=
      continuousAt_snd.eventually (e.open_source.mem_nhds hp)
    refine ContinuousAt.congr_of_eventuallyEq ?_ (hnhds.mono fun q hq => conjFun_of_mem hq)
    have hFt : F p.1 (e p.2) ∈ e.target := by
      by_cases h : e p.2 ∈ K
      · exact hKt (hm _ _ h)
      · rw [hid _ _ h]; exact e.map_source hp
    have h1 : ContinuousAt (fun q : R × M => (q.1, e q.2)) p :=
      continuousAt_fst.prodMk ((e.continuousAt hp).comp continuousAt_snd)
    have h2 : ContinuousAt (fun q : R × M => F q.1 (e q.2)) p :=
      ContinuousAt.comp (g := fun p : R × Y => F p.1 p.2) hF.continuousAt h1
    exact ContinuousAt.comp (g := e.symm) (e.continuousAt_symm hFt) h2
  · have hpK : p.2 ∉ e.symm '' K := by
      rintro ⟨q, hq, hqp⟩
      exact hp (hqp ▸ e.map_target (hKt hq))
    have hnhds : ∀ᶠ q : R × M in 𝓝 p, q.2 ∉ e.symm '' K :=
      continuousAt_snd.eventually (hKc.isOpen_compl.mem_nhds hpK)
    refine ContinuousAt.congr_of_eventuallyEq continuousAt_snd (hnhds.mono fun q hq => ?_)
    by_cases hqs : q.2 ∈ e.source
    · show conjFun e (F q.1) q.2 = q.2
      rw [conjFun_of_mem hqs, hid _ _ fun h => hq ⟨_, h, e.left_inv hqs⟩, e.left_inv hqs]
    · exact conjFun_of_notMem hqs

/-- **A homeomorphism of the model, the identity off a compact part of the target, transports to a
homeomorphism of a Hausdorff `M`.** -/
def conjHomeo [T2Space M] (e : OpenPartialHomeomorph M Y) (F : Y ≃ₜ Y) {K : Set Y} (hK : IsCompact K)
    (hKt : K ⊆ e.target) (hid : ∀ q ∉ K, F q = q) : M ≃ₜ M :=
  have hm : ∀ q ∈ K, F q ∈ K := fun q hq => by
    by_contra h
    exact h ((F.injective (hid _ h)).symm ▸ hq)
  have hid' : ∀ q ∉ K, F.symm q = q := fun q hq => by rw [F.symm_apply_eq, hid q hq]
  have hm' : ∀ q ∈ K, F.symm q ∈ K := fun q hq => by
    by_contra h
    have := hid _ h
    rw [F.apply_symm_apply] at this
    exact h (this ▸ hq)
  have key : ∀ F G : Y ≃ₜ Y, (∀ q ∉ K, F q = q) → (∀ q ∈ K, F q ∈ K) → (∀ q, G (F q) = q) →
      ∀ z, conjFun e G (conjFun e F z) = z := fun F G h1 h2 h3 z => by
    by_cases hz : z ∈ e.source
    · have ht : F (e z) ∈ e.target := by
        by_cases h : e z ∈ K
        · exact hKt (h2 _ h)
        · rw [h1 _ h]; exact e.map_source hz
      rw [conjFun_of_mem hz, conjFun_of_mem (e.map_target ht), e.right_inv ht, h3, e.left_inv hz]
    · rw [conjFun_of_notMem hz, conjFun_of_notMem hz]
  { toFun := conjFun e F
    invFun := conjFun e F.symm
    left_inv := key F F.symm hid hm F.symm_apply_apply
    right_inv := key F.symm F hid' hm' F.apply_symm_apply
    continuous_toFun := (continuous_conjFun (R := Unit) (F := fun _ => F)
      (F.continuous.comp continuous_snd) hK hKt (fun _ => hid) fun _ => hm).comp
        ((continuous_const (y := ())).prodMk continuous_id)
    continuous_invFun := (continuous_conjFun (R := Unit) (F := fun _ => F.symm)
      (F.symm.continuous.comp continuous_snd) hK hKt (fun _ => hid') fun _ => hm').comp
        ((continuous_const (y := ())).prodMk continuous_id) }

theorem conjHomeo_apply [T2Space M] (e : OpenPartialHomeomorph M Y) (F : Y ≃ₜ Y) {K : Set Y}
    (hK : IsCompact K) (hKt : K ⊆ e.target) (hid : ∀ q ∉ K, F q = q) (z : M) :
    conjHomeo e F hK hKt hid z = conjFun e F z := rfl

end Push

/-! ## 7. The slope of the pushed graph -/

section Slope

open AdSCover SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ} {w₀ : 𝔼}

/-- The base cut-off `σ(2 − ν²/η²)`, `σ` mathlib's smooth transition: `1` for `ν ≤ η`, `0` for
`ν² ≥ 2η²`. -/
def baseBump (ν : X → ℝ) (η : ℝ) (y : X) : ℝ := Real.smoothTransition (2 - ν y ^ 2 / η ^ 2)

omit [MetricSpace X] in
theorem baseBump_eq_one {η : ℝ} (hη : 0 < η) {y : X} (h : ν y ^ 2 ≤ η ^ 2) : baseBump ν η y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ν y ^ 2 / η ^ 2 ≤ 1 := (div_le_one (by positivity)).2 h
  linarith

omit [MetricSpace X] in
theorem baseBump_eq_zero {η : ℝ} (hη : 0 < η) {y : X} (h : 2 * η ^ 2 ≤ ν y ^ 2) :
    baseBump ν η y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ ν y ^ 2 / η ^ 2 := (le_div_iff₀ (by positivity)).2 h
  linarith

/-- **`g` has slope `< 1` at `y`** in the static chart `e`: near `y` it is, in a sector chart, a `C¹`
function of slope `< 1` of the gnomonic coordinate. -/
def HasSlopeLT (A : SingularKStructure (-1) M) (e : OpenPartialHomeomorph M (ℝ × X)) (ν : X → ℝ)
    (w₀ : 𝔼) (g : X → ℝ) (y : X) : Prop :=
  ∃ Γ U i, IsSector A e ν w₀ Γ U i ∧ y ∈ U ∧ ∃ (u : 𝔼 → ℝ) (N : Set 𝔼), IsOpen N ∧
    (∀ w ∈ N, ContDiffAt ℝ 1 u w ∧ SlopeLT w (fderiv ℝ u w)) ∧
    ∀ y' ∈ U, (i y').coord ∈ N ∧ g y' = u (i y').coord

/-- **A graph of slope `< 1` near `z`**: a strict graph at `z`, and `C¹` space-like on an open
neighbourhood of `z` free of singular points. -/
theorem HasSlopeLT.isGraphAt {S : Set M} {g : X → ℝ} {z : M} {W : Set (ℝ × X)}
    (h : HasSlopeLT A e ν w₀ g (e z).2) (hz : z ∈ e.source) (hW : IsOpen W) (hWt : W ⊆ e.target)
    (hzW : e z ∈ W) (hS : ∀ p ∈ W, e.symm p ∈ S ↔ p.1 = g p.2) :
    (∃ f ρ, IsGraphAt e S z f ρ) ∧ ∃ O : Set M, IsOpen O ∧ z ∈ O ∧ O ⊆ A.singᶜ ∧
      A.IsSpacelikeC1 (S ∩ O) := by
  obtain ⟨Γ, U, i, hsec, hzU, u, N, hN, hu, hg⟩ := h
  set P := W ∩ Prod.snd ⁻¹' U with hPdef
  have hP : IsOpen P := hW.inter (hsec.isOpen.preimage continuous_snd)
  have hPS : ∀ p ∈ P, p.2 ∈ U ∧ (i p.2).coord ∈ N ∧ (e.symm p ∈ S ↔ p.1 = u (i p.2).coord) :=
    fun p hp => ⟨hp.2, (hg _ hp.2).1, by rw [hS p hp.1, (hg _ hp.2).2]⟩
  obtain ⟨h1, h2⟩ := hu _ (hg _ hzU).1
  refine ⟨⟨_, isGraphAt_of_sector hsec h1 h2 hP ⟨hzW, hzU⟩ (fun p hp => hWt hp.1) hzU
    fun p hp => (hPS p hp).2.2⟩, e.source ∩ e ⁻¹' P, e.isOpen_inter_preimage hP, ⟨hz, hzW, hzU⟩,
    fun w hw => hsec.notMem_sing hw.1 hw.2.2, isSpacelikeC1_of_sector_graph hsec hN hu hP hPS⟩

/-- **The slope of the pushed graph.** Let `S` be the graph of `f` on an open `W`, and
`e⁻¹(f(y), y)` a regular point of `S`. If `ν y < η`, then `f + rβ` has slope `< 1` at `y` for every
`r` (`β = 1` there); in general it has slope `< 1` at `y'` for all `(r, y')` near `(0, y)`. -/
theorem hasSlopeLT_push {S : Set M} (hS : A.IsSpacelikeC1 (S ∩ A.singᶜ)) {f : X → ℝ}
    {W : Set (ℝ × X)} (hW : IsOpen W) (hWt : W ⊆ e.target)
    (hSW : ∀ p ∈ W, e.symm p ∈ S ↔ p.1 = f p.2) {y : X} (hy : (f y, y) ∈ W) (hf : ContinuousAt f y)
    (hsec : ∃ Γ U i, IsSector A e ν w₀ Γ U i ∧ y ∈ U) {η : ℝ} (hη : 0 < η) :
    (ν y ^ 2 < η ^ 2 → ∀ r : ℝ, HasSlopeLT A e ν w₀ (fun x => f x + r * baseBump ν η x) y) ∧
      ∀ᶠ q : ℝ × X in 𝓝 (0, y),
        HasSlopeLT A e ν w₀ (fun x => f x + q.1 * baseBump ν η x) q.2 := by
  obtain ⟨Γ, U, i, hsec, hyU⟩ := hsec
  set z := e.symm (f y, y) with hz
  have hzs : z ∈ e.source := e.map_target (hWt hy)
  have hez : e z = (f y, y) := e.right_inv (hWt hy)
  obtain ⟨u, N, P, hN, hu, hP, hzP, -, hPS⟩ := exists_sector_graph hsec hS hzs
    (by rw [hez]; exact hyU) ((hSW _ hy).2 rfl)
  rw [hez] at hzP
  -- a neighbourhood of `y` over which `f = u ∘ i`
  have hc : ContinuousAt (fun x => ((f x, x) : ℝ × X)) y := hf.prodMk continuousAt_id
  obtain ⟨U₁, hU₁, hU₁o, hyU₁⟩ :=
    _root_.mem_nhds_iff.1 (hc (inter_mem (hP.mem_nhds hzP) (hW.mem_nhds hy)))
  set U' := U ∩ U₁ with hU'
  have hU'o : IsOpen U' := hsec.isOpen.inter hU₁o
  have hyU' : y ∈ U' := ⟨hyU, hyU₁⟩
  have hsec' := hsec.mono hU'o inter_subset_left
  have hfu : ∀ x ∈ U', (i x).coord ∈ N ∧ f x = u (i x).coord := fun x hx => by
    obtain ⟨h1, h2⟩ := hU₁ hx.2
    obtain ⟨-, h3, h4⟩ := hPS _ h1
    exact ⟨h3, h4.1 ((hSW _ h2).2 rfl)⟩
  -- the cut-off in the gnomonic coordinate
  set b : 𝔼 → ℝ := fun w => Real.smoothTransition (2 - ‖w - w₀‖ ^ 2 / η ^ 2) with hb
  have hbC : ContDiff ℝ 1 b := by
    have h1 : ContDiff ℝ 1 fun w : 𝔼 => ‖w - w₀‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (h1.div_const _))
  have hbi : ∀ x ∈ U', baseBump ν η x = b (i x).coord := fun x hx => by
    rw [baseBump, hb]; simp only [hsec'.norm_eq x hx]
  set ℓ : ℝ → 𝔼 → (𝔼 →L[ℝ] ℝ) := fun r w => fderiv ℝ u w + r • fderiv ℝ b w with hℓ
  have hd : ∀ r, ∀ w ∈ N, ContDiffAt ℝ 1 (fun w => u w + r * b w) w ∧
      fderiv ℝ (fun w => u w + r * b w) w = ℓ r w := fun r w hw => by
    have h1 := (hu w hw).1
    have h2 : ContDiffAt ℝ 1 (fun w => r * b w) w := contDiffAt_const.mul hbC.contDiffAt
    refine ⟨h1.add h2, ?_⟩
    have h3 := (h1.differentiableAt one_ne_zero).hasFDerivAt
    have h4 := (hbC.contDiffAt.differentiableAt (x := w) one_ne_zero).hasFDerivAt.const_mul r
    exact (h3.add h4).fderiv
  have hℓc : ∀ q : ℝ × 𝔼, q.2 ∈ N → ContinuousAt (fun q : ℝ × 𝔼 => (q.2, ℓ q.1 q.2)) q := by
    intro q hq
    have h1 : ContinuousAt (fun q : ℝ × 𝔼 => fderiv ℝ u q.2) q :=
      ContinuousAt.comp (f := Prod.snd) ((hu _ hq).1.continuousAt_fderiv one_ne_zero)
        continuousAt_snd
    have h2 : ContinuousAt (fun q : ℝ × 𝔼 => fderiv ℝ b q.2) q :=
      ((hbC.continuous_fderiv one_ne_zero).comp continuous_snd).continuousAt
    exact continuousAt_snd.prodMk (h1.add (continuousAt_fst.smul h2))
  -- it is enough to check the slope at one point
  have key : ∀ (r : ℝ), ∀ x ∈ U', SlopeLT (i x).coord (ℓ r (i x).coord) →
      HasSlopeLT A e ν w₀ (fun x => f x + r * baseBump ν η x) x := by
    intro r x hx hs
    set N' := N ∩ (fun w => (w, ℓ r w)) ⁻¹' {p : 𝔼 × (𝔼 →L[ℝ] ℝ) | SlopeLT p.1 p.2} with hN'
    have hcr : ContinuousOn (fun w => (w, ℓ r w)) N := fun w hw =>
      (ContinuousAt.comp (f := fun w : 𝔼 => (r, w)) (g := fun q : ℝ × 𝔼 => (q.2, ℓ q.1 q.2))
        (hℓc (r, w) hw) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hN'o : IsOpen N' := hcr.isOpen_inter_preimage hN isOpen_slopeLT
    have hUr : IsOpen (U' ∩ (fun x => (i x).coord) ⁻¹' N') :=
      hsec'.continuousOn.isOpen_inter_preimage hU'o hN'o
    refine ⟨Γ, _, i, hsec'.mono hUr inter_subset_left, ⟨hx, (hfu x hx).1, hs⟩,
      fun w => u w + r * b w, N', hN'o, fun w hw => ?_, fun x' hx' => ⟨hx'.2, ?_⟩⟩
    · obtain ⟨h1, h2⟩ := hd r w hw.1
      exact ⟨h1, by rw [h2]; exact hw.2⟩
    · simp only [(hfu x' hx'.1).2, hbi x' hx'.1]
  have hyN := (hfu y hyU').1
  refine ⟨fun hνy r => key r y hyU' ?_, ?_⟩
  · -- `b = 1` near the coordinate of `y`
    have h1 : fderiv ℝ b (i y).coord = 0 := by
      have hev : b =ᶠ[𝓝 (i y).coord] fun _ => 1 := by
        have ho : IsOpen {w : 𝔼 | ‖w - w₀‖ ^ 2 < η ^ 2} :=
          isOpen_lt ((continuous_id.sub continuous_const).norm.pow 2) continuous_const
        have hm : (i y).coord ∈ {w : 𝔼 | ‖w - w₀‖ ^ 2 < η ^ 2} := by
          show ‖(i y).coord - w₀‖ ^ 2 < η ^ 2
          rw [hsec.norm_eq y hyU]; exact hνy
        filter_upwards [ho.mem_nhds hm] with w hw
        refine Real.smoothTransition.one_of_one_le ?_
        have hw' : ‖w - w₀‖ ^ 2 < η ^ 2 := hw
        have : ‖w - w₀‖ ^ 2 / η ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hw'.le
        linarith
      rw [hev.fderiv_eq]; simp
    simp only [hℓ, h1, smul_zero, add_zero]
    exact (hu _ hyN).2
  · have h0 : SlopeLT (i y).coord (ℓ 0 (i y).coord) := by
      simp only [hℓ, zero_smul, add_zero]; exact (hu _ hyN).2
    have hcy : ContinuousAt (fun q : ℝ × X => (q.1, (i q.2).coord)) (0, y) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (g := fun x => (i x).coord)
        (hsec.continuousOn.continuousAt (hsec.isOpen.mem_nhds hyU)) continuousAt_snd)
    have hcc := ContinuousAt.comp (f := fun q : ℝ × X => (q.1, (i q.2).coord))
      (g := fun q : ℝ × 𝔼 => (q.2, ℓ q.1 q.2)) (hℓc (0, (i y).coord) hyN) hcy
    have hev : ∀ᶠ q : ℝ × X in 𝓝 (0, y), SlopeLT (i q.2).coord (ℓ q.1 (i q.2).coord) :=
      hcc (isOpen_slopeLT.mem_nhds h0)
    have hevU : ∀ᶠ q : ℝ × X in 𝓝 (0, y), q.2 ∈ U' :=
      continuousAt_snd.eventually (hU'o.mem_nhds hyU')
    filter_upwards [hev, hevU] with q h1 h2 using key q.1 q.2 h2 h1

end Slope

/-! ## 8. The push of a space-like surface of record -/

section Main

open AdSCover SingularChartStructure

variable {M : Type*} [TopologicalSpace M]

/-- **A vertical push of `S` at `x`, with support in `O`** (`A` a singular structure at κ = −1,
`e : M → ℝ × X` a chart): homeomorphisms `h r` of `M`, `r ∈ ℝ`, and an amplitude `r₀ > 0`.

* `isCompact`, `subset`, `subset_source`, `eq_self`: `h r` is the identity off the compact `K`, `K ⊆
  O`, `K ⊆ e.source`;
* `zero`, `continuous`, `mem_sing_iff`, `column`: `h 0 = id`, `(r, z) ↦ h r z` is continuous, `h r`
  keeps the singular set and the vertical lines of the chart;
* `isOpen_nhd`, `mem_nhd`, `nhd_subset`, `shift`: on the open `V ∋ x`, `V ⊆ K`, `h r` is
  `(t, y) ↦ (t + r, y)`, `|r| ≤ r₀`;
* `timelike`: for each `z`, either `h r z = z` for all `r`, or `r ↦ h r z` is a future time-like curve
  of record on every segment of `[−r₀, r₀]`;
* `surface`: `h r (S)` is a space-like surface of record, `|r| ≤ r₀`;
* `isOpen_window`, `window_subset`, `mem_window`, `graph`, `strict`, `graph_push`: in the open window
  `W ⊆ e.target`, which contains `e(K)`, `S` is the graph of `f`, `|f(y) − f(y')| < d(y, y')` for `y ≠
  y'`, and `h r (S)` is the graph of `f + rβ`;
* `continuous_bump`, `bump_nonneg`, `bump_le_one`, `bump_eq_one`: `β` is continuous, `0 ≤ β ≤ 1`, and
  `β = 1` over `V`. -/
structure IsSlicePush (A : SingularKStructure (-1) M) (S O : Set M) (x : M) {X : Type} [MetricSpace X]
    (e : OpenPartialHomeomorph M (ℝ × X)) (f β : X → ℝ) (W : Set (ℝ × X)) (K V : Set M) (r₀ : ℝ)
    (h : ℝ → M ≃ₜ M) : Prop where
  isCompact : IsCompact K
  subset : K ⊆ O
  subset_source : K ⊆ e.source
  eq_self : ∀ r, ∀ z ∉ K, h r z = z
  pos : 0 < r₀
  zero : h 0 = Homeomorph.refl M
  continuous : Continuous fun p : ℝ × M => h p.1 p.2
  mem_sing_iff : ∀ r z, h r z ∈ A.sing ↔ z ∈ A.sing
  column : ∀ r, ∀ z ∈ e.source, h r z ∈ e.source ∧ (e (h r z)).2 = (e z).2
  isOpen_nhd : IsOpen V
  mem_nhd : x ∈ V
  nhd_subset : V ⊆ K
  shift : ∀ r, |r| ≤ r₀ → ∀ z ∈ V, (e (h r z)).1 = (e z).1 + r
  timelike : ∀ z, (∀ r, h r z = z) ∨ ∀ r₁ r₂, -r₀ ≤ r₁ → r₁ < r₂ → r₂ ≤ r₀ →
    A.IsCurve (KLt (-1)) fun s => h (r₁ + (r₂ - r₁) * s) z
  surface : ∀ r, |r| ≤ r₀ → A.IsSpacelikeSurface (h r '' S)
  isOpen_window : IsOpen W
  window_subset : W ⊆ e.target
  mem_window : ∀ z ∈ K, e z ∈ W
  graph : ∀ p ∈ W, e.symm p ∈ S ↔ p.1 = f p.2
  strict : ∀ p ∈ W, ∀ q ∈ W, p.2 ≠ q.2 → |f p.2 - f q.2| < dist p.2 q.2
  graph_push : ∀ r, |r| ≤ r₀ → ∀ p ∈ W, e.symm p ∈ h r '' S ↔ p.1 = f p.2 + r * β p.2
  continuous_bump : Continuous β
  bump_nonneg : ∀ y, 0 ≤ β y
  bump_le_one : ∀ y, β y ≤ 1
  bump_eq_one : ∀ z ∈ V, β (e z).2 = 1

variable {A : SingularKStructure (-1) M}

/-- **The push in a static chart where `S` is a strict graph.** -/
theorem exists_isSlicePush_of_graph [T2Space M] (hA : A.IsParticleStructure) {S O : Set M}
    (hS : A.IsSpacelikeSurface S) {x : M} (hO : O ∈ 𝓝 x) {X : Type} [MetricSpace X]
    [Causal.GeodesicSpace X] [LocallyCompactSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
    {ν : X → ℝ} {w₀ : 𝔼} (hxe : x ∈ e.source) (hxS : x ∈ S)
    (hchart : IsStaticChart A e (e x).2 ν w₀) {f : X → ℝ} {ρ : ℝ} (hgr : IsGraphAt e S x f ρ) :
    ∃ β W K V r₀ h, IsSlicePush A S O x e f β W K V r₀ h := by
  obtain ⟨hScl, hSedge, hSac, hSC1⟩ := hS
  obtain ⟨hρ, hρt, hgraph, hstrict⟩ := hgr
  have hCrec := A.adsParticleCausality_toPrecausality hA
  have hiso := hchart.iso _ hCrec
  set a := (e x).2 with ha
  set t₀ := (e x).1 with ht₀
  have hfa : t₀ = f a := (hgraph _ (mem_ball_self hρ)).1 (by rw [e.left_inv hxe]; exact hxS)
  -- the sizes
  have hOe : e.symm ⁻¹' O ∈ 𝓝 (e x) := by
    have := e.continuousAt_symm (e.map_source hxe)
    rw [ContinuousAt, e.left_inv hxe] at this
    exact this hO
  obtain ⟨ρO, hρO, hOb⟩ := Metric.mem_nhds_iff.1 hOe
  obtain ⟨rc, hrc, hcpt⟩ := Metric.exists_isCompact_closedBall a
  set ρ₂ := min (min ρ ρO) rc with hρ₂
  have hρ₂0 : 0 < ρ₂ := lt_min (lt_min hρ hρO) hrc
  have hρ₂a : ρ₂ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₂b : ρ₂ ≤ ρO := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₂c : ρ₂ ≤ rc := min_le_right _ _
  set c := ρ₂ / 3 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨η₀, hη₀, hsmall⟩ := hchart.small c hc0
  set η := η₀ / 2 with hη
  have hη0 : 0 < η := by positivity
  have hν2 : ∀ y, ν y < 2 * η → dist y a < c := fun y hy => hsmall y (by rw [hη] at hy; linarith)
  have hsq : ∀ y, ν y ^ 2 ≤ 2 * η ^ 2 → ν y < 2 * η := fun y hy => by
    have := hchart.rad_nonneg y
    nlinarith
  have hfc : ∀ y, ν y < 2 * η → |f y - t₀| ≤ c := by
    intro y hy
    have hd := hν2 y hy
    by_cases h : y = a
    · rw [h, hfa, sub_self, abs_zero]; exact hc0.le
    · rw [hfa]
      exact ((hstrict y (mem_ball.2 (by linarith)) a (mem_ball_self hρ) h).trans hd).le
  -- the window, the compact set, the bump
  set W : Set (ℝ × X) := {p | |p.1 - t₀| < 3 * c ∧ ν p.2 < 2 * η} with hW
  have hWo : IsOpen W := (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (hchart.continuous_rad.comp continuous_snd) continuous_const)
  have hWb : W ⊆ ball (e x) ρ₂ := by
    rintro p ⟨h1, h2⟩
    rw [mem_ball, Prod.dist_eq, Real.dist_eq]
    exact max_lt (by rw [hc] at h1; linarith) ((hν2 _ h2).trans (by linarith))
  have hWt : W ⊆ e.target := hWb.trans ((ball_subset_ball hρ₂a).trans hρt)
  have hWS : ∀ p ∈ W, e.symm p ∈ S ↔ p.1 = f p.2 := fun p hp =>
    hgraph p (ball_subset_ball hρ₂a (hWb hp))
  have hWa : ∀ p ∈ W, p.2 ∈ ball a ρ := fun p hp =>
    mem_ball.2 ((hν2 _ hp.2).trans (by linarith))
  set K₀ : Set (ℝ × X) := {p | |p.1 - t₀| ≤ 2 * c ∧ ν p.2 ^ 2 ≤ 2 * η ^ 2} with hK₀
  have hK₀W : K₀ ⊆ W := fun p hp => ⟨lt_of_le_of_lt hp.1 (by linarith), hsq _ hp.2⟩
  have hK₀t : K₀ ⊆ e.target := hK₀W.trans hWt
  have hK₀c : IsCompact K₀ := by
    refine ((isCompact_Icc (a := t₀ - 2 * c) (b := t₀ + 2 * c)).prod hcpt).of_isClosed_subset
      ((isClosed_le (continuous_fst.sub continuous_const).abs continuous_const).inter
        (isClosed_le ((hchart.continuous_rad.comp continuous_snd).pow 2) continuous_const))
      fun p hp => ⟨?_, ?_⟩
    · have := abs_le.1 hp.1
      exact ⟨by linarith, by linarith⟩
    · exact mem_closedBall.2 ((hν2 _ (hsq _ hp.2)).le.trans (by linarith))
  set β := baseBump ν η with hβdef
  have hβ : Continuous β := by
    rw [hβdef]; unfold baseBump
    exact Real.smoothTransition.continuous.comp
      (continuous_const.sub ((hchart.continuous_rad.pow 2).div_const _))
  have hβ0 : ∀ y, 0 ≤ β y := fun y => Real.smoothTransition.nonneg _
  have hβ1 : ∀ y, β y ≤ 1 := fun y => Real.smoothTransition.le_one _
  have hid : ∀ r, ∀ q ∉ K₀, pushFun t₀ c β r q = q := by
    intro r q hq
    have : timeBump t₀ c q.1 * β q.2 = 0 := by
      by_cases h1 : |q.1 - t₀| ≤ 2 * c
      · have h2 : ¬ ν q.2 ^ 2 ≤ 2 * η ^ 2 := fun h2 => hq ⟨h1, h2⟩
        rw [hβdef, baseBump_eq_zero hη0 (not_le.1 h2).le, mul_zero]
      · rw [timeBump_eq_zero hc0 (not_le.1 h1).le, zero_mul]
    rw [pushFun, this, mul_zero, add_zero]
  set P := pushHomeo t₀ hc0 hβ hβ0 hβ1 with hP
  have hPa : ∀ r q, P r q = pushFun t₀ c β r q := fun _ _ => rfl
  have hPm : ∀ r, ∀ q ∈ K₀, pushFun t₀ c β r q ∈ K₀ := fun r q hq => by
    by_contra h
    have h1 : P r (P r q) = P r q := hid r _ h
    have h2 : pushFun t₀ c β r q = q := (P r).injective h1
    rw [h2] at h
    exact h hq
  set h : ℝ → M ≃ₜ M := fun r => conjHomeo e (P r) hK₀c hK₀t (hid r) with hh
  have hhs : ∀ r, ∀ z ∈ e.source, h r z = e.symm (pushFun t₀ c β r (e z)) := fun r z hz =>
    conjFun_of_mem hz
  have hhn : ∀ r, ∀ z ∉ e.source, h r z = z := fun r z hz => conjFun_of_notMem hz
  have hPt : ∀ r, ∀ q ∈ e.target, pushFun t₀ c β r q ∈ e.target := fun r q hq => by
    by_cases hqK : q ∈ K₀
    · exact hK₀t (hPm r q hqK)
    · rw [hid r q hqK]; exact hq
  have hhe : ∀ r, ∀ z ∈ e.source, h r z ∈ e.source ∧ e (h r z) = pushFun t₀ c β r (e z) :=
    fun r z hz => by
      rw [hhs r z hz]
      exact ⟨e.map_target (hPt r _ (e.map_source hz)), e.right_inv (hPt r _ (e.map_source hz))⟩
  set K := e.symm '' K₀ with hK
  have hKs : K ⊆ e.source := by rintro _ ⟨p, hp, rfl⟩; exact e.map_target (hK₀t hp)
  have hKe : ∀ z ∈ K, e z ∈ K₀ := by
    rintro _ ⟨p, hp, rfl⟩; rw [e.right_inv (hK₀t hp)]; exact hp
  have hKcpt : IsCompact K := hK₀c.image_of_continuousOn (e.continuousOn_symm.mono hK₀t)
  have hself : ∀ r, ∀ z ∉ K, h r z = z := by
    intro r z hz
    by_cases hzs : z ∈ e.source
    · rw [hhs r z hzs, hid r _ fun hq => hz ⟨_, hq, e.left_inv hzs⟩, e.left_inv hzs]
    · exact hhn r z hzs
  have hbump : ∀ p ∈ W, timeBump t₀ c (f p.2) = 1 := fun p hp =>
    timeBump_eq_one hc0 (hfc _ hp.2)
  -- the pushed graph
  have hpush : ∀ r, |r| ≤ c / 2 → ∀ p ∈ W, e.symm p ∈ h r '' S ↔ p.1 = f p.2 + r * β p.2 := by
    intro r hr p hp
    set q := (P r).symm p with hq
    have hPq : pushFun t₀ c β r q = p := (P r).apply_symm_apply p
    have hqW : q ∈ W := by
      by_cases hqK : q ∈ K₀
      · exact hK₀W hqK
      · rw [hid r q hqK] at hPq; rw [hPq]; exact hp
    have hq2 : q.2 = p.2 := by
      have := congrArg Prod.snd hPq; exact this
    have hhq : h r (e.symm q) = e.symm p := by
      rw [hhs r _ (e.map_target (hWt hqW)), e.right_inv (hWt hqW), hPq]
    have hval : pushFun t₀ c β r (f p.2, p.2) = (f p.2 + r * β p.2, p.2) := by
      simp only [pushFun, hbump p hp, one_mul, clampAmp_eq hr]
    rw [← hhq, (h r).injective.mem_set_image, hWS q hqW, hq2]
    constructor
    · intro h1
      have h2 : q = (f p.2, p.2) := Prod.ext h1 hq2
      rw [h2, hval] at hPq
      exact (congrArg Prod.fst hPq).symm
    · intro h1
      have h2 : P r q = P r (f p.2, p.2) := by
        rw [hPa, hPa, hPq, hval]; exact Prod.ext h1 rfl
      exact congrArg Prod.fst ((P r).injective h2)
  -- the slope, uniformly
  have hfW : ∀ y, ν y < 2 * η → (f y, y) ∈ W := fun y hy =>
    ⟨lt_of_le_of_lt (hfc y hy) (by linarith), hy⟩
  have hfcont : ∀ y, ν y < 2 * η → ContinuousAt f y := by
    intro y hy
    have hl : LipschitzOnWith 1 f (ball a ρ) := LipschitzOnWith.mk_one fun y hy y' hy' => by
      by_cases h : y = y'
      · subst h; simp
      · rw [Real.dist_eq]; exact (hstrict y hy y' hy' h).le
    exact hl.continuousOn.continuousAt (isOpen_ball.mem_nhds (hWa _ (hfW y hy)))
  have hslope : ∀ y, ν y < 2 * η → (∃ z ∈ e.source, (e z).2 = y ∧ z ∉ A.sing) →
      (ν y ^ 2 < η ^ 2 → ∀ r : ℝ, HasSlopeLT A e ν w₀ (fun x => f x + r * β x) y) ∧
        ∀ᶠ q : ℝ × X in 𝓝 (0, y), HasSlopeLT A e ν w₀ (fun x => f x + q.1 * β x) q.2 := by
    rintro y hy ⟨z, hz, rfl, hzs⟩
    exact hasSlopeLT_push hSC1 hWo hWt hWS (hfW _ hy) (hfcont _ hy) (hchart.sector z hz hzs) hη0
  set Kc : Set X := {y | η ^ 2 ≤ ν y ^ 2 ∧ ν y ^ 2 ≤ 2 * η ^ 2} with hKc
  have hKcc : IsCompact Kc := hcpt.of_isClosed_subset
    ((isClosed_le continuous_const (hchart.continuous_rad.pow 2)).inter
      (isClosed_le (hchart.continuous_rad.pow 2) continuous_const))
    fun y hy => mem_closedBall.2 ((hν2 _ (hsq _ hy.2)).le.trans (by linarith))
  have hunif : ∀ᶠ r : ℝ in 𝓝 0, ∀ y ∈ Kc, HasSlopeLT A e ν w₀ (fun x => f x + r * β x) y := by
    refine hKcc.eventually_forall_of_forall_eventually fun y hy => ?_
    have hy2 := hsq _ hy.2
    refine (hslope y hy2 ⟨e.symm (f y, y), e.map_target (hWt (hfW y hy2)), ?_, fun hs => ?_⟩).2
    · rw [e.right_inv (hWt (hfW y hy2))]
    · have h1 := hchart.snd_eq _ (e.map_target (hWt (hfW y hy2))) hs
      rw [e.right_inv (hWt (hfW y hy2))] at h1
      have h2 := hy.1
      rw [show y = a from h1, hchart.rad_centre] at h2
      nlinarith [sq_pos_of_pos hη0]
  obtain ⟨r₁, hr₁, hr₁b⟩ := Metric.eventually_nhds_iff.1 hunif
  set r₀ := min (c / 2) (r₁ / 2) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (by linarith) (by linarith)
  have hr₀c : r₀ ≤ c / 2 := min_le_left _ _
  have hgood : ∀ r, |r| ≤ r₀ → ∀ y ∈ Kc, HasSlopeLT A e ν w₀ (fun x => f x + r * β x) y := by
    intro r hr
    refine hr₁b ?_
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hr.trans (min_le_right _ _)) (by linarith)
  -- the neighbourhood of `x` where the push is a translation
  set V : Set M := e.source ∩ e ⁻¹' {p | |p.1 - t₀| < c ∧ ν p.2 ^ 2 < η ^ 2} with hV
  have hVo : IsOpen V := e.isOpen_inter_preimage
    ((isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt ((hchart.continuous_rad.comp continuous_snd).pow 2) continuous_const))
  have hβV : ∀ y, ν y ^ 2 < η ^ 2 → β y = 1 := fun y hy => baseBump_eq_one hη0 hy.le
  have hνa : ν a ^ 2 < η ^ 2 := by rw [hchart.rad_centre]; nlinarith [sq_pos_of_pos hη0]
  refine ⟨β, W, K, V, r₀, h, ⟨hKcpt, ?_, hKs, hself, hr₀0, ?_, ?_, ?_, ?_, hVo,
    ⟨hxe, by show |(e x).1 - t₀| < c; rw [← ht₀, sub_self, abs_zero]; exact hc0, hνa⟩, ?_, ?_, ?_, ?_,
    hWo, hWt, fun z hz => hK₀W (hKe z hz), hWS, ?_, fun r hr => hpush r (hr.trans hr₀c), hβ, hβ0, hβ1,
    fun z hz => hβV _ hz.2.2⟩⟩
  · -- `K ⊆ O`
    rintro _ ⟨p, hp, rfl⟩
    exact hOb (ball_subset_ball hρ₂b (hWb (hK₀W hp)))
  · -- `h 0 = id`
    ext z
    by_cases hz : z ∈ e.source
    · have : pushFun t₀ c β 0 (e z) = e z := by
        rw [pushFun, clampAmp_eq (by rw [abs_zero]; linarith), zero_mul, add_zero]
      rw [hhs 0 z hz, this, e.left_inv hz]; rfl
    · rw [hhn 0 z hz]; rfl
  · exact continuous_conjFun (continuous_pushFun t₀ c hβ) hK₀c hK₀t hid hPm
  · -- the singular set
    intro r z
    by_cases hz : z ∈ e.source
    · obtain ⟨h1, h2⟩ := hhe r z hz
      have h3 : (e (h r z)).2 = (e z).2 := by rw [h2]; rfl
      exact ⟨hchart.mem_sing _ h1 _ hz h3, hchart.mem_sing _ hz _ h1 h3.symm⟩
    · rw [hhn r z hz]
  · intro r z hz
    obtain ⟨h1, h2⟩ := hhe r z hz
    exact ⟨h1, by rw [h2]; rfl⟩
  · -- `V ⊆ K`
    rintro z ⟨hz, h1, h2⟩
    refine ⟨e z, ⟨?_, ?_⟩, e.left_inv hz⟩
    · have h1' : |(e z).1 - t₀| < c := h1
      linarith
    · have h2' : ν (e z).2 ^ 2 < η ^ 2 := h2
      nlinarith [sq_nonneg η]
  · -- the translation
    rintro r hr z ⟨hz, h1, h2⟩
    have h1' : |(e z).1 - t₀| < c := h1
    rw [(hhe r z hz).2, pushFun, timeBump_eq_one hc0 h1'.le, hβV _ h2,
      clampAmp_eq (hr.trans hr₀c), mul_one, mul_one]
  · -- time-like or constant
    intro z
    by_cases hz : z ∈ e.source
    swap
    · exact Or.inl fun r => hhn r z hz
    set m := timeBump t₀ c (e z).1 * β (e z).2 with hm
    have hm0 : 0 ≤ m := mul_nonneg (timeBump_nonneg _ _ _) (hβ0 _)
    rcases hm0.eq_or_lt with hm1 | hm1
    · refine Or.inl fun r => ?_
      rw [hhs r z hz, pushFun, ← hm, ← hm1, mul_zero, add_zero, e.left_inv hz]
    · refine Or.inr fun r₁ r₂ h₁ h₁₂ h₂ => ?_
      have hzK : e z ∈ K₀ := by
        by_contra hn
        have h1 := congrArg Prod.fst (hid (c / 2) _ hn)
        rw [pushFun, clampAmp_eq (by rw [abs_of_pos (by linarith)])] at h1
        simp only [← hm] at h1
        nlinarith
      have hrng : ∀ r, -r₀ ≤ r → r ≤ r₀ → pushFun t₀ c β r (e z) = ((e z).1 + r * m, (e z).2) :=
        fun r ha hb => by rw [pushFun, clampAmp_eq ((abs_le.2 ⟨ha, hb⟩).trans hr₀c)]
      have hlt : (e z).1 + r₁ * m < (e z).1 + r₂ * m := by nlinarith
      have hcv := hchart.vert (e z).2 _ _ hlt fun τ hτ => by
        have k1 := hPm r₁ _ hzK
        have k2 := hPm r₂ _ hzK
        rw [hrng r₁ h₁ (by linarith)] at k1
        rw [hrng r₂ (by linarith) h₂] at k2
        refine hK₀t ⟨?_, k1.2⟩
        have l1 := abs_le.1 k1.1
        have l2 := abs_le.1 k2.1
        simp only at l1 l2
        exact abs_le.2 ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩
      refine isCurve_congr_Icc hcv fun s hs => ?_
      have ha : -r₀ ≤ r₁ + (r₂ - r₁) * s := by nlinarith [hs.1]
      have hb : r₁ + (r₂ - r₁) * s ≤ r₀ := by nlinarith [hs.2]
      rw [hhs _ z hz, hrng _ ha hb]
      congr 2; ring
  · -- the pushed surface
    intro r hr
    have hgrr := hpush r (hr.trans hr₀c)
    set S' := h r '' S with hS'
    have hKo : IsOpen Kᶜ := hKcpt.isClosed.isOpen_compl
    have hoff : ∀ z ∉ K, z ∈ S' ↔ z ∈ S := by
      intro z hz
      constructor
      · rintro ⟨s, hs, hsz⟩
        have : h r s = h r z := by rw [hsz, hself r z hz]
        rwa [← (h r).injective this]
      · exact fun hs => ⟨z, hs, hself r z hz⟩
    -- the three local clauses at each point
    have hloc : ∀ z ∈ S', ((∃ U ∈ 𝓝 z, IsAchronalFor (A.IsCurve (KLe (-1))) U (U ∩ S')) ∧
        ∃ U ∈ 𝓝 z, IsEdgeCond (A.IsCurve (KLt (-1))) (A.IsCurve (KLe (-1))) S' U z) ∧
        (z ∉ A.sing → ∃ Q : Set M, IsOpen Q ∧ z ∈ Q ∧ ∃ T : Set M, A.IsSpacelikeC1 T ∧
          (S' ∩ A.singᶜ) ∩ Q ⊆ T ∧ T ∩ Q ⊆ S' ∩ A.singᶜ) := by
      intro z hzS'
      by_cases hzK : z ∈ K
      · have hzs := hKs hzK
        have hzK₀ := hKe z hzK
        have hzW := hK₀W hzK₀
        by_cases hsg : z ∈ A.sing
        · -- on the line: a translated graph
          have hza : (e z).2 = a := hchart.snd_eq z hzs hsg
          refine ⟨?_, fun hn => absurd hsg hn⟩
          have hW'o : IsOpen (W ∩ {p | ν p.2 ^ 2 < η ^ 2}) := hWo.inter
            (isOpen_lt ((hchart.continuous_rad.comp continuous_snd).pow 2) continuous_const)
          have hzW' : e z ∈ W ∩ {p | ν p.2 ^ 2 < η ^ 2} := ⟨hzW, by
            show ν (e z).2 ^ 2 < η ^ 2
            rw [hza]; exact hνa⟩
          obtain ⟨ρ', hρ', hb'⟩ := Metric.isOpen_iff.1 hW'o _ hzW'
          have hcol : ∀ y ∈ ball (e z).2 ρ', y ∈ ball a ρ := fun y hy => by
            have : ((e z).1, y) ∈ ball (e z) ρ' := by
              rw [mem_ball, Prod.dist_eq, dist_self]
              exact max_lt hρ' (mem_ball.1 hy)
            exact hWa _ (hb' this).1
          refine acausal_edge_of_graph hCrec hiso hzs hzS' (f := fun y => f y + r) hρ'
            (fun p hp => ?_) fun y hy y' hy' hne => ?_
          · obtain ⟨h1, h2⟩ := hb' hp
            rw [hgrr p h1, hβV _ h2, mul_one]
          · rw [add_sub_add_right_eq_sub]
            exact hstrict y (hcol y hy) y' (hcol y' hy') hne
        · have hgoodz : HasSlopeLT A e ν w₀ (fun x => f x + r * β x) (e z).2 := by
            by_cases h1 : ν (e z).2 ^ 2 < η ^ 2
            · exact (hslope _ (hsq _ hzK₀.2) ⟨z, hzs, rfl, hsg⟩).1 h1 r
            · exact hgood r hr _ ⟨not_lt.1 h1, hzK₀.2⟩
          obtain ⟨⟨g, ρ', hρ', -, hg1, hg2⟩, Q, hQ, hzQ, hQs, hQC⟩ :=
            hgoodz.isGraphAt hzs hWo hWt hzW hgrr
          exact ⟨acausal_edge_of_graph hCrec hiso hzs hzS' hρ' hg1 hg2, fun _ =>
            ⟨Q, hQ, hzQ, _, hQC, fun w hw => ⟨hw.1.1, hw.2⟩, fun w hw => ⟨hw.1.1, hQs hw.2⟩⟩⟩
      · have hzS : z ∈ S := (hoff z hzK).1 hzS'
        have hKn : Kᶜ ∈ 𝓝 z := hKo.mem_nhds hzK
        obtain ⟨U, hU, hUa⟩ := hSac z hzS
        obtain ⟨U', hU', hUe⟩ := hSedge.2 z hzS
        refine ⟨⟨⟨U ∩ Kᶜ, inter_mem hU hKn, ?_⟩, ⟨U' ∩ Kᶜ, inter_mem hU' hKn, ?_⟩⟩, fun _ =>
          ⟨Kᶜ, hKo, hzK, _, hSC1, fun w hw => ⟨(hoff w hw.2).1 hw.1.1, hw.1.2⟩,
            fun w hw => ⟨(hoff w hw.2).2 hw.1.1, hw.1.2⟩⟩⟩
        · exact (hUa.mono_open inter_subset_left).mono_set fun w hw =>
            ⟨hw.1.1, (hoff w hw.1.2).1 hw.2⟩
        · intro γ hγ hγU h0 h1
          obtain ⟨s, hs, hsS⟩ := (hUe.mono inter_subset_left) γ hγ hγU h0 h1
          exact ⟨s, hs, (hoff _ (hγU s hs).2).2 hsS⟩
    have hac : A.IsLocallyAcausal S' := fun z hz => (hloc z hz).1.1
    exact ⟨(h r).isClosed_image.2 hScl, ⟨hac.isLocallyAchronal, fun z hz => (hloc z hz).1.2⟩, hac,
      IsSpacelikeC1.of_local fun z hz => (hloc z hz.1).2 hz.2⟩
  · -- `f` is strict on the window
    exact fun p hp q hq hne => hstrict _ (hWa p hp) _ (hWa q hq) hne

end Main

section Statement

open AdSCover SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **A space-like surface of record is a strict graph in a static chart, at every point.** For `A` a
particle structure at κ = −1, `S` a space-like surface of record and `x ∈ S`: a static chart `e` at
`x`, whose vertical line through `x` is the singular set in the source if `x` is singular, small
balls about `(e x).2` being discs, and a ball about `e x` on which `S = {t = f(y)}` with
`|f(y) − f(y')| < d(y, y')` for `y ≠ y'`. -/
theorem exists_isGraphAt (hA : A.IsParticleStructure) {S : Set M} (hS : A.IsSpacelikeSurface S)
    {x : M} (hxS : x ∈ S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
      (e : OpenPartialHomeomorph M (ℝ × X)) (ν : X → ℝ) (w₀ : 𝔼) (f : X → ℝ) (ρ : ℝ),
      x ∈ e.source ∧ IsStaticChart A e (e x).2 ν w₀ ∧ IsGraphAt e S x f ρ ∧
      (x ∈ A.sing → ∀ y ∈ e.source, (e y).2 = (e x).2 ↔ y ∈ A.sing) ∧
      ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball (e x).2 R ≃ₜ ℂ) := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨α, hα, e, hxe, hex, hchart, hsing, hconv⟩ := exists_isStaticChart_singular hA hx
    obtain ⟨f, ρ, hgr⟩ := exists_isGraphAt_singular hS hxS hxe hex hchart hsing hconv
    have ha : (e x).2 = SphHemiCone.apex := by rw [hex]
    refine ⟨SphHemiCone α, inferInstance, inferInstance, SphHemiCone.locallyCompactSpace, e, _, 0, f,
      ρ, hxe, by rw [ha]; exact hchart, hgr, fun _ y hy => by rw [ha]; exact hsing y hy,
      1, one_pos, fun R hR _ => by rw [ha]; exact ⟨SphHemiCone.ballApexHomeoComplex hR⟩⟩
  · obtain ⟨e, ν, w₀, hxe, hchart, -⟩ := exists_isStaticChart_regular hx
    obtain ⟨Γ, U, i, hsec, hU⟩ := hchart.sector x hxe hx
    obtain ⟨u, N, P, -, hu, hP, hzP, hPt, hPS⟩ := exists_sector_graph hsec hS.2.2.2 hxe hU hxS
    obtain ⟨h1, h2⟩ := hu _ (hPS _ hzP).2.1
    obtain ⟨ρ, hgr⟩ := isGraphAt_of_sector hsec h1 h2 hP hzP hPt hU fun p hp => (hPS p hp).2.2
    exact ⟨AdSHemi 2, inferInstance, inferInstance, inferInstance, e, ν, w₀, _, ρ, hxe, hchart, hgr,
      fun h => absurd h hx, AdSHemi.exists_ball_homeomorph_complex _⟩

/-- **The vertical push of a space-like surface of record** (N68 § 4, one push). Let `M` be Hausdorff,
`A` a particle structure at κ = −1, `S` a space-like surface of record, `x ∈ S` and `O` a
neighbourhood of `x`. There are a static chart `e` at `x` (a `Causal.ChartIso` from every Causality
of record onto `staticCausality X`; if `x` is singular the singular points of its source are those of
the vertical line through `x`; small balls about `(e x).2` are discs) and a vertical push of `S` at `x`
with support in `O` (`IsSlicePush`): homeomorphisms `h r` of `M`, continuous in `r`, `h 0 = id`, the
identity off a compact `K ⊆ O`, keeping the singular set, with `r ↦ h r z` constant or a future
time-like curve of record, a vertical translation by `r` on a neighbourhood of `x`, such that
`h r (S)` is a space-like surface of record for `|r| ≤ r₀`, the graph of `f + rβ` where `S` is that
of `f`. -/
theorem exists_isSlicePush [T2Space M] (hA : A.IsParticleStructure) {S : Set M}
    (hS : A.IsSpacelikeSurface S) {x : M} (hxS : x ∈ S) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
      (e : OpenPartialHomeomorph M (ℝ × X)) (f β : X → ℝ) (W : Set (ℝ × X)) (K V : Set M) (r₀ : ℝ)
      (h : ℝ → M ≃ₜ M), IsSlicePush A S O x e f β W K V r₀ h ∧
      (∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
        Causal.ChartIso C (Causal.staticCausality X) e) ∧
      (x ∈ A.sing → ∀ y ∈ e.source, (e y).2 = (e x).2 ↔ y ∈ A.sing) ∧
      ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball (e x).2 R ≃ₜ ℂ) := by
  obtain ⟨X, _, _, _, e, ν, w₀, f, ρ, hxe, hchart, hgr, hsing, hdisc⟩ := exists_isGraphAt hA hS hxS
  obtain ⟨β, W, K, V, r₀, h, hp⟩ := exists_isSlicePush_of_graph hA hS hO hxe hxS hchart hgr
  exact ⟨X, inferInstance, inferInstance, inferInstance, e, f, β, W, K, V, r₀, h, hp, hchart.iso,
    hsing, hdisc⟩

namespace IsSlicePush

variable {S O : Set M} {x : M} {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
  {f β : X → ℝ} {W : Set (ℝ × X)} {K V : Set M} {r₀ : ℝ} {h : ℝ → M ≃ₜ M}

/-- **The push goes to the future**: for `−r₀ ≤ r₁ < r₂ ≤ r₀`, `h r₁ z = h r₂ z` or `h r₁ z ≪ h r₂ z`
for every Causality of record. -/
theorem eq_or_lt (H : IsSlicePush A S O x e f β W K V r₀ h) {C : Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) {r₁ r₂ : ℝ} (h₁ : -r₀ ≤ r₁) (h₁₂ : r₁ < r₂)
    (h₂ : r₂ ≤ r₀) (z : M) : h r₁ z = h r₂ z ∨ C.lt ⊤ (h r₁ z) (h r₂ z) := by
  rcases H.timelike z with hz | hz
  · exact Or.inl ((hz r₁).trans (hz r₂).symm)
  · refine Or.inr ((lt_iff_of_toPrecausality hC _ _ _).2 (Relation.TransGen.single
      ⟨_, hz r₁ r₂ h₁ h₁₂ h₂, fun _ _ => trivial, ?_, ?_⟩))
    · simp only [mul_zero, add_zero]
    · simp only [mul_one, add_sub_cancel]

/-- **On `V` the push moves every point**, strictly to the future as `r` increases. -/
theorem lt_of_mem (H : IsSlicePush A S O x e f β W K V r₀ h) {C : Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) {r₁ r₂ : ℝ} (h₁ : -r₀ ≤ r₁) (h₁₂ : r₁ < r₂)
    (h₂ : r₂ ≤ r₀) {z : M} (hz : z ∈ V) : h r₁ z ≠ h r₂ z ∧ C.lt ⊤ (h r₁ z) (h r₂ z) := by
  have hne : h r₁ z ≠ h r₂ z := fun he => by
    have e1 := H.shift r₁ (abs_le.2 ⟨h₁, by linarith⟩) z hz
    have e2 := H.shift r₂ (abs_le.2 ⟨by linarith, h₂⟩) z hz
    rw [he, e2] at e1
    linarith
  exact ⟨hne, (H.eq_or_lt hC h₁ h₁₂ h₂ z).resolve_left hne⟩

/-- **Near `x` the pushed surfaces are the vertical translates of `S`**: near `e x`, `S` is the graph of
`f` and `h r (S)` that of `f + r`, for all `|r| ≤ r₀` at once. -/
theorem eventually_graph (H : IsSlicePush A S O x e f β W K V r₀ h) :
    ∀ᶠ p in 𝓝 (e x), (e.symm p ∈ S ↔ p.1 = f p.2) ∧
      ∀ r, |r| ≤ r₀ → (e.symm p ∈ h r '' S ↔ p.1 = f p.2 + r) := by
  have hxe := H.subset_source (H.nhd_subset H.mem_nhd)
  have h1 : ∀ᶠ p in 𝓝 (e x), p ∈ W :=
    H.isOpen_window.mem_nhds (H.mem_window _ (H.nhd_subset H.mem_nhd))
  have h2 : ∀ᶠ p in 𝓝 (e x), e.symm p ∈ V := by
    have := e.continuousAt_symm (e.map_source hxe)
    rw [ContinuousAt, e.left_inv hxe] at this
    exact this (H.isOpen_nhd.mem_nhds H.mem_nhd)
  filter_upwards [h1, h2] with p hp hpV
  have hβ : β p.2 = 1 := by
    have := H.bump_eq_one _ hpV
    rwa [e.right_inv (H.window_subset hp)] at this
  exact ⟨H.graph p hp, fun r hr => by rw [H.graph_push r hr p hp, hβ, mul_one]⟩

end IsSlicePush

end Statement

/-! ## 9. Instances -/

section Instances

open SingularChartStructure

/-- **Instance at a singular point**: on the static diamond domain about the vertex of the elliptic
model of cone angle `π`, a Hausdorff particle structure, the slice `T` is a space-like surface of
record through the vertex `x`, a singular point: every hypothesis of `exists_isSlicePush`, with `O` the
whole space, and its push. -/
theorem exists_isSlicePush_instance_singular :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (A : SingularKStructure (-1) M)
      (T : Set M) (x : M), A.IsParticleStructure ∧ A.IsSpacelikeSurface T ∧ x ∈ T ∧ x ∈ A.sing ∧
      ∃ (X : Type) (_ : MetricSpace X) (e : OpenPartialHomeomorph M (ℝ × X)) (f β : X → ℝ)
        (W : Set (ℝ × X)) (K V : Set M) (r₀ : ℝ) (h : ℝ → M ≃ₜ M),
        IsSlicePush A T univ x e f β W K V r₀ h := by
  obtain ⟨L, _, C, Δ, hA, -, N, T, x, -, ⟨hxT, hxs⟩, ⟨⟨⟨hT2, -, hB⟩, -⟩, -⟩, hS⟩ :=
    exists_staticParticleCauchy_instance
  haveI := hT2
  obtain ⟨X, i₁, -, -, e, f, β, W, K, V, r₀, h, hp, -⟩ :=
    exists_isSlicePush hB hS.2.1 hxT univ_mem
  exact ⟨N, inferInstance, hT2, _, T, x, hB, hS.2.1, hxT, hxs, X, i₁, e, f, β, W, K, V, r₀, h, hp⟩

/-- **Instance at a regular point**: `ũAdS₃`, the slice `θ = 0`, the point `mk 0 0`, `O` the whole
space. -/
theorem exists_isSlicePush_instance_regular :
    ∃ (X : Type) (_ : MetricSpace X) (e : OpenPartialHomeomorph (AdSCover 2) (ℝ × X)) (f β : X → ℝ)
      (W : Set (ℝ × X)) (K V : Set (AdSCover 2)) (r₀ : ℝ) (h : ℝ → AdSCover 2 ≃ₜ AdSCover 2),
      IsSlicePush adsCoverStructure (adsSlice 0) univ (AdSCover.mk 0 0) e f β W K V r₀ h := by
  obtain ⟨X, i₁, -, -, e, f, β, W, K, V, r₀, h, hp, -⟩ :=
    exists_isSlicePush adsCoverStructure_isParticleStructure
      (adsCoverStructure_isSpacelikeSurface_adsSlice 0) (mk_mem_adsSlice 0 0) univ_mem
  exact ⟨X, i₁, e, f, β, W, K, V, r₀, h, hp⟩

end Instances

end GX.SlicePush
