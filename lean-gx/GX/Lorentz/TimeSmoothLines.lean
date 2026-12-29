import GX.Lorentz.ParticleAtlas
import GX.Lorentz.TimeAcrossLines

/-!
# BBS § 6.3: a singular AdS spacetime with particles has a time function which is `C^∞` on the whole of `M`, the lines included, if and only if its regular part has a time function

Target `T-bbs-s6-time-smooth-lines` (`roadmap/roadmap.toml`, paper `bbs`; route `papers/bbs/NOTES-3+1.md` N71 § 2). It is
the second sentence of `bbslem:singstable` (`colI_v1.tex` l.2422–2427), « smooth » being asked on `M` as printed;
`GX.TimeAcrossLines` had it off the lines. No label is marked: the first sentence, on stable causality, and the mark are in
`GX/Lorentz/RegularMetric.lean`. `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. **0 `sorry`**, standard axioms only; no
cited theorem.

> The singular metric `g₀` is stably causal if and only if its restriction to the regular part `M*` is stably causal.
> Therefore, `(M, g₀)` admits a smooth time function if and only if `(M*, g₀)` admits a time function. (l.2424–2426)

« Smooth » is for « some differentiable atlas on the manifold `M` », for which the singular line « is perfectly smooth »
(l.2403–2406): here `GX.ParticleAtlas.smoothStructure`.

## Main declarations

`M` is Hausdorff and second countable, `A` a particle structure at κ = −1; `𝒫_θ = ℝ × H_θ` has the coordinates `(t, σ, φ)`.
* `IsTimeAt A T x`: near the point `x` of a line, `T = u(t)`, `t` the static time of a chart into a `𝒫_θ`, `u` `C^∞` at
  `t(x)`, `u′(t(x)) > 0`. `IsTimeAt.of_chart`: then so in every such chart. `IsTimeAt.contMDiffAt`: `T` is `C^∞` at `x`, with
  differential `c dt`, `c > 0`, in the coordinates `(t, ζ)`. `IsTimeAt.level`: its level through `x` is the slice `t = t(x)`.
* **`IsSmoothTimeFunctionOn hA T`**: a time function, `C^∞` on `M`, `dT ≠ 0` at every point, `dT(v) > 0` for `v ≠ 0` future
  causal at the regular points, `IsTimeAt` at the points of the lines.
* **`exists_isSmoothTimeFunctionOn_iff_reg`**: the sentence. `exists_isSmoothTimeFunctionOn_iff`: a time function on `M`
  gives one which is `C^∞` on `M`.
* **`exists_isSmoothTimeFunctionOn`**: a time function `T`, `C^∞` off the lines, becomes `C^∞` on `M` by a change `≥ 0`, at most
  `ε`, in any given neighbourhood of the lines. `exists_modification`: in one tube; `exists_isTimeAt`: along all the lines.
* With Cauchy levels: `exists_isSmoothTimeFunctionOn_cauchy`, `exists_isSmoothTimeFunctionOn_of_isGloballyHyperbolicFor`
  (`bbsprop:ghtime` with `T` `C^∞` on `M`); `exists_splitting_isSmoothTimeFunctionOn`: it is the time of a splitting.
* Tools: `exists_smooth_strictMono`, smoothing of a monotone function; `exists_cone_profile`; `strict_of_local`: a strict
  increase along the causal curves is a local property; `smax_at`, `height_at`; `isCauchySurface_level_of_near`.
* Instances: `exists_isSmoothTimeFunctionOn_instance`, not globally hyperbolic, with a particle, where `M*` has a time
  function with no continuous extension; `exists_isSmoothTimeFunctionOn_instance_cauchy`, levels not compact.

## The proof

Not that of the text, nor the route of the roadmap: the steps of `GX.TimeStep` are not summed again. `T` is the time
function of `GX.TimeAcrossLines`, `C^∞` off the lines, continuous on them. In a tube `a < t < b`, `σ < r` about a segment
of a line put `v = U(t − h(σ))`, with `h = 0` near `0`, `|h′| < 1`, `h(σ)` near `σ`, and `U′ > 0`. It increases along the causal
curves. `T(t, σ, φ) ≥ T(t − σ, apex)`, since `(t − σ, apex) ≤ (t, σ, φ)`, strictly if `σ > 0`. So `U` can be chosen, near
`s ↦ T(s, apex) + δ` in the middle of the segment and lower at its ends, for which `v > T` near the middle of the segment
and `v < T` near the boundary of the tube. The `C^∞` maximum of `T` and `v` is again a time function; it is `T` near the
boundary of the tube, and `U(t)` near the middle of the segment. Where `T` was already a function of `t`, the maximum is
one. The tubes are a locally finite family; one takes them one after the other.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular AdS manifold, massive particles only, no interaction (l.2276–2277) | ⚠ weakened: `A.IsParticleStructure` at κ = −1, any cone angle |
| « manifold » | ✓ `T2Space M`, `SecondCountableTopology M`: not printed, visible hypotheses, the class of DEC-338 (a) |
| the regular part `(M*, g₀)` | ✓ `A.restrictOpens A.regOpens`, with its own causal curves |
| « time function » (l.2375–2376) | ✓ as in `GX.TimeAcrossLines`, DEC-338 (b); ⚠ « continuous » is added, see (a) |
| « smooth » (l.2426), on `M` | ⚠ `ContMDiff … ∞ T` on `M`, for `GX.ParticleAtlas.smoothStructure`: a choice of atlas, not ruled for this row, see (b) |
| « admits … if and only if … admits » | ✓ the two directions; nothing is asked of the time function of `M*` near the lines |
| « Therefore », by stable causality and the cited theorem (l.2394–2399, l.2413) | ✓ neither is used |

## SCOPE (disclosed)

* **(a) Continuous**, for the time function of `M*`, is not printed; without it the sentence is false:
  `GX.ContinuousNeeded.slitAdS_singstable_continuous_needed`.
* **(b) The structure** is that of `GX.ParticleAtlas`, `(t, ζ)` about the lines, `t` the static time. It is a choice, to be
  ruled with the mark of the row: for `θ < 2π` the printed coordinates, centred at every point of a line, are not a
  differentiable atlas (l.2312–2313, l.2404), see below. Near the lines `T` is a function of `t` alone, so
  another modulus of `ζ` changes nothing (compiled: `IsSmoothTimeFunctionOn.contMDiffB`, `GX/Lorentz/ExponentAtlas.lean`). In one printed chart, centred at a point of the line (l.2288–2305), the static
  time is a function of `t` and `|ζ|^{θ/π}`, by hand, so `T` need not be `C^∞` there; these charts are not `C²` compatible
  with one another for `θ < 2π` (`GX.ParticleAtlas.printed_incompatible`).
* **(c) At the points of the lines** « `dT(v) > 0` » is said of the vectors with `dt(v) > 0`; no cone is defined here; it is in
  `GX/Lorentz/SingularDomination.lean`, `IsFutureVec`.
  The printed one is the half-line of `∂_t` (l.2404–2405), and `dT(∂_t) = c > 0`.
* **(d) The splitting.** `F` of `exists_splitting_isSmoothTimeFunctionOn` is a homeomorphism, `C^∞` off the lines. Its smoothness at
  the lines is not stated here; `GX.SplittingSmooth.exists_isSplitting_diffeomorph` gives, for such a `T`, an `F` which is a
  diffeomorphism.
* **(e) Not here**: the first sentence of the lemma, stable causality (`GX/Lorentz/RegularMetric.lean`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the
strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Convolution
open GX.SurgeryKey GX.SlicePush GX.SlicePushOff GX.SingularChartStructure GX.AdSCover GX.SphHemiCone
open GX.GraphReplace GX.SmoothGraph GX.CauchySmoothing GX.CauchyTrap GX.TimeStep GX.InextensibleCurves
open GX.ParticleChart GX.ParticleSplitting GX.ParticleAtlas GX.SmoothTimeFunction GX.TimeAcrossLines

namespace GX.TimeSmoothLines

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. Functions of one real variable -/

section Real

/-- **Smoothing a monotone function**: a continuous monotone `f` is, on a bounded interval, as near as one likes to a `C^∞`
function with positive derivative. -/
theorem exists_smooth_strictMono {f : ℝ → ℝ} (hf : Continuous f) (hm : Monotone f) {c d ε : ℝ} (hcd : c ≤ d)
    (hε : 0 < ε) : ∃ U : ℝ → ℝ, ContDiff ℝ ∞ U ∧ (∀ x, 0 < deriv U x) ∧ ∀ x ∈ Icc c d, |U x - f x| ≤ ε := by
  have huc : UniformContinuousOn f (Icc (c - 1) (d + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨r, hr, hfr⟩ := Metric.uniformContinuousOn_iff_le.1 huc (ε / 2) (by positivity)
  set r₁ := min r 1 with hr₁
  have hr₁0 : 0 < r₁ := lt_min hr one_pos
  let φ : ContDiffBump (0 : ℝ) := ⟨r₁ / 2, r₁, by positivity, by linarith⟩
  set V : ℝ → ℝ := (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) with hV
  have hVc : ContDiff ℝ ∞ V := φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed hf.locallyIntegrable
  have hint : ∀ x, Integrable fun t => φ.normed volume t * f (x - t) := fun x => by
    refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport_normed.mul_right
    exact φ.continuous_normed.mul (hf.comp (continuous_const.sub continuous_id))
  have hVm : Monotone V := fun x y hxy => by
    refine integral_mono (hint x) (hint y) fun t => ?_
    exact mul_le_mul_of_nonneg_left (hm (by linarith)) (φ.nonneg_normed t)
  set k := ε / (2 * (d - c + 1)) with hk
  have hdc : 0 < d - c + 1 := by linarith
  have hk0 : 0 < k := by positivity
  have hd : ∀ x, HasDerivAt (fun x => V x + k * (x - c)) (deriv V x + k * 1) x := fun x =>
    ((hVc.differentiable infty_ne x).hasDerivAt).add (((hasDerivAt_id x).sub_const c).const_mul k)
  refine ⟨fun x => V x + k * (x - c), hVc.add (contDiff_const.mul (contDiff_id.sub contDiff_const)), fun x => ?_,
    fun x hx => ?_⟩
  · rw [(hd x).deriv, mul_one]
    linarith [hVm.deriv_nonneg (x := x)]
  · have h1 : dist (V x) (f x) ≤ ε / 2 := by
      refine φ.dist_normed_convolution_le hf.aestronglyMeasurable fun y hy => ?_
      have hy' : dist y x < r₁ := hy
      have h2 := abs_lt.1 (by rwa [Real.dist_eq] at hy' : |y - x| < r₁)
      have h3 : r₁ ≤ 1 := min_le_right _ _
      exact hfr y ⟨by linarith [hx.1], by linarith [hx.2]⟩ x ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (hy'.le.trans (min_le_left _ _))
    rw [Real.dist_eq] at h1
    have h2 : 0 ≤ k * (x - c) := mul_nonneg hk0.le (by linarith [hx.1])
    have h3 : k * (x - c) ≤ ε / 2 := by
      calc k * (x - c) ≤ k * (d - c + 1) := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hk0.le
        _ = ε / 2 := by rw [hk]; field_simp
    obtain ⟨h4, h5⟩ := abs_le.1 h1
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A profile near the light cone**: `h` is `C^∞`, `0` near `0`, `|h′| < 1`, and `s − δ ≤ h(s) ≤ s` for `0 ≤ s ≤ r`. -/
theorem exists_cone_profile {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
    (∀ᶠ s in 𝓝 0, h s = 0) ∧ (∀ s, |deriv h s| < 1) ∧ ∀ s ∈ Icc 0 r, 0 ≤ h s ∧ h s ≤ s ∧ s - δ ≤ h s := by
  obtain ⟨q, hq0, hq1, hqr⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1 / 2 ∧ q * r ≤ δ / 2 :=
    ⟨min (1 / 2) (δ / (2 * r)), lt_min (by norm_num) (by positivity), min_le_left _ _, by
      calc _ ≤ δ / (2 * r) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
        _ = δ / 2 := by field_simp⟩
  set ρ := δ / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hder : ∀ s, HasDerivAt (fun s => (1 - q) * smoothPos ρ (s - 2 * ρ)) ((1 - q) * smoothWeight ρ (s - 2 * ρ)) s :=
    fun s => ((hasDerivAt_smoothPos ρ (s - 2 * ρ)).comp_sub_const s (2 * ρ)).const_mul (1 - q)
  have hz : ∀ s ≤ ρ, (1 - q) * smoothPos ρ (s - 2 * ρ) = 0 := fun s hs => by
    rw [smoothPos_of_le hρ0 (by linarith), mul_zero]
  refine ⟨fun s => (1 - q) * smoothPos ρ (s - 2 * ρ),
    contDiff_const.mul ((contDiff_smoothPos ρ).comp (contDiff_id.sub contDiff_const)), ?_, fun s => ?_, fun s hs => ?_⟩
  · filter_upwards [gt_mem_nhds hρ0] with s hs using hz s (le_of_lt hs)
  · have h1 := smoothWeight_mem ρ (s - 2 * ρ)
    rw [(hder s).deriv, abs_of_nonneg (mul_nonneg (by linarith) h1.1)]
    nlinarith [h1.1, h1.2]
  · obtain ⟨h1, h2⟩ := smoothPos_mem hρ0 (s - 2 * ρ)
    have h3 := le_max_left (s - 2 * ρ) 0
    have h4 := le_max_right (s - 2 * ρ) 0
    refine ⟨mul_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · by_cases h5 : s ≤ ρ
      · simp only [hz s h5]; exact hs.1
      · have h6 : max (s - 2 * ρ) 0 ≤ s - ρ := max_le (by linarith) (by linarith)
        have h7 : 0 ≤ smoothPos ρ (s - 2 * ρ) := by linarith
        show (1 - q) * smoothPos ρ (s - 2 * ρ) ≤ s
        nlinarith
    · have h5 := mul_le_mul_of_nonneg_left hs.2 hq0.le
      have h6 := mul_nonneg hq0.le hs.1
      show s - δ ≤ (1 - q) * smoothPos ρ (s - 2 * ρ)
      nlinarith

/-- `M_η` increases strictly. -/
theorem smax_lt {η s s' t t' : ℝ} (hs : s < s') (ht : t < t') : smax η s t < smax η s' t' := by
  have h0 : 0 < min (s' - s) (t' - t) := lt_min (sub_pos.2 hs) (sub_pos.2 ht)
  have h1 := smax_mono (η := η) (show s + min (s' - s) (t' - t) ≤ s' by linarith [min_le_left (s' - s) (t' - t)])
    (show t + min (s' - s) (t' - t) ≤ t' by linarith [min_le_right (s' - s) (t' - t)])
  rw [smax_add] at h1
  linarith

/-- A positive continuous function on a compact set has a positive lower bound. -/
theorem exists_pos_le {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K)
    (h : ∀ x ∈ K, 0 < f x) : ∃ m > 0, ∀ x ∈ K, m ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf
    exact ⟨f x₀, h x₀ hx₀, fun x hx => hmin hx⟩

end Real

/-! ## 2. Local increase, and the `C^∞` maximum of two time functions -/

section Local

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {T T' : M → ℝ}

/-- **A strict increase along the causal curves is a local property.** -/
theorem strict_of_local [T2Space M] (hC : C.toPrecausality = A.precausality) (hT : Continuous T)
    (h : ∀ x, ∃ V : Opens M, x ∈ V ∧ ∀ p q, C.le V p q → p ≠ q → T p < T q) :
    ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y := by
  have harc := causallyArcConnected hC
  have hmono : ∀ x y, C.le ⊤ x y → T x ≤ T y := fun x y hxy => by
    obtain ⟨c, hc, h0, h1⟩ := (harc ⊤ le_rfl x y).1.1 hxy
    have hcc : ContinuousOn (fun s => T (c s)) (Icc 0 1) :=
      hT.comp_continuousOn (Causal.CurveOn.continuousOn C.isRelFamily_le hc)
    have hall : Icc (0 : ℝ) 1 ⊆ (fun s => T (c s)) ⁻¹' Ici (T x) := by
      refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
      · rw [inter_comm]; exact hcc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      · show T x ≤ T (c 0); rw [h0]
      · rintro s ⟨hsZ, hs1⟩ y hy
        have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs1
        obtain ⟨V, hsV, hV⟩ := h (c s)
        obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel s hs' V le_top hsV
        obtain ⟨s', k1, k2⟩ := exists_between (lt_min (show s < y from hy) (lt_min hu hs1.2))
        have k3 := k2.trans_le (min_le_left _ _)
        have k4 := k2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have k5 := k2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hle := hrel s hs' s' ⟨hs1.1.trans k1.le, k5.le⟩ hl k1 k4
        refine ⟨s', le_trans (show T x ≤ T (c s) from hsZ) ?_, k1, k3.le⟩
        by_cases hne : c s = c s'
        · exact (congrArg T hne).le
        · exact (hV _ _ hle hne).le
    have := hall (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    rwa [mem_preimage, h1] at this
  intro x y hxy hne
  obtain ⟨V, hxV, hV⟩ := h x
  obtain ⟨w, hwx, h1, h2⟩ := exists_first_step harc hxy hne hxV
  exact (hV _ _ h1 hwx.symm).trans_le (hmono _ _ h2)

/-- **The `C^∞` maximum of two functions which are `C^∞` at a regular point, `dT(v) > 0` for both.** -/
theorem smax_at {η : ℝ} {x : M} (hT : IsSmoothAt A T x) (hT' : IsSmoothAt A T' x) (hi : IsIncAt A T x)
    (hi' : IsIncAt A T' x) :
    IsSmoothAt A (fun y => smax η (T y) (T' y)) x ∧ IsIncAt A (fun y => smax η (T y) (T' y)) x := by
  refine ⟨fun Γ hΓ hx => (contDiff_smax (η := η)).contDiffAt.comp _ ((hT Γ hΓ hx).prodMk (hT' Γ hΓ hx)),
    fun Γ hΓ hx v hv hv0 => ?_⟩
  have h1 := HasFDerivAt.comp (coords (Γ x))
    (hasFDerivAt_smax (η := η) (readIn T Γ (coords (Γ x)), readIn T' Γ (coords (Γ x))))
    (((hT Γ hΓ hx).differentiableAt infty_ne).hasFDerivAt.prodMk ((hT' Γ hΓ hx).differentiableAt infty_ne).hasFDerivAt)
  have hw := smoothWeight_mem η (readIn T Γ (coords (Γ x)) - readIn T' Γ (coords (Γ x)))
  rw [show fderiv ℝ (readIn (fun y => smax η (T y) (T' y)) Γ) (coords (Γ x)) = _ from h1.fderiv]
  have k1 := hi Γ hΓ hx v hv hv0
  have k2 := hi' Γ hΓ hx v hv hv0
  set w := smoothWeight η (readIn T Γ (coords (Γ x)) - readIn T' Γ (coords (Γ x)))
  show 0 < w * fderiv ℝ (readIn T Γ) (coords (Γ x)) v + (1 - w) * fderiv ℝ (readIn T' Γ) (coords (Γ x)) v
  rcases hw.1.eq_or_lt with h0 | h0
  · rw [← h0]; simpa using k2
  · have := mul_pos h0 k1
    have := mul_nonneg (sub_nonneg.2 hw.2) k2.le
    linarith

/-- **The height over a graph** `t = w(y)`, `C^∞` of slope `< 1` at the foot of the regular point `x`, is `C^∞` at `x` with
`d(t − w)(v) > 0`. The proof is in that of `GX.TimeStep.IsCap.capFun_smooth`. -/
theorem height_at {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
    {ν : X → ℝ} {w₀ : 𝔼} {w : X → ℝ} {x : M} (hx : x ∈ e.source) (h : HasSmoothSlope A e ν w₀ w (e x).2) :
    IsSmoothAt A (height e w) x ∧ IsIncAt A (height e w) x := by
  obtain ⟨Γ, V, i, hsec, hxV, u, N, hN, hu, hw⟩ := h
  obtain ⟨hxΓ, hΓx⟩ := hsec.chart x hx hxV
  obtain ⟨hu1, hu2⟩ := hu _ (hw _ hxV).1
  have hsp : (Γ x).space = (i (e x).2).coord := by rw [hΓx]; rfl
  have hxV' : ∀ᶠ x' in 𝓝 x, (e x').2 ∈ V :=
    (continuous_snd.continuousAt.comp (e.continuousAt hx)).eventually (hsec.isOpen.mem_nhds hxV)
  have hread : readIn (height e w) Γ =ᶠ[𝓝 (coords (Γ x))] fun p => p.1 - u p.2 := by
    filter_upwards [(tendsto_symm hxΓ).eventually (Filter.Eventually.and (e.open_source.mem_nhds hx) hxV'),
      (tendsto_mk_coords (Γ x)).eventually (Γ.open_target.mem_nhds (Γ.map_source hxΓ))] with p hp hpt
    obtain ⟨k1, k4⟩ := hp
    have k5 := (hsec.chart _ k1 k4).2
    rw [Γ.right_inv hpt] at k5
    obtain ⟨k6, k7⟩ := AdSCover.ext_iff'.1 k5
    simp only [angle_mk, space_mk] at k6 k7
    show height e w _ = _
    rw [height, (hw _ k4).2, ← k6, ← k7]
  have hu1' : ContDiffAt ℝ ∞ u (coords (Γ x)).2 := by
    show ContDiffAt ℝ ∞ u (Γ x).space
    rw [hsp]; exact hu1
  have k1 : HasFDerivAt (fun p : ℝ × 𝔼 => p.1 - u p.2) _ (coords (Γ x)) :=
    hasFDerivAt_fst.sub ((hu1'.differentiableAt infty_ne).hasFDerivAt.comp _ hasFDerivAt_snd)
  obtain ⟨r1, -, r3⟩ := of_chart hsec.isIso hxΓ
    ((contDiffAt_fst.sub (hu1'.comp _ contDiffAt_snd)).congr_of_eventuallyEq hread)
  refine ⟨r1, r3 fun v hv h0 => ?_⟩
  rw [hread.fderiv_eq, k1.fderiv]
  exact sub_pos.2 (hv.lt h0 (by show SlopeLT (Γ x).space (fderiv ℝ u (Γ x).space); rw [hsp]; exact hu2))

end Local

/-! ## 3. Functions of the time alone near a point of a line -/

section Line

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {T T' : M → ℝ}
  {x : M}

/-- **Near the point `x` of a line `T` is a `C^∞` function of the time alone, with positive derivative**: `T = u(t)` near `x`,
`t` the time of an isometry of record `g` onto an open part of `𝒫_θ`, `u′(t(x)) > 0`. By `IsTimeAt.of_chart` it is so for
every such `g`. -/
def IsTimeAt (A : SingularKStructure (-1) M) (T : M → ℝ) (x : M) : Prop :=
  ∃ (θ : ℝ) (_ : Fact (0 < θ)) (g : OpenPartialHomeomorph M (ParticleSpace θ)), A.IsIso (particleStructure θ) g ∧
    x ∈ g.source ∧ ∃ u : ℝ → ℝ, ContDiffAt ℝ ∞ u (g x).1 ∧ 0 < deriv u (g x).1 ∧ ∀ᶠ y in 𝓝 x, T y = u (g y).1

theorem IsTimeAt.congr (h : IsTimeAt A T x) (he : T' =ᶠ[𝓝 x] T) : IsTimeAt A T' x := by
  obtain ⟨θ, hθ, g, hg, hx, u, h1, h2, h3⟩ := h
  exact ⟨θ, hθ, g, hg, hx, u, h1, h2, by filter_upwards [h3, he] with y h4 h5 using h5.trans h4⟩

/-- **Any chart into a `𝒫_θ` will do.** -/
theorem IsTimeAt.of_chart (h : IsTimeAt A T x) (hA : A.IsParticleStructure) (hxs : x ∈ A.sing) {θ : ℝ} [Fact (0 < θ)]
    {g : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g) (hx : x ∈ g.source) :
    ∃ u : ℝ → ℝ, ContDiffAt ℝ ∞ u (g x).1 ∧ 0 < deriv u (g x).1 ∧ ∀ᶠ y in 𝓝 x, T y = u (g y).1 := by
  obtain ⟨θ', hθ', g', hg', hx', u, h1, h2, h3⟩ := h
  obtain ⟨L, _, D, Δ, hv, -⟩ := hA x hxs
  obtain rfl : θ' = θ := (coneAngle_eq_of_isIso hg' hx' hxs hv).1.symm.trans (coneAngle_eq_of_isIso hg hx hxs hv).1
  obtain ⟨k, hk⟩ := exists_time_rad hA hg hg' hx hx' hxs
  have e := hk.self_of_nhds.1
  rw [e] at h1 h2
  refine ⟨fun s => u (s + k), ?_, ?_, ?_⟩
  · exact ContDiffAt.comp (g := u) _ h1 (contDiffAt_id.add contDiffAt_const)
  · rwa [deriv_comp_add_const]
  · filter_upwards [h3, hk] with y h4 h5
    rw [h4, h5.1]

/-- The `C^∞` maximum of two such functions is one. -/
theorem IsTimeAt.smax (h : IsTimeAt A T x) (h' : IsTimeAt A T' x) (hA : A.IsParticleStructure) (hxs : x ∈ A.sing)
    (η : ℝ) : IsTimeAt A (fun y => SmoothGraph.smax η (T y) (T' y)) x := by
  obtain ⟨θ, hθ, g, hg, hx, u, h1, h2, h3⟩ := h
  obtain ⟨u', k1, k2, k3⟩ := h'.of_chart hA hxs hg hx
  refine ⟨θ, hθ, g, hg, hx, fun s => SmoothGraph.smax η (u s) (u' s),
    (contDiff_smax (η := η)).contDiffAt.comp _ (h1.prodMk k1), ?_, ?_⟩
  · have d := (hasFDerivAt_smax (η := η) (u (g x).1, u' (g x).1)).comp_hasDerivAt (g x).1
      ((h1.differentiableAt infty_ne).hasDerivAt.prodMk (k1.differentiableAt infty_ne).hasDerivAt)
    rw [show deriv (fun s => SmoothGraph.smax η (u s) (u' s)) (g x).1 = _ from d.deriv]
    have hw := smoothWeight_mem η (u (g x).1 - u' (g x).1)
    set w := smoothWeight η (u (g x).1 - u' (g x).1)
    show 0 < w * deriv u (g x).1 + (1 - w) * deriv u' (g x).1
    rcases hw.1.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using k2
    · have := mul_pos h0 h2
      have := mul_nonneg (sub_nonneg.2 hw.2) k2.le
      linarith
  · filter_upwards [h3, k3] with y h4 h5
    rw [h4, h5]

/-- **A time function**, in relations, `C^∞` off the lines with `dT(v) > 0` for `v ≠ 0` future causal. -/
structure IsTime (A : SingularKStructure (-1) M) (C : Causal.Causality M) (T : M → ℝ) : Prop where
  continuous : Continuous T
  strict : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y
  smooth : IsSmoothOffLines A T
  inc : ∀ x ∉ A.sing, IsIncAt A T x

/-- **A tube about a segment of a line**: in the chart `g` into `𝒫_θ` it is `a < t < b`, `σ < r`, and the chart contains
the closed tube and the segment `[a − r, b]` of the line. -/
structure IsTube {θ : ℝ} [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)) (a b r : ℝ) : Prop where
  lt : a < b
  pos : 0 < r
  compact : IsCompact (closedBall (apex : SphHemiCone θ) r)
  target : ∀ t ∈ Icc (a - r) b, ∀ y ∈ closedBall (apex : SphHemiCone θ) r, (t, y) ∈ g.target

/-- The open tube. -/
def tube {θ : ℝ} [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)) (a b r : ℝ) : Set M :=
  g.source ∩ g ⁻¹' (Ioo a b ×ˢ ball (apex : SphHemiCone θ) r)

variable {θ : ℝ} [hθ : Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)} {a b r : ℝ}

theorem isOpen_tube : IsOpen (tube g a b r) := g.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_ball)

theorem IsTube.mono (h : IsTube g a b r) {r' : ℝ} (h0 : 0 < r') (hr : r' ≤ r) : IsTube g a b r' :=
  ⟨h.lt, h0, h.compact.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hr),
    fun t ht y hy => h.target t ⟨by linarith [ht.1], ht.2⟩ y (closedBall_subset_closedBall hr hy)⟩

/-- **In a tube, the past point of the line on the light cone**: `(t − σ, apex) ≤ (t, σ, φ)`. -/
theorem IsTube.le (h : IsTube g a b r) (hg : A.IsIso (particleStructure θ) g) (hC : C.toPrecausality = A.precausality)
    {t : ℝ} (ht : t ∈ Icc a b) {y : SphHemiCone θ} (hy : y ∈ closedBall (apex : SphHemiCone θ) r) :
    C.le ⊤ (g.symm (t - dist y apex, apex)) (g.symm (t, y)) := by
  have hy' : dist y apex ≤ r := hy
  have hr := h.pos.le
  rcases (dist_nonneg (x := y) (y := apex)).eq_or_lt with h0 | h0
  · rw [← h0, sub_zero, dist_eq_zero.1 h0.symm]
    exact C.le_refl trivial
  set d := dist y apex with hd
  obtain ⟨γ, g1, g2, hγ⟩ := Causal.exists_lipOn_segment (X := SphHemiCone θ) (p := (t - d, apex)) (q := (t, y))
    (show t - d < t by linarith)
  simp only at g1 g2 hγ
  have hK : dist (apex : SphHemiCone θ) y / (t - (t - d)) = 1 := by
    rw [dist_comm, ← hd, sub_sub_cancel, div_self h0.ne']
  rw [hK] at hγ
  have hmem : ∀ τ ∈ Icc (t - d) t, (τ, γ τ) ∈ g.target := fun τ hτ => by
    refine h.target τ ⟨by linarith [hτ.1, ht.1], hτ.2.trans ht.2⟩ _ ?_
    have k1 := hγ τ hτ (t - d) ⟨le_rfl, by linarith⟩
    rw [g1, one_mul, abs_of_nonneg (by linarith [hτ.1])] at k1
    exact k1.trans (by linarith [hτ.2])
  have m1 := hmem (t - d) ⟨le_rfl, by linarith⟩
  have m2 := hmem t ⟨by linarith, le_rfl⟩
  rw [g1] at m1
  rw [g2] at m2
  refine C.le_mono le_top (((isStaticChart_of_isIso hg).iso C hC (Causal.chartSource g) le_rfl _ (g.map_target m1) _
    (g.map_target m2)).1.2 ?_)
  rw [g.right_inv m1, g.right_inv m2]
  refine ⟨show t - d ≤ t by linarith, γ, g1, g2, ⟨hγ, fun τ hτ => ?_⟩⟩
  exact ⟨g.symm (τ, γ τ), ⟨g.map_target (hmem τ hτ), g.map_target (hmem τ hτ)⟩, g.right_inv (hmem τ hτ)⟩

/-- **The modification in one tube.** `T` is a time function, `C^∞` off the lines; `K` is a compact part of the
singular set in the tube. There is a time function `T'`, `C^∞` off the lines, `T ≤ T' ≤ T + ε`, `T' = T` off the tube, which
near each point of `K` is a `C^∞` function of the time alone; and `T'` keeps this property where `T` has it. -/
theorem exists_modification [T2Space M] (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hT : IsTime A C T) (hg : A.IsIso (particleStructure θ) g) (hB : IsTube g a b r) {K : Set M} (hK : IsCompact K)
    (hKB : K ⊆ tube g a b r) (hKs : K ⊆ A.sing) {ε : ℝ} (hε : 0 < ε) :
    ∃ T' : M → ℝ, IsTime A C T' ∧ (∀ x ∉ tube g a b r, T' x = T x) ∧ (∀ x, T x ≤ T' x ∧ T' x ≤ T x + ε) ∧
      (∀ x ∈ A.sing, IsTimeAt A T x → IsTimeAt A T' x) ∧ ∀ x ∈ K, IsTimeAt A T' x := by
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · exact ⟨T, hT, fun _ _ => rfl, fun x => ⟨le_rfl, by linarith⟩, fun _ _ h => h, fun x hx => absurd hx (notMem_empty x)⟩
  have hchart := isStaticChart_of_isIso hg
  have hap : ∀ y ∈ g.source, (g y).2 = apex ↔ y ∈ A.sing := fun y hy => mem_sing_iff_of_isIso hg hy
  -- the times of `K` are in `[a', b']`
  have hgK : ContinuousOn (fun x => (g x).1) K :=
    continuous_fst.comp_continuousOn (g.continuousOn.mono fun x hx => (hKB hx).1)
  obtain ⟨x₁, hx₁, hmin⟩ := hK.exists_isMinOn hKn hgK
  obtain ⟨x₂, hx₂, hmax⟩ := hK.exists_isMaxOn hKn hgK
  set a' := (g x₁).1 with ha'
  set b' := (g x₂).1 with hb'
  have haa' : a < a' := (hKB hx₁).2.1.1
  have hbb' : b' < b := (hKB hx₂).2.1.2
  have hab' : a' ≤ b' := hmin hx₂
  have hKt : ∀ x ∈ K, (g x).1 ∈ Icc a' b' := fun x hx => ⟨hmin hx, hmax hx⟩
  -- a thinner tube
  set r₁ := min r ((b - b') / 2) with hr₁
  have hr₁0 : 0 < r₁ := lt_min hB.pos (by linarith)
  have hr₁b : b' < b - r₁ := by linarith [min_le_right r ((b - b') / 2)]
  have hB₁ := hB.mono hr₁0 (min_le_left _ _)
  -- `T` on the line
  set u₀ : ℝ → ℝ := fun s => T (g.symm (s, apex)) with hu₀
  have hapm : (apex : SphHemiCone θ) ∈ closedBall (apex : SphHemiCone θ) r₁ := mem_closedBall_self hr₁0.le
  have hu₀c : ContinuousOn u₀ (Icc (a - r₁) b) := hT.continuous.comp_continuousOn
    (g.continuousOn_symm.comp (by fun_prop) fun s hs => hB₁.target s hs _ hapm)
  have hu₀m : StrictMonoOn u₀ (Icc (a - r₁) b) := fun s hs s' hs' hss => by
    have h1 := lt_of_vertical hchart hC (apex : SphHemiCone θ) hss fun τ hτ =>
      hB₁.target τ ⟨hs.1.trans hτ.1, hτ.2.trans hs'.2⟩ _ hapm
    refine hT.strict _ _ (C.le_of_lt h1) fun e => hss.ne ?_
    have := g.symm.injOn (hB₁.target s hs _ hapm) (hB₁.target s' hs' _ hapm) e
    exact congrArg Prod.fst this
  have hab₁ : a - r₁ ≤ b := by linarith [hB.lt]
  set u := IccExtend hab₁ ((Icc (a - r₁) b).restrict u₀) with hu
  have huc : Continuous u := (continuousOn_iff_continuous_restrict.1 hu₀c).Icc_extend'
  have hum : Monotone u := Monotone.IccExtend _ fun s s' hss => hu₀m.monotoneOn s.2 s'.2 hss
  have hueq : ∀ s ∈ Icc (a - r₁) b, u s = u₀ s := fun s hs => IccExtend_of_mem _ _ hs
  -- `T` is above `u` on the light cones of the line
  set Q : Set (ParticleSpace θ) := Icc a b ×ˢ closedBall apex r₁ with hQ
  have hQt : ∀ p ∈ Q, p ∈ g.target := fun p hp => hB₁.target p.1 ⟨by linarith [hp.1.1], hp.1.2⟩ p.2 hp.2
  have hQK : IsCompact Q := isCompact_Icc.prod hB₁.compact
  have hTQ : ContinuousOn (fun p => T (g.symm p)) Q := hT.continuous.comp_continuousOn (g.continuousOn_symm.mono hQt)
  have hdI : ∀ p ∈ Q, p.1 - dist p.2 apex ∈ Icc (a - r₁) b := fun p hp => by
    have h1 : dist p.2 apex ≤ r₁ := hp.2
    have h2 := dist_nonneg (x := p.2) (y := apex)
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hlow : ∀ p ∈ Q, u (p.1 - dist p.2 apex) ≤ T (g.symm p) ∧
      (p.2 ≠ apex → u (p.1 - dist p.2 apex) < T (g.symm p)) := fun p hp => by
    have h1 := hB₁.le hg hC hp.1 hp.2
    have h2 : p.2 ≠ apex → u (p.1 - dist p.2 apex) < T (g.symm p) := fun hne => by
      rw [hueq _ (hdI p hp)]
      refine hT.strict _ _ h1 fun e => hne ?_
      have := g.symm.injOn (hB₁.target _ (hdI p hp) _ hapm) (hQt p hp) e
      exact (congrArg Prod.snd this).symm
    refine ⟨?_, h2⟩
    by_cases hne : p.2 = apex
    · rw [hueq _ (hdI p hp), hne, dist_self, sub_zero, hu₀, ← hne]
    · exact (h2 hne).le
  -- the margins
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ p ∈ Q, dist p.2 apex = r₁ → u (p.1 - r₁) + m ≤ T (g.symm p) := by
    have h1 : IsCompact (Icc a b ×ˢ sphere (apex : SphHemiCone θ) r₁) :=
      hQK.of_isClosed_subset (isClosed_Icc.prod isClosed_sphere) (prod_mono le_rfl sphere_subset_closedBall)
    obtain ⟨m, hm0, hm⟩ := exists_pos_le h1 (f := fun p : ParticleSpace θ => T (g.symm p) - u (p.1 - r₁))
      ((hTQ.mono (prod_mono le_rfl sphere_subset_closedBall)).sub (by fun_prop)) fun p hp => by
        have hp2 : dist p.2 apex = r₁ := hp.2
        have := (hlow p ⟨hp.1, sphere_subset_closedBall hp.2⟩).2 fun e => by
          rw [e, dist_self] at hp2; exact hr₁0.ne hp2
        rw [hp2] at this
        exact sub_pos.2 this
    exact ⟨m, hm0, fun p hp h => by linarith [hm p ⟨hp.1, h⟩]⟩
  have hub : u b' < u (b - r₁) := by
    rw [hueq _ ⟨by linarith, hbb'.le⟩, hueq _ ⟨by linarith [hB.lt], by linarith⟩]
    exact hu₀m ⟨by linarith, hbb'.le⟩ ⟨by linarith [hB.lt], by linarith⟩ hr₁b
  obtain ⟨δ, hδ0, hδε, hδm, hδb⟩ : ∃ δ > 0, 2 * δ ≤ ε ∧ 4 * δ ≤ m ∧ 4 * δ ≤ u (b - r₁) - u b' := by
    refine ⟨min (ε / 2) (min (m / 4) ((u (b - r₁) - u b') / 4)), lt_min (by positivity) (lt_min (by positivity)
      (by linarith)), ?_, ?_, ?_⟩
    · linarith [min_le_left (ε / 2) (min (m / 4) ((u (b - r₁) - u b') / 4))]
    · linarith [(min_le_right (ε / 2) (min (m / 4) ((u (b - r₁) - u b') / 4))).trans (min_le_left _ _)]
    · linarith [(min_le_right (ε / 2) (min (m / 4) ((u (b - r₁) - u b') / 4))).trans (min_le_right _ _)]
  -- the profile of the graph
  obtain ⟨ω', hω0, hω⟩ : ∃ w > 0, ∀ s ∈ Icc (a - r₁) b, ∀ s' ∈ Icc (a - r₁) b, s' ≤ s + w → u s' ≤ u s + δ / 8 := by
    obtain ⟨w, hw, h⟩ := Metric.uniformContinuousOn_iff_le.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (huc.continuousOn (s := Icc (a - r₁) b))) (δ / 8) (by positivity)
    refine ⟨w, hw, fun s hs s' hs' hss => ?_⟩
    rcases le_total s' s with h1 | h1
    · linarith [hum h1]
    · have h2 := h s' hs' s hs (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
      rw [Real.dist_eq] at h2
      linarith [(abs_le.1 h2).2]
  obtain ⟨h, hhc, hh0, hh1, hh2⟩ := exists_cone_profile hr₁0 hω0
  -- the profile in the time
  set k := 2 * δ / (a' - a) with hk
  have hk0 : 0 < k := div_pos (by positivity) (by linarith)
  have hka : k * (a' - a) = 2 * δ := div_mul_cancel₀ _ (by linarith)
  set f : ℝ → ℝ := fun s => min (u s) (u b') + δ - k * max (a' - s) 0 with hf
  have hfc : Continuous f := by simp only [hf]; fun_prop
  have hfm : Monotone f := fun s s' hss => by
    have h1 := min_le_min_right (u b') (hum hss)
    have h2 := mul_le_mul_of_nonneg_left (max_le_max_right 0 (show a' - s' ≤ a' - s by linarith)) hk0.le
    simp only [hf]; linarith
  obtain ⟨U, hUc, hU', hUf⟩ := exists_smooth_strictMono hfc hfm hab₁ (show 0 < δ / 8 by positivity)
  have hUm : StrictMono U := strictMono_of_deriv_pos hU'
  -- the second function
  set w : SphHemiCone θ → ℝ := fun y => h (dist y apex) with hw
  have hwc : Continuous w := hhc.continuous.comp (continuous_id.dist continuous_const)
  have hw0 : w apex = 0 := by simp only [hw, dist_self]; exact hh0.self_of_nhds
  set V : ParticleSpace θ → ℝ := fun p => U (p.1 - w p.2) with hV
  have hVc : Continuous V := hUc.continuous.comp (continuous_fst.sub (hwc.comp continuous_snd))
  have hsI : ∀ p ∈ Q, p.1 - w p.2 ∈ Icc (a - r₁) b ∧ u (p.1 - w p.2) ≤ T (g.symm p) + δ / 8 := fun p hp => by
    have h1 : dist p.2 apex ≤ r₁ := hp.2
    obtain ⟨h3, h4, h5⟩ := hh2 _ ⟨dist_nonneg (x := p.2) (y := apex), h1⟩
    have h6 : p.1 - w p.2 ∈ Icc (a - r₁) b := by
      simp only [hw]; exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    refine ⟨h6, (hω _ (hdI p hp) _ h6 (by simp only [hw]; linarith)).trans ?_⟩
    linarith [(hlow p hp).1]
  have hVle : ∀ p ∈ Q, V p ≤ f (p.1 - w p.2) + δ / 8 := fun p hp => by
    linarith [(abs_le.1 (hUf _ (hsI p hp).1)).2]
  have hfle : ∀ s, f s ≤ u s + δ ∧ f s ≤ u b' + δ := fun s => by
    have h1 := mul_nonneg hk0.le (le_max_right (a' - s) 0)
    have h2 := min_le_left (u s) (u b')
    have h3 := min_le_right (u s) (u b')
    simp only [hf]; exact ⟨by linarith, by linarith⟩
  have hVT : ∀ p ∈ Q, V p ≤ T (g.symm p) + 5 * δ / 4 := fun p hp => by
    linarith [hVle p hp, (hfle (p.1 - w p.2)).1, (hsI p hp).2]
  -- on the boundary of the tube the second function is smaller
  have hbd : ∀ p ∈ Q, p ∉ Ioo a b ×ˢ ball (apex : SphHemiCone θ) r₁ → V p < T (g.symm p) - δ / 8 := fun p hp hn => by
    have h1 := hVle p hp
    obtain ⟨h2, h3⟩ := hsI p hp
    have hd : dist p.2 apex ≤ r₁ := hp.2
    obtain ⟨h4, h5, h6⟩ := hh2 _ ⟨dist_nonneg (x := p.2) (y := apex), hd⟩
    rcases hp.1.1.eq_or_lt with ha | ha
    · have h7 : k * (a' - a) ≤ k * max (a' - (p.1 - w p.2)) 0 := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_left _ _)) hk0.le
        simp only [hw]; linarith
      have h8 := min_le_left (u (p.1 - w p.2)) (u b')
      simp only [hf] at h1
      linarith
    rcases hp.1.2.eq_or_lt with hb | hb
    · have h7 := (hlow p hp).1
      have h8 : u (b - r₁) ≤ u (p.1 - dist p.2 apex) := hum (by linarith)
      linarith [(hfle (p.1 - w p.2)).2]
    rcases hd.eq_or_lt with hr | hr
    · have h7 := hm p hp hr
      have h8 := hω _ (by have := hdI p hp; rwa [hr] at this) _ h2 (by simp only [hw]; linarith)
      linarith [(hfle (p.1 - w p.2)).1]
    · exact absurd ⟨⟨ha, hb⟩, hr⟩ hn
  -- where the second function counts
  set Z : Set M := g.symm '' {p | p ∈ Q ∧ T (g.symm p) - δ / 8 ≤ V p} with hZ
  have hZc : IsClosed Z := by
    refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_ (g.continuousOn_symm.mono fun p hp => hQt p hp.1))
    refine hQK.of_isClosed_subset ?_ fun p hp => hp.1
    have : ContinuousOn (fun p => V p - (T (g.symm p) - δ / 8)) Q :=
      hVc.continuousOn.sub (hTQ.sub continuousOn_const)
    convert this.preimage_isClosed_of_isClosed hQK.isClosed (isClosed_Ici (a := (0 : ℝ))) using 1
    ext p; simp [sub_nonneg]
  set B : Set M := tube g a b r₁ with hBd
  have hBo : IsOpen B := isOpen_tube
  have hBQ : ∀ x ∈ B, g x ∈ Q := fun x hx => ⟨Ioo_subset_Icc_self hx.2.1, ball_subset_closedBall hx.2.2⟩
  have hBsub : B ⊆ tube g a b r := fun x hx => ⟨hx.1, hx.2.1, ball_subset_ball (min_le_left _ _) hx.2.2⟩
  have hZB : Z ⊆ B := by
    rintro _ ⟨p, ⟨hp, hpV⟩, rfl⟩
    refine ⟨g.map_target (hQt p hp), ?_⟩
    rw [mem_preimage, g.right_inv (hQt p hp)]
    by_contra hn
    exact absurd (hbd p hp hn) (not_lt.2 hpV)
  classical
  set S : M → ℝ := fun x => SmoothGraph.smax (δ / 8) (T x) (V (g x)) with hS
  set T' : M → ℝ := fun x => if x ∈ B then S x else T x with hT'
  have hη : 0 < δ / 8 := by positivity
  have hBev : ∀ x ∈ B, T' =ᶠ[𝓝 x] S := fun x hx => by
    filter_upwards [hBo.mem_nhds hx] with y hy using if_pos hy
  have hoffZ : ∀ x ∉ Z, T' x = T x := fun x hx => by
    by_cases hxB : x ∈ B
    · have h1 : V (g x) < T x - δ / 8 := by
        by_contra hn
        refine hx ⟨g x, ⟨hBQ x hxB, ?_⟩, g.left_inv hxB.1⟩
        rw [g.left_inv hxB.1]; exact not_lt.1 hn
      simp only [hT', if_pos hxB, hS]
      rw [smax_eq_max hη (by rw [abs_of_pos (by linarith)]; linarith), max_eq_left (by linarith)]
    · exact if_neg hxB
  have hZev : ∀ x ∉ Z, T' =ᶠ[𝓝 x] T := fun x hx => by
    filter_upwards [hZc.isOpen_compl.mem_nhds hx] with y hy using hoffZ y hy
  have hor : ∀ x, x ∉ Z ∨ x ∈ B := fun x => (em (x ∈ Z)).elim (fun h => Or.inr (hZB h)) Or.inl
  have hVh : ∀ x, V (g x) = U (height g w x) := fun _ => rfl
  have hSc : ∀ x ∈ B, ContinuousAt S x := fun x hx =>
    (contDiff_smax (η := δ / 8)).continuous.continuousAt.comp
      (hT.continuous.continuousAt.prodMk (hVc.continuousAt.comp (g.continuousAt hx.1)))
  -- the second function near the line
  have hVline : ∀ x ∈ B, x ∈ A.sing → ∀ᶠ y in 𝓝 x, V (g y) = U (g y).1 := fun x hx hxs => by
    have h1 : Tendsto (fun y => dist (g y).2 apex) (𝓝 x) (𝓝 0) := by
      have h2 : ContinuousAt (fun y => dist (g y).2 apex) x :=
        ((continuous_snd.continuousAt.comp (g.continuousAt hx.1)).dist continuousAt_const)
      rwa [ContinuousAt, (hap x hx.1).2 hxs, dist_self] at h2
    filter_upwards [h1.eventually hh0] with y hy
    simp only [hV, hw, hy, sub_zero]
  have hVtime : ∀ x ∈ B, x ∈ A.sing → IsTimeAt A (fun y => V (g y)) x := fun x hx hxs =>
    ⟨θ, hθ, g, hg, hx.1, U, hUc.contDiffAt, hU' _, hVline x hx hxs⟩
  -- the second function off the line
  have hslope : ∀ x ∈ B, x ∉ A.sing → IsSmoothAt A (fun y => V (g y)) x ∧ IsIncAt A (fun y => V (g y)) x :=
    fun x hx hxs => by
      have h1 := isCapCentre_apex hchart hap r₁ h hhc (hh0.mono fun s hs => hs.trans hh0.self_of_nhds.symm) hh1
        (g x).2 hx.2.2 ⟨x, hx.1, hxs, rfl⟩
      obtain ⟨h2, h3⟩ := height_at hx.1 h1
      obtain ⟨k1, -, k3⟩ := h2.comp hUc
      exact ⟨k1, k3 (hU' _) h3⟩
  have hSreg : ∀ x ∈ B, x ∉ A.sing → IsSmoothAt A S x ∧ IsIncAt A S x := fun x hx hxs =>
    smax_at (hT.smooth x hxs) (hslope x hx hxs).1 (hT.inc x hxs) (hslope x hx hxs).2
  have hTc' : Continuous T' := continuous_iff_continuousAt.2 fun x => by
    rcases hor x with hx | hx
    · exact hT.continuous.continuousAt.congr (hZev x hx).symm
    · exact (hSc x hx).congr (hBev x hx).symm
  refine ⟨T', ⟨hTc', ?_, fun x hxs => ?_, fun x hxs => ?_⟩, fun x hx => if_neg fun h => hx (hBsub h), fun x => ?_,
    fun x hxs hx => ?_, fun x hx => ?_⟩
  · refine strict_of_local hC hTc' fun x => ?_
    rcases hor x with hx | hx
    · refine ⟨⟨Zᶜ, hZc.isOpen_compl⟩, hx, fun p q hpq hne => ?_⟩
      rw [hoffZ p (C.le_mem_left hpq), hoffZ q (C.le_mem_right hpq)]
      exact hT.strict p q (C.le_mono le_top hpq) hne
    · refine ⟨⟨B, hBo⟩, hx, fun p q hpq hne => ?_⟩
      have hp : p ∈ B := C.le_mem_left hpq
      have hq : q ∈ B := C.le_mem_right hpq
      have hd := ((hchart.iso C hC ⟨B, hBo⟩ (fun z hz => hz.1) _ hp _ hq).1.1 hpq).dist_le
      have hh : height g w p < height g w q := by
        rw [height, height]
        by_cases h2 : (g p).2 = (g q).2
        · rw [h2, dist_self] at hd
          have h3 : (g p).1 ≠ (g q).1 := fun h1 => hne (g.injOn hp.1 hq.1 (Prod.ext h1 h2))
          rw [h2]
          linarith [lt_of_le_of_ne (sub_nonneg.1 hd) h3]
        · linarith [(abs_lt.1 (radial_strict hhc hh1 (a := apex) h2)).1]
      simp only [hT', if_pos hp, if_pos hq, hS, hVh]
      exact smax_lt (hT.strict p q (C.le_mono le_top hpq) hne) (hUm hh)
  · rcases hor x with hx | hx
    · exact (hT.smooth x hxs).congr (hZev x hx)
    · exact (hSreg x hx hxs).1.congr (hBev x hx)
  · rcases hor x with hx | hx
    · exact (hT.inc x hxs).congr (hZev x hx)
    · exact (hSreg x hx hxs).2.congr (hBev x hx)
  · by_cases hx : x ∈ B
    · simp only [hT', if_pos hx, hS]
      have h1 := smax_mem hη (T x) (V (g x))
      have h2 := hVT _ (hBQ x hx)
      rw [g.left_inv hx.1] at h2
      have h3 : max (T x) (V (g x)) ≤ T x + 5 * δ / 4 := max_le (by linarith) h2
      exact ⟨(le_max_left _ _).trans h1.1, by linarith [h1.2]⟩
    · simp only [hT', if_neg hx]
      exact ⟨le_rfl, by linarith⟩
  · rcases hor x with h1 | h1
    · exact hx.congr (hZev x h1)
    · exact (hx.smax (hVtime x h1 hxs) hA hxs _).congr (hBev x h1)
  · have hxs := hKs hx
    have hxg := (hKB hx).1
    have hgx := (hap x hxg).2 hxs
    have hxB : x ∈ B := ⟨hxg, (hKB hx).2.1, by rw [hgx]; exact mem_ball_self hr₁0⟩
    refine (hVtime x hxB hxs).congr ?_
    have hI := hKt x hx
    have h1 : T x + δ / 8 < V (g x) := by
      have h2 : V (g x) = U (g x).1 := (hVline x hxB hxs).self_of_nhds
      have h3 : (g x).1 ∈ Icc (a - r₁) b := ⟨by linarith [hI.1], by linarith [hI.2]⟩
      have h4 : u (g x).1 = T x := by
        rw [hueq _ h3, hu₀]
        simp only [← hgx]
        exact congrArg T (g.left_inv hxg)
      have h5 : f (g x).1 = u (g x).1 + δ := by
        simp only [hf]
        rw [min_eq_left (hum hI.2), max_eq_right (by linarith [hI.1]), mul_zero, sub_zero]
      have h6 := (abs_le.1 (hUf _ h3)).1
      rw [h2]; linarith
    filter_upwards [hBo.mem_nhds hxB, (hT.continuous.continuousAt.add continuousAt_const).eventually_lt
      (hVc.continuousAt.comp (g.continuousAt hxg)) h1] with y hy hy'
    have hy' : T y + δ / 8 < V (g y) := hy'
    simp only [hT', if_pos hy, hS]
    rw [smax_eq_max hη (by rw [abs_of_neg (by linarith)]; linarith), max_eq_right (by linarith)]

/-- The tubes about the lines are arbitrarily small. -/
theorem exists_tube (hA : A.IsParticleStructure) (hxs : x ∈ A.sing) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)) (g : OpenPartialHomeomorph M (ParticleSpace θ)) (a b r : ℝ),
      A.IsIso (particleStructure θ) g ∧ IsTube g a b r ∧ x ∈ tube g a b r ∧ tube g a b r ⊆ W := by
  obtain ⟨θ, hθ, g, -, hx, hgW, hgx, hg, -⟩ := exists_particleChart hA hxs hW 0
  haveI := SphHemiCone.locallyCompactSpace (α := θ)
  obtain ⟨ρ, hρ, hKc⟩ := Metric.exists_isCompact_closedBall (apex : SphHemiCone θ)
  obtain ⟨s, hs, hsb⟩ := Metric.isOpen_iff.1 g.open_target _ (g.map_source hx)
  rw [hgx] at hsb
  set r := min ρ (s / 4) with hr
  have hr0 : 0 < r := lt_min hρ (by positivity)
  have hr1 : r ≤ s / 4 := min_le_right _ _
  refine ⟨θ, hθ, g, -r, r, r, hg, ⟨by linarith, hr0, hKc.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall (min_le_left _ _)), fun t ht y hy => hsb ?_⟩, ⟨hx, ?_⟩, fun y hy => hgW hy.1⟩
  · have hy' : dist y apex ≤ r := hy
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith⟩
  · rw [mem_preimage, hgx]
    exact ⟨⟨by linarith, hr0⟩, mem_ball_self hr0⟩

theorem IsTube.exists_compact (h : IsTube g a b r) : ∃ K, IsCompact K ∧ tube g a b r ⊆ K := by
  refine ⟨g.symm '' (Icc a b ×ˢ closedBall apex r), (isCompact_Icc.prod h.compact).image_of_continuousOn
    (g.continuousOn_symm.mono fun p hp => h.target p.1 ⟨by linarith [hp.1.1, h.pos], hp.1.2⟩ p.2 hp.2), fun x hx =>
    ⟨g x, ⟨Ioo_subset_Icc_self hx.2.1, ball_subset_closedBall hx.2.2⟩, g.left_inv hx.1⟩⟩

end Line

/-! ## 4. Along all the lines -/

section All

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {T : M → ℝ}

/-- **A time function `C^∞` off the lines can be made a `C^∞` function of the time alone near every point of the lines**,
with positive derivative: by a change as small as one likes, upwards, in any neighbourhood `W` of the lines. -/
theorem exists_isTimeAt [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hT : IsTime A C T) {W : Set M} (hW : IsOpen W) (hsW : A.sing ⊆ W) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T' : M → ℝ, IsTime A C T' ∧ (∀ x ∉ W, T' x = T x) ∧ (∀ x, T x ≤ T' x ∧ T' x ≤ T x + ε) ∧
      ∀ x ∈ A.sing, IsTimeAt A T' x := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  let R : Set M → Prop := fun U => ∃ (θ : ℝ) (_ : Fact (0 < θ)) (g : OpenPartialHomeomorph M (ParticleSpace θ))
    (a b r : ℝ), A.IsIso (particleStructure θ) g ∧ IsTube g a b r ∧ U = tube g a b r
  have hRo : ∀ U, R U → IsOpen U := by rintro _ ⟨θ, hθ, g, a, b, r, -, -, rfl⟩; exact isOpen_tube
  have hbas : ∀ x ∈ A.sing, (𝓝 x).HasBasis (fun U : Set M => (x ∈ U ∧ R U) ∧ U ⊆ W) id := by
    refine fun x hx => ⟨fun O => ⟨fun hO => ?_, fun ⟨U, ⟨⟨h1, h2⟩, _⟩, h3⟩ =>
      mem_of_superset ((hRo U h2).mem_nhds h1) h3⟩⟩
    obtain ⟨θ, hθ, g, a, b, r, h1, h2, h3, h4⟩ := exists_tube hA hx (inter_mem hO (hW.mem_nhds (hsW hx)))
    exact ⟨_, ⟨⟨h3, θ, hθ, g, a, b, r, h1, h2, rfl⟩, h4.trans inter_subset_right⟩, h4.trans inter_subset_left⟩
  obtain ⟨ι, c, U, hU, hcov, hlf⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis_set A.isClosed_sing hbas
  simp only [id] at hcov hlf
  obtain ⟨v, hv, hvc, hvU⟩ := exists_subset_iUnion_closed_subset A.isClosed_sing (fun i => hRo _ (hU i).2.1.2)
    (fun x _ => hlf.point_finite x) hcov
  haveI : Countable ι := countable_univ_iff.1 (hlf.countable_univ fun i => ⟨_, (hU i).2.1.1⟩)
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  -- one step
  have step : ∀ (n : ℕ) (T : {T : M → ℝ // IsTime A C T}), ∃ T' : M → ℝ, IsTime A C T' ∧
      (∀ x, (∀ i, f i = n → x ∉ U i) → T' x = T.1 x) ∧
      (∀ x, T.1 x ≤ T' x ∧ T' x ≤ T.1 x + ε * ((1 / 2) ^ n - (1 / 2) ^ (n + 1))) ∧
      (∀ x ∈ A.sing, IsTimeAt A T.1 x → IsTimeAt A T' x) ∧ ∀ i, f i = n → ∀ x ∈ v i ∩ A.sing, IsTimeAt A T' x := by
    rintro n ⟨T, hT⟩
    have hp : (0 : ℝ) < (1 / 2) ^ n - (1 / 2) ^ (n + 1) := by
      have : (0 : ℝ) < (1 / 2) ^ n := by positivity
      rw [pow_succ]; linarith
    by_cases hn : ∃ i, f i = n
    · obtain ⟨i, rfl⟩ := hn
      obtain ⟨θ, hθ, g, a, b, r, h1, h2, h3⟩ := (hU i).2.1.2
      obtain ⟨K, hK, hKU⟩ := h2.exists_compact
      have hvK : IsCompact (v i ∩ A.sing) := hK.of_isClosed_subset ((hvc i).inter A.isClosed_sing)
        (inter_subset_left.trans ((hvU i).trans (h3.subset.trans hKU)))
      obtain ⟨T', k1, k2, k3, k4, k5⟩ := exists_modification hA hC hT h1 h2 hvK
        (inter_subset_left.trans ((hvU i).trans h3.subset)) inter_subset_right (mul_pos hε hp)
      exact ⟨T', k1, fun x hx => k2 x (h3 ▸ hx i rfl), k3, k4, fun j hj => hf hj ▸ k5⟩
    · exact ⟨T, hT, fun _ _ => rfl, fun x => ⟨le_rfl, by linarith [mul_pos hε hp]⟩, fun _ _ h => h,
        fun i hi => absurd ⟨i, hi⟩ hn⟩
  choose F h1 h2 h3 h4 h5 using step
  set s : ℕ → {T : M → ℝ // IsTime A C T} := fun n => Nat.rec ⟨T, hT⟩ (fun n t => ⟨F n t, h1 n t⟩) n with hs
  have hs0 : (s 0).1 = T := rfl
  have hsS : ∀ n, (s (n + 1)).1 = F n (s n) := fun n => rfl
  -- near each point the sequence is constant after some rank
  have hloc : ∀ x, ∃ V ∈ 𝓝 x, ∃ N, ∀ n ≥ N, ∀ y ∈ V, (s n).1 y = (s N).1 y := fun x => by
    obtain ⟨V, hV, hfin⟩ := hlf x
    obtain ⟨N, hN⟩ := (hfin.image f).bddAbove
    refine ⟨V, hV, N + 1, fun n hn y hy => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [hsS, h2 n _ y fun i hi hyi => ?_, ih]
      have := hN (mem_image_of_mem f (show i ∈ {i | (U i ∩ V).Nonempty} from ⟨y, hyi, hy⟩))
      omega
  choose V hV N hN using hloc
  set T' : M → ℝ := fun x => (s (N x)).1 x with hT'
  have hlim : ∀ x n, N x ≤ n → T' x = (s n).1 x := fun x n hn => (hN x n hn x (mem_of_mem_nhds (hV x))).symm
  have hev : ∀ x n, N x ≤ n → T' =ᶠ[𝓝 x] (s n).1 := fun x n hn => by
    filter_upwards [hV x] with y hy
    rw [hlim y (max (N y) n) (le_max_left _ _), hN x _ (hn.trans (le_max_right _ _)) y hy, hN x n hn y hy]
  have hbd : ∀ n x, T x ≤ (s n).1 x ∧ (s n).1 x ≤ T x + ε * (1 - (1 / 2) ^ n) := fun n x => by
    induction n with
    | zero => rw [hs0]; simp
    | succ n ih =>
      have := h3 n (s n) x
      rw [hsS]
      exact ⟨ih.1.trans this.1, by linarith [this.2, ih.2]⟩
  have hkeep : ∀ x ∈ A.sing, ∀ n k, IsTimeAt A (s n).1 x → IsTimeAt A (s (n + k)).1 x := fun x hx n k h => by
    induction k with
    | zero => exact h
    | succ k ih => rw [← add_assoc, hsS]; exact h4 _ _ x hx ih
  refine ⟨T', ⟨continuous_iff_continuousAt.2 fun x => ?_, fun x y hxy hne => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    fun x hx => ?_, fun x => ⟨(hbd _ x).1, (hbd _ x).2.trans ?_⟩, fun x hx => ?_⟩
  · exact (s (N x)).2.continuous.continuousAt.congr (hev x _ le_rfl).symm
  · rw [hlim x _ (le_max_left (N x) (N y)), hlim y _ (le_max_right (N x) (N y))]
    exact (s _).2.strict x y hxy hne
  · exact ((s (N x)).2.smooth x hx).congr (hev x _ le_rfl)
  · exact ((s (N x)).2.inc x hx).congr (hev x _ le_rfl)
  · have : ∀ n, (s n).1 x = T x := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [hsS, h2 n _ x fun i _ hi => hx ((hU i).2.2 hi), ih]
    exact this _
  · have : (0 : ℝ) < (1 / 2) ^ N x := by positivity
    nlinarith
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hv hx)
    have k1 : IsTimeAt A (s (f i + 1)).1 x := by rw [hsS]; exact h5 _ _ i rfl x ⟨hi, hx⟩
    exact (hkeep x hx (f i + 1) (N x) k1).congr (hev x _ (by omega))

end All

/-! ## 5. Time functions `C^∞` on `M`, the lines included -/

section Smooth

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {T : M → ℝ} {x : M}

/-- **`dT ≠ 0` read in a chart** of the atlas. -/
theorem mfderiv_ne_zero (hA : A.IsParticleStructure) {f : OpenPartialHomeomorph M (ℝ × ℂ)} (hf : f ∈ smoothAtlas A)
    (hx : x ∈ f.source) (hT : letI := smoothStructure hA; ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T x) {v : ℝ × ℂ}
    (hv : fderiv ℝ (fun q => T (f.symm q)) (f x) v ≠ 0) :
    letI := smoothStructure hA
    mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) T x ≠ 0 := by
  letI := smoothStructure hA
  haveI := isManifold hA
  intro h0
  have h1 : f ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ∞ M := IsManifold.subset_maximalAtlas hf
  have hfx := f.map_source hx
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) f.symm (f x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas h1).contMDiffAt (f.open_target.mem_nhds hfx)).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) T (f.symm (f x)) := by
    rw [f.left_inv hx]; exact hT.mdifferentiableAt (by simp)
  have h4 := mfderiv_comp (f x) h3 h2
  rw [mfderiv_eq_fderiv, f.left_inv hx, h0] at h4
  refine hv ?_
  rw [show (fun q => T (f.symm q)) = T ∘ f.symm from rfl, h4]
  rfl

/-- **At a point of a line**: `T` is `C^∞`, and in the coordinates `(t, ζ)` of every chart into a `𝒫_θ` its differential is
`c dt`, `c > 0`. -/
theorem IsTimeAt.contMDiffAt (h : IsTimeAt A T x) (hA : A.IsParticleStructure) (hxs : x ∈ A.sing) :
    letI := smoothStructure hA
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T x ∧ mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) T x ≠ 0 ∧
      ∀ (θ : ℝ) [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)), A.IsIso (particleStructure θ) g →
        x ∈ g.source → ∃ c > 0, ∀ v,
          fderiv ℝ (fun q => T ((g.trans (zetaChart θ)).symm q)) (g.trans (zetaChart θ) x) v = c * v.1 := by
  letI := smoothStructure hA
  have key : ∀ (θ : ℝ) [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)),
      A.IsIso (particleStructure θ) g → x ∈ g.source → ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T x ∧ ∃ c > 0, ∀ v,
        fderiv ℝ (fun q => T ((g.trans (zetaChart θ)).symm q)) (g.trans (zetaChart θ) x) v = c * v.1 := by
    intro θ _ g hg hx
    obtain ⟨u, h1, h2, h3⟩ := h.of_chart hA hxs hg hx
    obtain ⟨k1, k2⟩ := contMDiffAt_of_time hA hg hx h1 h3
    exact ⟨k1, _, h2, k2⟩
  obtain ⟨θ, hθ, g, hg, hx, -⟩ := h
  obtain ⟨h1, c, hc, h2⟩ := key θ g hg hx
  refine ⟨h1, mfderiv_ne_zero hA (trans_zetaChart_mem hg) (by rwa [trans_zetaChart_source]) h1 (v := (1, 0)) ?_,
    fun θ _ g hg hx => (key θ g hg hx).2⟩
  rw [h2]; simpa using hc.ne'

/-- **The level of `T` through a point of a line** is, near this point, the slice `t = t(x)` of every chart into a `𝒫_θ`. -/
theorem IsTimeAt.level (h : IsTimeAt A T x) (hA : A.IsParticleStructure) (hxs : x ∈ A.sing) {θ : ℝ} [Fact (0 < θ)]
    {g : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g) (hx : x ∈ g.source) :
    ∀ᶠ y in 𝓝 x, T y = T x ↔ (g y).1 = (g x).1 := by
  obtain ⟨u, h1, h2, h3⟩ := h.of_chart hA hxs hg hx
  have h4 : ∀ᶠ s in 𝓝 (g x).1, 0 < deriv u s ∧ ContinuousAt u s :=
    (((h1.continuousAt_fderiv infty_ne).clm_apply (continuousAt_const (y := (1 : ℝ)))).eventually (lt_mem_nhds h2)).and
      (((h1.of_le (show (0 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun _ hs => hs.continuousAt)
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h4
  have h5 : StrictMonoOn u (ball (g x).1 ρ) := by
    refine strictMonoOn_of_deriv_pos (convex_ball _ _) (fun s hs => (hb s hs).2.continuousWithinAt) fun s hs => ?_
    rw [isOpen_ball.interior_eq] at hs; exact (hb s hs).1
  filter_upwards [h3, (continuous_fst.continuousAt.comp (g.continuousAt hx)).eventually (ball_mem_nhds _ hρ)] with y k1 k2
  rw [k1, h3.self_of_nhds]
  exact ⟨fun e => h5.injOn k2 (mem_ball_self hρ) e, fun e => by rw [e]⟩

/-- **A smooth time function on `M`, the lines included**, for a particle structure `A` at κ = −1 and the `C^∞` structure
`GX.ParticleAtlas.smoothStructure`: a time function (l.2375–2376), `C^∞` on `M`, with `dT ≠ 0` everywhere, `dT(v) > 0` for
every future causal `v ≠ 0` at the regular points, and which is near each point of a line a `C^∞` function of the static
time `t` alone, with positive derivative. -/
structure IsSmoothTimeFunctionOn (hA : A.IsParticleStructure) (T : M → ℝ) : Prop where
  isTimeFunctionFor : IsTimeFunctionFor A T
  contMDiff : letI := smoothStructure hA; ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T
  mfderiv_ne : letI := smoothStructure hA; ∀ x, mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) T x ≠ 0
  inc : ∀ x ∉ A.sing, IsIncAt A T x
  time : ∀ x ∈ A.sing, IsTimeAt A T x

/-- It is one in the sense of `GX.TimeAcrossLines`, « smooth » being asked there off the lines only. -/
theorem IsSmoothTimeFunctionOn.isSmoothTimeFunctionFor {hA : A.IsParticleStructure} (h : IsSmoothTimeFunctionOn hA T) :
    IsSmoothTimeFunctionFor A T :=
  ⟨h.isTimeFunctionFor, fun x hx => (isSmoothAt_iff hA hx).2 (h.contMDiff x), h.inc⟩

/-- **What is left at the lines**: `C^∞` off the lines, and a function of the time alone near each point of a line. -/
theorem isSmoothTimeFunctionOn_of_isTimeAt (hA : A.IsParticleStructure) (hT : IsSmoothTimeFunctionFor A T)
    (h : ∀ x ∈ A.sing, IsTimeAt A T x) : IsSmoothTimeFunctionOn hA T := by
  letI := smoothStructure hA
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T := fun x => by
    by_cases hx : x ∈ A.sing
    · exact ((h x hx).contMDiffAt hA hx).1
    · exact (isSmoothAt_iff hA hx).1 (hT.smooth x hx)
  refine ⟨hT.isTimeFunctionFor, h1, fun x => ?_, hT.inc, h⟩
  by_cases hx : x ∈ A.sing
  · exact ((h x hx).contMDiffAt hA hx).2.1
  · obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover hx
    refine mfderiv_ne_zero hA (trans_adsHomeo_mem hΓ) (by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxΓ, trivial⟩)
      (h1 x) (v := planeC (1, 0)) ?_
    have k1 := ((hT.smooth x hx Γ hΓ hxΓ).differentiableAt infty_ne).hasFDerivAt
    have k2 : HasFDerivAt (fun q => readIn T Γ (planeC.symm q))
        ((fderiv ℝ (readIn T Γ) (coords (Γ x))).comp (planeC.symm : ℝ × ℂ →L[ℝ] ℝ × 𝔼)) (planeC (coords (Γ x))) := by
      refine HasFDerivAt.comp (g := readIn T Γ) _ ?_ planeC.symm.hasFDerivAt
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact k1
    have k3 := hT.inc x hx Γ hΓ hxΓ _ (isFutureTimelike_vertical _).causal (isFutureTimelike_vertical (Γ x).space).ne_zero
    have k4 : fderiv ℝ (fun q => T ((Γ.trans adsHomeo.toOpenPartialHomeomorph).symm q))
        (Γ.trans adsHomeo.toOpenPartialHomeomorph x) = _ := k2.fderiv
    rw [k4]
    show fderiv ℝ (readIn T Γ) (coords (Γ x)) (planeC.symm (planeC (1, 0))) ≠ 0
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact k3.ne'

theorem isTime_iff (hC : C.toPrecausality = A.precausality) : IsTime A C T ↔ IsSmoothTimeFunctionFor A T :=
  ⟨fun h => ⟨(isTimeFunctionFor_iff (by norm_num) hC).2 ⟨h.continuous, h.strict⟩, h.smooth, h.inc⟩, fun h =>
    ⟨h.isTimeFunctionFor.1, ((isTimeFunctionFor_iff (by norm_num) hC).1 h.isTimeFunctionFor).2, h.smooth, h.inc⟩⟩

/-- **From « `C^∞` off the lines » to « `C^∞` on `M` »**, by a change as small as one likes, in any neighbourhood of the
lines. -/
theorem exists_isSmoothTimeFunctionOn [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hT : IsSmoothTimeFunctionFor A T) {W : Set M} (hW : IsOpen W) (hsW : A.sing ⊆ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ T' : M → ℝ, IsSmoothTimeFunctionOn hA T' ∧ (∀ x ∉ W, T' x = T x) ∧ ∀ x, T x ≤ T' x ∧ T' x ≤ T x + ε := by
  have hC := A.adsParticleCausality_toPrecausality hA
  obtain ⟨T', h1, h2, h3, h4⟩ := exists_isTimeAt hA hC ((isTime_iff hC).2 hT) hW hsW hε
  exact ⟨T', isSmoothTimeFunctionOn_of_isTimeAt hA ((isTime_iff hC).1 h1) h4, h2, h3⟩

/-- The second sentence of `bbslem:singstable` (l.2425–2426), « smooth » being `C^∞` on the whole of `M`, the lines
included, in the structure `GX.ParticleAtlas.smoothStructure`: « `(M, g₀)` admits a smooth time function if and only if
`(M*, g₀)` admits a time function ». `A` is a particle structure at κ = −1, of any cone angles, on a Hausdorff and
second countable `M`; `M*` is its regular part with its own structure and its own causal curves. Nothing is asked of the
time function of `M*` near the lines. -/
theorem exists_isSmoothTimeFunctionOn_iff_reg [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) :
    (∃ T : M → ℝ, IsSmoothTimeFunctionOn hA T) ↔
      ∃ T : A.regOpens → ℝ, IsTimeFunctionFor (A.restrictOpens A.regOpens) T := by
  rw [← exists_smoothTimeFunctionFor_iff_reg hA]
  exact ⟨fun ⟨T, hT⟩ => ⟨T, hT.isSmoothTimeFunctionFor⟩, fun ⟨T, hT⟩ =>
    (exists_isSmoothTimeFunctionOn hA hT isOpen_univ (subset_univ _) one_pos).imp fun _ h => h.1⟩

/-- **A time function gives one which is `C^∞` on `M`.** -/
theorem exists_isSmoothTimeFunctionOn_iff [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) :
    (∃ T : M → ℝ, IsSmoothTimeFunctionOn hA T) ↔ ∃ T : M → ℝ, IsTimeFunctionFor A T :=
  (exists_isSmoothTimeFunctionOn_iff_reg hA).trans ((timeFunction_tfae hA).out 1 2).symm

end Smooth

/-! ## 6. With Cauchy levels -/

section Cauchy

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}

/-- **A bounded change keeps the Cauchy levels.** -/
theorem isCauchySurface_level_of_near {T T' : M → ℝ} (hTc : Continuous T')
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T' x < T' y) (hlev : ∀ t, C.IsCauchySurface (T ⁻¹' {t})) {ε : ℝ}
    (h : ∀ x, T x ≤ T' x ∧ T' x ≤ T x + ε) (t : ℝ) : C.IsCauchySurface (T' ⁻¹' {t}) := by
  intro I γ hγ
  obtain ⟨_, ⟨⟨s₁, hs₁, rfl⟩, h1⟩, -⟩ := hlev (t - ε) I γ hγ
  obtain ⟨_, ⟨⟨s₂, hs₂, rfl⟩, h2⟩, -⟩ := hlev t I γ hγ
  have h1' : T' (γ s₁) ≤ t := by have := (h (γ s₁)).2; rw [show T (γ s₁) = t - ε from h1] at this; linarith
  have h2' : t ≤ T' (γ s₂) := by have := (h (γ s₂)).1; rwa [show T (γ s₂) = t from h2] at this
  have hsub : uIcc s₁ s₂ ⊆ I := hγ.1.ordConnected.uIcc_subset hs₁ hs₂
  have hcont : ContinuousOn (fun r => T' (γ r)) (uIcc s₁ s₂) := hTc.comp_continuousOn
    (Causal.CurveOn.continuousOn C.isRelFamily_le
      (hγ.1.curve _ (hsub ⟨le_rfl, min_le_max⟩) _ (hsub ⟨min_le_max, le_rfl⟩)))
  obtain ⟨r, hr, hrt⟩ := intermediate_value_uIcc hcont
    (show t ∈ uIcc (T' (γ s₁)) (T' (γ s₂)) from Icc_subset_uIcc ⟨h1', h2'⟩)
  refine ⟨γ r, ⟨⟨r, hsub hr, rfl⟩, hrt⟩, ?_⟩
  rintro _ ⟨⟨r', hr', rfl⟩, hrt'⟩
  have e : T' (γ r) = T' (γ r') := hrt.trans (show T' (γ r') = t from hrt').symm
  by_contra hne
  rcases le_total r r' with h | h
  · exact (hT _ _ (hγ.1.le_of_le (hsub hr) hr' h) (Ne.symm hne)).ne e
  · exact (hT _ _ (hγ.1.le_of_le hr' (hsub hr) h) hne).ne e.symm

/-- **A Cauchy time function `C^∞` on `M`, the lines included**, from a Cauchy surface, smooth or not
(`GX.SmoothTimeFunction.exists_smoothTimeFunction` with the lines): every level is a Cauchy surface of record, `C^∞` off
the lines; near each point of a line it is a slice `t = const` of the static charts (`IsTimeAt.level`). -/
theorem exists_isSmoothTimeFunctionOn_cauchy [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hG : ∃ S, IsTopCauchySurfaceFor A C S) :
    ∃ T : M → ℝ, IsSmoothTimeFunctionOn hA T ∧ C.IsCauchyTimeFunction T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧
      (Nonempty M → Function.Surjective T) ∧ ∀ t : ℝ, IsSmoothCauchySurfaceFor A C (T ⁻¹' {t}) := by
  obtain ⟨T₀, h1, h2, h3, h4, h5, h6⟩ := exists_smoothTimeFunction hA hG
  have hC := hG.choose_spec.1
  obtain ⟨T, k1, k2, k3⟩ := exists_isSmoothTimeFunctionOn hA ((isTime_iff hC).1 ⟨h1.1.continuous, h2, h3, h4⟩)
    isOpen_univ (subset_univ _) one_pos
  obtain ⟨l1, l2, l3, l4⟩ := (isTime_iff hC).2 k1.isSmoothTimeFunctionFor
  have l5 := isCauchySurface_level_of_near l1 l2 (fun t => (h6 t).1.2.2.2.2.2) k3
  have hsm := isSpacelikeSmooth_level l3 l4
  refine ⟨T, k1, isCauchyTimeFunction_of_strict hA hC l1 l2 l5, l2, fun ⟨x⟩ t => ?_, fun t =>
    ⟨isCauchySurfaceFor_of_isSpacelikeC1 hA (isTopCauchySurfaceFor_level hA hC l2 l5 t).1 (hsm t).isSpacelikeC1, hsm t⟩⟩
  obtain ⟨J, γ, hγ, -⟩ := Causal.Causality.exists_inextensible_of_timeFunction (C := C) (W := ⊤) l1 l2
    (Causal.Causality.CausalCurveOn.causalCurveIn_Icc
      (Causal.Causality.causalCurveOn_const (a := 0) (b := 0) (show x ∈ (⊤ : Opens M) from trivial)) le_rfl)
  obtain ⟨y, hy, -⟩ := l5 t J γ hγ
  exact ⟨y, hy.2⟩

/-- The time function of `bbsprop:ghtime` can be taken `C^∞` on `M`: from « globally hyperbolic » of record. -/
theorem exists_isSmoothTimeFunctionOn_of_isGloballyHyperbolicFor [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hG : A.IsGloballyHyperbolicFor C) :
    ∃ T : M → ℝ, IsSmoothTimeFunctionOn hA T ∧ C.IsCauchyTimeFunction T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧
      (Nonempty M → Function.Surjective T) ∧ ∀ t : ℝ, IsSmoothCauchySurfaceFor A C (T ⁻¹' {t}) :=
  exists_isSmoothTimeFunctionOn_cauchy hA (hG.imp fun _ h => isTopCauchySurfaceFor_of_record h)

/-- **Such a `T` is the time of a splitting `M ≈ T⁻¹(0) × ℝ`** of `GX.ParticleSplitting`. The smoothness of `F` is that of
`IsSplitting`, off the lines; at the lines too: `GX.SplittingSmooth.exists_splitting_diffeomorph`. -/
theorem exists_splitting_isSmoothTimeFunctionOn [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hG : A.IsGloballyHyperbolicFor C) :
    ∃ (T : M → ℝ) (F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ), IsSmoothTimeFunctionOn hA T ∧ C.IsCauchyTimeFunction T ∧
      IsSplitting A C T F ∧ ∀ t : ℝ, IsSmoothCauchySurfaceFor A C (T ⁻¹' {t}) := by
  obtain ⟨T, h1, h2, h3, -, h5⟩ := exists_isSmoothTimeFunctionOn_of_isGloballyHyperbolicFor hA hG
  obtain ⟨F, hF⟩ := exists_splitting hA hG.choose_spec.1 h2.1.continuous h3 (fun t => (h5 t).1.2.2.2.2.2)
    h1.isSmoothTimeFunctionFor.smooth h1.inc
  exact ⟨T, F, h1, h2, hF, h5⟩

end Cauchy

/-! ## 7. Instances, with a particle -/

section Instance

open HypPlaneCone in
/-- **Instance, not globally hyperbolic**: `M` is `ℝ × HypPlaneCone θ`, any cone angle `θ > 0`, without one point of its
particle (`GX.TimeAcrossLines.punctured`; massive for `θ < 2π`, `punctured_isMassiveParticleStructure`). The hypotheses are
met, there is a singular line, `M*` has a time function that no continuous function on `M` extends, and `M` has a time
function which is `C^∞` on `M`; at a singular point `x` it is a function of the time alone, with `dT ≠ 0`. -/
theorem exists_isSmoothTimeFunctionOn_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK.restrictOpens (punctured θ)
    T2Space (punctured θ) ∧ SecondCountableTopology (punctured θ) ∧
      (∀ C : Causal.Causality (punctured θ), ¬ A.IsGloballyHyperbolicFor C) ∧
      (∃ T : A.regOpens → ℝ, IsTimeFunctionFor (A.restrictOpens A.regOpens) T ∧
        ¬ ∃ T' : punctured θ → ℝ, Continuous T' ∧ ∀ x : A.regOpens, T' x = T x) ∧
      ∃ (hA : A.IsParticleStructure) (T : punctured θ → ℝ) (x : punctured θ), IsSmoothTimeFunctionOn hA T ∧
        x ∈ A.sing ∧ IsTimeAt A T x ∧
        letI := smoothStructure hA
        mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) T x ≠ 0 := by
  intro A
  obtain ⟨h1, h2, hA, ⟨x, hx⟩, h3, h4, -⟩ := exists_smoothTimeFunctionFor_instance θ
  obtain ⟨T, hT⟩ := (exists_isSmoothTimeFunctionOn_iff_reg hA).2 (h4.imp fun _ h => h.1)
  exact ⟨h1, h2, h3, h4, hA, T, x, hT, hx, hT.time x hx, hT.mfderiv_ne x⟩

open HypPlaneCone in
/-- **Instance with Cauchy levels**: `ℝ × HypPlaneCone θ`, any `θ > 0`, with its particle; the levels are not compact. -/
theorem exists_isSmoothTimeFunctionOn_instance_cauchy (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    A.sing.Nonempty ∧ A.IsGloballyHyperbolicFor C ∧
      ∃ (hA : A.IsParticleStructure) (T : ℝ × HypPlaneCone θ → ℝ), IsSmoothTimeFunctionOn hA T ∧
        C.IsCauchyTimeFunction T ∧ Function.Surjective T ∧
        ∀ t : ℝ, IsSmoothCauchySurfaceFor A C (T ⁻¹' {t}) ∧ ¬ IsCompact (T ⁻¹' {t}) := by
  intro A C
  obtain ⟨-, -, hA, hs, hG, -⟩ := GX.SmoothTimeFunction.exists_smoothTimeFunction_instance θ
  obtain ⟨T, h1, h2, -, h4, h5⟩ := exists_isSmoothTimeFunctionOn_of_isGloballyHyperbolicFor hA hG
  haveI : NoncompactSpace (HypPlaneCone θ) := (HypPlaneCone.polarHomeo (α := θ)).symm.isClosedEmbedding.noncompactSpace
  exact ⟨hs, hG, hA, T, h1, h2, h4 ⟨hs.some⟩, fun t => ⟨h5 t, noncompact_of_isCauchySurface (h5 t).1.2.2.2.2.2⟩⟩

end Instance

end GX.TimeSmoothLines
