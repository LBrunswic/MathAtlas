import GX.BTZ.GraphComplete
import GX.BTZ.SpearCurves

/-!
# btz § 2.1 and § 5.4: the cusp and the cap in one spear of `𝔼₀`, without smoothing

Target T-btz-cusp-and-cap (`papers/bbs/NOTES-3+1.md`, N77 § 4), for the constructions of
`BTZ_1.tex:607` (quoted), `1090–1093` and `1609–1610`:

> To construct a Cauchy-surface of $\reg(\mass{0})$ from $\Sigma$, it suffices to cut $\Sigma$
> along the boundary of $\T$ and replace the piece we took out by a piece of cusp going toward future
> infinity near the singular line. Converserly, starting from a Cauchy-surface $\Sigma^*$ of
> $\reg(\mass{0})$, one can construct a Cauchy-surface of $\mass{0}$ by cutting $\Sigma^*$ along
> $\T$ and replacing the interior piece by a spacelike disk that cut the BTZ line.

The text keeps only the circle of the surface and extends it by `btzlem:curve_extension`, which leaves
in general a crease along the circle. Here the surface itself is changed. With `δ(τ) = 1 − 2 ∂_r τ − (∂_θ τ/r)²` (l.750):

* the cusp is `τ* = τ + g(r)`, `g` smooth, `g′ ≤ 0`, `g = 0` for `r ≥ ρ`, `g = 1/r` for `r ≤ ρ/2`:
  `δ(τ*) = δ(τ) − 2 g′` (`cusp_delta`), and the metric gains `−2 g′ dr²` (`cusp_metric_eq`);
* the cap is `φ ∘ τ₀`, `φ` smooth, `0 ≤ φ′ ≤ 1`, `φ(s) = s` for `s ≤ c`, constant for `s ≥ c + 1`:
  with `a = φ′`, `δ = (1 − a) + a δ(τ₀) + a (1 − a) (∂_θ τ₀/r)² > 0` (`cap_delta`), and the metric
  is the mean of that of `τ₀` and of `dr² + r² dθ²` (`cap_metric`).

Statements, for a surface that is in the spear the graph of `T` on the disc of `ℂ`:
`cusp_in_spear`, `cap_in_spear`, and `exists_level_disc` for the level of the cap. In the
coordinates `(r, θ)`, for the consumers:

* smoothness at a point, `contDiffAt_cuspFun`, `contDiffAt_capFun`, `contDiffOn_capFun`; equality near
  the rim, `cuspFun_of_ge`, `capFun_eventuallyEq`;
* space-like by pieces, in the two senses of the library: `isPiecewiseSpacelikeGraph_cuspFun`,
  `isPiecewise_cuspFun`, and the same for `capFun`;
* the height along `≼`: `heightIncr_cuspFun`, `height_capOf_lt`, with no differentiability;
  `isSpearGraph_cuspFun`, `isSpearGraph_capFun` for the counts of `GX.E0SpearCurves`;
  `isCompact_between`, the region between two graphs over a closed annulus;
* lengths: `pathLength_le_cusp`, `edist_toSigmaLen_le_cusp` (the vertical projection),
  `log_min_le_localLength` (the axis is at infinite distance), `completeSpace_sigma_cusp` (in any
  connected `𝔼₀`-manifold), `edist_circle_le` (a circle has length at most `r |Δθ|`),
  `exists_level` (caps over discs as small as wanted).

## Hypothesis checklist

| note, text | here |
|---|---|
| the graph is smooth (l.227) | ⚠ weakened: `C^n` near the closed disc, `1 ≤ n ≤ ∞`, the centre left out; the results are `C^n` on the same open set, and at the centre for the cap |
| space-like (l.227, l.750) | ✓ `IsSpacelikeGraph`: `δ > 0` at each point `0 < r ≤ R`, rim included, that is all tangent vectors space-like (`isSpacelikeGraph_polarFn_iff`); by pieces, as DEC-357 and DEC-359 have it, in the forms in `(r, θ)` |
| the graph is in the spear | ✓ `v + r/2 ≤ τ`: on or above the head |
| `τ₀ → +∞` at the axis | ✓ asked for the cap, proved for the cusp |
| the cusp equals `τ` near the rim | ✓ for `r ≥ ρ`, `ρ ≤ R` free; beyond the rim too |
| the cap equals `τ₀` near the rim | ✓ on an open set that contains `ε ≤ r ≤ R`, `ε > 0` free, for a level `c` above `τ₀` there |
| the metric of the cusp is at least that of `τ` | ✓ pointwise, on the squares of chords, and on the length of every path |
| complete at the axis | ✓ `δ > 2/r²` for `r < ρ/2`; the whole cusp, rim included, is complete |
| no condition on the rim | ✓ none, against the C¹ rim of `GX.E0Surgery.IsE0C1SpacelikeCauchy` |

§4 and §5 ask less: §4 a height that increases strictly along `≼` (`HeightIncr`), §5 the uniform
condition `GX.E0Surgery.UnifSpacelike`, which a graph with creases has and a Lipschitz one may have.
The cut `min(τ₀, c)` is allowed in §4 (`isCut_min`).

## SCOPE (disclosed)

* One spear of `𝔼₀`. That the new surface is a Cauchy surface, and that it is complete as a whole when
  there are several spears, is not here; nor is the reading of a smooth space-like surface of a manifold
  as a smooth `T` in a spear.
* The metric of the cap is not compared with that of `τ₀` alone: `cap_metric` is a mean, and the
  length of a path may decrease. A completeness argument leads paths round the caps, on the circles.
* `n ≤ ∞`: a real analytic surface is not kept so.
* On the axis « space-like » is said of the cap as horizontal near the axis, and as
  `IsSpacelikeDiscGraph`.
* `cusp_in_spear` says nothing of the value `cuspC ρ T 0`, which is not a point of the cusp.
* 0 `sorry`; standard axioms only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. The three identities are
the planner's (N77). The proof of `completeSpace_sigma_cusp` follows that of
`GX.E0Surgery.IsPiecewiseC1.completeSpace_sigma`.
-/

namespace GX

open Set Filter Topology Function E0 E0Surgery
open scoped Real

namespace BTZCuspCap

/-! ### §1 The two functions of one variable -/

section Profiles

/-- The radial term of the cusp: `1/r` for `r ≤ ρ/2`, `0` for `r ≥ ρ`, smooth on `r > 0` and
non-increasing. -/
noncomputable def cuspG (ρ r : ℝ) : ℝ := (1 - Real.smoothTransition (2 * r / ρ - 1)) / r

variable {ρ r s : ℝ}

theorem cuspG_of_ge (hρ : 0 < ρ) (h : ρ ≤ r) : cuspG ρ r = 0 := by
  have : 1 ≤ 2 * r / ρ - 1 := by
    have : 2 ≤ 2 * r / ρ := by rw [le_div_iff₀ hρ]; linarith
    linarith
  simp [cuspG, Real.smoothTransition.one_of_one_le this]

theorem cuspG_of_le (hρ : 0 < ρ) (h : r ≤ ρ / 2) : cuspG ρ r = 1 / r := by
  have : 2 * r / ρ - 1 ≤ 0 := by
    have : 2 * r / ρ ≤ 1 := by rw [div_le_iff₀ hρ]; linarith
    linarith
  simp [cuspG, Real.smoothTransition.zero_of_nonpos this]

theorem cuspG_nonneg (hr : 0 ≤ r) : 0 ≤ cuspG ρ r :=
  div_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)) hr

theorem cuspG_antitone (hρ : 0 < ρ) (hr : 0 < r) (h : r ≤ s) : cuspG ρ s ≤ cuspG ρ r := by
  unfold cuspG
  have h1 : 2 * r / ρ - 1 ≤ 2 * s / ρ - 1 := by
    have := div_le_div_of_nonneg_right (show 2 * r ≤ 2 * s by linarith) hρ.le
    linarith
  exact div_le_div₀ (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (sub_le_sub_left (Real.smoothTransition.monotone h1) 1) hr h

theorem contDiffAt_cuspG {n : ℕ∞} (hr : r ≠ 0) : ContDiffAt ℝ n (cuspG ρ) r := by
  unfold cuspG
  have h : ContDiff ℝ n fun r : ℝ => 1 - Real.smoothTransition (2 * r / ρ - 1) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const ρ).sub contDiff_const))
  exact h.contDiffAt.div contDiffAt_id hr

/-- The derivative is `≤ 0`, and `−1/r²` near the axis. -/
theorem hasDerivAt_cuspG (hρ : 0 < ρ) (hr : 0 < r) :
    ∃ e, HasDerivAt (cuspG ρ) e r ∧ e ≤ 0 ∧ (r < ρ / 2 → e = -(1 / r ^ 2)) := by
  have hd := ((contDiffAt_cuspG (ρ := ρ) (n := 1) hr.ne').differentiableAt one_ne_zero).hasDerivAt
  refine ⟨_, hd, ?_, fun h => ?_⟩
  · refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd) ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr), self_mem_nhdsWithin] with s hs hne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show s ≠ r from hne) with h | h
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (cuspG_antitone hρ hs h.le))
        (by linarith)
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (cuspG_antitone hρ hr h.le))
        (by linarith)
  · have h1 : HasDerivAt (fun s : ℝ => 1 / s) (-(1 / r ^ 2)) r := by
      simpa [one_div] using hasDerivAt_inv hr.ne'
    refine HasDerivAt.unique hd (h1.congr_of_eventuallyEq ?_)
    filter_upwards [Iio_mem_nhds h] with s hs using cuspG_of_le hρ (le_of_lt hs)

theorem tendsto_cuspG (hρ : 0 < ρ) : Tendsto (cuspG ρ) (𝓝[>] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with r hr
  rw [cuspG_of_le hρ hr.2.le, one_div]

/-- A cut: non-decreasing, of slope at most `1`, equal to `top` from some height on. -/
structure IsCut (φ : ℝ → ℝ) (top : ℝ) : Prop where
  mono : Monotone φ
  sub_le : ∀ a b, a ≤ b → φ b - φ a ≤ b - a
  eq_top : ∃ s₀, ∀ s, s₀ ≤ s → φ s = top

theorem IsCut.le_top {φ : ℝ → ℝ} {top : ℝ} (h : IsCut φ top) (s : ℝ) : φ s ≤ top := by
  obtain ⟨s₀, hs⟩ := h.eq_top
  rw [← hs (max s s₀) (le_max_right _ _)]
  exact h.mono (le_max_left _ _)

theorem IsCut.continuous {φ : ℝ → ℝ} {top : ℝ} (h : IsCut φ top) : Continuous φ := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith [h.sub_le a b hab, h.mono hab]
  · rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith [h.sub_le b a hab, h.mono hab]

/-- The cut `min(·, c)`, only Lipschitz. -/
theorem isCut_min (c : ℝ) : IsCut (fun s => min s c) c where
  mono _ _ h := min_le_min_right c h
  sub_le a b h := by
    rcases le_total b c with h1 | h1
    · rw [min_eq_left h1, min_eq_left (h.trans h1)]
    · rw [min_eq_right h1]
      rcases le_total a c with h2 | h2
      · rw [min_eq_left h2]; linarith
      · rw [min_eq_right h2]; linarith
  eq_top := ⟨c, fun _ h => min_eq_right h⟩

/-- The smooth cut at the level `c`: `φ(s) = s` for `s ≤ c`, `φ` constant for `s ≥ c + 1`,
`φ′ = 1 − S(s − c)` with `S` Mathlib's smooth transition. -/
noncomputable def cutFn (c s : ℝ) : ℝ :=
  c + ∫ u in (0 : ℝ)..(s - c), (1 - Real.smoothTransition u)

/-- The value of `cutFn c` above `c + 1`. -/
noncomputable def cutTop (c : ℝ) : ℝ := cutFn c (c + 1)

variable {c : ℝ}

theorem hasDerivAt_cutFn (c s : ℝ) :
    HasDerivAt (cutFn c) (1 - Real.smoothTransition (s - c)) s := by
  have hc : Continuous fun u : ℝ => 1 - Real.smoothTransition u :=
    continuous_const.sub Real.smoothTransition.continuous
  have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (s - c))
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 : HasDerivAt (fun s : ℝ => s - c) 1 s := (hasDerivAt_id s).sub_const c
  have h3 := (h1.comp s h2).const_add c
  rw [mul_one] at h3
  exact h3

theorem contDiff_cutFn {n : ℕ∞} (c : ℝ) : ContDiff ℝ n (cutFn c) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutFn c) := by
    refine contDiff_infty_iff_deriv.2 ⟨fun s => (hasDerivAt_cutFn c s).differentiableAt, ?_⟩
    rw [show deriv (cutFn c) = fun s => 1 - Real.smoothTransition (s - c) from
      funext fun s => (hasDerivAt_cutFn c s).deriv]
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  exact h.of_le (by exact_mod_cast le_top)

theorem cutFn_of_le {s : ℝ} (h : s ≤ c) : cutFn c s = s := by
  have : ∫ u in (0 : ℝ)..(s - c), (1 - Real.smoothTransition u) =
      ∫ _ in (0 : ℝ)..(s - c), (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_ge (by linarith)] at hu
    simp [Real.smoothTransition.zero_of_nonpos hu.2]
  rw [cutFn, this]; simp

theorem cutFn_of_ge {s : ℝ} (h : c + 1 ≤ s) : cutFn c s = cutTop c := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun u => 1 - Real.smoothTransition u)
      MeasureTheory.volume a b := fun a b =>
    (continuous_const.sub Real.smoothTransition.continuous).intervalIntegrable a b
  have : ∫ u in (1 : ℝ)..(s - c), (1 - Real.smoothTransition u) = 0 := by
    rw [show (0 : ℝ) = ∫ _ in (1 : ℝ)..(s - c), (0 : ℝ) by simp]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    simp [Real.smoothTransition.one_of_one_le hu.1]
  rw [cutTop, cutFn, cutFn, add_sub_cancel_left,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 (s - c)), this, add_zero]

theorem isCut_cutFn (c : ℝ) : IsCut (cutFn c) (cutTop c) := by
  have hd : Differentiable ℝ (cutFn c) := fun s => (hasDerivAt_cutFn c s).differentiableAt
  refine ⟨monotone_of_deriv_nonneg hd fun s => ?_, fun a b hab => ?_, ⟨c + 1, fun s hs => ?_⟩⟩
  · rw [(hasDerivAt_cutFn c s).deriv]
    exact sub_nonneg.2 (Real.smoothTransition.le_one _)
  · have h : Monotone fun s => s - cutFn c s := by
      refine monotone_of_deriv_nonneg (differentiable_id.sub hd) fun s => ?_
      rw [HasDerivAt.deriv (f := fun s => s - cutFn c s)
        ((hasDerivAt_id s).sub (hasDerivAt_cutFn c s))]
      linarith [Real.smoothTransition.nonneg (s - c)]
    have := h hab
    simp only at this
    linarith
  · exact cutFn_of_ge hs

theorem cutFn_le (c s : ℝ) : cutFn c s ≤ s := by
  rcases le_total s c with h | h
  · rw [cutFn_of_le h]
  · have := (isCut_cutFn c).sub_le c s h
    rw [cutFn_of_le le_rfl] at this
    linarith

theorem min_le_cutFn (c s : ℝ) : min s c ≤ cutFn c s := by
  rcases le_total s c with h | h
  · rw [cutFn_of_le h, min_eq_left h]
  · have := (isCut_cutFn c).mono h
    rw [cutFn_of_le le_rfl] at this
    exact (min_le_right _ _).trans this

theorem le_cutTop (c : ℝ) : c ≤ cutTop c := by
  have := min_le_cutFn c (c + 1)
  rwa [min_eq_right (by linarith)] at this

end Profiles

/-! ### §2 The cusp and the cap in the coordinates `(r, θ)`: `δ` and the metric -/

section Algebra

/-- The cusp `τ* = τ + g(r)`. -/
noncomputable def cuspFun (ρ : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := g p + cuspG ρ p.1

/-- The cap `φ ∘ τ₀`, with the value `top` on the axis. -/
noncomputable def capOf (φ : ℝ → ℝ) (top : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  open Classical in if 0 < p.1 then φ (g p) else top

/-- The smooth cap at the level `c`. -/
noncomputable def capFun (c : ℝ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := capOf (cutFn c) (cutTop c) g

/-- Adding a function of `r` of derivative `e` adds `−2e` to `δ`. -/
theorem cusp_delta (u e w r : ℝ) :
    spacelikeDelta (u + e) w r = spacelikeDelta u w r - 2 * e := by
  unfold spacelikeDelta; ring

/-- `δ` stays positive when both derivatives are multiplied by `a ∈ [0, 1]`. -/
theorem cap_delta {u w r a : ℝ} (h : 0 < spacelikeDelta u w r) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 < spacelikeDelta (a * u) (a * w) r := by
  unfold spacelikeDelta at *
  have e : 1 - 2 * (a * u) - (a * w / r) ^ 2 =
      (1 - a) + a * (1 - 2 * u - (w / r) ^ 2) + a * (1 - a) * (w / r) ^ 2 := by ring
  rw [e]
  rcases h0.eq_or_lt with rfl | hp
  · simp
  · have := mul_pos hp h
    have := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (w / r))
    linarith [sub_nonneg.2 h1]

/-- The metric of the cusp is that of the first graph plus `−2 g′(r) dr²`. -/
theorem cusp_metric_eq (u e w r a b : ℝ) :
    graphQuad (u + e) w r a b = graphQuad u w r a b - 2 * e * a ^ 2 := by
  unfold graphQuad; ring

/-- The metric of the cusp is at least that of the graph it replaces. -/
theorem cusp_metric {u e w r a b : ℝ} (he : e ≤ 0) :
    graphQuad u w r a b ≤ graphQuad (u + e) w r a b := by
  rw [cusp_metric_eq]; nlinarith [mul_nonneg (neg_nonneg.2 he) (sq_nonneg a)]

/-- The metric of the cap is the mean, with the weights `a = φ′` and `1 − a`, of the metric of the
first graph and of the flat metric `dr² + r² dθ²`. -/
theorem cap_metric (u w r t a b : ℝ) :
    graphQuad (t * u) (t * w) r a b =
      t * graphQuad u w r a b + (1 - t) * (a ^ 2 + r ^ 2 * b ^ 2) := by
  unfold graphQuad; ring

end Algebra

/-! ### §3 Regularity, equality near the rim, and `δ > 0` -/

section Smooth

variable {g : ℝ × ℝ → ℝ} {ρ R c : ℝ}

theorem cuspFun_of_ge (hρ : 0 < ρ) {p : ℝ × ℝ} (h : ρ ≤ p.1) : cuspFun ρ g p = g p := by
  rw [cuspFun, cuspG_of_ge hρ h, add_zero]

theorem le_cuspFun {p : ℝ × ℝ} (h : 0 ≤ p.1) : g p ≤ cuspFun ρ g p :=
  le_add_of_nonneg_right (cuspG_nonneg h)

theorem capOf_of_pos {φ : ℝ → ℝ} {top : ℝ} {p : ℝ × ℝ} (h : 0 < p.1) :
    capOf φ top g p = φ (g p) := if_pos h

theorem capOf_of_nonpos {φ : ℝ → ℝ} {top : ℝ} {p : ℝ × ℝ} (h : p.1 ≤ 0) :
    capOf φ top g p = top := if_neg (not_lt.2 h)

/-- The cap is the first graph wherever this one is at a height `≤ c`. -/
theorem capFun_of_le {p : ℝ × ℝ} (h : 0 < p.1) (hc : g p ≤ c) : capFun c g p = g p := by
  rw [capFun, capOf_of_pos h, cutFn_of_le hc]

theorem capFun_le {p : ℝ × ℝ} (h : 0 < p.1) : capFun c g p ≤ g p := by
  rw [capFun, capOf_of_pos h]; exact cutFn_le _ _

theorem min_le_capFun {p : ℝ × ℝ} (h : 0 < p.1) : min (g p) c ≤ capFun c g p := by
  rw [capFun, capOf_of_pos h]; exact min_le_cutFn _ _

theorem capFun_le_top (p : ℝ × ℝ) : capFun c g p ≤ cutTop c := by
  by_cases h : 0 < p.1
  · rw [capFun, capOf_of_pos h]; exact (isCut_cutFn c).le_top _
  · rw [capFun, capOf_of_nonpos (not_lt.1 h)]

/-- Every lower bound `m ≤ c` of the first graph is one of the cap. -/
theorem le_capFun {p : ℝ × ℝ} {m : ℝ} (hc : m ≤ c) (h : 0 < p.1 → m ≤ g p) :
    m ≤ capFun c g p := by
  by_cases hp : 0 < p.1
  · exact (le_min (h hp) hc).trans (min_le_capFun hp)
  · rw [capFun, capOf_of_nonpos (not_lt.1 hp)]; exact hc.trans (le_cutTop c)

theorem cuspFun_periodic (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ)) (r θ : ℝ) :
    cuspFun ρ g (r, θ + 2 * π) = cuspFun ρ g (r, θ) := by
  simp only [cuspFun, hper]

theorem capOf_periodic {φ : ℝ → ℝ} {top : ℝ} (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ))
    (r θ : ℝ) : capOf φ top g (r, θ + 2 * π) = capOf φ top g (r, θ) := by
  simp only [capOf, hper]

/-- The cusp is as smooth as the first graph, at each point off the axis: across the circle
`r = ρ` and across the rim. -/
theorem contDiffAt_cuspFun {n : ℕ∞} {p : ℝ × ℝ} (hp : p.1 ≠ 0) (hg : ContDiffAt ℝ n g p) :
    ContDiffAt ℝ n (cuspFun ρ g) p :=
  hg.add ((contDiffAt_cuspG hp).comp p contDiffAt_fst)

theorem capOf_eventuallyEq {φ : ℝ → ℝ} {top : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    capOf φ top g =ᶠ[𝓝 p] fun q => φ (g q) := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
  exact capOf_of_pos hq

/-- Near the axis the cap is the constant `top`. -/
theorem exists_capOf_eq_top {φ : ℝ → ℝ} {top : ℝ} (hφ : IsCut φ top)
    (hlim : Tendsto g (comap Prod.fst (𝓝[>] 0)) atTop) :
    ∃ r₀ > 0, ∀ p : ℝ × ℝ, p.1 < r₀ → capOf φ top g p = top := by
  obtain ⟨s₀, hs⟩ := hφ.eq_top
  obtain ⟨V, hV, hVs⟩ := mem_comap.1 (hlim.eventually (eventually_ge_atTop s₀))
  obtain ⟨ε, hε, hεV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hV
  refine ⟨ε, hε, fun p hp => ?_⟩
  by_cases h : 0 < p.1
  · rw [capOf_of_pos h]; exact hs _ (hVs (hεV ⟨h, hp⟩))
  · exact capOf_of_nonpos (not_lt.1 h)

/-- The cap is as smooth as the first graph off the axis. -/
theorem contDiffAt_capFun {n : ℕ∞} {p : ℝ × ℝ} (hp : 0 < p.1) (hg : ContDiffAt ℝ n g p) :
    ContDiffAt ℝ n (capFun c g) p :=
  ((contDiff_cutFn c).contDiffAt.comp p hg).congr_of_eventuallyEq (capOf_eventuallyEq hp)

/-- The cap is smooth on the axis `r = 0` too, where it is constant. -/
theorem contDiffOn_capFun {n : ℕ∞} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hlim : Tendsto g (comap Prod.fst (𝓝[>] 0)) atTop)
    (hg : ContDiffOn ℝ n g (U ∩ {p | 0 < p.1})) : ContDiffOn ℝ n (capFun c g) U := by
  obtain ⟨r₀, hr₀, h⟩ := exists_capOf_eq_top (isCut_cutFn c) hlim
  intro p hp
  by_cases hp0 : 0 < p.1
  · exact (contDiffAt_capFun hp0 (hg.contDiffAt ((hU.inter
      (isOpen_lt continuous_const continuous_fst)).mem_nhds ⟨hp, hp0⟩))).contDiffWithinAt
  · refine (contDiffAt_const (c := cutTop c)).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show p.1 < r₀ from (not_lt.1 hp0).trans_lt hr₀)] with q hq using h q hq

/-- The cap is the first graph near each point where this one is below `c`: across the rim. -/
theorem capFun_eventuallyEq {p : ℝ × ℝ} (hp : 0 < p.1) (hg : ContinuousAt g p) (hc : g p < c) :
    capFun c g =ᶠ[𝓝 p] g := by
  filter_upwards [hg.eventually (gt_mem_nhds hc),
    (isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q h1 h2
  exact capFun_of_le h2 h1.le

theorem hasFDerivAt_cuspFun (hρ : 0 < ρ) {p : ℝ × ℝ} (hp : 0 < p.1) {L : ℝ × ℝ →L[ℝ] ℝ}
    (hL : HasFDerivAt g L p) : ∃ L' : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (cuspFun ρ g) L' p ∧
      ∃ e ≤ 0, (p.1 < ρ / 2 → e = -(1 / p.1 ^ 2)) ∧ L' (1, 0) = L (1, 0) + e ∧
        L' (0, 1) = L (0, 1) := by
  obtain ⟨e, he, he0, he1⟩ := hasDerivAt_cuspG hρ hp
  refine ⟨_, hL.add (he.hasFDerivAt.comp p hasFDerivAt_fst), e, he0, he1, ?_, ?_⟩ <;> simp

theorem hasFDerivAt_capFun {p : ℝ × ℝ} (hp : 0 < p.1) {L : ℝ × ℝ →L[ℝ] ℝ}
    (hL : HasFDerivAt g L p) : ∃ L' : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (capFun c g) L' p ∧
      ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ L' (1, 0) = a * L (1, 0) ∧ L' (0, 1) = a * L (0, 1) := by
  refine ⟨_, ((hasDerivAt_cutFn c (g p)).hasFDerivAt.comp p hL).congr_of_eventuallyEq
    (capOf_eventuallyEq hp), 1 - Real.smoothTransition (g p - c),
    sub_nonneg.2 (Real.smoothTransition.le_one _),
    by linarith [Real.smoothTransition.nonneg (g p - c)], ?_, ?_⟩ <;> simp [mul_comm]

/-- The cusp of a space-like graph is space-like; for `δ` near the axis see `cuspFun_delta_ge`. -/
theorem isSpacelikeGraph_cuspFun (hρ : 0 < ρ) (hg : IsSpacelikeGraph g R) :
    IsSpacelikeGraph (cuspFun ρ g) R := by
  refine ⟨cuspFun_periodic hg.periodic, fun p hp hpR => ?_⟩
  obtain ⟨L, hL, hδ⟩ := hg.deriv p hp hpR
  obtain ⟨L', hL', e, he, -, h1, h2⟩ := hasFDerivAt_cuspFun hρ hp hL
  refine ⟨L', hL', ?_⟩
  rw [h1, h2, cusp_delta]; linarith

/-- Near the axis, for `r < ρ/2`, the cusp has `δ > 2/r²`. -/
theorem cuspFun_delta_ge (hρ : 0 < ρ) (hg : IsSpacelikeGraph g R) {p : ℝ × ℝ} (hp : 0 < p.1)
    (hpR : p.1 ≤ R) (hpρ : p.1 < ρ / 2) : ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (cuspFun ρ g) L p ∧
      2 / p.1 ^ 2 < spacelikeDelta (L (1, 0)) (L (0, 1)) p.1 := by
  obtain ⟨L, hL, hδ⟩ := hg.deriv p hp hpR
  obtain ⟨L', hL', e, he, he', h1, h2⟩ := hasFDerivAt_cuspFun hρ hp hL
  refine ⟨L', hL', ?_⟩
  rw [h1, h2, cusp_delta, he' hpρ, show (2 : ℝ) / p.1 ^ 2 = 2 * (1 / p.1 ^ 2) by ring]
  linarith

/-- The cap of a space-like graph is space-like off the axis; on the axis see
`isSpacelikeDiscGraph_capFun`. -/
theorem isSpacelikeGraph_capFun (hg : IsSpacelikeGraph g R) :
    IsSpacelikeGraph (capFun c g) R := by
  refine ⟨capOf_periodic hg.periodic, fun p hp hpR => ?_⟩
  obtain ⟨L, hL, hδ⟩ := hg.deriv p hp hpR
  obtain ⟨L', hL', a, h0, h1, e1, e2⟩ := hasFDerivAt_capFun (c := c) hp hL
  exact ⟨L', hL', by rw [e1, e2]; exact cap_delta hδ h0 h1⟩

/-- The same for the graphs of `GX.E0SpearCurves`, space-like by pieces. -/
theorem isPiecewiseSpacelikeGraph_cuspFun (hρ : 0 < ρ)
    (hg : E0SpearCurves.IsPiecewiseSpacelikeGraph g (stripSet R)) :
    E0SpearCurves.IsPiecewiseSpacelikeGraph (cuspFun ρ g) (stripSet R) := by
  obtain ⟨hper, ι, K, f, h1, h2, h3, h4⟩ := hg
  refine ⟨cuspFun_periodic hper, ι, K, fun i => cuspFun ρ (f i), h1, h2, h3, fun i p hp => ?_⟩
  obtain ⟨e, L, hL, hδ⟩ := h4 i p hp
  obtain ⟨L', hL', e', he, -, h1, h2⟩ := hasFDerivAt_cuspFun hρ hp.2.1 hL
  refine ⟨by simp only [cuspFun, e], L', hL', ?_⟩
  rw [h1, h2, cusp_delta]; linarith

theorem isPiecewiseSpacelikeGraph_capFun
    (hg : E0SpearCurves.IsPiecewiseSpacelikeGraph g (stripSet R)) :
    E0SpearCurves.IsPiecewiseSpacelikeGraph (capFun c g) (stripSet R) := by
  obtain ⟨hper, ι, K, f, h1, h2, h3, h4⟩ := hg
  refine ⟨capOf_periodic hper, ι, K, fun i => capFun c (f i), h1, h2, h3, fun i p hp => ?_⟩
  obtain ⟨e, L, hL, hδ⟩ := h4 i p hp
  obtain ⟨L', hL', a, h0, h1, e1, e2⟩ := hasFDerivAt_capFun (c := c) hp.2.1 hL
  refine ⟨by simp only [capFun, capOf, e], L', hL', ?_⟩
  rw [e1, e2]; exact cap_delta hδ h0 h1

/-- The same for the graphs of `GX.E0Surgery`, `C¹` by pieces. -/
theorem isPiecewise_cuspFun (hρ : 0 < ρ) (hg : IsPiecewiseSpacelikeGraph g (stripSet R)) :
    IsPiecewiseSpacelikeGraph (cuspFun ρ g) (stripSet R) := by
  obtain ⟨hper, ι, K, f, hf, hδ⟩ := hg
  refine ⟨cuspFun_periodic hper, ι, K, fun i => cuspFun ρ (f i),
    ⟨hf.closed, hf.cover, hf.locFinite, fun i p hp => ?_, fun i => ?_⟩, fun i p hp => ?_⟩
  · simp only [cuspFun, hf.eqOn i hp]
  · obtain ⟨U, hU, hKU, hfU⟩ := hf.contDiff i
    refine ⟨U ∩ {p | 0 < p.1}, hU.inter (isOpen_lt continuous_const continuous_fst),
      fun p hp => ⟨hKU hp, hp.2.1⟩, fun p hp => ?_⟩
    exact (contDiffAt_cuspFun (n := 1) (ne_of_gt hp.2)
      (hfU.contDiffAt (hU.mem_nhds hp.1))).contDiffWithinAt
  · obtain ⟨L', hL', e', he, -, h1, h2⟩ := hasFDerivAt_cuspFun hρ hp.2.1 (hf.hasFDerivAt hp)
    rw [hL'.fderiv, h1, h2, cusp_delta]; linarith [hδ i p hp]

theorem isPiecewise_capFun (hg : IsPiecewiseSpacelikeGraph g (stripSet R)) :
    IsPiecewiseSpacelikeGraph (capFun c g) (stripSet R) := by
  obtain ⟨hper, ι, K, f, hf, hδ⟩ := hg
  refine ⟨capOf_periodic hper, ι, K, fun i => capFun c (f i),
    ⟨hf.closed, hf.cover, hf.locFinite, fun i p hp => ?_, fun i => ?_⟩, fun i p hp => ?_⟩
  · simp only [capFun, capOf, hf.eqOn i hp]
  · obtain ⟨U, hU, hKU, hfU⟩ := hf.contDiff i
    refine ⟨U ∩ {p | 0 < p.1}, hU.inter (isOpen_lt continuous_const continuous_fst),
      fun p hp => ⟨hKU hp, hp.2.1⟩, fun p hp => ?_⟩
    exact (contDiffAt_capFun (n := 1) hp.2
      (hfU.contDiffAt (hU.mem_nhds hp.1))).contDiffWithinAt
  · obtain ⟨L', hL', a, h0, h1, e1, e2⟩ := hasFDerivAt_capFun (c := c) hp.2.1 (hf.hasFDerivAt hp)
    rw [hL'.fderiv, e1, e2]; exact cap_delta (hδ i p hp) h0 h1

theorem tendsto_cuspFun (hρ : 0 < ρ) {m : ℝ} (hR : 0 < R)
    (hm : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ R → m ≤ g p) :
    Tendsto (cuspFun ρ g) (comap Prod.fst (𝓝[>] 0)) atTop := by
  refine tendsto_atTop_add_left_of_le' _ m ?_ ((tendsto_cuspG hρ).comp tendsto_comap)
  filter_upwards [preimage_mem_comap (Ioo_mem_nhdsGT hR)] with p hp using hm p hp.1 hp.2.le

end Smooth

/-! ### §4 The height along `≤`, the cap over the closed disc, the spear -/

section Order

variable {g h : ℝ × ℝ → ℝ} {ρ R c v : ℝ}

/-- The height above the graph of `g` increases strictly along `≼` in `0 < r ≤ R`. This is what the
arguments with causal curves use; a space-like graph has it, and `g` need not be differentiable. -/
def HeightIncr (g : ℝ × ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ x y : E0, Le x y → 0 < rad x → rad y ≤ R → x ≠ y → height g x < height g y

theorem heightIncr_of_isSpacelikeGraph (hg : IsSpacelikeGraph g R) : HeightIncr g R :=
  fun _ _ hxy hx hy hne => height_lt_of_le hg hxy hx hy hne

theorem heightIncr_of_piecewise (hg : E0SpearCurves.IsPiecewiseSpacelikeGraph g (stripSet R)) :
    HeightIncr g R :=
  fun _ _ hxy hx hy hne => E0SpearCurves.height_lt_of_le_piecewise hg hxy hx hy hne

theorem height_cuspFun (g : ℝ × ℝ → ℝ) (ρ : ℝ) (x : E0) :
    height (cuspFun ρ g) x = height g x - cuspG ρ (rad x) := by
  simp only [height, heightAt, cuspFun]; ring

/-- The height above the cusp increases strictly along `≼`: it is the height above the first graph
minus a non-increasing function of `r`, and `r` does not decrease along `≼`. -/
theorem heightIncr_cuspFun (hρ : 0 < ρ) (hg : HeightIncr g R) : HeightIncr (cuspFun ρ g) R := by
  intro x y hxy hx hy hne
  rw [height_cuspFun, height_cuspFun]
  linarith [hg x y hxy hx hy hne, cuspG_antitone hρ hx (rad_le_of_le hxy)]

theorem height_capOf_of_pos {φ : ℝ → ℝ} {top : ℝ} {x : E0} (hx : 0 < rad x) :
    height (capOf φ top g) x = x.1 - φ (x.1 - height g x) := by
  simp only [height, heightAt]
  rw [capOf_of_pos (p := (rad x, Complex.arg x.2)) hx, sub_sub_cancel]

theorem height_capOf_of_axis {φ : ℝ → ℝ} {top : ℝ} {x : E0} (hx : rad x = 0) :
    height (capOf φ top g) x = x.1 - top := by
  simp only [height, heightAt]
  rw [capOf_of_nonpos (p := (rad x, Complex.arg x.2)) hx.le]

/-- The height above the cap increases strictly along `≼`, from the axis too. -/
theorem height_capOf_lt {φ : ℝ → ℝ} {top : ℝ} (hφ : IsCut φ top) (hg : HeightIncr g R) {x y : E0}
    (hxy : Le x y) (hy : rad y ≤ R) (hne : x ≠ y) :
    height (capOf φ top g) x < height (capOf φ top g) y := by
  have hτ := fst_lt_of_le_of_ne hxy hne
  have hr := rad_le_of_le hxy
  rcases (rad_nonneg x).lt_or_eq with hx | hx
  · have h1 := hg x y hxy hx hy hne
    rw [height_capOf_of_pos hx, height_capOf_of_pos (hx.trans_le hr)]
    rcases le_total (x.1 - height g x) (y.1 - height g y) with h | h
    · linarith [hφ.sub_le _ _ h]
    · linarith [hφ.mono h]
  · rw [height_capOf_of_axis hx.symm]
    rcases (rad_nonneg y).lt_or_eq with hy0 | hy0
    · rw [height_capOf_of_pos hy0]; linarith [hφ.le_top (y.1 - height g y)]
    · rw [height_capOf_of_axis hy0.symm]; linarith

/-- The height above the cap is continuous on the closed solid cylinder, axis included. -/
theorem continuousOn_height_capOf {φ : ℝ → ℝ} {top : ℝ} (hφ : IsCut φ top)
    (hlim : Tendsto g (comap Prod.fst (𝓝[>] 0)) atTop)
    (hc : ContinuousOn (height g) {x : E0 | 0 < rad x ∧ rad x ≤ R}) :
    ContinuousOn (height (capOf φ top g)) {x : E0 | rad x ≤ R} := by
  obtain ⟨r₀, hr₀, h⟩ := exists_capOf_eq_top hφ hlim
  intro x hx
  rcases (rad_nonneg x).lt_or_eq with hx0 | hx0
  · have h1 : ContinuousWithinAt (fun y : E0 => y.1 - φ (y.1 - height g y))
        {x : E0 | 0 < rad x ∧ rad x ≤ R} x :=
      continuous_fst.continuousWithinAt.sub (hφ.continuous.continuousAt.comp_continuousWithinAt
        (continuous_fst.continuousWithinAt.sub (hc x ⟨hx0, hx⟩)))
    have h2 : 𝓝[{x : E0 | rad x ≤ R}] x ≤ 𝓝[{x : E0 | 0 < rad x ∧ rad x ≤ R}] x := by
      refine nhdsWithin_le_iff.2 ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_lt continuous_const continuous_rad).mem_nhds hx0)] with y h1 h2 using ⟨h2, h1⟩
    refine (h1.congr (fun y hy => height_capOf_of_pos hy.1) (height_capOf_of_pos hx0)).mono_left h2
  · have : (fun y : E0 => y.1 - top) =ᶠ[𝓝 x] height (capOf φ top g) := by
      filter_upwards [(isOpen_lt continuous_rad continuous_const).mem_nhds
        (show rad x < r₀ by rw [← hx0]; exact hr₀)] with y hy
      simp only [height, heightAt]
      rw [h (rad y, Complex.arg y.2) hy]
    exact ((continuous_fst.sub continuous_const).continuousAt.congr this).continuousWithinAt

/-- **The cap is a space-like graph over the closed disc**, axis included, in the integrated sense
of `GX.E0Surgery.IsSpacelikeDiscGraph`: for every graph with a strictly increasing continuous height
and `τ₀ → +∞` at the axis, and every cut `φ`, `min(·, c)` included. -/
theorem isSpacelikeDiscGraph_capOf {φ : ℝ → ℝ} {top : ℝ} (hφ : IsCut φ top)
    (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ)) (hg : HeightIncr g R)
    (hc : ContinuousOn (height g) {x : E0 | 0 < rad x ∧ rad x ≤ R})
    (hlim : Tendsto g (comap Prod.fst (𝓝[>] 0)) atTop) :
    IsSpacelikeDiscGraph (capOf φ top g) R :=
  ⟨capOf_periodic hper, continuousOn_height_capOf hφ hlim hc,
    fun _ _ hxy hy hne => height_capOf_lt hφ hg hxy hy hne⟩

theorem isSpacelikeDiscGraph_capFun
    (hg : E0SpearCurves.IsPiecewiseSpacelikeGraph g (stripSet R))
    (hlim : Tendsto g (comap Prod.fst (𝓝[>] 0)) atTop) : IsSpacelikeDiscGraph (capFun c g) R :=
  isSpacelikeDiscGraph_capOf (isCut_cutFn c) hg.periodic (heightIncr_of_piecewise hg)
    (E0SpearCurves.continuousOn_height hg) hlim

/-! #### The two graphs in the spear -/

/-- The cusp lies above the head if the first graph does. -/
theorem graphSet_cuspFun_subset (hv : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ R → v + p.1 / 2 ≤ g p) :
    graphSet (cuspFun ρ g) R ⊆ E0BluntSpear.bspear v R := by
  rintro x ⟨h0, hR, hh⟩
  refine ⟨?_, h0, hR⟩
  have h1 := hv (rad x, Complex.arg x.2) h0 hR
  have h2 := le_cuspFun (g := g) (ρ := ρ) (p := (rad x, Complex.arg x.2)) h0.le
  simp only [height, heightAt] at hh
  simp only [fcoord]
  simp only at h1
  linarith

/-- The cap lies above the head if the first graph does and the level is above the rim of the
head. -/
theorem discGraphSet_capFun_subset (hc : v + R / 2 ≤ c)
    (hv : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ R → v + p.1 / 2 ≤ g p) :
    discGraphSet (capFun c g) R ⊆ E0Spear.spear v R := by
  rintro x ⟨hxR, hh⟩
  refine ⟨?_, hxR⟩
  have h1 := le_capFun (g := g) (c := c) (p := (rad x, Complex.arg x.2)) (m := v + rad x / 2)
    (by linarith) fun h => hv (rad x, Complex.arg x.2) h hxR
  simp only [height, heightAt] at hh
  simp only [fcoord]
  linarith

/-- The cusp in the form that `GX.E0SpearCurves` counts with. -/
theorem isSpearGraph_cuspFun (hR : 0 < R) (hρ : 0 < ρ)
    (hg : E0SpearCurves.IsPiecewiseSpacelikeGraph g (stripSet R))
    (hv : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ R → v + p.1 / 2 ≤ g p) :
    E0SpearCurves.IsSpearGraph (E0BluntSpear.bspear v R) {x | 0 < rad x ∧ rad x ≤ R}
      (graphSet (cuspFun ρ g) R) (cuspFun ρ g) v R :=
  E0SpearCurves.isSpearGraph_punctured hR (isPiecewiseSpacelikeGraph_cuspFun hρ hg)
    (graphSet_cuspFun_subset hv)

/-- The cap in the form that `GX.E0SpearCurves` counts with. -/
theorem isSpearGraph_capFun (hR : 0 < R)
    (hg : E0SpearCurves.IsPiecewiseSpacelikeGraph g (stripSet R))
    (hlim : Tendsto g (comap Prod.fst (𝓝[>] 0)) atTop) (hc : v + R / 2 ≤ c)
    (hv : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ R → v + p.1 / 2 ≤ g p) :
    E0SpearCurves.IsSpearGraph (E0Spear.spear v R) {x | rad x ≤ R}
      (discGraphSet (capFun c g) R) (capFun c g) v R :=
  E0SpearCurves.isSpearGraph_disc hR (isPiecewiseSpacelikeGraph_capFun hg)
    (isSpacelikeDiscGraph_capFun hg hlim).continuousOn (discGraphSet_capFun_subset hc hv)

/-- **The region between two graphs over a closed annulus is compact.** -/
theorem isCompact_between {ε : ℝ} (hε : 0 < ε)
    (hg : ContinuousOn (height g) {x : E0 | 0 < rad x ∧ rad x ≤ R})
    (hh : ContinuousOn (height h) {x : E0 | 0 < rad x ∧ rad x ≤ R}) :
    IsCompact {x : E0 | ε ≤ rad x ∧ rad x ≤ R ∧ 0 ≤ height g x ∧ height h x ≤ 0} := by
  set K : Set ℂ := Metric.closedBall 0 R ∩ {z | ε ≤ ‖z‖} with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 R).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hb : ∀ f : ℝ × ℝ → ℝ, ContinuousOn (height f) {x : E0 | 0 < rad x ∧ rad x ≤ R} →
      ContinuousOn (fun z : ℂ => -height f ((0 : ℝ), z)) K := fun f hf => by
    refine (hf.comp (Continuous.continuousOn (by fun_prop)) fun z hz => ?_).neg
    exact ⟨hε.trans_le hz.2, by simpa [rad] using hz.1⟩
  have he : ∀ (f : ℝ × ℝ → ℝ) (x : E0), -height f ((0 : ℝ), x.2) = x.1 - height f x := fun f x => by
    simp only [height, heightAt, rad]; ring
  have him : IsCompact ((fun q : ℂ × ℝ => ((-height g ((0 : ℝ), q.1) +
      q.2 * (-height h ((0 : ℝ), q.1) - -height g ((0 : ℝ), q.1)), q.1) : E0)) ''
      (K ×ˢ Icc 0 1)) := by
    refine (hKc.prod isCompact_Icc).image_of_continuousOn ?_
    have h1 := (hb g hg).comp (continuousOn_fst (s := K ×ˢ Icc (0 : ℝ) 1)) fun q hq => hq.1
    have h2 := (hb h hh).comp (continuousOn_fst (s := K ×ˢ Icc (0 : ℝ) 1)) fun q hq => hq.1
    exact (h1.add (continuousOn_snd.mul (h2.sub h1))).prodMk continuousOn_fst
  by_cases hempty : ∀ x : E0, ¬ (ε ≤ rad x ∧ rad x ≤ R ∧ 0 ≤ height g x ∧ height h x ≤ 0)
  · convert isCompact_empty using 1
    exact eq_empty_of_forall_notMem hempty
  have hcl : IsClosed {q : E0 | q.2 ∈ K} := hKc.isClosed.preimage continuous_snd
  have hset : {x : E0 | ε ≤ rad x ∧ rad x ≤ R ∧ 0 ≤ height g x ∧ height h x ≤ 0} =
      {x : E0 | x.2 ∈ K} ∩ {x : E0 | -height g ((0 : ℝ), x.2) ≤ x.1} ∩
        {x : E0 | x.1 ≤ -height h ((0 : ℝ), x.2)} := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, hK, Metric.mem_closedBall, dist_zero_right, he]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h2, h1⟩, by linarith⟩, by linarith⟩
    · rintro ⟨⟨⟨h2, h1⟩, h3⟩, h4⟩
      exact ⟨h1, h2, by linarith, by linarith⟩
  refine him.of_isClosed_subset ?_ ?_
  · rw [hset]
    have h1 : ContinuousOn (fun x : E0 => -height g ((0 : ℝ), x.2)) {x : E0 | x.2 ∈ K} :=
      (hb g hg).comp continuousOn_snd fun x hx => hx
    have h2 : ContinuousOn (fun x : E0 => -height h ((0 : ℝ), x.2)) {x : E0 | x.2 ∈ K} :=
      (hb h hh).comp continuousOn_snd fun x hx => hx
    have h3 := (h1.sub (continuousOn_fst (s := {x : E0 | x.2 ∈ K}))).preimage_isClosed_of_isClosed
      hcl isClosed_Iic (t := Iic 0)
    have h4 := ((continuousOn_fst (s := {x : E0 | x.2 ∈ K})).sub h2).preimage_isClosed_of_isClosed
      hcl isClosed_Iic (t := Iic 0)
    convert h3.inter h4 using 1
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Iic, sub_nonpos]
    tauto
  · rintro x hx
    rw [hset] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    simp only [mem_setOf_eq] at h1 h2 h3
    rcases h2.lt_or_eq with h4 | h4
    · have hpos : 0 < -height h ((0 : ℝ), x.2) - -height g ((0 : ℝ), x.2) :=
        sub_pos.2 (h4.trans_le h3)
      refine ⟨(x.2, (x.1 - -height g ((0 : ℝ), x.2)) /
        (-height h ((0 : ℝ), x.2) - -height g ((0 : ℝ), x.2))), ⟨h1, ?_, ?_⟩, Prod.ext ?_ rfl⟩
      · exact div_nonneg (by linarith) hpos.le
      · rw [div_le_one hpos]; linarith
      · simp only
        rw [div_mul_cancel₀ _ hpos.ne']; ring
    · exact ⟨(x.2, 0), ⟨h1, by simp⟩, Prod.ext (by simp only [zero_mul, add_zero]; exact h4) rfl⟩

end Order

/-! ### §5 Lengths: the cusp against the first graph, and at the axis -/

section Length

variable {g : ℝ × ℝ → ℝ} {ρ R : ℝ}

/-- A graph space-like and `C¹` near `0 < r ≤ R` is uniformly space-like near each point of the
strip, the hypothesis of this section. A Lipschitz graph may have it too. -/
theorem unif_of_isSpacelikeGraph (hg : IsSpacelikeGraph g R) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hRU : stripSet R ⊆ U) (hC : ContDiffOn ℝ 1 g U) : UnifSpacelike g R := by
  refine unifSpacelike_of_piecewise ⟨hg.periodic, Unit, _, _, isPiecewiseC1_single hU hRU hC,
    fun _ p hp => ?_⟩
  obtain ⟨L, hL, h⟩ := hg.deriv p hp.2.1 hp.2.2
  rw [hL.fderiv]; exact h

/-- The square of a chord of the cusp is that of the chord of the first graph plus
`−2 Δg Δr ≥ 0`. -/
theorem minkQ_cusp_sub (a b : Strip R) :
    Causal.Flat.minkQ (graphDev (cuspFun ρ g) R a - graphDev (cuspFun ρ g) R b) =
      Causal.Flat.minkQ (graphDev g R a - graphDev g R b) -
        2 * (cuspG ρ a.1.1 - cuspG ρ b.1.1) * (a.1.1 - b.1.1) := by
  unfold graphDev
  rw [minkQ_graphDev_sub, minkQ_graphDev_sub]
  simp only [cuspFun]; ring

theorem cuspG_sub_mul_nonpos (hρ : 0 < ρ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (cuspG ρ r - cuspG ρ s) * (r - s) ≤ 0 := by
  rcases le_total r s with h | h
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (cuspG_antitone hρ hr h)) (by linarith)
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (cuspG_antitone hρ hs h)) (by linarith)

theorem minkQ_le_minkQ_cusp (hρ : 0 < ρ) (a b : Strip R) :
    Causal.Flat.minkQ (graphDev g R a - graphDev g R b) ≤
      Causal.Flat.minkQ (graphDev (cuspFun ρ g) R a - graphDev (cuspFun ρ g) R b) := by
  rw [minkQ_cusp_sub]; linarith [cuspG_sub_mul_nonpos hρ a.2.1 b.2.1]

/-- The cusp is uniformly space-like near each point, for a Lipschitz graph too. -/
theorem unifSpacelike_cuspFun (hρ : 0 < ρ) (hU : UnifSpacelike g R) :
    UnifSpacelike (cuspFun ρ g) R := by
  intro x
  obtain ⟨W, hW, κ, hκ, hWκ⟩ := hU x
  obtain ⟨L, T, hT, hL⟩ :=
    (contDiffAt_cuspG (ρ := ρ) (n := 1) x.2.1.ne').exists_lipschitzOnWith
  set w : Causal.Minkowski 2 := btzPaperDev (1, 0, 0) with hw
  set A : ℝ := 1 + L * ‖rCoordL‖ * ‖w‖ with hA
  have hA0 : 0 < A := by positivity
  have hrT : {q : Strip R | q.1.1 ∈ T} ∈ 𝓝 x :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hT
  refine ⟨W ∩ {q | q.1.1 ∈ T}, inter_mem hW hrT, κ / A ^ 2, by positivity, fun a ha b hb => ?_⟩
  have h1 : graphDev (cuspFun ρ g) R a - graphDev (cuspFun ρ g) R b =
      (graphDev g R a - graphDev g R b) + (cuspG ρ a.1.1 - cuspG ρ b.1.1) • w := by
    have h : ∀ q : Strip R, graphDev (cuspFun ρ g) R q = graphDev g R q + cuspG ρ q.1.1 • w := by
      intro q
      simp only [graphDev, graphMap, cuspFun, btzPaperDev, hw]
      refine Prod.ext (by simp; ring) ?_
      ext i
      fin_cases i
      · simp; ring
      · simp
    rw [h, h, sub_smul]; abel
  have h2 : |a.1.1 - b.1.1| ≤ ‖rCoordL‖ * ‖graphDev g R a - graphDev g R b‖ := by
    have := rCoordL.le_opNorm (graphDev g R a - graphDev g R b)
    rwa [map_sub, graphDev, graphDev, rCoordL_btzPaperDev, rCoordL_btzPaperDev,
      Real.norm_eq_abs] at this
  have h3 : |cuspG ρ a.1.1 - cuspG ρ b.1.1| ≤ L * |a.1.1 - b.1.1| := by
    have := hL.dist_le_mul _ ha.2 _ hb.2
    rwa [Real.dist_eq, Real.dist_eq] at this
  have h4 : ‖graphDev (cuspFun ρ g) R a - graphDev (cuspFun ρ g) R b‖ ≤
      A * ‖graphDev g R a - graphDev g R b‖ := by
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hA]
    have := mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_left h2 L.2)) (norm_nonneg w)
    linarith
  have h5 := hWκ a ha.1 b hb.1
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  refine le_trans ?_ (h5.trans (minkQ_le_minkQ_cusp hρ a b))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [mul_pow] at h6
  nlinarith [mul_le_mul_of_nonneg_left h6 hκ.le]

/-- A path of the strip with Lipschitz coordinates has a Lipschitz development, on every locally
Lipschitz graph. -/
theorem exists_lipschitzWith_dev (hg : LocallyLipschitzOn (stripSet R) g) {x y : Strip R}
    (γ : Path x y) {K : NNReal} (hK : LipschitzWith K fun t => (γ.extend t : ℝ × ℝ)) :
    ∃ K' : NNReal, LipschitzWith K' fun t => graphDev g R (γ.extend t) := by
  have hloc : LocallyLipschitzOn (stripSet R) fun p => btzPaperDev (graphMap g p) := fun p hp => by
    obtain ⟨L, ε, hε, hL⟩ := exists_lipschitzOnWith_dev_nhds hg hp
    exact ⟨L, _, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hε))
      self_mem_nhdsWithin, hL⟩
  have hcpt : IsCompact (Subtype.val '' range γ : Set (ℝ × ℝ)) :=
    (isCompact_range γ.continuous).image continuous_subtype_val
  obtain ⟨L, hL⟩ := (hloc.mono (by rintro _ ⟨z, -, rfl⟩; exact z.2)).exists_lipschitzOnWith_of_compact
    hcpt
  exact ⟨_, lipschitzOnWith_univ.1 (hL.comp hK.lipschitzOnWith fun t _ =>
    ⟨γ.extend t, ⟨projIcc 0 1 zero_le_one t, rfl⟩, rfl⟩)⟩

/-- **The vertical projection of the cusp to the first graph does not increase lengths**, path by
path, over the strip. -/
theorem pathLength_le_cusp (hρ : 0 < ρ) (hg : LocallyLipschitzOn (stripSet R) g) {x y : Strip R}
    (γ : Path x y) :
    Causal.Flat.pathLength (fun (_ : Strip R) z => graphDev g R z) γ ≤
      Causal.Flat.pathLength (fun (_ : Strip R) z => graphDev (cuspFun ρ g) R z) γ := by
  by_cases hγ : Causal.Flat.IsLocLip (fun (_ : Strip R) z => graphDev (cuspFun ρ g) R z) γ.extend
  swap
  · rw [Causal.Flat.pathLength_of_not_isLocLip _ hγ]; exact le_top
  obtain ⟨m, -, -, K, hK⟩ := path_coords γ hγ
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzWith_dev hg γ hK
  obtain ⟨K₂, hK₂⟩ := (Causal.Flat.isLocLip_pulled_iff _ γ).1 hγ
  rw [Causal.Flat.pathLength_of_isLocLip _ ((Causal.Flat.isLocLip_pulled_iff _ γ).2 ⟨_, hK₁⟩),
    Causal.Flat.pathLength_of_isLocLip _ hγ, Causal.Flat.localLength_pulled,
    Causal.Flat.localLength_pulled]
  unfold Causal.Flat.lorentzLength
  refine MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_ae ?_)
  filter_upwards [hK₁.ae_differentiableAt_real, hK₂.ae_differentiableAt_real] with t h1 h2
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  refine le_of_tendsto_of_tendsto'
    ((Causal.Flat.continuous_minkQ.tendsto _).comp (hasDerivAt_iff_tendsto_slope.1 h1.hasDerivAt))
    ((Causal.Flat.continuous_minkQ.tendsto _).comp (hasDerivAt_iff_tendsto_slope.1 h2.hasDerivAt))
    fun s => ?_
  simp only [comp_apply, slope_def_module, Causal.Flat.minkQ_smul]
  exact mul_le_mul_of_nonneg_left (minkQ_le_minkQ_cusp hρ _ _) (sq_nonneg _)

theorem edist_le_edist_cusp (hρ : 0 < ρ) (hg : LocallyLipschitzOn (stripSet R) g) (x y : Strip R) :
    edist ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm x)
        ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm y) ≤
      edist ((Causal.Flat.PulledLength.toSpace (graphDev (cuspFun ρ g) R)).symm x)
        ((Causal.Flat.PulledLength.toSpace (graphDev (cuspFun ρ g) R)).symm y) :=
  le_iInf fun γ => (iInf_le _ γ).trans (pathLength_le_cusp hρ hg γ)

/-- **The cusp is long near the axis**: almost everywhere, the density of a path of the cusp at
`r < ρ/2` is at least `|r′|/r`. -/
theorem ae_log_le_density (hρ : 0 < ρ) (hU : UnifSpacelike g R) {x y : Strip R} (γ : Path x y)
    (hγ : Causal.Flat.IsLocLip (fun (_ : Strip R) z => graphDev (cuspFun ρ g) R z) γ.extend) :
    ∀ᵐ t, (γ.extend t : ℝ × ℝ).1 < ρ / 2 → ∃ r' : ℝ,
      HasDerivAt (fun s => (γ.extend s : ℝ × ℝ).1) r' t ∧
      ENNReal.ofReal (|r'| / (γ.extend t : ℝ × ℝ).1) ≤
        Causal.Flat.localDensity (fun (_ : Strip R) z => graphDev (cuspFun ρ g) R z) γ.extend t := by
  obtain ⟨K, hK⟩ := (Causal.Flat.isLocLip_pulled_iff _ γ).1 hγ
  filter_upwards [hK.ae_differentiableAt_real] with t ht hr
  set Γ : ℝ → Causal.Minkowski 2 := fun s => graphDev (cuspFun ρ g) R (γ.extend s) with hΓ
  set r : ℝ → ℝ := fun s => (γ.extend s : ℝ × ℝ).1 with hrdef
  have hr0 : 0 < r t := (γ.extend t).2.1
  have hΓd : HasDerivAt Γ (deriv Γ t) t := ht.hasDerivAt
  have hrd : HasDerivAt r (rCoordL (deriv Γ t)) t := by
    have h := rCoordL.hasFDerivAt.comp_hasDerivAt t hΓd
    have e : r = rCoordL ∘ Γ := by
      funext s
      simp only [comp_apply, hΓ, graphDev, rCoordL_btzPaperDev, graphMap, hrdef]
    rw [e]; exact h
  set r' := rCoordL (deriv Γ t)
  refine ⟨r', hrd, ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)⟩
  rw [div_pow, sq_abs]
  obtain ⟨W, hW, κ, hκ, hWκ⟩ := hU (γ.extend t)
  have hsl := hasDerivAt_iff_tendsto_slope.1 hrd
  have hsΓ := (Causal.Flat.continuous_minkQ.tendsto _).comp (hasDerivAt_iff_tendsto_slope.1 hΓd)
  have hrc : Tendsto r (𝓝[≠] t) (𝓝 (r t)) := hrd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s => slope r t s ^ 2 / (r s * r t)) (𝓝[≠] t)
      (𝓝 (r' ^ 2 / (r t * r t))) :=
    (hsl.pow 2).div (hrc.mul_const _) (by positivity)
  rw [← sq] at hlim
  refine le_of_tendsto_of_tendsto hlim hsΓ ?_
  filter_upwards [nhdsWithin_le_nhds (γ.continuous_extend.continuousAt.preimage_mem_nhds hW),
    hrc.eventually (gt_mem_nhds hr)] with s hs hsρ
  have hs0 : 0 < r s := (γ.extend s).2.1
  have h1 := hWκ _ hs _ (mem_of_mem_nhds hW)
  have h2 : 0 ≤ Causal.Flat.minkQ (graphDev g R (γ.extend s) - graphDev g R (γ.extend t)) :=
    le_trans (by positivity) h1
  have h3 := minkQ_cusp_sub (ρ := ρ) (g := g) (γ.extend s) (γ.extend t)
  rw [cuspG_of_le hρ (le_of_lt hsρ), cuspG_of_le hρ (le_of_lt hr)] at h3
  have h4 : (1 / r s - 1 / r t) * (r s - r t) = -((r s - r t) ^ 2 / (r s * r t)) := by
    field_simp; ring
  have h5 : (r s - r t) ^ 2 / (r s * r t) ≤ Causal.Flat.minkQ (Γ s - Γ t) := by
    have h6 : 0 ≤ (r s - r t) ^ 2 / (r s * r t) := by positivity
    simp only [hΓ]
    rw [h3, mul_assoc, h4]; linarith
  simp only [comp_apply]
  rw [slope_def_field, slope_def_module (f := Γ), Causal.Flat.minkQ_smul, div_pow, inv_pow]
  have h7 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 (sq_nonneg (s - t)))
  calc _ = ((s - t) ^ 2)⁻¹ * ((r s - r t) ^ 2 / (r s * r t)) := by
        rw [div_div, mul_comm ((s - t) ^ 2), ← div_div, div_eq_inv_mul _ ((s - t) ^ 2)]
    _ ≤ _ := h7

/-- **The estimate of `log r` near the axis**, for every path of the cusp, wherever it goes: with
`ℓ < ρ/2`, `|log min(r(b), ℓ) − log min(r(a), ℓ)|` is at most the length over `(a, b]`. -/
theorem log_min_le_localLength (hρ : 0 < ρ) (hU : UnifSpacelike g R) {x y : Strip R} (γ : Path x y)
    (hγ : Causal.Flat.IsLocLip (fun (_ : Strip R) z => graphDev (cuspFun ρ g) R z) γ.extend)
    {l : ℝ} (hl : 0 < l) (hlρ : l < ρ / 2) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal |Real.log (min (γ.extend b : ℝ × ℝ).1 l) -
        Real.log (min (γ.extend a : ℝ × ℝ).1 l)| ≤
      Causal.Flat.localLength (fun (_ : Strip R) z => graphDev (cuspFun ρ g) R z)
        γ.extend a b := by
  obtain ⟨m, hm, hmt, C₀, hC₀⟩ := path_coords γ hγ
  set r : ℝ → ℝ := fun t => (γ.extend t : ℝ × ℝ).1 with hrdef
  have hr : LipschitzWith C₀ r := (LipschitzWith.prod_fst.comp hC₀).weaken (by simp)
  have hrm : LipschitzWith C₀ fun t => min (r t) l := (hr.min_const l)
  have hm' : 0 < min m l := lt_min hm hl
  obtain ⟨K₁, hK₁⟩ := (Real.contDiffOn_log.mono (fun z (hz : z ∈ Icc (min m l) l) =>
    (hm'.trans_le hz.1).ne')).exists_lipschitzOnWith one_ne_zero (convex_Icc _ l) isCompact_Icc
  have hf : LipschitzWith (K₁ * C₀) fun t => Real.log (min (r t) l) :=
    lipschitzOnWith_univ.1 (hK₁.comp hrm.lipschitzOnWith fun t _ =>
      ⟨min_le_min_right l (hmt t), min_le_right _ _⟩)
  have key := le_localLength_of_lipschitzOnWith
    (fun (_ : Strip R) z => graphDev (cuspFun ρ g) R z) γ.extend hab zero_le_one
    (hf.lipschitzOnWith (s := Icc a b)) ?_
  · simpa only [one_mul] using key
  filter_upwards [ae_log_le_density hρ hU γ hγ, hf.ae_differentiableAt_real] with t h1 h2 _
  rw [one_mul]
  rcases lt_or_ge l (r t) with h | h
  · have : (fun s => Real.log (min (r s) l)) =ᶠ[𝓝 t] fun _ => Real.log l := by
      filter_upwards [hr.continuous.continuousAt.eventually (lt_mem_nhds h)] with s hs
      rw [min_eq_right (le_of_lt hs)]
    rw [this.deriv_eq]; simp
  · obtain ⟨r', hr', hd⟩ := h1 (h.trans_lt hlρ)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hd
    have hr0 : 0 < r t := (γ.extend t).2.1
    have hlog := hr'.log hr0.ne'
    rw [show |r'| / (γ.extend t : ℝ × ℝ).1 = |r' / r t| by rw [abs_div, abs_of_pos hr0]]
    refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h2.hasDerivAt).abs
      (hasDerivAt_iff_tendsto_slope.1 hlog).abs (Eventually.of_forall fun s => ?_)
    simp only [slope_def_field, abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    have hs0 : 0 < r s := (γ.extend s).2.1
    rw [min_eq_left h]
    show |Real.log (min (r s) l) - Real.log (r t)| ≤ |Real.log (r s) - Real.log (r t)|
    rcases le_total (r s) l with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h']
      have e1 := Real.log_le_log hr0 h
      have e2 := Real.log_le_log hl h'
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- The same for the distance of the cusp. -/
theorem log_min_le_edist (hρ : 0 < ρ) (hU : UnifSpacelike g R) {l : ℝ} (hl : 0 < l)
    (hlρ : l < ρ / 2) (x y : Causal.Flat.PulledLength (graphDev (cuspFun ρ g) R)) :
    ENNReal.ofReal |Real.log (min (Causal.Flat.PulledLength.toSpace
        (graphDev (cuspFun ρ g) R) y : ℝ × ℝ).1 l) -
      Real.log (min (Causal.Flat.PulledLength.toSpace
        (graphDev (cuspFun ρ g) R) x : ℝ × ℝ).1 l)| ≤ edist x y := by
  refine le_edist_of_forall_path fun γ hγ => ?_
  rw [Causal.Flat.pathLength_of_isLocLip _ hγ]
  have := log_min_le_localLength hρ hU γ hγ hl hlρ zero_le_one
  rwa [Path.extend_zero, Path.extend_one] at this

/-! #### In an `𝔼₀`-manifold -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace E0Y M] [HasGroupoid M e0Groupoid]
  [T2Space M] [ConnectedSpace M] {W : Set E0Y} {ψ : E0Y → M}

/-- **The vertical projection `Σ* → Σ` is `1`-Lipschitz** for the induced lengths of the two
surfaces, in a connected `𝔼₀`-manifold, in a chart that contains both graphs. -/
theorem edist_toSigmaLen_le_cusp (hρ : 0 < ρ) (h : IsGraphChart W ψ g R)
    (h' : IsGraphChart W ψ (cuspFun ρ g) R) (hg : LocallyLipschitzOn (stripSet R) g)
    (x y : Strip R) :
    edist (toSigmaLen h ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm x))
        (toSigmaLen h ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm y)) ≤
      edist (toSigmaLen h' ((Causal.Flat.PulledLength.toSpace (graphDev (cuspFun ρ g) R)).symm x))
        (toSigmaLen h' ((Causal.Flat.PulledLength.toSpace (graphDev (cuspFun ρ g) R)).symm y)) := by
  refine le_of_forall_gt fun d hd => ?_
  obtain ⟨b, hb, hb'⟩ := exists_lift_edist_lt h' _ _ d hd
  obtain ⟨k, hk⟩ := exists_shift_of_toSigma_eq h' (a := Causal.Flat.PulledLength.toSpace _ b)
    (b := y) hb
  have e : toSigmaLen h ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm y) =
      toSigmaLen h ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm
        (Causal.Flat.PulledLength.toSpace _ b)) := by
    rw [hk]; exact toSigma_shift h k _
  rw [e]
  exact ((edist_toSigmaLen_le h _ _).trans (edist_le_edist_cusp hρ hg _ _)).trans_lt hb'

/-- **The cusp is complete**, with its rim, for every uniformly space-like first graph (Lipschitz
allowed): a Cauchy sequence stays at `r ≥ r₀ > 0` by the estimate of `log r`, and the part
`r₀ ≤ r ≤ R` is compact. -/
theorem completeSpace_sigma_cusp (hρ : 0 < ρ) (hU : UnifSpacelike g R)
    (h : IsGraphChart W ψ (cuspFun ρ g) R) :
    CompleteSpace (Causal.Flat.InducedLengthSpace 2 (sigmaIn M ψ (cuspFun ρ g) R)) := by
  set G := cuspFun ρ g with hG
  have hUG : UnifSpacelike G R := unifSpacelike_cuspFun hρ hU
  set l := ρ / 4 with hl
  have hl0 : 0 < l := by positivity
  have hlρ : l < ρ / 2 := by rw [hl]; linarith
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hlift : ∀ n, ∃ q : Strip R, q.1.2 ∈ Icc 0 (2 * π) ∧
      toSigmaLen h ((Causal.Flat.PulledLength.toSpace (graphDev G R)).symm q) = u n := fun n => by
    obtain ⟨a, ha⟩ := surjective_toSigmaLen h (u n)
    obtain ⟨k, hk⟩ := exists_int_sub_mem_Icc (Causal.Flat.PulledLength.toSpace _ a).1.2
    refine ⟨stripShift (-k) (Causal.Flat.PulledLength.toSpace _ a), ?_, ?_⟩
    · show _ + ((-k : ℤ) : ℝ) * (2 * π) ∈ _
      rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]; exact hk
    · rw [← ha]; exact toSigma_shift h _ _
  choose q hqθ hq using hlift
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu 1 one_pos
  set r₀ := min (q N).1.1 l * Real.exp (-(1 / 1)) with hr₀
  have hr₀0 : 0 < r₀ := mul_pos (lt_min (q N).2.1 hl0) (Real.exp_pos _)
  have hlow : ∀ n, N ≤ n → r₀ ≤ (q n).1.1 := fun n hn => by
    have h1 : edist (toSigmaLen h ((Causal.Flat.PulledLength.toSpace (graphDev G R)).symm (q N)))
        (u n) < 1 := by rw [hq N]; exact hN N le_rfl n hn
    obtain ⟨b, hb, hb'⟩ := exists_lift_edist_lt h _ _ _ h1
    have h2 := (log_min_le_edist hρ hU hl0 hlρ _ b).trans hb'.le
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one, ← one_mul |_|] at h2
    have h3 := le_of_abs_log_sub_le (lt_min (q N).2.1 hl0)
      (lt_min (Causal.Flat.PulledLength.toSpace _ b).2.1 hl0) one_pos h2
    obtain ⟨k, hk⟩ := exists_shift_of_toSigma_eq h (a := Causal.Flat.PulledLength.toSpace _ b)
      (b := q n) (hb.trans (hq n).symm)
    rw [hk]; exact h3.trans (min_le_left _ _)
  have hcpt : IsCompact (Icc r₀ R ×ˢ Icc 0 (2 * π)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p, hp, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun n => (q (n + N)).1) fun n =>
    ⟨⟨hlow _ (Nat.le_add_left _ _), (q _).2.2⟩, hqθ _⟩
  set a : Strip R := ⟨p, hr₀0.trans_le hp.1.1, hp.1.2⟩ with ha
  have hlim' : Tendsto (fun n => q (φ n + N)) atTop (𝓝 a) := tendsto_subtype_rng.2 hlim
  have h1 := ((continuous_toSpace_symm (locallyLipschitzOn_of_unif hUG)).tendsto a).comp hlim'
  have hQc : Continuous (toSigmaLen h) :=
    LipschitzWith.continuous (K := 1) fun x y => by
      rw [ENNReal.coe_one, one_mul]; exact edist_toSigmaLen_le h x y
  have h2 := (hQc.tendsto _).comp h1
  have h3 : Tendsto (fun n => φ n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hφ.tendsto_atTop
  exact ⟨_, tendsto_nhds_of_cauchySeq_of_subseq hu h3 (h2.congr fun n => hq _)⟩

/-- The cusp in `𝔼₀` itself: complete, and its length refines its topology. -/
theorem completeSpace_graphE0_cusp (hρ : 0 < ρ) (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ))
    (hU : UnifSpacelike g R) :
    CompleteSpace (Causal.Flat.InducedLengthSpace 2 (regSet e0Open (graphE0 (cuspFun ρ g) R))) ∧
      Continuous fun x : Causal.Flat.InducedLengthSpace 2
        (regSet e0Open (graphE0 (cuspFun ρ g) R)) =>
          Causal.Flat.InducedLengthSpace.toSubtype x := by
  have hUG := unifSpacelike_cuspFun hρ hU
  obtain ⟨W, ψ, h, he⟩ := exists_isGraphChart_e0Open (g := cuspFun ρ g) (R := R)
    (cuspFun_periodic hper) (locallyLipschitzOn_of_unif hUG).continuousOn
  rw [← he]
  exact ⟨completeSpace_sigma_cusp hρ hU h,
    continuous_toSubtype_sigma h (continuous_toSpace_of_unif hUG)⟩

end Length

/-! ### §6 The level of a cap, and the circles -/

section Level

variable {g : ℝ × ℝ → ℝ} {R : ℝ}

/-- **A cap may be taken over a disc as small as wanted**: for `ε > 0`, every high level `c` is above
the graph over `ε ≤ r ≤ R`, so the cap differs from the graph over `r < ε` only. -/
theorem exists_level (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ)) (hc : ContinuousOn g (stripSet R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀, ∀ c, c₀ ≤ c → ∀ p : ℝ × ℝ, ε ≤ p.1 → p.1 ≤ R → g p < c ∧ capFun c g p = g p := by
  obtain ⟨B, -, hB⟩ := exists_bound_annulus hc (fun n p => periodic_int hper n p.1 p.2) hε
  refine ⟨B + 1, fun c hBc p h1 h2 => ?_⟩
  have h3 := (le_abs_self _).trans (hB p h1 h2)
  exact ⟨by linarith, capFun_of_le (hε.trans_le h1) (by linarith)⟩

/-- **An arc of the circle `r = const` of a graph has the length `r |Δθ|` at most, whatever the
graph**: a path that would enter a cap can be led along its circle. -/
theorem edist_circle_le (hU : UnifSpacelike g R) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (θ₁ θ₂ : ℝ) :
    edist ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm ⟨(r, θ₁), hr, hrR⟩)
        ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm ⟨(r, θ₂), hr, hrR⟩) ≤
      ENNReal.ofReal (r * |θ₂ - θ₁|) := by
  set x : Strip R := ⟨(r, θ₁), hr, hrR⟩
  set y : Strip R := ⟨(r, θ₂), hr, hrR⟩
  obtain ⟨K, hK⟩ := exists_lipschitzWith_dev (locallyLipschitzOn_of_unif hU) (stripSegment x y)
    (lipschitzWith_stripSegment x y)
  refine (iInf_le _ (stripSegment x y)).trans ((Causal.Flat.pathLength_of_isLocLip _
    ((Causal.Flat.isLocLip_pulled_iff (graphDev g R) (stripSegment x y)).2 ⟨_, hK⟩)).trans_le ?_)
  rw [Causal.Flat.localLength_pulled]
  unfold Causal.Flat.lorentzLength
  rw [MeasureTheory.setLIntegral_congr MeasureTheory.Ioo_ae_eq_Ioc.symm]
  have key : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → ENNReal.ofReal (Real.sqrt (Causal.Flat.minkQ
      (deriv (fun t => graphDev g R ((stripSegment x y).extend t)) t))) ≤
        ENNReal.ofReal (r * |θ₂ - θ₁|) := by
    filter_upwards [hK.ae_differentiableAt_real] with t ht h01
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    refine le_of_tendsto ((Causal.Flat.continuous_minkQ.tendsto _).comp
      (hasDerivAt_iff_tendsto_slope.1 ht.hasDerivAt)) ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds h01.1 h01.2), self_mem_nhdsWithin] with s hs hne
    have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, ((stripSegment x y).extend s : ℝ × ℝ) =
        (r, θ₁ + s * (θ₂ - θ₁)) := fun s hs => by
      rw [stripSegment_extend_coe, projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2.le⟩]
      exact Prod.ext (by simp [x, y]) (by simp [x, y])
    have hst : s - t ≠ 0 := sub_ne_zero.2 hne
    simp only [comp_apply, slope_def_module, Causal.Flat.minkQ_smul, graphDev]
    rw [minkQ_graphDev_sub, hpt s hs, hpt t h01, mul_pow, sq_abs]
    apply le_of_eq
    simp only
    field_simp
    ring
  calc _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (r * |θ₂ - θ₁|) := by
        refine MeasureTheory.lintegral_mono_ae ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo,
          MeasureTheory.ae_restrict_of_ae key] with t h1 h2 using h2 h1
    _ = _ := by simp

end Level

/-! ### §7 The statements, for a height given on the disc of `ℂ` -/

section Disc

variable {T : ℂ → ℝ} {ρ R c v : ℝ}

/-- A function on the disc read in the coordinates `(r, θ)`; on the rim it is
`GX.E0Surgery.rimFun`. -/
noncomputable def polarFn (T : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  T ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))

/-- The cusp over the punctured disc: `T(z) + g(|z|)`. -/
noncomputable def cuspC (ρ : ℝ) (T : ℂ → ℝ) (z : ℂ) : ℝ := T z + cuspG ρ ‖z‖

/-- The smooth cap over the disc: `φ(T(z))`, and `top` at the centre. -/
noncomputable def capC (c : ℝ) (T : ℂ → ℝ) (z : ℂ) : ℝ :=
  open Classical in if z = 0 then cutTop c else cutFn c (T z)

theorem polarFn_periodic (T : ℂ → ℝ) (r θ : ℝ) :
    polarFn T (r, θ + 2 * π) = polarFn T (r, θ) := rimFun_periodic T r θ

theorem norm_polar {p : ℝ × ℝ} (h : 0 ≤ p.1) :
    ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ = p.1 := norm_rimPoint h p.2

theorem polar_ne_zero {p : ℝ × ℝ} (h : 0 < p.1) :
    (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ≠ 0 := by
  rw [← norm_pos_iff, norm_polar h.le]; exact h

theorem polarFn_cuspC {p : ℝ × ℝ} (h : 0 ≤ p.1) :
    polarFn (cuspC ρ T) p = cuspFun ρ (polarFn T) p := by
  simp only [polarFn, cuspC, cuspFun, norm_polar h]

theorem polarFn_capC {p : ℝ × ℝ} (h : 0 ≤ p.1) :
    polarFn (capC c T) p = capFun c (polarFn T) p := by
  rcases h.lt_or_eq with h | h
  · rw [capFun, capOf_of_pos h]
    exact if_neg (polar_ne_zero h)
  · rw [capFun, capOf_of_nonpos h.symm.le]
    exact if_pos (by rw [← h]; simp)

/-- The height above the graph of `T`, without angles: `τ − T(z)`. -/
theorem height_polarFn (T : ℂ → ℝ) (x : E0) : height (polarFn T) x = x.1 - T x.2 := by
  simp only [height, heightAt, polarFn, rad]
  rw [Complex.norm_mul_exp_arg_mul_I]

theorem mem_graphSet_polarFn {x : E0} :
    x ∈ graphSet (polarFn T) R ↔ 0 < rad x ∧ rad x ≤ R ∧ x.1 = T x.2 := by
  rw [graphSet, mem_setOf_eq, height_polarFn, sub_eq_zero]

theorem mem_discGraphSet_polarFn {x : E0} :
    x ∈ discGraphSet (polarFn T) R ↔ rad x ≤ R ∧ x.1 = T x.2 := by
  rw [discGraphSet, mem_setOf_eq, height_polarFn, sub_eq_zero]

theorem height_congr {g g' : ℝ × ℝ → ℝ} (h : ∀ p : ℝ × ℝ, 0 ≤ p.1 → g p = g' p) :
    height g = height g' := by
  funext x
  simp only [height, heightAt]
  rw [h (rad x, _) (rad_nonneg x)]

theorem isSpacelikeGraph_congr {g g' : ℝ × ℝ → ℝ} (h : ∀ p : ℝ × ℝ, 0 ≤ p.1 → g p = g' p)
    (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ)) (hg : IsSpacelikeGraph g' R) :
    IsSpacelikeGraph g R := by
  refine ⟨hper, fun p hp hpR => ?_⟩
  obtain ⟨L, hL, hδ⟩ := hg.deriv p hp hpR
  refine ⟨L, hL.congr_of_eventuallyEq ?_, hδ⟩
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    using h q (le_of_lt hq)

theorem contDiffAt_polarFn {n : WithTop ℕ∞} {p : ℝ × ℝ}
    (hT : ContDiffAt ℝ n T ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) :
    ContDiffAt ℝ n (polarFn T) p := by
  have h1 : ContDiff ℝ n fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)
  exact hT.comp p h1.contDiffAt

/-- `δ > 0` for the graph of a differentiable `T` says that its tangent vectors off the axis are
space-like, for the metric of `𝔼₀` (`btzlem:surface_causal`). -/
theorem isSpacelikeGraph_polarFn_iff (hT : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → DifferentiableAt ℝ T z) :
    IsSpacelikeGraph (polarFn T) R ↔ ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ R → ∀ w : ℝ × ℝ, w ≠ 0 →
      0 < Causal.Flat.minkQ (fderiv ℝ btzPaperDev (graphMap (polarFn T) p)
        (fderiv ℝ (graphMap (polarFn T)) p w)) := by
  constructor
  · intro h p hp hpR
    obtain ⟨L, hL, hδ⟩ := h.deriv p hp hpR
    exact (lem_surface_causal hL hp).2 hδ
  · intro h
    refine ⟨polarFn_periodic T, fun p hp hpR => ?_⟩
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        p := by
      have : ContDiff ℝ 1 fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) :=
        (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
          (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)
      exact (this.differentiable one_ne_zero) p
    have hd : DifferentiableAt ℝ (polarFn T) p :=
      (hT _ (polar_ne_zero hp) (by rw [norm_polar hp.le]; exact hpR)).comp p h1
    exact ⟨_, hd.hasFDerivAt, (lem_surface_causal hd.hasFDerivAt hp).1 (h p hp hpR)⟩

theorem tendsto_polarFn (hlim : Tendsto T (𝓝[≠] 0) atTop) :
    Tendsto (polarFn T) (comap Prod.fst (𝓝[>] 0)) atTop := by
  refine hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (comap Prod.fst (𝓝[>] 0)) (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [preimage_mem_comap self_mem_nhdsWithin] with p hp
      using (norm_polar (le_of_lt hp)).symm
  · filter_upwards [preimage_mem_comap self_mem_nhdsWithin] with p hp using polar_ne_zero hp

/-- The uniform hypothesis of §5, from a graph that is space-like and `C¹` near the punctured
disc. -/
theorem unif_polarFn (hs : IsSpacelikeGraph (polarFn T) R) {U : Set ℂ} (hU : IsOpen U)
    (hRU : Metric.closedBall 0 R \ {0} ⊆ U) (hT : ContDiffOn ℝ 1 T U) :
    UnifSpacelike (polarFn T) R := by
  have hc : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
    fun_prop
  refine unif_of_isSpacelikeGraph hs (hU.preimage hc) (fun p hp => hRU ⟨?_, polar_ne_zero hp.1⟩)
    fun p hp => (contDiffAt_polarFn (hT.contDiffAt (hU.mem_nhds hp))).contDiffWithinAt
  rw [Metric.mem_closedBall, dist_zero_right, norm_polar hp.1.le]; exact hp.2

/-- **The cusp in one spear** (`BTZ_1.tex`, l.607, l.1090–1093, with no crease). `Σ` is, in the
spear of vertex `(v, 0)` and radius `R` of `𝔼₀`, the graph of `T`, of class `C^n` near the closed
disc except perhaps at its centre, space-like off the axis and not below the head. For
`0 < ρ ≤ R` the graph of `T* = T + g(|z|)`:
* is of class `C^n` wherever `T` is, off the axis, so across the circle `r = ρ` and the rim;
* is that of `T` for `r ≥ ρ`, and nowhere below it;
* is space-like, tends to `+∞` at the axis, and lies in the blunt spear;
* the height above it increases strictly along `≼`;
* with its induced length it is complete, rim included, and this length refines its topology;
* a path of the punctured disc is at least as long on it as on `Σ`. -/
theorem cusp_in_spear {n : ℕ∞} (hn : 1 ≤ n) (hρ : 0 < ρ) (hρR : ρ ≤ R) {U : Set ℂ} (hU : IsOpen U)
    (hRU : Metric.closedBall 0 R \ {0} ⊆ U) (hT : ContDiffOn ℝ n T (U \ {0}))
    (hs : IsSpacelikeGraph (polarFn T) R) (hv : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → v + ‖z‖ / 2 ≤ T z) :
    ContDiffOn ℝ n (cuspC ρ T) (U \ {0}) ∧
    (∀ z : ℂ, ρ ≤ ‖z‖ → cuspC ρ T z = T z) ∧ (∀ z : ℂ, T z ≤ cuspC ρ T z) ∧
    IsSpacelikeGraph (polarFn (cuspC ρ T)) R ∧ Tendsto (cuspC ρ T) (𝓝[≠] 0) atTop ∧
    graphSet (polarFn (cuspC ρ T)) R ⊆ E0BluntSpear.bspear v R ∧
    HeightIncr (polarFn (cuspC ρ T)) R ∧
    CompleteSpace (Causal.Flat.InducedLengthSpace 2
      (regSet e0Open (graphE0 (polarFn (cuspC ρ T)) R))) ∧
    (Continuous fun x : Causal.Flat.InducedLengthSpace 2
      (regSet e0Open (graphE0 (polarFn (cuspC ρ T)) R)) =>
        Causal.Flat.InducedLengthSpace.toSubtype x) ∧
    ∀ (x y : Strip R) (γ : Path x y),
      Causal.Flat.pathLength (fun (_ : Strip R) z => graphDev (polarFn T) R z) γ ≤
        Causal.Flat.pathLength (fun (_ : Strip R) z => graphDev (polarFn (cuspC ρ T)) R z) γ := by
  have hR : 0 < R := hρ.trans_le hρR
  have hU' : IsOpen (U \ {0}) := hU.sdiff isClosed_singleton
  have h1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hcg : ∀ p : ℝ × ℝ, 0 ≤ p.1 → polarFn (cuspC ρ T) p = cuspFun ρ (polarFn T) p :=
    fun p hp => polarFn_cuspC hp
  have hs' : IsSpacelikeGraph (polarFn (cuspC ρ T)) R :=
    isSpacelikeGraph_congr hcg (polarFn_periodic _) (isSpacelikeGraph_cuspFun hρ hs)
  have hUn : UnifSpacelike (polarFn T) R :=
    unif_polarFn hs hU' (fun z hz => ⟨hRU hz, hz.2⟩) (hT.of_le h1)
  have hgr : graphSet (polarFn (cuspC ρ T)) R = graphSet (cuspFun ρ (polarFn T)) R := by
    unfold graphSet; rw [height_congr hcg]
  have hdev : graphDev (polarFn (cuspC ρ T)) R = graphDev (cuspFun ρ (polarFn T)) R := by
    funext q
    simp only [graphDev, graphMap, hcg q.1 q.2.1.le]
  have hE : graphE0 (polarFn (cuspC ρ T)) R = graphE0 (cuspFun ρ (polarFn T)) R := by
    unfold graphE0; rw [hgr]
  obtain ⟨hcomp, htop⟩ := completeSpace_graphE0_cusp hρ (polarFn_periodic T) hUn
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z => ?_, hs', ?_, ?_,
    heightIncr_of_isSpacelikeGraph hs', by rw [hE]; exact hcomp, by rw [hE]; exact htop,
    fun x y γ => by rw [hdev]; exact pathLength_le_cusp hρ (locallyLipschitzOn_of_unif hUn) γ⟩
  · have hz0 : z ≠ 0 := hz.2
    exact ((hT.contDiffAt (hU'.mem_nhds hz)).add
      ((contDiffAt_cuspG (norm_ne_zero_iff.2 hz0)).comp z (contDiffAt_norm ℝ hz0))).contDiffWithinAt
  · rw [cuspC, cuspG_of_ge hρ hz, add_zero]
  · exact le_add_of_nonneg_right (cuspG_nonneg (norm_nonneg z))
  · refine tendsto_atTop_add_left_of_le' _ v ?_ ((tendsto_cuspG hρ).comp tendsto_norm_nhdsNE_zero)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) hR)] with z hz hzR
    have := hv z hz (by simpa using hzR)
    linarith [norm_nonneg z]
  · rw [hgr]
    refine graphSet_cuspFun_subset fun p hp hpR => ?_
    have := hv _ (polar_ne_zero hp) (by rw [norm_polar hp.le]; exact hpR)
    rwa [norm_polar hp.le] at this

/-- **The cap in one spear** (l.607, l.1609–1610). `Σ₀` is, in the blunt spear of vertex `(v, 0)`
and radius `R`, the graph of `T`, of class `C^n` near the closed disc except at its centre,
space-like, not below the head, `T → +∞` at the axis. Let `c ≥ v + R/2` be a level above `T` over
`ε ≤ r ≤ R` (`exists_level_disc`: every high level is one). The graph of `φ ∘ T`:
* is of class `C^n` near the whole closed disc, centre included;
* is that of `T` near `ε ≤ r ≤ R`, the rim included, and nowhere above it;
* is horizontal near the axis;
* is space-like off the axis, and the height above it increases strictly along `≼`, axis included;
* is compact and lies in the spear. -/
theorem cap_in_spear {n : ℕ∞} {ε : ℝ} (hε : 0 < ε) {U : Set ℂ} (hU : IsOpen U)
    (hRU : Metric.closedBall 0 R ⊆ U) (hT : ContDiffOn ℝ n T (U \ {0}))
    (hs : IsSpacelikeGraph (polarFn T) R) (hlim : Tendsto T (𝓝[≠] 0) atTop)
    (hv : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → v + ‖z‖ / 2 ≤ T z) (hcv : v + R / 2 ≤ c)
    (hc : ∀ z : ℂ, ε ≤ ‖z‖ → ‖z‖ ≤ R → T z < c) :
    ContDiffOn ℝ n (capC c T) U ∧
    (∃ V : Set ℂ, IsOpen V ∧ {z : ℂ | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R} ⊆ V ∧ EqOn (capC c T) T V) ∧
    (∀ z : ℂ, z ≠ 0 → capC c T z ≤ T z) ∧
    (∃ r₀ > 0, ∀ z : ℂ, ‖z‖ < r₀ → capC c T z = cutTop c) ∧
    IsSpacelikeGraph (polarFn (capC c T)) R ∧ IsSpacelikeDiscGraph (polarFn (capC c T)) R ∧
    IsCompact (discGraphSet (polarFn (capC c T)) R) ∧
    discGraphSet (polarFn (capC c T)) R ⊆ E0Spear.spear v R := by
  have hU' : IsOpen (U \ {0}) := hU.sdiff isClosed_singleton
  have hcg : ∀ p : ℝ × ℝ, 0 ≤ p.1 → polarFn (capC c T) p = capFun c (polarFn T) p :=
    fun p hp => polarFn_capC hp
  have hlim' := tendsto_polarFn hlim
  have hh := height_congr hcg
  have hdisc : IsSpacelikeDiscGraph (polarFn (capC c T)) R := by
    have h := isSpacelikeDiscGraph_capFun (c := c)
      (E0SpearCurves.isPiecewiseSpacelikeGraph_of_isSpacelikeGraph hs) hlim'
    exact ⟨polarFn_periodic _, by rw [hh]; exact h.continuousOn, by rw [hh]; exact h.height_lt⟩
  have hval : ∀ z : ℂ, z ≠ 0 → capC c T z = cutFn c (T z) := fun z hz => if_neg hz
  obtain ⟨r₀, hr₀, hr⟩ : ∃ r₀ > 0, ∀ z : ℂ, ‖z‖ < r₀ → capC c T z = cutTop c := by
    obtain ⟨r₀, hr₀, h⟩ := Metric.mem_nhdsWithin_iff.1
      (hlim.eventually (eventually_ge_atTop (c + 1)))
    refine ⟨r₀, hr₀, fun z hz => ?_⟩
    by_cases hz0 : z = 0
    · exact if_pos hz0
    · rw [hval z hz0]; exact cutFn_of_ge (h ⟨by simpa using hz, hz0⟩)
  refine ⟨fun z hz => ?_, ⟨(U \ {0}) ∩ T ⁻¹' Iio c,
    hT.continuousOn.isOpen_inter_preimage hU' isOpen_Iio, fun z hz => ⟨⟨hRU ?_, ?_⟩, hc z hz.1 hz.2⟩,
    fun z hz => ?_⟩, fun z hz => ?_, ⟨r₀, hr₀, hr⟩, ?_, hdisc, hdisc.isCompact, ?_⟩
  · by_cases hz0 : z = 0
    · refine ((contDiffAt_const (c := cutTop c)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [Metric.ball_mem_nhds z hr₀] with w hw
      exact hr w (by simpa [hz0] using hw)
    · refine (((contDiff_cutFn c).contDiffAt.comp z (hT.contDiffAt
        (hU'.mem_nhds ⟨hz, hz0⟩))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw using hval w hw
  · simpa using hz.2
  · exact norm_pos_iff.1 (hε.trans_le hz.1)
  · rw [hval z hz.1.2]; exact cutFn_of_le (le_of_lt hz.2)
  · rw [hval z hz]; exact cutFn_le _ _
  · exact isSpacelikeGraph_congr hcg (polarFn_periodic _) (isSpacelikeGraph_capFun hs)
  · have : discGraphSet (polarFn (capC c T)) R = discGraphSet (capFun c (polarFn T)) R := by
      unfold discGraphSet; rw [hh]
    rw [this]
    refine discGraphSet_capFun_subset hcv fun p hp hpR => ?_
    have := hv _ (polar_ne_zero hp) (by rw [norm_polar hp.le]; exact hpR)
    rwa [norm_polar hp.le] at this

/-- Every high level is above `T` over `ε ≤ r ≤ R`. -/
theorem exists_level_disc {ε : ℝ} (hT : ContinuousOn T {z : ℂ | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R}) :
    ∃ c₀, ∀ c, c₀ ≤ c → ∀ z : ℂ, ε ≤ ‖z‖ → ‖z‖ ≤ R → T z < c := by
  have hK : IsCompact {z : ℂ | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
    refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
    simpa using hz.2
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hT
  refine ⟨B + 1, fun c hc z h1 h2 => ?_⟩
  have := (le_abs_self _).trans (hB z ⟨h1, h2⟩)
  linarith

end Disc

/-! ### §8 Instances -/

section Instances

/-- A plane that is not horizontal, `τ = x/4`. -/
noncomputable def tilt (z : ℂ) : ℝ := z.re / 4

theorem polarFn_tilt (p : ℝ × ℝ) : polarFn tilt p = p.1 * Real.cos p.2 / 4 := by
  simp only [polarFn, tilt, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem isSpacelikeGraph_tilt (R : ℝ) : IsSpacelikeGraph (polarFn tilt) R := by
  refine ⟨polarFn_periodic _, fun p hp _ => ?_⟩
  have h : HasFDerivAt (fun p : ℝ × ℝ => p.1 * Real.cos p.2 / 4) _ p :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul
      ((Real.hasDerivAt_cos p.2).hasFDerivAt.comp p hasFDerivAt_snd))).mul_const (4 : ℝ)⁻¹
  refine ⟨_, by rw [show polarFn tilt = _ from funext polarFn_tilt]; exact h, ?_⟩
  simp only [spacelikeDelta]
  simp
  have h1 : -((4 : ℝ)⁻¹ * (p.1 * Real.sin p.2)) / p.1 = -(Real.sin p.2 / 4) := by field_simp
  rw [h1]
  nlinarith [Real.sin_sq_add_cos_sq p.2, Real.cos_le_one p.2, sq_nonneg (Real.sin p.2),
    sq_nonneg (Real.cos p.2)]

theorem tilt_above (z : ℂ) (hz : ‖z‖ ≤ 1) : -1 + ‖z‖ / 2 ≤ tilt z := by
  have := (abs_le.1 (Complex.abs_re_le_norm z)).1
  unfold tilt; linarith

/-- `cusp_in_spear` at `T = x/4`, `R = ρ = 1`, `v = −1`: all hypotheses hold. -/
theorem cusp_tilt :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cuspC 1 tilt) (univ \ {0}) ∧
    (∀ z : ℂ, 1 ≤ ‖z‖ → cuspC 1 tilt z = tilt z) ∧ (∀ z : ℂ, tilt z ≤ cuspC 1 tilt z) ∧
    IsSpacelikeGraph (polarFn (cuspC 1 tilt)) 1 ∧ Tendsto (cuspC 1 tilt) (𝓝[≠] 0) atTop ∧
    graphSet (polarFn (cuspC 1 tilt)) 1 ⊆ E0BluntSpear.bspear (-1) 1 ∧
    CompleteSpace (Causal.Flat.InducedLengthSpace 2
      (regSet e0Open (graphE0 (polarFn (cuspC 1 tilt)) 1))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -⟩ := cusp_in_spear (T := tilt) (ρ := 1) (R := 1)
    (v := -1) (n := ⊤) le_top one_pos le_rfl isOpen_univ (subset_univ _)
    (Complex.reCLM.contDiff.div_const 4).contDiffOn (isSpacelikeGraph_tilt 1)
    fun z _ hz => tilt_above z hz
  exact ⟨h1, h2, h3, h4, h5, h6, h8⟩

/-- `cap_in_spear` at the cusp of `x/4`: the hypotheses hold together, for every `ε ∈ (0, 1]` and
every high level, and the result agrees with `x/4` on the rim. -/
theorem cap_cusp_tilt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ c₀, ∀ c, c₀ ≤ c →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (capC c (cuspC 1 tilt)) ∧
    IsSpacelikeDiscGraph (polarFn (capC c (cuspC 1 tilt))) 1 ∧
    discGraphSet (polarFn (capC c (cuspC 1 tilt))) 1 ⊆ E0Spear.spear (-1) 1 ∧
    ∀ z : ℂ, ‖z‖ = 1 → capC c (cuspC 1 tilt) z = tilt z := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := cusp_tilt
  obtain ⟨c₀, hc₀⟩ := exists_level_disc (R := 1) (ε := ε) (h1.continuousOn.mono fun z hz =>
    ⟨trivial, norm_pos_iff.1 (hε.trans_le hz.1)⟩)
  refine ⟨max c₀ 0, fun c hc => ?_⟩
  obtain ⟨k1, ⟨V, -, hV, hVe⟩, -, -, -, k6, -, k8⟩ := cap_in_spear (c := c) (v := -1) hε isOpen_univ
    (subset_univ _) h1 h4 h5 (fun z _ hz => (tilt_above z hz).trans (h3 z))
    (by linarith [(le_max_right c₀ 0).trans hc]) (hc₀ c ((le_max_left _ _).trans hc))
  exact ⟨contDiffOn_univ.1 k1, k6, k8, fun z hz =>
    (hVe (hV ⟨by rw [hz]; exact hε1, hz.le⟩)).trans (h2 z hz.ge)⟩

/-- A first graph with creases, `2/r + |sin θ|`: its cusp is complete, and it is one of the graphs
of §3. -/
example (R : ℝ) : IsPiecewiseSpacelikeGraph (cuspFun 1 creaseFun) (stripSet R) ∧
    CompleteSpace (Causal.Flat.InducedLengthSpace 2
      (regSet e0Open (graphE0 (cuspFun 1 creaseFun) R))) := by
  obtain ⟨h, -⟩ := creaseFun_instance R
  exact ⟨isPiecewise_cuspFun one_pos h,
    (completeSpace_graphE0_cusp one_pos h.1 (unifSpacelike_of_piecewise h)).1⟩

/-- The cap `min(τ₀, c)`, only Lipschitz, is a space-like disc graph too. -/
example (c : ℝ) : IsSpacelikeDiscGraph (capOf (fun s => min s c) c (polarFn (cuspC 1 tilt))) 1 := by
  obtain ⟨-, -, -, h4, h5, -⟩ := cusp_tilt
  exact isSpacelikeDiscGraph_capOf (isCut_min c) h4.periodic (heightIncr_of_isSpacelikeGraph h4)
    (E0SpearCurves.continuousOn_height
      (E0SpearCurves.isPiecewiseSpacelikeGraph_of_isSpacelikeGraph h4)) (tendsto_polarFn h5)

end Instances

end BTZCuspCap

end GX
