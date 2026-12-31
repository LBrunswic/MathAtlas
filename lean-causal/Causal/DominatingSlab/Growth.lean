import Causal.DominatingSlab.RunDist
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A speed which grows slowly does not go to infinity in a finite time

Target `T-loc-dominating-slab` (`programme/roadmap.toml`, DEC-386), `thm:slab` (`lectures/ett/16-dominating.tex`). **No label is marked.**

> Assume that $\int_0^{+\infty}\frac{dr}{\omega(r)}=+\infty$. […] So $\rho$ is bounded on each ball of $d'$, by the hypothesis on $\omega$.

* `SlowGrowth ω`: `ω` is continuous and positive on `[0, ∞[`, and `∫₀^R 1/ω → ∞`. Values of `ω` at the negative numbers play no role. `slowGrowth_const`.
* `growthTime ω r = ∫₀ʳ 1/ω` (`growthTime_eq`).
* **`SlowGrowth.growthTime_le`**: along a run at the speed `ω(ρ)`, `growthTime ω (ρ)` grows at most as the time.
* `SlowGrowth.speedFn x₀`: the speed `ω(d(·, x₀))`, as a `SpeedFn`. `SlowGrowth.growthTime_dist_le`: `growthTime ω ∘ ρ` is `1`-Lipschitz for the new distance.

## Hypothesis checklist

| the text | here |
|---|---|
| `ω : [0, ∞[ → ]0, ∞[` continuous, `∫ 1/ω = ∞` | ✓ `SlowGrowth ω` |
| `N` a Riemannian manifold | ⚠ weakened: a metric space; proper and geodesic only for the new distance |

## SCOPE (disclosed)

* Only the implication « the integral of `1/ω` is infinite ⇒ no run goes to infinity in a finite time » is proved. The converse is not stated; for
  `ω(r) = 1 + r²` the curve `TooFast.escape` (`Causal.Model.DominatingSlab`) shows that a condition is needed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Metric MeasureTheory

universe u

/-- **The bound `ω` of the speed grows slowly**: `ω : [0, ∞[ → ]0, ∞[` is continuous, and the integral of `1/ω` is infinite. -/
structure SlowGrowth (ω : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn ω (Ici 0)
  pos : ∀ r, 0 ≤ r → 0 < ω r
  diverges : Tendsto (fun R => ∫ r in (0 : ℝ)..R, (ω r)⁻¹) atTop atTop

/-- The time to go from the distance `0` to the distance `r`: `∫₀ʳ 1/ω`. -/
noncomputable def growthTime (ω : ℝ → ℝ) (r : ℝ) : ℝ := ∫ q in (0 : ℝ)..r, (ω (max q 0))⁻¹

theorem growthTime_eq {ω : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) : growthTime ω r = ∫ q in (0 : ℝ)..r, (ω q)⁻¹ := by
  refine intervalIntegral.integral_congr fun q hq => ?_
  rw [uIcc_of_le hr] at hq
  simp only [max_eq_left hq.1]

/-- A constant bound grows slowly. -/
theorem slowGrowth_const {c : ℝ} (hc : 0 < c) : SlowGrowth fun _ => c := by
  refine ⟨continuousOn_const, fun _ _ => hc, ?_⟩
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact tendsto_id.atTop_mul_const (inv_pos.2 hc)

namespace SlowGrowth

variable {ω : ℝ → ℝ} (h : SlowGrowth ω)
include h

theorem continuous_max : Continuous fun r => ω (max r 0) :=
  h.continuousOn.comp_continuous (by fun_prop) fun r => le_max_right r 0

theorem pos_max (r : ℝ) : 0 < ω (max r 0) := h.pos _ (le_max_right r 0)

theorem hasDerivAt_growthTime (r : ℝ) : HasDerivAt (growthTime ω) (ω (max r 0))⁻¹ r := by
  have hc : Continuous fun q => (ω (max q 0))⁻¹ := h.continuous_max.inv₀ fun q => (h.pos_max q).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem strictMono_growthTime : StrictMono (growthTime ω) :=
  strictMono_of_deriv_pos fun r => by
    rw [(h.hasDerivAt_growthTime r).deriv]; exact inv_pos.2 (h.pos_max r)

theorem tendsto_growthTime : Tendsto (growthTime ω) atTop atTop :=
  h.diverges.congr' (by filter_upwards [eventually_ge_atTop 0] with r hr using (growthTime_eq hr).symm)

variable {N : Type u} [MetricSpace N]

/-- **Along a run at the speed `ω(d(·, x₀))`, the time `∫₀^ρ 1/ω` of the distance `ρ` to `x₀` grows at most as the time.** -/
theorem growthTime_le {x₀ : N} {γ : ℝ → N} {a b : ℝ} (hγ : IsRun (fun y => ω (dist y x₀)) γ a b) {s : ℝ} (hs : s ∈ Icc a b) :
    growthTime ω (dist (γ s) x₀) ≤ growthTime ω (dist (γ a) x₀) + (s - a) := by
  have hG : Continuous (growthTime ω) := continuous_iff_continuousAt.2 fun r => (h.hasDerivAt_growthTime r).continuousAt
  have hρ : ContinuousOn (fun t => dist (γ t) x₀) (Icc a b) := (continuous_id.dist continuous_const).comp_continuousOn hγ.continuousOn
  refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => growthTime ω (dist (γ t) x₀)) (a := a) (b := b)
    (hG.comp_continuousOn hρ) (B := fun t => growthTime ω (dist (γ a) x₀) + (t - a)) (B' := fun _ => 1) (by simp) (by fun_prop)
    (fun t _ => (((hasDerivAt_id t).sub_const a).const_add _).hasDerivWithinAt) (fun t ht r hr => ?_) hs
  refine Eventually.frequently ?_
  have hω0 : 0 < ω (dist (γ t) x₀) := h.pos _ dist_nonneg
  have hmax : max (dist (γ t) x₀) 0 = dist (γ t) x₀ := max_eq_left dist_nonneg
  -- `c > 1` with `c² < r`
  obtain ⟨c, hc1, hcr⟩ : ∃ c : ℝ, 1 < c ∧ c * c < r := by
    have hr0 : (0 : ℝ) ≤ (1 + r) / 2 := by linarith
    refine ⟨√((1 + r) / 2), ?_, ?_⟩
    · exact Real.lt_sqrt_of_sq_lt (by linarith)
    · rw [Real.mul_self_sqrt hr0]; linarith
  -- near `t`, the speed is at most `c ω₀`, and `G` has a slope at most `c / ω₀`
  have h1 : ∀ᶠ q in 𝓝[Icc a b] t, ω (dist (γ q) x₀) < c * ω (dist (γ t) x₀) := by
    have h2 : ContinuousWithinAt (fun q => ω (max (dist (γ q) x₀) 0)) (Icc a b) t :=
      h.continuous_max.continuousAt.comp_continuousWithinAt (hρ t ⟨ht.1, ht.2.le⟩)
    have h3 : ω (max (dist (γ t) x₀) 0) < c * ω (dist (γ t) x₀) := by rw [hmax]; nlinarith
    filter_upwards [h2.eventually (Iio_mem_nhds h3)] with q hq
    rwa [max_eq_left dist_nonneg] at hq
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have h4 : ∀ᶠ q in 𝓝 (dist (γ t) x₀), q ≠ dist (γ t) x₀ →
      slope (growthTime ω) (dist (γ t) x₀) q < c * (ω (dist (γ t) x₀))⁻¹ := by
    have h5 := hasDerivAt_iff_tendsto_slope.1 (h.hasDerivAt_growthTime (dist (γ t) x₀))
    rw [hmax] at h5
    exact eventually_nhdsWithin_iff.1 (h5.eventually (Iio_mem_nhds (by have := inv_pos.2 hω0; nlinarith)))
  have h6 : ∀ᶠ z in 𝓝[>] t, dist (γ z) x₀ ≠ dist (γ t) x₀ →
      slope (growthTime ω) (dist (γ t) x₀) (dist (γ z) x₀) < c * (ω (dist (γ t) x₀))⁻¹ := by
    refine ((hρ t ⟨ht.1, ht.2.le⟩).tendsto.eventually h4).filter_mono ?_
    rw [← nhdsWithin_Ioo_eq_nhdsGT ht.2]
    exact nhdsWithin_mono _ fun q hq => ⟨ht.1.trans hq.1.le, hq.2.le⟩
  filter_upwards [h6, Ioo_mem_nhdsGT (lt_min ht.2 (lt_add_of_pos_right t hε))] with z hz hzI
  have hzt : 0 < z - t := sub_pos.2 hzI.1
  have hzb : z < b := hzI.2.trans_le (min_le_left _ _)
  rw [slope_def_field, div_lt_iff₀ hzt]
  rcases le_or_gt (dist (γ z) x₀) (dist (γ t) x₀) with hle | hlt
  · have := h.strictMono_growthTime.monotone hle
    have h7 : 0 < r * (z - t) := mul_pos (by linarith) hzt
    linarith
  · have h7 := hz hlt.ne'
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hlt)] at h7
    have h8 := hγ.dist_le t z ht.1 hzI.1.le hzb.le (c * ω (dist (γ t) x₀)) fun q hq => le_of_lt (hεs
      ⟨by rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hq.1])]
          linarith [hq.2, hzI.2.trans_le (min_le_right b (t + ε))], ht.1.trans hq.1, hq.2.trans hzb.le⟩)
    have h9 : dist (γ z) x₀ - dist (γ t) x₀ ≤ c * ω (dist (γ t) x₀) * (z - t) := by
      have := dist_triangle (γ z) (γ t) x₀
      rw [dist_comm (γ z) (γ t)] at this
      linarith
    calc growthTime ω (dist (γ z) x₀) - growthTime ω (dist (γ t) x₀)
        < c * (ω (dist (γ t) x₀))⁻¹ * (dist (γ z) x₀ - dist (γ t) x₀) := h7
      _ ≤ c * (ω (dist (γ t) x₀))⁻¹ * (c * ω (dist (γ t) x₀) * (z - t)) := mul_le_mul_of_nonneg_left h9 (by positivity)
      _ = c * c * (z - t) := by field_simp
      _ ≤ r * (z - t) := mul_le_mul_of_nonneg_right hcr.le hzt.le

/-- **The speed `ω(d(·, x₀))`** on a metric space `N`: the runs do not go to infinity in a finite time. -/
noncomputable def speedFn (x₀ : N) : SpeedFn N where
  w y := ω (dist y x₀)
  continuous := h.continuousOn.comp_continuous (by fun_prop) fun _ => dist_nonneg
  pos _ := h.pos _ dist_nonneg
  confined x T := by
    obtain ⟨R, hR⟩ := (h.tendsto_growthTime.eventually_gt_atTop (growthTime ω (dist x x₀) + T)).exists
    refine ⟨R + dist x x₀, fun γ b hb hγ h0 s hs => ?_⟩
    have h1 := h.growthTime_le hγ hs
    rw [h0, sub_zero] at h1
    have h2 : dist (γ s) x₀ < R := h.strictMono_growthTime.lt_iff_lt.1 (by linarith [hs.2])
    linarith [dist_triangle_right (γ s) x x₀]

/-- The time `∫₀^ρ 1/ω` of the distance to `x₀` is `1`-Lipschitz for the new distance. -/
theorem growthTime_dist_le [ProperSpace N] [GeodesicSpace N] (x₀ x y : N) :
    growthTime ω (dist y x₀) ≤ growthTime ω (dist x x₀) + dist ((h.speedFn x₀).toSpace x) ((h.speedFn x₀).toSpace y) := by
  obtain ⟨hT, γ, hγ, h0, h1⟩ := SpeedFn.runDist_mem (v := h.speedFn x₀) x y
  have h2 := h.growthTime_le hγ (right_mem_Icc.2 hT)
  rwa [h0, h1, sub_zero] at h2

end SlowGrowth

end Causal
