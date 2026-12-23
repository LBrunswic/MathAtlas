import Lorentz.ChartDiameter.Chart

/-!
# Step 1.3 for a metric that is continuous and not C¹

Tests for T-loc-c0-chart-diameter. No label is marked. The metric is `rootMetric`, `-(1 + √|x|) dt² + dx²` on the plane, neither C¹
nor locally Lipschitz (`rootMetric_not_isLocallyLipschitz`); the chart is `(t, x)` on `(-1/100, 1/100)²`.

* `rootLevel_length`: the curve `t ↦ (t, h)` over `[a, b]` has length `√(1 + √|h|) (b - a)`, more than its increase of `t` for `h ≠ 0`:
  the factor of Step 1.3 cannot be `1`.
* `rootDiamond_diam`: for `s₀ = 1/200` the timelike diameter of the chart diamond is `d((-s₀, 0), (0, 0))`, and
  `s₀ < d((-s₀, 0), (0, 0)) ≤ √(39/32) s₀`.
* `rootHalf_length`: `N = {t < 0}` with the inclusion `ι : N → ℝ²`, isometric and not onto: a timelike curve of `N` whose image is in
  the chart, its length, and the bound of `Metric.IsIsometricMap.lorentzLength_le_chart`.
* `rootCurve_step_1_3`: `Metric.exists_chart_step_1_3` for the curve `s ↦ (s, s²/4)`.

## Hypothesis checklist

| hypothesis tested | here |
|---|---|
| `g` continuous, no more | ✓ `rootMetric` |
| `Metric.IsNearMinkowskiChart`, `IsChartOrientation` | ✓ `planeChart (1/100)`, `rootTime` |
| `Metric.IsIsometricMap`, not onto | ✓ the inclusion of `{t < 0}` |

## SCOPE (disclosed)

* The value of the distance of the diamond is not computed. No curve here has a corner.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {n : ℕ∞ω} {a b h : ℝ}

/-- The curve `t ↦ (t, h)`. -/
def rootLevel (h t : ℝ) : ℝ × ℝ := (t, h)

private theorem hasDerivAt_rootLevel (h t : ℝ) : HasDerivAt (rootLevel h) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t h)

private theorem velocityOn_rootLevel {J : Set ℝ} {t : ℝ} (hJ : UniqueDiffWithinAt ℝ J t) :
    (Metric.velocityOn (E := ℝ × ℝ) (rootLevel h) J t : ℝ × ℝ) = (1, 0) := by
  rw [velocityOn_eq_derivWithin]
  exact (hasDerivAt_rootLevel h t).hasDerivWithinAt.derivWithin hJ

theorem rootLevel_isFutureDirectedCurve (hn : n ≠ 0) (hab : a < b) :
    rootTime.IsFutureDirectedCurve n (Icc a b) (rootLevel h) := by
  refine (TimeOrientation.isFutureDirectedCurve_iff hn).2
    ⟨⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩, TimeOrientation.IsTimelikeSegment.isPiecewiseTimelike hn ⟨?_, ?_⟩⟩
  · exact contMDiffOn_iff_contDiffOn.2 (by unfold rootLevel; fun_prop)
  · intro t ht
    refine (iff_of_eq (congrArg (fun v : ℝ × ℝ ↦ rootTime.IsFutureTimelike (x := rootLevel h t) v)
      (velocityOn_rootLevel (uniqueDiffOn_Icc hab t ht)))).2 (rootTime_isFutureTimelike_iff.2 ⟨?_, one_pos⟩)
    simp only [mul_zero, mul_one]
    positivity

/-- **The length of `t ↦ (t, h)`** over `[a, b]` is `√(1 + √|h|) (b - a)`. -/
theorem rootLevel_length (hab : a ≤ b) : rootMetric.lorentzLength (rootLevel h) a b = √(1 + √|h|) * (b - a) := by
  have h1 : ∀ t ∈ Ioo a b, rootMetric.speedOn (rootLevel h) univ t = √(1 + √|h|) := fun t _ ↦ by
    rw [Metric.speedOn_of_velocityOn (velocityOn_rootLevel uniqueDiffWithinAt_univ)]
    change √(-(diagForm (1 + √|h|) 1 ((1, 0) : ℝ × ℝ) (1, 0))) = _
    simp
  rw [Metric.lorentzLength_eq hab, setIntegral_congr_fun measurableSet_Ioo h1]
  simp [Real.volume_real_Ioo_of_le hab, mul_comm]

/-- The points of the chart. -/
theorem mem_chartDomain_planeChart {ε : ℝ} {p : ℝ × ℝ} (h1 : p.1 ∈ Ioo (-ε) ε) (h2 : p.2 ∈ Ioo (-ε) ε) :
    p ∈ chartDomain (planeChart ε) := by
  have h3 : planeCoord p ∈ (planeChart ε).target := by
    rw [planeChart_target, SetLike.mem_coe, mem_coordBox]
    intro μ
    fin_cases μ
    exacts [h1, h2]
  have h4 := (planeChart ε).map_target h3
  rwa [show (planeChart ε).symm (planeCoord p) = p from planeCoord.symm_apply_apply p] at h4

/-- The inner cone in the chart: a slope at most `1/2` is timelike. -/
private theorem rootChart_curveLt (hn : n ≠ 0) {p q : chartDomain (planeChart (1 / 100))}
    (h1 : 2 * |q.1.2 - p.1.2| ≤ q.1.1 - p.1.1) (h2 : p.1.1 < q.1.1) :
    (rootTime.restrict (chartDomain (planeChart (1 / 100)))).CurveLt n p q := by
  refine (TimeOrientation.restrict_curveLt_iff hn).2 (TimeOrientation.lt_of_sub_mem_conePlus one_ne_zero
    (planeChart_isNearMinkowskiChart 1) (planeChart_isFutureChart (1 / 100)) p.2 q.2 ?_)
  rw [planeChart_apply, planeChart_apply, ← map_sub, mem_conePlus (by norm_num)]
  have h3 : ‖planeCoord (q.1 - p.1)‖ ^ 2 = (q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h4 : planeCoord (q.1 - p.1) 0 = q.1.1 - p.1.1 := rfl
  rw [h4]
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  rw [mul_pow, h3, ← sq_abs (q.1.2 - p.1.2)]
  have h5 : (2 * |q.1.2 - p.1.2|) ^ 2 ≤ (q.1.1 - p.1.1) ^ 2 := by gcongr
  have h6 : 0 < (q.1.1 - p.1.1) ^ 2 := by have : 0 < q.1.1 - p.1.1 := by linarith
                                          positivity
  nlinarith

/-- **Step 1.3 for `-(1 + √|x|) dt² + dx²`**, in the chart `(t, x)` on `(-1/100, 1/100)²`, with `s₀ = 1/200`: the timelike diameter of
the diamond from `(-s₀, 0)` to `(0, 0)` is the distance of its vertices, and lies in `(s₀, √(39/32) s₀]`. The metric is continuous,
not C¹. -/
theorem rootDiamond_diam (hn : n ≠ 0) : ¬ rootMetric.IsCkMetric 1 ∧
    ∃ p q : chartDomain (planeChart (1 / 100)), p.1 = (-(1 / 200), 0) ∧ q.1 = (0, 0) ∧
      ((rootTime.restrict (chartDomain (planeChart (1 / 100)))).restrict
        ((rootTime.restrict (chartDomain (planeChart (1 / 100)))).timelikeDiamond hn p q)).timelikeDiam n =
          (rootTime.restrict (chartDomain (planeChart (1 / 100)))).lorentzDist n p q ∧
      ENNReal.ofReal (1 / 200) < (rootTime.restrict (chartDomain (planeChart (1 / 100)))).lorentzDist n p q ∧
      (rootTime.restrict (chartDomain (planeChart (1 / 100)))).lorentzDist n p q ≤ ENNReal.ofReal (√(39 / 32) * (1 / 200)) := by
  refine ⟨rootMetric_not_isLocallyLipschitz.2, ?_⟩
  obtain ⟨p, q, hp, hq, -, h1, -, h2⟩ := TimeOrientation.step_1_3 hn (planeChart_isNearMinkowskiChart n)
    (planeChart_isFutureChart (1 / 100)).isChartOrientation (s₀ := 1 / 200) ⟨by norm_num, by norm_num⟩
  have hp' : p.1 = (-(1 / 200), 0) := by
    rw [planeChart_apply] at hp
    refine Prod.ext ?_ ?_
    · have := congrArg (fun x : CoordSpace 1 ↦ x 0) hp; simpa using this
    · have := congrArg (fun x : CoordSpace 1 ↦ x 1) hp; simpa using this
  have hq' : q.1 = (0, 0) := by
    rw [planeChart_apply] at hq
    refine Prod.ext ?_ ?_
    · have := congrArg (fun x : CoordSpace 1 ↦ x 0) hq; simpa using this
    · have := congrArg (fun x : CoordSpace 1 ↦ x 1) hq; simpa using this
  refine ⟨p, q, hp', hq', h1, ?_, h2⟩
  -- the way by `x = 10⁻⁸`
  have hab : (-(1 / 200) + 2 / 10 ^ 8 : ℝ) < -(2 / 10 ^ 8) := by norm_num
  have hU : MapsTo (rootLevel (1 / 10 ^ 8)) (Icc (-(1 / 200) + 2 / 10 ^ 8) (-(2 / 10 ^ 8)))
      (chartDomain (planeChart (1 / 100))) := fun t ht ↦
    mem_chartDomain_planeChart ⟨by simp only [rootLevel]; norm_num at ht ⊢; linarith [ht.1],
      by simp only [rootLevel]; norm_num at ht ⊢; linarith [ht.2]⟩ (by simp only [rootLevel]; norm_num)
  have h3 := TimeOrientation.ofReal_lorentzLength_le_restrict hn hab (rootLevel_isFutureDirectedCurve hn hab) hU
  rw [rootLevel_length hab.le] at h3
  set r : chartDomain (planeChart (1 / 100)) := ⟨rootLevel (1 / 10 ^ 8) (-(1 / 200) + 2 / 10 ^ 8), hU (left_mem_Icc.2 hab.le)⟩ with hr
  set r' : chartDomain (planeChart (1 / 100)) := ⟨rootLevel (1 / 10 ^ 8) (-(2 / 10 ^ 8)), hU (right_mem_Icc.2 hab.le)⟩ with hr'
  have h4 := rootChart_curveLt hn (p := p) (q := r) (by rw [hp', hr]; norm_num [rootLevel, abs_of_pos])
    (by rw [hp', hr]; norm_num [rootLevel])
  have h5 := rootChart_curveLt hn (p := r) (q := r') (by rw [hr, hr']; norm_num [rootLevel]) (by rw [hr, hr']; norm_num [rootLevel])
  have h6 := rootChart_curveLt hn (p := r') (q := q) (by rw [hq', hr']; norm_num [rootLevel, abs_of_pos])
    (by rw [hq', hr']; norm_num [rootLevel])
  have h7 := (le_add_self.trans (TimeOrientation.lorentzDist_add_le hn h4 h5)).trans
    (le_self_add.trans (TimeOrientation.lorentzDist_add_le hn (h4.trans hn h5) h6))
  refine lt_of_lt_of_le ?_ (h3.trans h7)
  have e : √|(1 / 10 ^ 8 : ℝ)| = 1 / 10 ^ 4 := by
    rw [abs_of_pos (by positivity), show (1 / 10 ^ 8 : ℝ) = (1 / 10 ^ 4) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [e]
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
  have h8 : (1.00004 : ℝ) < √(1 + 1 / 10 ^ 4) := Real.lt_sqrt_of_sq_lt (by norm_num)
  norm_num at h8 ⊢
  linarith

/-! ## A curve of an open part that enters the chart -/

/-- The half plane `{t < 0}`. -/
def rootHalf : Opens (ℝ × ℝ) := ⟨{p | p.1 < 0}, isOpen_lt continuous_fst continuous_const⟩

/-- The curve `t ↦ (t, 1/400)` of `{t < 0}`, constant after `t = -1/400`. -/
def rootHalfCurve (t : ℝ) : rootHalf :=
  ⟨(min t (-(1 / 400)), 1 / 400), show min t (-(1 / 400)) < 0 from (min_le_right _ _).trans_lt (by norm_num)⟩

/-- **The bound along `ι`**: `N = {t < 0}`, `ι : N → ℝ²` the inclusion, isometric, with `(0, 0)`, a point of the chart, outside `ι(N)`.
The curve `t ↦ (t, 1/400)` over `[-1/200, -1/400]` is a timelike curve of `N`, its length is `√(21/20) / 400`, more than its increase
`1/400` of `t`, and at most `√(39/32) / 400`, by `Metric.IsIsometricMap.lorentzLength_le_chart`. -/
theorem rootHalf_length (hn : n ≠ 0) :
    ((0, 0) : ℝ × ℝ) ∈ chartDomain (planeChart (1 / 100)) ∧ ((0, 0) : ℝ × ℝ) ∉ range (Subtype.val : rootHalf → ℝ × ℝ) ∧
    (rootMetric.restrict rootHalf).IsPiecewiseTimelikeCurve n (Icc (-(1 / 200)) (-(1 / 400))) rootHalfCurve ∧
    (rootMetric.restrict rootHalf).lorentzLength rootHalfCurve (-(1 / 200)) (-(1 / 400)) = √(21 / 20) * (1 / 400) ∧
    (rootMetric.restrict rootHalf).lorentzLength rootHalfCurve (-(1 / 200)) (-(1 / 400)) ≤ √(39 / 32) * (1 / 400) := by
  have hab : (-(1 / 200) : ℝ) < -(1 / 400) := by norm_num
  have heq : EqOn (fun t ↦ (rootHalfCurve t).1) (rootLevel (1 / 400)) (Icc (-(1 / 200)) (-(1 / 400))) := fun t ht ↦ by
    simp only [rootHalfCurve, rootLevel, min_eq_left ht.2]
  have h1 : (rootMetric.restrict rootHalf).IsPiecewiseTimelikeCurve n (Icc (-(1 / 200)) (-(1 / 400))) rootHalfCurve :=
    (rootLevel_isFutureDirectedCurve hn hab).1.lift_opens heq
  refine ⟨mem_chartDomain_planeChart (by norm_num) (by norm_num), ?_, h1, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    have h2 : x.1.1 < 0 := x.2
    rw [hx] at h2
    exact lt_irrefl _ h2
  · rw [Metric.restrict_lorentzLength, Metric.lorentzLength_congr hab.le heq, rootLevel_length hab.le]
    have e : √|(1 / 400 : ℝ)| = 1 / 20 := by
      rw [abs_of_pos (by positivity), show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [e]; norm_num
  · have h2 := (rootMetric.restrict_isIsometricMap rootHalf).lorentzLength_le_chart (rootTime.restrict rootHalf)
      (contMDiff_subtype_val (n := n)) (planeChart_isNearMinkowskiChart n) hn hn le_rfl hab h1 fun t ht ↦ by
        have h3 : (rootHalfCurve t).1 = rootLevel (1 / 400) t := heq ht
        rw [h3]
        exact mem_chartDomain_planeChart ⟨by simp only [rootLevel]; norm_num at ht ⊢; linarith [ht.1],
          by simp only [rootLevel]; norm_num at ht ⊢; linarith [ht.2]⟩ (by simp only [rootLevel]; norm_num)
    refine h2.trans_eq ?_
    rw [chartSpeed_coneDelta, planeChart_apply, planeChart_apply, planeCoord_apply_zero, planeCoord_apply_zero,
      show (rootHalfCurve (-(1 / 400))).1 = _ from heq (right_mem_Icc.2 hab.le),
      show (rootHalfCurve (-(1 / 200))).1 = _ from heq (left_mem_Icc.2 hab.le)]
    norm_num [rootLevel, abs_of_pos]

/-- **`Metric.exists_chart_step_1_3` for the curve `s ↦ (s, s²/4)`** and a metric that is not C¹: every hypothesis holds. -/
theorem rootCurve_step_1_3 : ∃ k > (0 : ℝ), ∃ (ε : ℝ) (φ : OpenPartialHomeomorph (ℝ × ℝ) (CoordSpace 1)),
    rootMetric.IsNearMinkowskiChart ∞ (coneDelta 1) ε φ ∧ rootCurve 0 ∈ φ.source ∧
      ∀ s₀ s₁, 0 ≤ s₁ → s₁ < s₀ → s₀ < ε → ∀ (a b : ℝ) (c : ℝ → ℝ × ℝ), a < b →
        rootMetric.IsPiecewiseTimelikeCurve ∞ (Icc a b) c → MapsTo c (Icc a b) φ.source → c a = rootCurve (k * -s₀) →
        c b = rootCurve (k * -s₁) → rootMetric.lorentzLength c a b ≤ √(39 / 32) * (s₀ - s₁) := by
  obtain ⟨k, hk, h⟩ := rootMetric.exists_chart_step_1_3 (d := 1) (n := ⊤) (by simp) (by simp) rootCurve_isFutureDirectedCurve.1
  obtain ⟨ε, φ, h1, -, h2, -, -, h3, -⟩ := h univ univ_mem
  exact ⟨k, hk, ε, φ, h1, h2, h3⟩

end Lorentz
