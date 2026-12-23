import Lorentz.TimelikeDiameter.Distance

/-!
# The Lorentzian distance of Minkowski space (Sbierski 1507.00601, Theorem 3.1, Step 2.2)

Target T-loc-minkowski-timelike-diameter (`programme/roadmap.toml`; layer 3, model minkowski). No label is marked: these are
steps of the proof of `schwthm:MinkInex` (Sbierski, arXiv 1507.00601, Theorem 3.1,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`), which is not proved here.

Step 2.1, `:570`:

> Recall that for $p, q \in \Mmink$ with $p \ll q $, the unique Lorentzian length maximising timelike geodesic from $p$ to $q$
> is given by the straight line connecting $p$ with $q$.

Step 2.2, `:586–603`:

> Let $\lambda : [0, \infty) \to \Mmink$ be a future directed and future inextendible timelike curve. Then $d\big(\lambda(0),
> \lambda(s)\big) \to \infty$ for $s \to \infty$.

> After a translation of the coordinate system we can again assume that $\lambda(0) = 0$, so that $d\big(\lambda(0),
> \lambda(s)\big)$ is given by $\sqrt{- m\big(\lambda(s), \lambda(s)\big)}$. […] The future inextendibility of $\lambda =
> (\lambda_0, \lambda_1, \ldots, \lambda_d)$ implies that $\lambda_0(s) \to \infty$ for $s \to \infty$.

Minkowski space is `ℝ × F`, `F` a real inner product space, with `m = -dt² + |dx|²`; the paper's is `F = ℝ^d`, `d ≥ 1`.

* `minkowski_isGreatest_lorentzLength`: for `p ≪ q` the greatest length of the future-directed timelike curves from `p` to `q`
  is `√(-m(q - p, q - p))`, the length of the straight line (`minkowski_lorentzLength_line`).
* `minkowski_eq_line_of_lorentzLength_eq`: a curve with that length is the straight line, up to its parameter.
* `minkowski_lorentzDist_eq`: `d(p, q) = √(-m(q - p, q - p))` for `p ≪ q`; `minkowski_lorentzDist_sq`: `d(p, q)² =
  -m(q - p, q - p)`; `d(p, q) = 0` otherwise. `minkowski_curveLt_iff`: `p ≪ q` iff `|x(q) - x(p)| < t(q) - t(p)`.
* `minkowski_exists_isFutureEnd_or_tendsto`: along a future-directed timelike curve the time coordinate tends to `∞`, or
  the curve has a future end point.
* Step 2.2: `minkowski_tendsto_lorentzDist_atTop`, over `[0, ∞)`; `minkowski_tendsto_lorentzDist_of_futureInextendible`,
  over `[a, b)` with « future inextendible » of Definition 2.10; `minkowski_exists_forall_lt_lorentzDist`, over any interval.
* `minkowski_timelikeDiam`: the timelike diameter of Minkowski space is `∞`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `F = ℝ^d`, `d ≥ 1` | ⚠ weakened: any real inner product space; complete for Step 2.2, where the paper's is |
| `λ` a timelike curve, piecewise smooth | ⚠ weakened: piecewise of class C^n, `n ≠ 0` |
| `λ` future directed, future inextendible | ✓ carried |

## SCOPE (disclosed)

* Definition 2.10 is for intervals with real ends, and Step 2.2 is about `[0, ∞)`. Reading: `λ` is future inextendible if
  `λ(s)` has no limit as `s → ∞`. It is Definition 2.10 for `λ` after the change of time `s = t / (1 - t)`
  (`futureExtendible_comp_iff`).
* The statement is about the distance of the points, not the length of `λ` between them, which can stay bounded
  (`Lorentz.exists_bounded_length_tendsto_lorentzDist`).
* Step 2.1 (the homotopy) is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Lorentz

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ∞ω} {I : Set ℝ} {c : ℝ → ℝ × F} {a b : ℝ}
  {p q x y w : ℝ × F}

/-! ## 1. The reverse Cauchy–Schwarz inequality -/

theorem minkowskiForm_self (v : ℝ × F) : minkowskiForm F v v = -v.1 ^ 2 + ‖v.2‖ ^ 2 := by
  rw [minkowskiForm_apply, real_inner_self_eq_norm_sq, sq v.1]

theorem minkowskiForm_comm (v w : ℝ × F) : minkowskiForm F v w = minkowskiForm F w v := by
  rw [minkowskiForm_apply, minkowskiForm_apply, mul_comm, real_inner_comm]

theorem minkowskiForm_self_neg (h : ‖x.2‖ < x.1) : minkowskiForm F x x < 0 := by
  rw [minkowskiForm_self]
  nlinarith [norm_nonneg x.2]

/-- **The reverse Cauchy–Schwarz inequality** for two future-directed causal vectors. -/
theorem sqrt_mul_sqrt_le_neg_minkowskiForm (hx : ‖x.2‖ ≤ x.1) (hy : ‖y.2‖ ≤ y.1) :
    √(-minkowskiForm F x x) * √(-minkowskiForm F y y) ≤ -minkowskiForm F x y := by
  have hx0 := norm_nonneg x.2
  have hy0 := norm_nonneg y.2
  have h1 : ‖x.2‖ * ‖y.2‖ ≤ x.1 * y.1 := mul_le_mul hx hy hy0 (hx0.trans hx)
  have h2 : x.1 * y.1 - ‖x.2‖ * ‖y.2‖ ≤ -minkowskiForm F x y := by
    rw [minkowskiForm_apply]
    linarith [real_inner_le_norm x.2 y.2]
  refine le_trans ?_ h2
  have h3 : 0 ≤ -minkowskiForm F x x := by rw [minkowskiForm_self]; nlinarith
  rw [← Real.sqrt_mul h3]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  rw [minkowskiForm_self, minkowskiForm_self]
  nlinarith [sq_nonneg (x.1 * ‖y.2‖ - y.1 * ‖x.2‖)]

/-- **The equality case of the reverse triangle inequality.** -/
theorem eq_smul_add_of_sqrt_add_le (hx : ‖x.2‖ < x.1) (hy : ‖y.2‖ < y.1)
    (h : √(-minkowskiForm F (x + y) (x + y)) ≤ √(-minkowskiForm F x x) + √(-minkowskiForm F y y)) :
    x = (√(-minkowskiForm F x x) / (√(-minkowskiForm F x x) + √(-minkowskiForm F y y))) • (x + y) := by
  have hX := minkowskiForm_self_neg hx
  have hY := minkowskiForm_self_neg hy
  set X := √(-minkowskiForm F x x) with hXd
  set Y := √(-minkowskiForm F y y) with hYd
  have hX0 : 0 < X := Real.sqrt_pos.2 (by linarith)
  have hY0 : 0 < Y := Real.sqrt_pos.2 (by linarith)
  have hX2 : X ^ 2 = -minkowskiForm F x x := Real.sq_sqrt (by linarith)
  have hY2 : Y ^ 2 = -minkowskiForm F y y := Real.sq_sqrt (by linarith)
  have h1 : -minkowskiForm F (x + y) (x + y) ≤ (X + Y) ^ 2 := (Real.sqrt_le_left (by positivity)).1 h
  have h2 : -minkowskiForm F x y ≤ X * Y := by
    have e : minkowskiForm F (x + y) (x + y) =
        minkowskiForm F x x + 2 * minkowskiForm F x y + minkowskiForm F y y := by
      simp only [map_add, add_apply]
      rw [minkowskiForm_comm y x]; ring
    rw [e] at h1
    nlinarith
  have h3 : -minkowskiForm F x y = X * Y := le_antisymm h2 (sqrt_mul_sqrt_le_neg_minkowskiForm hx.le hy.le)
  -- `Y x - X y` is orthogonal to `x`, and of square zero
  set z := Y • x - X • y with hz
  have h4 : (minkowski F).val x x z = 0 := by
    change minkowskiForm F x z = 0
    simp only [hz, map_sub, map_smul, smul_eq_mul]
    linear_combination Y * hX2 + X * h3
  have h5 : minkowskiForm F z z = 0 := by
    simp only [hz, map_sub, map_smul, smul_eq_mul, sub_apply, smul_apply]
    rw [minkowskiForm_comm y x]
    linear_combination Y ^ 2 * hX2 + X ^ 2 * hY2 + 2 * X * Y * h3
  have h6 : z = 0 := by
    by_contra h0
    exact (Metric.IsTimelike.pos_of_orthogonal (g := minkowski F) (x := x) (u := x) hX h4 h0).ne' h5
  have h7 : Y • x = X • y := sub_eq_zero.1 h6
  have h8 : (X + Y) • x = X • (x + y) := by rw [add_smul, smul_add, h7]
  rw [div_eq_inv_mul, mul_smul, ← h8, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-! ## 2. The straight line maximises -/

theorem minkowski_speedOn (c : ℝ → ℝ × F) (J : Set ℝ) (t : ℝ) : (minkowski F).speedOn c J t =
    √(-minkowskiForm F (derivWithin c J t) (derivWithin c J t)) :=
  Metric.speedOn_of_velocityOn (velocityOn_eq_derivWithin c J t)

/-- **The length against a fixed future-directed timelike vector** `u`: `√(-m(u, u)) L(c) ≤ -m(u, c(b) - c(a))`. -/
theorem minkowski_sqrt_mul_lorentzLength_le (hn : n ≠ 0) (hab : a < b)
    (h : (minkowskiTime F).IsPiecewiseTimelike n (Icc a b) c) {u : ℝ × F} (hu : ‖u.2‖ < u.1) :
    √(-minkowskiForm F u u) * (minkowski F).lorentzLength c a b ≤ -minkowskiForm F u (c b - c a) := by
  have hint := (Metric.intervalIntegrable_speedOn (g := minkowski F) hn hab.le h.isPiecewiseContMDiff).const_mul
    √(-minkowskiForm F u u)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le] at hint
  have hR : ∀ t, ∃ w : ℝ × F, t ∈ Ioo a b → HasDerivWithinAt c w (Ioi t) t ∧
      √(-minkowskiForm F u u) * (minkowski F).speedOn c (Icc a b) t ≤ -minkowskiForm F u w := by
    intro t
    by_cases ht : t ∈ Ioo a b
    swap; · exact ⟨0, fun h ↦ absurd h ht⟩
    obtain ⟨r, hr, h1⟩ := h.right t (Ioo_subset_Icc_self ht) b (right_mem_Icc.2 hab.le) ht.2
    have h2 := minkowski_isTimelikeSegment_iff.1 h1
    have htt : t ∈ Icc t r := left_mem_Icc.2 hr.1.le
    have hud : UniqueDiffWithinAt ℝ (Icc t r) t := uniqueDiffOn_Icc hr.1 t htt
    have h3 := (h2.1.differentiableOn hn t htt).hasDerivWithinAt
    have h4 := h2.2 t htt
    refine ⟨derivWithin c (Icc t r) t, fun _ ↦ ⟨h3.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hr.1), ?_⟩⟩
    refine le_trans ?_ (sqrt_mul_sqrt_le_neg_minkowskiForm hu.le h4.le)
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [minkowski_speedOn]
    by_cases hd : DifferentiableWithinAt ℝ c (Icc a b) t
    · rw [(hd.hasDerivWithinAt.mono (Icc_subset_Icc ht.1.le hr.2)).derivWithin hud]
    · rw [derivWithin_zero_of_not_differentiableWithinAt hd]
      simp
  choose w hw using hR
  have hL : ∀ (s : Set ℝ) (t : ℝ) (w : ℝ × F), HasDerivWithinAt c w s t →
      HasDerivWithinAt (fun t ↦ -minkowskiForm F u (c t)) (-minkowskiForm F u w) s t := fun s t w h ↦
    ((minkowskiForm F u).hasFDerivAt.comp_hasDerivWithinAt t h).neg
  have h1 := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab.le
    (g := fun t ↦ -minkowskiForm F u (c t)) (g' := fun t ↦ -minkowskiForm F u (w t))
    (((minkowskiForm F u).continuous.comp_continuousOn (h.continuousOn hn)).neg)
    (fun t ht ↦ hL _ _ _ (hw t ht).1) hint (fun t ht ↦ (hw t ht).2)
  rw [intervalIntegral.integral_const_mul] at h1
  rw [map_sub]
  unfold Metric.lorentzLength
  linarith

/-- **No timelike curve from `c(a)` to `c(b)` is longer than the straight line.** -/
theorem minkowski_lorentzLength_le (hn : n ≠ 0) (hab : a < b)
    (h : (minkowskiTime F).IsPiecewiseTimelike n (Icc a b) c) :
    (minkowski F).lorentzLength c a b ≤ √(-minkowskiForm F (c b - c a) (c b - c a)) := by
  have hu : ‖(c b - c a).2‖ < (c b - c a).1 := minkowskiTime_norm_lt_of_lt
    (h.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab)
  have h1 := minkowski_sqrt_mul_lorentzLength_le hn hab h hu
  have h2 := minkowskiForm_self_neg hu
  have h3 : 0 < √(-minkowskiForm F (c b - c a) (c b - c a)) := Real.sqrt_pos.2 (by linarith)
  have h4 := Real.mul_self_sqrt (show 0 ≤ -minkowskiForm F (c b - c a) (c b - c a) by linarith)
  exact le_of_mul_le_mul_left (h1.trans_eq h4.symm) h3

/-- The straight line from `p` to `q`, `p ≪ q`, is a future-directed timelike curve, for every class. -/
theorem minkowski_line_isFutureDirectedCurve (hn : n ≠ 0) (h : ‖q.2 - p.2‖ < q.1 - p.1) :
    (minkowskiTime F).IsFutureDirectedCurve n (Icc 0 1) fun s : ℝ ↦ p + s • (q - p) := by
  refine minkowski_isFutureDirectedCurve (by fun_prop) hn ordConnected_Icc ⟨0, by simp, 1, by simp, zero_ne_one⟩ fun t _ ↦ ?_
  have : HasDerivAt (fun s : ℝ ↦ p + s • (q - p)) (q - p) t := by
    simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  rw [this.deriv]
  exact h

/-- **The length of the straight line** from `p` to `q`. -/
theorem minkowski_lorentzLength_line (p q : ℝ × F) :
    (minkowski F).lorentzLength (fun s : ℝ ↦ p + s • (q - p)) 0 1 = √(-minkowskiForm F (q - p) (q - p)) := by
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, (minkowski F).speedOn (fun s : ℝ ↦ p + s • (q - p)) (Icc 0 1) t =
      √(-minkowskiForm F (q - p) (q - p)) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have : HasDerivAt (fun s : ℝ ↦ p + s • (q - p)) (q - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
    rw [minkowski_speedOn, this.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
  rw [Metric.lorentzLength, intervalIntegral.integral_congr h]
  simp

/-- `p ≪ q` in Minkowski space, for Sbierski's curves of every class. -/
theorem minkowski_curveLt_iff (hn : n ≠ 0) :
    (minkowskiTime F).CurveLt n p q ↔ ‖q.2 - p.2‖ < q.1 - p.1 := by
  constructor
  · rintro ⟨a, b, σ, hab, hσ, rfl, rfl⟩
    exact minkowskiTime_norm_lt_of_lt (((TimeOrientation.isFutureDirectedCurve_iff hn).1 hσ).2.lt_of_lt hn (W := ⊤)
      (fun _ _ ↦ trivial) (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab)
  · intro h
    exact ⟨0, 1, _, zero_lt_one, minkowski_line_isFutureDirectedCurve hn h, by simp, by simp⟩

/-- **The straight line maximises**: for `p ≪ q` the greatest length of the future-directed timelike curves from `p` to `q` is
`√(-m(q - p, q - p))`, and the straight line has it. -/
theorem minkowski_isGreatest_lorentzLength (hn : n ≠ 0) (h : (minkowskiTime F).CurveLt n p q) :
    (minkowskiTime F).IsFutureDirectedCurve n (Icc 0 1) (fun s : ℝ ↦ p + s • (q - p)) ∧
    (minkowski F).lorentzLength (fun s : ℝ ↦ p + s • (q - p)) 0 1 = √(-minkowskiForm F (q - p) (q - p)) ∧
    IsGreatest {L : ℝ | ∃ σ : ℝ → ℝ × F, (minkowskiTime F).IsFutureDirectedCurve n (Icc 0 1) σ ∧ σ 0 = p ∧ σ 1 = q ∧
      L = (minkowski F).lorentzLength σ 0 1} √(-minkowskiForm F (q - p) (q - p)) := by
  have h1 := minkowski_line_isFutureDirectedCurve hn ((minkowski_curveLt_iff hn).1 h)
  refine ⟨h1, minkowski_lorentzLength_line p q, ⟨_, h1, by simp, by simp, (minkowski_lorentzLength_line p q).symm⟩, ?_⟩
  rintro _ ⟨σ, hσ, rfl, rfl, rfl⟩
  exact minkowski_lorentzLength_le hn zero_lt_one ((TimeOrientation.isFutureDirectedCurve_iff hn).1 hσ).2

/-- **« Unique »** (:570): a future-directed timelike curve from `p` to `q` with the length of the straight line is the
straight line, up to its parameter. -/
theorem minkowski_eq_line_of_lorentzLength_eq (hn : n ≠ 0) (hab : a < b)
    (h : (minkowskiTime F).IsFutureDirectedCurve n (Icc a b) c)
    (hL : (minkowski F).lorentzLength c a b = √(-minkowskiForm F (c b - c a) (c b - c a))) :
    ∃ θ : ℝ → ℝ, StrictMonoOn θ (Icc a b) ∧ ContinuousOn θ (Icc a b) ∧ θ a = 0 ∧ θ b = 1 ∧
      ∀ t ∈ Icc a b, c t = c a + θ t • (c b - c a) := by
  have hc := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 h).2
  have hlt : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → ‖(c t - c s).2‖ < (c t - c s).1 := fun s hs t ht hst ↦
    minkowskiTime_norm_lt_of_lt (hc.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs ht hst)
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  have hT : 0 < (c b - c a).1 := (norm_nonneg _).trans_lt (hlt a ha b hb hab)
  have key : ∀ t ∈ Icc a b, ∃ k : ℝ, c t - c a = k • (c b - c a) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h1
    · exact ⟨0, by simp⟩
    rcases ht.2.eq_or_lt with rfl | h2
    · exact ⟨1, by simp⟩
    have h3 := Metric.lorentzLength_add (g := minkowski F) hn hc.isPiecewiseContMDiff ht
    have h4 := minkowski_lorentzLength_le hn h1 (hc.mono (Icc_subset_Icc le_rfl ht.2) ordConnected_Icc)
    have h5 := minkowski_lorentzLength_le hn h2 (hc.mono (Icc_subset_Icc ht.1 le_rfl) ordConnected_Icc)
    have e : c b - c a = (c t - c a) + (c b - c t) := by abel
    have h6 := eq_smul_add_of_sqrt_add_le (hlt a ha t ht h1) (hlt t ht b hb h2) (by rw [← e]; linarith)
    rw [← e] at h6
    exact ⟨_, h6⟩
  have hθ : ∀ t ∈ Icc a b, c t = c a + ((c t - c a).1 / (c b - c a).1) • (c b - c a) := by
    intro t ht
    obtain ⟨k, hk⟩ := key t ht
    have h1 : (c t - c a).1 / (c b - c a).1 = k := by
      rw [hk, Prod.smul_fst, smul_eq_mul, mul_div_cancel_right₀ _ hT.ne']
    rw [h1, ← hk]; abel
  refine ⟨fun t ↦ (c t - c a).1 / (c b - c a).1, fun s hs t ht hst ↦ ?_, ?_, by simp, div_self hT.ne', hθ⟩
  · refine div_lt_div_of_pos_right ?_ hT
    have := (norm_nonneg _).trans_lt (hlt s hs t ht hst)
    simp only [Prod.fst_sub] at this ⊢
    linarith
  · exact ((continuous_fst.comp_continuousOn ((hc.continuousOn hn).sub continuousOn_const))).div_const _

/-! ## 3. The distance -/

/-- **`d(p, q) = √(-m(q - p, q - p))` for `p ≪ q`**, and `0` otherwise, for the curves of every class `n ≠ 0`. -/
theorem minkowski_lorentzDist_eq (hn : n ≠ 0) (p q : ℝ × F) : ((minkowskiTime F).CurveLt n p q →
    (minkowskiTime F).lorentzDist n p q = ENNReal.ofReal √(-minkowskiForm F (q - p) (q - p))) ∧
      (¬ (minkowskiTime F).CurveLt n p q → (minkowskiTime F).lorentzDist n p q = 0) := by
  refine ⟨fun h ↦ ?_, TimeOrientation.lorentzDist_of_not_mem⟩
  obtain ⟨h1, h2, h3⟩ := minkowski_isGreatest_lorentzLength hn h
  refine le_antisymm (TimeOrientation.lorentzDist_le fun σ hσ h0 h1 ↦
    ENNReal.ofReal_le_ofReal (h3.2 ⟨σ, hσ, h0, h1, rfl⟩)) ?_
  have h4 := TimeOrientation.ofReal_lorentzLength_le hn zero_lt_one h1
  rw [h2] at h4
  simpa using h4

/-- **`d(p, q)² = -m(q - p, q - p)` for `p ≪ q`.** -/
theorem minkowski_lorentzDist_sq (hn : n ≠ 0) (h : (minkowskiTime F).CurveLt n p q) :
    (minkowskiTime F).lorentzDist n p q ≠ ⊤ ∧
      ((minkowskiTime F).lorentzDist n p q).toReal ^ 2 = -minkowskiForm F (q - p) (q - p) := by
  have h1 := minkowskiForm_self_neg (x := q - p) ((minkowski_curveLt_iff hn).1 h)
  rw [(minkowski_lorentzDist_eq hn p q).1 h]
  exact ⟨ENNReal.ofReal_ne_top, by rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]⟩

/-- `d(p, q)` is at most the difference of the times. -/
theorem minkowski_lorentzDist_le (hn : n ≠ 0) (p q : ℝ × F) :
    (minkowskiTime F).lorentzDist n p q ≤ ENNReal.ofReal (q.1 - p.1) := by
  by_cases h : (minkowskiTime F).CurveLt n p q
  · rw [(minkowski_lorentzDist_eq hn p q).1 h]
    have h1 := (minkowski_curveLt_iff hn).1 h
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨(norm_nonneg _).trans h1.le, ?_⟩)
    rw [minkowskiForm_self]
    simp only [Prod.fst_sub]
    nlinarith [sq_nonneg ‖(q - p).2‖]
  · rw [(minkowski_lorentzDist_eq hn p q).2 h]; exact zero_le

/-- **The timelike diameter of Minkowski space is `∞`.** -/
theorem minkowski_timelikeDiam (hn : n ≠ 0) : (minkowskiTime F).timelikeDiam n = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  have h : (minkowskiTime F).CurveLt n (0 : ℝ × F) (r + 1, 0) := (minkowski_curveLt_iff hn).2 (by
    simpa using (by positivity : (0 : ℝ) < r + 1))
  refine le_trans ?_ (TimeOrientation.lorentzDist_le_timelikeDiam (0 : ℝ × F) (r + 1, 0))
  rw [(minkowski_lorentzDist_eq hn _ _).1 h, minkowskiForm_self]
  have e : √(-(-((((r : ℝ) + 1, (0 : F)) - (0 : ℝ × F)).1) ^ 2 + ‖(((r : ℝ) + 1, (0 : F)) - (0 : ℝ × F)).2‖ ^ 2)) = r + 1 := by
    simp only [sub_zero, norm_zero]
    rw [show -(-((r : ℝ) + 1) ^ 2 + 0 ^ 2) = ((r : ℝ) + 1) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [e, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## 4. Step 2.2 -/

/-- **(FutureInex), `:590–593`**: along a future-directed timelike curve of Minkowski space, over any interval, the time
coordinate is unbounded, or the curve has a future end point. `F` is complete. -/
theorem minkowski_exists_isFutureEnd_or_tendsto [CompleteSpace F] (hn : n ≠ 0) (hne : I.Nonempty)
    (h : (minkowskiTime F).IsPiecewiseTimelike n I c) :
    (∃ y, IsFutureEnd I c y) ∨ ∀ C : ℝ, ∃ s₀ ∈ I, ∀ s ∈ I, s₀ ≤ s → C < (c s).1 := by
  haveI : Nonempty I := hne.to_subtype
  have hle : ∀ s t : I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1 := by
    intro s t hst
    rcases eq_or_lt_of_le hst with rfl | h1
    · simp
    · exact (minkowskiTime_norm_lt_of_lt (h.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) s.2 t.2 h1)).le
  have hmono : Monotone fun s : I ↦ (c s).1 := fun s t hst ↦ by
    have := (norm_nonneg _).trans (hle s t hst); simp only; linarith
  rcases tendsto_atTop_of_monotone hmono with h1 | ⟨l, hl⟩
  · right
    intro C
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (h1.eventually (eventually_gt_atTop C))
    exact ⟨s₀, s₀.2, fun s hs hst ↦ hs₀ ⟨s, hs⟩ hst⟩
  · left
    have hcau : CauchySeq fun s : I ↦ (c s).2 := by
      refine cauchySeq_of_le_tendsto_0' (fun s : I ↦ l - (c s).1) (fun s t hst ↦ ?_)
        (by simpa using (tendsto_const_nhds (x := l)).sub hl)
      rw [dist_comm, dist_eq_norm]
      exact (hle s t hst).trans (sub_le_sub_right (hmono.ge_of_tendsto hl t) _)
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨(l, z), fun O hO ↦ ?_⟩
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((hl.prodMk_nhds hz).eventually hO)
    exact ⟨s₀, s₀.2, fun s hs hst ↦ hs₀ ⟨s, hs⟩ hst⟩

/-- **Step 2.2 over any interval `I`**: along a future-directed timelike curve without a future end point, the distance
from any of its points becomes larger than any number. -/
theorem minkowski_exists_forall_lt_lorentzDist [CompleteSpace F] (hn : n ≠ 0)
    (h : (minkowskiTime F).IsPiecewiseTimelike n I c) (hend : ¬ ∃ y, IsFutureEnd I c y) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (C : ℝ) :
    ∃ s₁ ∈ I, ∀ s ∈ I, s₁ ≤ s → ENNReal.ofReal C < (minkowskiTime F).lorentzDist n (c s₀) (c s) := by
  -- a later point of the curve
  obtain ⟨r, hr, hsr⟩ : ∃ r ∈ I, s₀ < r := by
    by_contra hcon
    push Not at hcon
    refine hend ⟨c s₀, fun O hO ↦ ⟨s₀, hs₀, fun s hs hst ↦ ?_⟩⟩
    rw [le_antisymm (hcon s hs) hst]
    exact mem_of_mem_nhds hO
  have hlt : ∀ s ∈ I, ∀ t ∈ I, s < t → ‖(c t).2 - (c s).2‖ < (c t).1 - (c s).1 := fun s hs t ht hst ↦
    minkowskiTime_norm_lt_of_lt (h.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs ht hst)
  set δ := (c r).1 - (c s₀).1 - ‖(c r).2 - (c s₀).2‖ with hδ
  have hδ0 : 0 < δ := by linarith [hlt s₀ hs₀ r hr hsr]
  obtain ⟨s₁, hs₁, h1⟩ := (minkowski_exists_isFutureEnd_or_tendsto hn ⟨s₀, hs₀⟩ h).resolve_left hend
    ((c r).1 + (C ^ 2 + 1) / δ)
  refine ⟨s₁, hs₁, fun s hs hst ↦ ?_⟩
  have h2 := h1 s hs hst
  have h3 : 0 < (C ^ 2 + 1) / δ := by positivity
  have hrs : r < s := by
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with rfl | h4
    · linarith
    · linarith [(norm_nonneg _).trans_lt (hlt s hs r hr h4)]
  have hs₀s := hlt s₀ hs₀ s hs (hsr.trans hrs)
  rw [(minkowski_lorentzDist_eq hn _ _).1 ((minkowski_curveLt_iff hn).2 hs₀s)]
  have h5 : C ^ 2 < -minkowskiForm F (c s - c s₀) (c s - c s₀) := by
    rw [minkowskiForm_self, Prod.fst_sub, Prod.snd_sub]
    have h6 := (hlt r hr s hs hrs).le
    have h7 : ‖(c s).2 - (c s₀).2‖ ≤ ‖(c r).2 - (c s₀).2‖ + ((c s).1 - (c r).1) := by
      have := norm_add_le ((c r).2 - (c s₀).2) ((c s).2 - (c r).2)
      rw [show (c r).2 - (c s₀).2 + ((c s).2 - (c r).2) = (c s).2 - (c s₀).2 by abel] at this
      linarith
    have h8 : C ^ 2 + 1 < δ * ((c s).1 - (c r).1) := by
      rw [← div_lt_iff₀' hδ0]; linarith
    have h9 := norm_nonneg ((c s).2 - (c s₀).2)
    have h10 : δ ≤ (c s).1 - (c s₀).1 - ‖(c s).2 - (c s₀).2‖ := by rw [hδ]; linarith
    have h11 : (c s).1 - (c r).1 ≤ (c s).1 - (c s₀).1 + ‖(c s).2 - (c s₀).2‖ := by
      linarith [(norm_nonneg _).trans_lt (hlt s₀ hs₀ r hr hsr)]
    have h12 : 0 ≤ (c s).1 - (c r).1 := by linarith
    nlinarith [mul_le_mul h10 h11 h12 (hδ0.le.trans h10)]
  have h6 : C < √(-minkowskiForm F (c s - c s₀) (c s - c s₀)) := Real.lt_sqrt_of_sq_lt h5
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 ((sq_nonneg C).trans_lt h5))).2 h6

/-- A curve over `[a, ∞)` has a future end point exactly when it has a limit. -/
theorem isFutureEnd_Ici_iff {X : Type*} [TopologicalSpace X] {c : ℝ → X} {y : X} :
    IsFutureEnd (Ici a) c y ↔ Tendsto c atTop (𝓝 y) := by
  constructor
  · intro h O hO
    obtain ⟨t, ht, h1⟩ := h O hO
    exact mem_atTop_sets.2 ⟨t, fun s hs ↦ h1 s (le_trans ht hs) hs⟩
  · intro h O hO
    obtain ⟨t, ht⟩ := mem_atTop_sets.1 (h hO)
    exact ⟨max a t, mem_Ici.2 (le_max_left _ _), fun s _ hs ↦ ht s ((le_max_right _ _).trans hs)⟩

/-- **The reading of « future inextendible » over `[0, ∞)`**: the curve `λ` has a limit at `∞` if and only if, after the
change of time `s = t / (1 - t)` onto `[0, 1)`, it is future extendible in the sense of Definition 2.10. -/
theorem futureExtendible_comp_iff {X : Type*} [TopologicalSpace X] {c : ℝ → X} (hc : ContinuousOn c (Ici 0)) :
    FutureExtendible 1 (Ico 0 1) (fun t ↦ c (t / (1 - t))) ↔ ∃ y, Tendsto c atTop (𝓝 y) := by
  have hmaps : MapsTo (fun t : ℝ ↦ t / (1 - t)) (Ico 0 1) (Ici 0) := fun t ht ↦
    div_nonneg ht.1 (by linarith [ht.2])
  have h1 : ContinuousOn (fun t ↦ c (t / (1 - t))) (Ico 0 1) :=
    hc.comp (continuousOn_id.div (by fun_prop) fun t ht ↦ by linarith [ht.2]) hmaps
  rw [futureExtendible_iff (a := 0) ⟨zero_lt_one, .inr (.inr (.inl rfl))⟩ h1]
  refine exists_congr fun y ↦ ?_
  rw [← isFutureEnd_Ici_iff (a := 0)]
  have hinv : ∀ s : ℝ, 0 ≤ s → s / (1 + s) ∈ Ico (0 : ℝ) 1 ∧ s / (1 + s) / (1 - s / (1 + s)) = s := fun s hs ↦ by
    have h2 : 0 < 1 + s := by linarith
    refine ⟨⟨by positivity, (div_lt_one h2).2 (by linarith)⟩, ?_⟩
    field_simp
    ring
  constructor
  · intro h O hO
    obtain ⟨t, ht, h2⟩ := h O hO
    refine ⟨t / (1 - t), hmaps ht, fun s hs hts ↦ ?_⟩
    obtain ⟨h3, h4⟩ := hinv s hs
    have h5 := h2 _ h3 (by
      have h6 : 0 < 1 - t := by linarith [ht.2]
      have h7 : (0 : ℝ) < 1 + s := by linarith [mem_Ici.1 hs]
      rw [div_le_iff₀ h6] at hts
      rw [le_div_iff₀ h7]
      nlinarith)
    simpa only [h4] using h5
  · intro h O hO
    obtain ⟨s, hs, h2⟩ := h O hO
    obtain ⟨h3, h4⟩ := hinv s hs
    refine ⟨_, h3, fun t ht hts ↦ h2 _ (hmaps ht) ?_⟩
    have h6 : 0 < 1 - t := by linarith [ht.2]
    have h7 : (0 : ℝ) < 1 + s := by linarith [mem_Ici.1 hs]
    rw [div_le_iff₀ h7] at hts
    rw [le_div_iff₀ h6]
    nlinarith

/-- **Sbierski 1507.00601, Theorem 3.1, Step 2.2**: `λ : [0, ∞) → ℝ × F` is a future-directed timelike curve, future
inextendible: `λ(s)` has no limit as `s → ∞`. Then `d(λ(0), λ(s)) → ∞`. -/
theorem minkowski_tendsto_lorentzDist_atTop [CompleteSpace F] (hn : n ≠ 0)
    (h : (minkowskiTime F).IsFutureDirectedCurve n (Ici 0) c) (hend : ¬ ∃ y, Tendsto c atTop (𝓝 y)) :
    Tendsto (fun s ↦ (minkowskiTime F).lorentzDist n (c 0) (c s)) atTop (𝓝 ⊤) := by
  refine ENNReal.tendsto_nhds_top fun N ↦ ?_
  obtain ⟨s₁, hs₁, h1⟩ := minkowski_exists_forall_lt_lorentzDist hn ((TimeOrientation.isFutureDirectedCurve_iff hn).1 h).2
    (by simpa only [isFutureEnd_Ici_iff] using hend) (self_mem_Ici (a := (0 : ℝ))) N
  filter_upwards [eventually_ge_atTop s₁] with s hs
  simpa using h1 s (le_trans hs₁ hs) hs

/-- **Step 2.2 over `[a, b)`**, with Definition 2.10 as printed, as it is used for `γ : [-1, 0) → M` in Step 2: if `λ` is a
future-directed timelike curve over `[a, b)`, future inextendible, then `d(λ(s₀), λ(s)) → ∞` as `s → b`, for every `s₀`. -/
theorem minkowski_tendsto_lorentzDist_of_futureInextendible [CompleteSpace F] (hn : n ≠ 0)
    (h : (minkowskiTime F).IsFutureDirectedCurve n (Ico a b) c) (hend : FutureInextendible b (Ico a b) c) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ico a b) :
    Tendsto (fun s ↦ (minkowskiTime F).lorentzDist n (c s₀) (c s)) (𝓝[<] b) (𝓝 ⊤) := by
  have hc := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 h).2
  rw [FutureInextendible, futureExtendible_iff ⟨hs₀.1.trans_lt hs₀.2, .inr (.inr (.inl rfl))⟩ (hc.continuousOn hn)] at hend
  refine ENNReal.tendsto_nhds_top fun N ↦ ?_
  obtain ⟨s₁, hs₁, h1⟩ := minkowski_exists_forall_lt_lorentzDist hn hc hend hs₀ N
  filter_upwards [Ico_mem_nhdsLT hs₁.2] with s hs
  simpa using h1 s ⟨hs₁.1.trans hs.1, hs.2⟩ hs.1

end Lorentz
