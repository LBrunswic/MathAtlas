import Lorentz.FlrwOneConnected.Theorem

/-!
# An instance: a full turn is timelike homotopic to rest, for `a(t) = t`

Programme target T-loc-flrw-one-connected (`programme/roadmap.toml`; layer 3, model `flrw`), part 2. **No label is marked.**

`flrw_turn_homotopic_rest`: on `]0, ∞[ × S^d`, `d ≥ 2`, with `-dt² + t² γ`, the curve `s ↦ (e^{7s}, one turn of a great circle through q)` and the observer `s ↦ (e^{7s}, q)` are future-directed timelike curves
from `(1, q)` to `(e⁷, q)`; they are different, and timelike homotopic. It is timelike since `t′ = 7t > 2π t`. The scale factor tends to `0` for `t → 0`, as the paper asks.

## Hypothesis checklist

| hypothesis tested | here |
|---|---|
| two future-directed timelike curves with the same ends | ✓ the turn and the observer |

## SCOPE (disclosed)

* One scale factor, and one pair of curves.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace WarpedProduct

attribute [local instance] fact_finrank_succ

/-- The clock `s ↦ e^{7s}`. -/
def expClock (s : ℝ) : posLine := ⟨Real.exp (7 * s), Real.exp_pos _⟩

private theorem hasDerivAt_expClock (s : ℝ) : HasDerivAt (fun s ↦ Real.exp (7 * s)) (7 * Real.exp (7 * s)) s :=
  (((hasDerivAt_id s).const_mul 7).exp).congr_deriv (by simp only [id]; ring)

private theorem velocityOn_expClock {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (Metric.velocityOn (E := ℝ) expClock (Icc 0 1) s : ℝ) = 7 * Real.exp (7 * s) :=
  (Metric.velocityOn_opens (E := ℝ) (c := expClock) (J := Icc 0 1) (t := s)).symm.trans
    ((velocityOn_eq_derivWithin _ _ _).trans ((hasDerivAt_expClock s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one s hs)))

variable {k : ℕ∞} {d : ℕ}

/-- The curve `s ↦ (e^{7s}, cos(ws) q + sin(ws) e)` is future timelike for `|w| < 7`. -/
theorem isFutureDirectedCurve_expTurn (hk : k ≠ 0) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    (hqe : inner ℝ (q : EuclideanSpace ℝ (Fin (d + 1))) e = 0) {w : ℝ} (hw : w ^ 2 < 49) :
    (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (d + 1))) d) (a := fun t ↦ t) continuousOn_id fun _ ht ↦ ht).IsFutureDirectedCurve k (Icc 0 1)
      fun s ↦ (expClock s, circlePoint q he hqe (w * s)) := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have hθ : ContDiffOn ℝ k (fun s : ℝ ↦ w * s) (Icc 0 1) := by fun_prop
  refine (TimeOrientation.isFutureDirectedCurve_iff hk').2 ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, TimeOrientation.IsTimelikeSegment.isPiecewiseTimelike hk' ?_⟩
  refine (isTimelikeSegment_circle_iff q he hqe hk' zero_lt_one hθ).2 ((isTimelikeSegment_line_iff hk' zero_lt_one).2 ⟨⟨?_, fun s hs ↦ ?_⟩, hθ, fun s hs ↦ ?_⟩)
  · exact contMDiffOn_curve_opens_iff.1 (contMDiffOn_iff_contDiffOn.2 (by change ContDiffOn ℝ k (fun s ↦ Real.exp (7 * s)) _; fun_prop))
  · refine (iff_of_eq (congrArg (fun v : ℝ ↦ (lineTime.restrict posLine).IsFutureTimelike (x := expClock s) v) (velocityOn_expClock hs))).2 ?_
    exact (lineTime_isFutureTimelike_iff (t := Real.exp (7 * s))).2 (by positivity)
  · have h1 : derivWithin (fun s : ℝ ↦ w * s) (Icc 0 1) s = w :=
      (((hasDerivAt_id s).const_mul w).congr_deriv (mul_one w)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one s hs)
    rw [h1, velocityOn_expClock hs]
    change Real.exp (7 * s) ^ 2 * w ^ 2 < -(-(7 * Real.exp (7 * s) * (7 * Real.exp (7 * s))))
    nlinarith [pow_pos (Real.exp_pos (7 * s)) 2]

/-- **A full turn around the sphere is timelike homotopic to rest**, for `a(t) = t` and `d ≥ 2`: `c₀` is at rest at `q`, `c₁` makes one turn of the great circle through `q` and a unit vector `e ⊥ q`, and is
at `-q` at `s = 1/2`; both have the time `e^{7s}`. -/
theorem flrw_turn_homotopic_rest (hk : k ≠ 0) (hd : 2 ≤ d) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∃ c₀ c₁ : ℝ → posLine × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, (∀ s, c₀ s = (expClock s, q)) ∧ (∀ s, (c₁ s).1 = expClock s) ∧
      (∃ e : EuclideanSpace ℝ (Fin (d + 1)), ‖e‖ = 1 ∧ inner ℝ (q : EuclideanSpace ℝ (Fin (d + 1))) e = 0 ∧
        ∀ s, ((c₁ s).2 : EuclideanSpace ℝ (Fin (d + 1))) = Real.cos (2 * Real.pi * s) • (q : EuclideanSpace ℝ (Fin (d + 1))) + Real.sin (2 * Real.pi * s) • e) ∧
      ((c₁ (1 / 2)).2 : EuclideanSpace ℝ (Fin (d + 1))) = -q ∧
        (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (d + 1))) d) (a := fun t ↦ t) continuousOn_id fun _ ht ↦ ht).TimelikeHomotopic k c₀ c₁ := by
  obtain ⟨e, he, hqe⟩ := exists_unit_orthogonal (V := EuclideanSpace ℝ (Fin (d + 1))) (by rw [finrank_euclideanSpace_fin]; omega) (q : EuclideanSpace ℝ (Fin (d + 1)))
  have k0 := isFutureDirectedCurve_expTurn hk q he hqe (w := 0) (by norm_num)
  have k1 := isFutureDirectedCurve_expTurn hk q he hqe (w := 2 * Real.pi) (by nlinarith [Real.pi_pos, Real.pi_lt_d2])
  have e0 : (fun s : ℝ ↦ (expClock s, circlePoint q he hqe (0 * s))) = fun s ↦ (expClock s, q) := funext fun s ↦ by rw [zero_mul, circlePoint_zero]
  rw [e0] at k0
  have a0 : (expClock 0, circlePoint q he hqe (2 * Real.pi * 0)) = (expClock 0, q) := by rw [mul_zero, circlePoint_zero]
  have a1 : (expClock 1, circlePoint q he hqe (2 * Real.pi * 1)) = (expClock 1, q) := Prod.ext rfl (Subtype.ext (by simp [coe_circlePoint]))
  refine ⟨_, _, fun _ ↦ rfl, fun _ ↦ rfl, ⟨e, he, hqe, fun _ ↦ rfl⟩, ?_, flrw_sphere_isFutureOneConnected _ _ hk hd _ _ _ _ _ k0 rfl rfl k1 a0 a1⟩
  rw [coe_circlePoint, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  simp

end WarpedProduct

end Lorentz
