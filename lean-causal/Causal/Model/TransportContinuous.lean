import Causal.TransportContinuous
import Causal.Cone.Time.Proper
import Causal.Model.DominatingSlab

/-!
# Transport by a velocity which is only continuous: examples

Target `T-loc-transport-continuous` (`programme/roadmap.toml`); layer 3. **No label is marked.** The theorems are in
`Causal.Cone.DominatingInvariants` and `Causal.TransportContinuous`.

The velocity is `2√|x|`, whose solutions are not unique: from `x = 0` one may wait, and leave at any time.

* **`Plane`**: `x' = 2√|x|`, `y' = 0`, on `ℝ × ℝ²`. Two solutions arrive at the event `(0, 0, 0)`, and two leave from it (`two_arrive`, `two_leave`;
  `not_unique`); `u(t, x, y) = y` is a solution of class `C¹` which is not constant (`isSolution_y`); the domination holds (`dominates`).
* **`Line`**: `x' = 2√|x|` on `ℝ × ℝ`: two solutions arrive and two leave there also, but **every solution is constant** (`isSolution_iff`). The axis
  `x = 0` is a solution, every event with `x < 0` goes to it, and every event with `x > 0` comes from it. So a third dimension, or another
  velocity, is needed for a solution which is not constant.
* **`Half`**: `x' = 2√(max(x, 0))` on `ℝ × ℝ`: two solutions leave from `(0, 0)`, and `u(t, x) = min(x, 0)²` is of class `C¹`, is a solution, and is not
  constant.
* `inverse_dominates`: an instance where the velocity `1/x` is continuous on `Ω = {x > 0}` only.
* `dominates_lineField`: the case `Ω = ℝ × E`, with the cone field `lineField` of `Causal.Model.DominatingSlab` on `ℝ × E` itself.
* `not_dominatesEquation_empty`: the hypothesis « no empty fibre » is needed.

## SCOPE (disclosed)

* Nothing is said of the solutions in the sense of distributions, nor of the slowest dominating causality.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal.TransportContinuous

universe u

section Tools

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An event of `ℝ × E`, as a point of the open set `ℝ × E`. -/
def ev (t : ℝ) (x : E) : (⊤ : Opens (ℝ × E)) := ⟨(t, x), trivial⟩

/-- A solution defined at all the times joins its events. -/
theorem le_of_solution {f : ℝ × E → E} {hf : ContinuousOn f (⊤ : Opens (ℝ × E))} {ξ : ℝ → E} (h : ∀ t, HasDerivAt ξ (f (t, ξ t)) t) {a b : ℝ}
    (hab : a ≤ b) : (halfLinePair ⊤ f hf).causality.le ⊤ (ev a (ξ a)) (ev b (ξ b)) :=
  halfLinePair_le_iff.2 ⟨hab, ξ, rfl, rfl, fun t _ => ⟨ev t (ξ t), trivial, rfl, (h t).hasDerivWithinAt⟩⟩

/-- `max(t, 0)²` is of class `C¹`. -/
theorem hasDerivAt_max_sq (t : ℝ) : HasDerivAt (fun t : ℝ => max t 0 ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    rw [max_eq_right (le_of_lt hs)]; simp
  · rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have h1 : |max s 0| ≤ |s| := by
      rcases le_total s 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_left h]
    simp only [max_self, mul_zero, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.norm_eq_abs, abs_pow]
    nlinarith [abs_nonneg s, abs_nonneg (max s 0)]
  · rw [max_eq_left h.le]
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    rw [max_eq_left (le_of_lt hs)]

/-- The map `s ↦ s |s|`. -/
def signSq (s : ℝ) : ℝ := s * |s|

theorem signSq_eq (s : ℝ) : signSq s = max s 0 ^ 2 - max (-s) 0 ^ 2 := by
  rcases le_total s 0 with h | h
  · rw [signSq, abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [signSq, abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring

/-- **`(s - c) |s - c|` is a solution of `x' = 2√|x|`**, for each `c`. -/
theorem hasDerivAt_signSq (c s : ℝ) : HasDerivAt (fun s => signSq (s - c)) (2 * √|signSq (s - c)|) s := by
  have h1 : HasDerivAt signSq (2 * |s - c|) (s - c) := by
    have h2 := (hasDerivAt_max_sq (s - c)).sub ((hasDerivAt_max_sq (-(s - c))).comp (s - c) (hasDerivAt_neg (s - c)))
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · rcases le_total (s - c) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · exact signSq_eq s
  have h3 : √|signSq (s - c)| = |s - c| := by rw [signSq, abs_mul, abs_abs, Real.sqrt_mul_self (abs_nonneg _)]
  rw [h3]
  exact (h1.comp s ((hasDerivAt_id s).sub_const c)).congr_deriv (mul_one _)

end Tools

/-! ### `x' = 2√|x|`, `y' = 0` on `ℝ × ℝ²` -/

namespace Plane

/-- The velocity `(2√|x|, 0)`. -/
def vel (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (2 * √|p.2.1|, 0)

theorem continuous_vel : Continuous vel := by unfold vel; fun_prop

/-- The cones: the half-lines of `(1, 2√|x|, 0)`. -/
def pair : ConePair (ℝ × ℝ × ℝ) (⊤ : Opens (ℝ × ℝ × ℝ)) := halfLinePair ⊤ vel continuous_vel.continuousOn

/-- **Two solutions**, `(0, 0)` and `(t|t|, 0)`: they are equal at the time `0`, and at no other time. -/
theorem not_unique : ∃ ξ ζ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt ξ (vel (t, ξ t)) t) ∧ (∀ t, HasDerivAt ζ (vel (t, ζ t)) t) ∧
    ξ 0 = ζ 0 ∧ ∀ t ≠ 0, ξ t ≠ ζ t := by
  refine ⟨fun _ => (0, 0), fun t => (signSq (t - 0), 0), fun t => ?_, fun t => (hasDerivAt_signSq 0 t).prodMk (hasDerivAt_const t 0), by simp [signSq],
    fun t ht h => ?_⟩
  · have h : vel (t, (0, 0)) = 0 := by simp [vel]
    rw [h]
    exact hasDerivAt_const t _
  · have h1 : 0 = signSq (t - 0) := congrArg Prod.fst h
    simp [signSq, ht] at h1

theorem axis (a b : ℝ) (hab : a ≤ b) (y : ℝ) : pair.causality.le ⊤ (ev a (0, y)) (ev b (0, y)) :=
  le_of_solution (ξ := fun _ => ((0 : ℝ), y)) (fun t => by
    have h : vel (t, (0, y)) = 0 := by simp [vel]
    rw [h]
    exact hasDerivAt_const t _) hab

theorem parabola (a b : ℝ) (hab : a ≤ b) (y : ℝ) : pair.causality.le ⊤ (ev a (signSq a, y)) (ev b (signSq b, y)) := by
  have h := le_of_solution (hf := continuous_vel.continuousOn) (ξ := fun t => (signSq (t - 0), y)) (fun t => (hasDerivAt_signSq 0 t).prodMk (hasDerivAt_const t y)) hab
  simp only [sub_zero] at h
  exact h

/-- **Two events of the same time `-1` are before `(0, 0, 0)`.** -/
theorem two_arrive : pair.causality.le ⊤ (ev (-1) (0, 0)) (ev 0 (0, 0)) ∧ pair.causality.le ⊤ (ev (-1) (-1, 0)) (ev 0 (0, 0)) :=
  ⟨axis _ _ (by norm_num) 0, by simpa [signSq] using parabola (-1) 0 (by norm_num) 0⟩

/-- **Two events of the same time `1` are after `(0, 0, 0)`.** -/
theorem two_leave : pair.causality.le ⊤ (ev 0 (0, 0)) (ev 1 (0, 0)) ∧ pair.causality.le ⊤ (ev 0 (0, 0)) (ev 1 (1, 0)) :=
  ⟨axis _ _ (by norm_num) 0, by simpa [signSq] using parabola 0 1 (by norm_num) 0⟩

/-- **`u(t, x, y) = y` is a solution, of class `C¹`, of `∂ₜu + 2√|x| ∂ₓu = 0`, and is not constant.** -/
theorem isSolution_y : (pair.annihilated ℝ).IsSolution (fun p => p.1.2.2) ∧ (fun p : (⊤ : Opens (ℝ × ℝ × ℝ)) => p.1.2.2) (ev 0 (0, 0)) ≠
    (fun p : (⊤ : Opens (ℝ × ℝ × ℝ)) => p.1.2.2) (ev 0 (0, 1)) := by
  refine ⟨(mem_annihilated_halfLine_iff (hf := continuous_vel.continuousOn) (U := ⊤) (u := fun p => p.2.2)).2 fun p _ => ⟨by fun_prop, ?_⟩, by simp [ev]⟩
  have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p.1 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  rw [h.fderiv]
  simp [vel]

/-- **The domination holds**, though the solutions are not unique. -/
theorem dominates : pair.causality.DominatesEquation (pair.annihilated ℝ) ∧ pair.causality.DominatesEquation (pair.causality.continuousInvariants ℝ) :=
  ⟨dominatesEquation_halfLine_annihilated _, dominatesEquation_halfLine _⟩

end Plane

/-! ### `x' = 2√|x|` on `ℝ × ℝ`: only the constants -/

namespace Line

/-- The velocity `2√|x|`. -/
def vel (p : ℝ × ℝ) : ℝ := 2 * √|p.2|

theorem continuous_vel : Continuous vel := by unfold vel; fun_prop

/-- The cones: the half-lines of `(1, vel)`. -/
def pair : ConePair (ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) := halfLinePair ⊤ vel continuous_vel.continuousOn

theorem axis (a b : ℝ) (hab : a ≤ b) : pair.causality.le ⊤ (ev a 0) (ev b 0) :=
  le_of_solution (ξ := fun _ => (0 : ℝ)) (fun t => by
    have h : vel (t, 0) = 0 := by simp [vel]
    rw [h]
    exact hasDerivAt_const t _) hab

theorem parabola (c a b : ℝ) (hab : a ≤ b) : pair.causality.le ⊤ (ev a (signSq (a - c))) (ev b (signSq (b - c))) :=
  le_of_solution (ξ := fun t => signSq (t - c)) (hasDerivAt_signSq c) hab

/-- Two solutions arrive at `(0, 0)`, and two leave from it. -/
theorem two_arrive_two_leave : (pair.causality.le ⊤ (ev (-1) 0) (ev 0 0) ∧ pair.causality.le ⊤ (ev (-1) (-1)) (ev 0 0)) ∧
    pair.causality.le ⊤ (ev 0 0) (ev 1 0) ∧ pair.causality.le ⊤ (ev 0 0) (ev 1 1) :=
  ⟨⟨axis _ _ (by norm_num), by simpa [signSq] using parabola 0 (-1) 0 (by norm_num)⟩,
    axis _ _ (by norm_num), by simpa [signSq] using parabola 0 0 1 (by norm_num)⟩

/-- **A map on `ℝ × ℝ` which is constant along each solution of `x' = 2√|x|` is constant.** No continuity is asked. -/
theorem isSolution_iff {B : Type*} {u : (⊤ : Opens (ℝ × ℝ)) → B} : (pair.causality.invariants B).IsSolution u ↔ ∀ p q, u p = u q := by
  refine ⟨fun h => ?_, fun h x y _ => h _ _⟩
  have hle : ∀ {p q}, pair.causality.le ⊤ p q → u p = u q := fun {p q} hpq => h ⟨p, trivial⟩ ⟨q, trivial⟩ hpq
  have h0 : ∀ c, u (ev c 0) = u (ev 0 0) := fun c => by
    rcases le_total c 0 with hc | hc
    exacts [hle (axis _ _ hc), (hle (axis _ _ hc)).symm]
  have h1 : ∀ p, u p = u (ev 0 0) := by
    rintro ⟨⟨t, x⟩, -⟩
    rcases le_total 0 x with hx | hx
    · have h2 := hle (parabola (t - √x) (t - √x) t (by linarith [Real.sqrt_nonneg x]))
      have h3 : signSq (t - (t - √x)) = x := by rw [sub_sub_cancel, signSq, abs_of_nonneg (Real.sqrt_nonneg x), Real.mul_self_sqrt hx]
      rw [h3, sub_self, show signSq 0 = 0 by simp [signSq], h0] at h2
      exact h2.symm
    · have h2 := hle (parabola (t + √(-x)) t (t + √(-x)) (by linarith [Real.sqrt_nonneg (-x)]))
      have h3 : signSq (t - (t + √(-x))) = x := by
        rw [sub_add_cancel_left, signSq, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul, Real.mul_self_sqrt (by linarith), neg_neg]
      rw [h3, sub_self, show signSq 0 = 0 by simp [signSq], h0] at h2
      exact h2
  exact fun p q => (h1 p).trans (h1 q).symm

/-- **So no solution of class `C¹` of `∂ₜu + 2√|x| ∂ₓu = 0` on `ℝ × ℝ` is non-constant.** -/
theorem eq_of_annihilated {u : (⊤ : Opens (ℝ × ℝ)) → ℝ} (h : (pair.annihilated ℝ).IsSolution u) (p q) : u p = u q :=
  isSolution_iff.1 (ConePair.annihilated_subset ⊤ h).2 p q

end Line

/-! ### `x' = 2√(max(x, 0))` on `ℝ × ℝ` -/

namespace Half

/-- The velocity `2√(max(x, 0))`; the square root of Lean is `0` on the negative numbers. -/
def vel (p : ℝ × ℝ) : ℝ := 2 * √p.2

theorem vel_eq (p : ℝ × ℝ) : vel p = 2 * √(max p.2 0) := by
  rcases le_total p.2 0 with h | h
  · rw [vel, max_eq_right h, Real.sqrt_eq_zero_of_nonpos h, Real.sqrt_zero]
  · rw [vel, max_eq_left h]

theorem continuous_vel : Continuous vel := by unfold vel; fun_prop

/-- The cones: the half-lines of `(1, vel)`. -/
def pair : ConePair (ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) := halfLinePair ⊤ vel continuous_vel.continuousOn

/-- Two solutions leave from `(0, 0)`. -/
theorem two_leave : pair.causality.le ⊤ (ev 0 0) (ev 1 0) ∧ pair.causality.le ⊤ (ev 0 0) (ev 1 1) := by
  constructor
  · exact le_of_solution (ξ := fun _ => (0 : ℝ)) (fun t => by
      have h : vel (t, 0) = 0 := by simp [vel]
      rw [h]
      exact hasDerivAt_const t _) zero_le_one
  · have h := le_of_solution (hf := continuous_vel.continuousOn) (ξ := fun t => max t 0 ^ 2) (fun t => by
      have h : vel (t, max t 0 ^ 2) = 2 * max t 0 := by rw [vel, Real.sqrt_sq (le_max_right _ _)]
      rw [h]
      exact hasDerivAt_max_sq t) zero_le_one
    simp only [max_self, max_eq_left zero_le_one, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact h

/-- The solution `min(x, 0)²`. -/
def sol (p : ℝ × ℝ) : ℝ := min p.2 0 ^ 2

theorem hasDerivAt_min_sq (x : ℝ) : HasDerivAt (fun x : ℝ => min x 0 ^ 2) (2 * min x 0) x := by
  have h1 : ∀ x : ℝ, min x 0 = -max (-x) 0 := fun x => by rw [← min_neg_neg, neg_neg, neg_zero]
  have h2 := (hasDerivAt_max_sq (-x)).comp x (hasDerivAt_neg x)
  refine (h2.congr_deriv (by rw [h1]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp [h1]

/-- **`u(t, x) = min(x, 0)²` is of class `C¹`, is a solution of `∂ₜu + 2√(max(x, 0)) ∂ₓu = 0`, and is not constant.** -/
theorem isSolution_sol : (pair.annihilated ℝ).IsSolution (fun p => sol p.1) ∧ sol (0, 0) ≠ sol (0, -1) := by
  have h1 : ContDiff ℝ 1 fun x : ℝ => min x 0 ^ 2 := contDiff_one_iff_deriv.2 ⟨fun x => (hasDerivAt_min_sq x).differentiableAt, by
    rw [show deriv (fun x : ℝ => min x 0 ^ 2) = fun x => 2 * min x 0 from funext fun x => (hasDerivAt_min_sq x).deriv]; fun_prop⟩
  refine ⟨(mem_annihilated_halfLine_iff (hf := continuous_vel.continuousOn) (U := ⊤) (u := sol)).2 fun p _ => ⟨(h1.comp contDiff_snd).contDiffAt, ?_⟩, by norm_num [sol]⟩
  have h2 : HasFDerivAt sol ((2 * min p.1.2 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) p.1 :=
    (hasDerivAt_min_sq p.1.2).comp_hasFDerivAt p.1 hasFDerivAt_snd
  rw [h2.fderiv]
  rcases le_total p.1.2 0 with h | h
  · simp [vel, Real.sqrt_eq_zero_of_nonpos h]
  · simp [min_eq_right h]

/-- The domination holds. -/
theorem dominates : pair.causality.DominatesEquation (pair.annihilated ℝ) := dominatesEquation_halfLine_annihilated _

end Half

/-! ### Other instances -/

/-- The open set `{x > 0}` of `ℝ × ℝ`. -/
def posX : Opens (ℝ × ℝ) := ⟨{p | 0 < p.2}, isOpen_lt continuous_const continuous_snd⟩

theorem continuousOn_inverse : ContinuousOn (fun p : ℝ × ℝ => p.2⁻¹) posX := continuousOn_snd.inv₀ fun _ hp => ne_of_gt hp

/-- `x' = 1/x` on `Ω = {x > 0}`: the velocity is continuous on `Ω`, and not on `ℝ × ℝ`. -/
theorem inverse_dominates : (halfLinePair posX _ continuousOn_inverse).causality.DominatesEquation
    ((halfLinePair posX _ continuousOn_inverse).annihilated ℝ) := dominatesEquation_halfLine_annihilated _

/-- **The case `Ω = ℝ × E`**, with the cones on `ℝ × E` itself, and any open cone field inside. -/
theorem dominates_lineField {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : ℝ × E → E} (hF : Continuous F)
    {P : ConePair (ℝ × E) (ℝ × E)} (hP : P.causal = lineField F hF) {B : Type*} [TopologicalSpace B] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] : P.causality.DominatesEquation (P.causality.continuousInvariants B) ∧ P.causality.DominatesEquation (P.annihilated G) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  have h1 : ∀ x, IsRegularCone (coneAt P.causal.carrier x) := fun x => by rw [hP]; exact ⟨ContinuousLinearMap.fst ℝ ℝ E, fun _ hv => hv.1⟩
  have h2 : ∀ x, (coneAt P.causal.carrier x).Nonempty := fun x => by rw [hP]; exact lineField_nonempty x
  exact ⟨ConePair.dominatesEquation_continuousInvariants h1 h2, ConePair.dominatesEquation_annihilated h1 h2⟩

/-- **« No empty fibre » is needed**: with empty cones on `ℝ`, all of them regular, every continuous function is constant along the causal curves, and the
equation is not dominated. -/
theorem not_dominatesEquation_empty : ¬ (ConePair.ofClosed (ClosedConeField.empty ℝ ℝ)).causality.DominatesEquation
    ((ConePair.ofClosed (ClosedConeField.empty ℝ ℝ)).causality.continuousInvariants ℝ) := by
  set P := ConePair.ofClosed (ClosedConeField.empty ℝ ℝ) with hP
  have hle : ∀ {U : Opens ℝ} {x y : ℝ}, P.causality.le U x y → x = y := fun {U x y} h =>
    ConePair.eq_of_le_of_mfderiv (P := P) (u := id) (fun _ _ => contMDiffAt_id) (fun _ _ _ hv => hv.elim) h
  have hsol : ∀ c : ℝ, (P.causality.continuousInvariants ℝ).IsSolution fun _ => c := fun c => ⟨continuous_const, fun _ _ _ => rfl⟩
  intro h
  refine Causality.not_determinedByPast_of_eventuallyEq (u := fun _ => 0) (v := fun _ => 1) (hsol 1) (p := 0) (fun y hy hne => absurd (hle hy) hne)
    (fun h => one_ne_zero h.self_of_nhds) (h _ (hsol 0)).1

end Causal.TransportContinuous
