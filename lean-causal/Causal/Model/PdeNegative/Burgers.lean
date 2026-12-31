import Causal.Model.Ray
import Causal.Model.PdeNegative.Criterion

/-!
# Burgers' equation: the solutions of class `C¹`, and the solutions with shocks

Target `T-loc-pde-negative-examples` (`programme/roadmap.toml`), its item 3; layer 3: a model. **No label is marked**: there is no label. The
bounded entropy solutions, in the sense of Kruzkov, are in `BurgersEntropy`.

* `burgersEquation`: `∂ₜu + ∂ₓ(u²/2) = 0` for the maps of class `C¹` on `ℝ²`.
* `shockEquation`: the same for the maps which are of class `C¹` but for shocks: near each point, a solution of class `C¹`, or two such solutions on the
  two sides of a curve of class `C¹`, with the conditions of Rankine and Hugoniot and of Lax (`ShockAt`).
* **`rayCausality_dominates_burgers`**: among the solutions of class `C¹`, the half-line of `(1, 0)`, that is the characteristics of `u = 0`,
  dominates at `u = 0`.
* `shock a p`: `2a` on the left of the line of speed `a` through `p`, and `0` on the right; `shock_isSolution`. With `a = 1`, `p = 0` it is `2` for
  `x ≤ t` and `0` for `x > t`.
* **`rayCausality_not_determinedByPast_shock`**: among the solutions with shocks, the same half-line does not determine `u = 0` by the past.
* **`not_determinedByPast_shock_of_cone`**: nor does any closed cone field with `dt > 0` on its cone at one point: there are faster shocks.
  `not_determinedByPast_shock` is the statement for a causality, with its past on the right of a line of speed `a > 0`.

## Hypothesis checklist

| the target | here |
|---|---|
| the vertical half-line cone field does not determine `u = 0` | ✓; ⚠ weakened to every closed cone field with `dt > 0` on one fibre |
| « dominated among `C¹` solutions if that is cheap » | ✓ at `u = 0` |

## SCOPE (disclosed)

* `shockEquation` is a class smaller than the entropy solutions: no point where two shocks meet, no centred rarefaction. A theorem « not determined »
  for a smaller class is stronger (`DeterminedByPast.of_sol_subset`). That its solutions satisfy the inequalities of Kruzkov is not proved, except for
  `shock a p` (`BurgersEntropy`).
* A map with a shock has the value of its left side on the curve. This choice makes the solutions maps, and `DeterminedByPast` is read as it is.
* `not_determinedByPast_shock_of_cone` uses shocks of arbitrary height: it is about the equation with no bound on the solutions. With values in a
  fixed interval, a cone with the speeds of this interval is expected to determine by the past (Kruzkov); this is not here.
* Domination at a solution `u` of class `C¹` other than `0`, for the half-line of `(1, u)`, is not here. Nor is the determination by the
  future, which is expected to fail with shocks.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.PdeNegative

open Set TopologicalSpace Topology Filter Causality Manifold
open scoped ContDiff

/-! ### The equations -/

section Equations

/-- **Burgers' equation at `z`**: `f` is of class `C¹` near `z`, and `∂ₜf + ∂ₓ(f²/2) = 0` at `z`. -/
def BurgersAt (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Prop :=
  ContDiffAt ℝ 1 f z ∧ deriv (fun s => f (s, z.2)) z.1 + deriv (fun y => f (z.1, y) ^ 2 / 2) z.2 = 0

/-- **A shock at `z`**: near `z` there are a curve `x = s(t)` of class `C¹` through `z`, and two solutions `l` and `r` of class `C¹`, such that
`f = l` for `x ≤ s(t)` and `f = r` for `x > s(t)`. On the curve, `s' (l - r) = l²/2 - r²/2` (Rankine and Hugoniot) and `r < l` (Lax). -/
def ShockAt (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ (s : ℝ → ℝ) (l r : ℝ × ℝ → ℝ), s z.1 = z.2 ∧ ContDiffAt ℝ 1 s z.1 ∧ (∀ᶠ y in 𝓝 z, BurgersAt l y ∧ BurgersAt r y) ∧
    (∀ᶠ y in 𝓝 z, (y.2 ≤ s y.1 → f y = l y) ∧ (s y.1 < y.2 → f y = r y)) ∧
    ∀ᶠ t in 𝓝 z.1, deriv s t * (l (t, s t) - r (t, s t)) = l (t, s t) ^ 2 / 2 - r (t, s t) ^ 2 / 2 ∧ r (t, s t) < l (t, s t)

variable {f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ}

theorem BurgersAt.congr (hf : BurgersAt f z) (h : f =ᶠ[𝓝 z] g) : BurgersAt g z := by
  have h1 : (fun s => f (s, z.2)) =ᶠ[𝓝 z.1] fun s => g (s, z.2) :=
    (by fun_prop : Continuous fun s : ℝ => (s, z.2)).continuousAt.eventually h
  have h2 : (fun y => f (z.1, y) ^ 2 / 2) =ᶠ[𝓝 z.2] fun y => g (z.1, y) ^ 2 / 2 :=
    ((by fun_prop : Continuous fun y : ℝ => (z.1, y)).continuousAt.eventually h).mono fun y hy => by simp only [hy]
  exact ⟨hf.1.congr_of_eventuallyEq h.symm, h1.deriv_eq ▸ h2.deriv_eq ▸ hf.2⟩

theorem ShockAt.congr (hf : ShockAt f z) (h : f =ᶠ[𝓝 z] g) : ShockAt g z := by
  obtain ⟨s, l, r, h1, h2, h3, h4, h5⟩ := hf
  exact ⟨s, l, r, h1, h2, h3, (h4.and h).mono fun y hy => ⟨fun h0 => hy.2.symm.trans (hy.1.1 h0), fun h0 => hy.2.symm.trans (hy.1.2 h0)⟩, h5⟩

/-- **Burgers' equation, for the maps of class `C¹`**. -/
noncomputable def burgersEquation : Equation (ℝ × ℝ) ℝ := localEquation BurgersAt fun _ _ _ h hf => hf.congr h

/-- **Burgers' equation, for the maps which are of class `C¹` but for shocks**: near each point, a solution of class `C¹`, or a shock. -/
noncomputable def shockEquation : Equation (ℝ × ℝ) ℝ :=
  localEquation (fun f z => BurgersAt f z ∨ ShockAt f z) fun _ _ _ h hf => hf.imp (fun h1 => h1.congr h) fun h1 => h1.congr h

/-- The solutions of class `C¹` are solutions. -/
theorem burgersEquation_sol_subset (U : Opens (ℝ × ℝ)) : burgersEquation.Sol U ⊆ shockEquation.Sol U := fun _ hu p hp => Or.inl (hu p hp)

theorem burgersAt_const (c : ℝ) (z : ℝ × ℝ) : BurgersAt (fun _ => c) z := ⟨contDiffAt_const, by simp⟩

theorem burgersEquation_const (c : ℝ) : burgersEquation.IsSolution fun _ => c := localEquation_isSolution_iff.2 (burgersAt_const c)

theorem shockEquation_const (c : ℝ) : shockEquation.IsSolution fun _ => c :=
  localEquation_isSolution_iff.2 fun z => Or.inl (burgersAt_const c z)

/-- For a solution of class `C¹`, `∂ₜf = -f ∂ₓf`. -/
theorem BurgersAt.hasDerivAt (h : BurgersAt f z) : HasDerivAt (fun s => f (s, z.2)) (-(f z * fderiv ℝ f z (0, 1))) z.1 := by
  have hd := h.1.differentiableAt (by simp)
  have h1 : HasDerivAt (fun s => f (s, z.2)) (fderiv ℝ f z (1, 0)) z.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, z.2)) z.1 hd.hasFDerivAt ((hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _))
  have h2 : HasDerivAt (fun y => f (z.1, y)) (fderiv ℝ f z (0, 1)) z.2 :=
    HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (z.1, y)) z.2 hd.hasFDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id z.2))
  have h3 := h.2
  have h4 : deriv (fun y => f (z.1, y) ^ 2 / 2) z.2 = _ := ((h2.pow 2).div_const 2).deriv
  rw [h1.deriv, h4] at h3
  convert h1 using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h3
  linarith

end Equations

/-! ### Among the solutions of class `C¹`, the characteristics of `u = 0` are enough -/

section Smooth

/-- **The causality of the half-line of `(1, 0)`, the characteristics of `u = 0`, dominates Burgers' equation at `u = 0`** among the
solutions of class `C¹`: such a solution `v` satisfies `∂ₜv = -(∂ₓv) v` on each vertical line. -/
theorem rayCausality_dominates_burgers : (rayCausality (1, 0) (one_zero_ne_zero ℝ)).Dominates burgersEquation fun _ => 0 := by
  have key : ∀ (p : ℝ × ℝ) (r : ℝ), 0 < r → ∀ v ∈ burgersEquation.Sol ⟨Metric.ball p r, Metric.isOpen_ball⟩, ∀ a : ℝ, |a - p.1| ≤ r / 2 →
      (∀ᶠ z in 𝓝 (a, p.2), ∀ hz : z ∈ Metric.ball p r, v ⟨z, hz⟩ = 0) → ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ Metric.ball p r, v ⟨z, hz⟩ = 0 := by
    intro p r hr v hv a ha hva
    set f := zeroExt ⟨Metric.ball p r, Metric.isOpen_ball⟩ v with hf
    have hfv : ∀ z (hz : z ∈ Metric.ball p r), f z = v ⟨z, hz⟩ := fun z hz => zeroExt_of_mem (U := ⟨Metric.ball p r, Metric.isOpen_ball⟩) hz
    have hB : ∀ z ∈ Metric.ball p r, BurgersAt f z := hv
    have hsub : Metric.closedBall p (r / 2) ⊆ Metric.ball p r := Metric.closedBall_subset_ball (by linarith)
    have hcont : ContinuousOn (fun z => fderiv ℝ f z (0, 1)) (Metric.closedBall p (r / 2)) := fun z hz =>
      (((hB z (hsub hz)).1.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
    obtain ⟨K, hK⟩ := (isCompact_closedBall p (r / 2)).exists_bound_of_continuousOn hcont
    have hc : Tendsto (fun z : ℝ × ℝ => (a, z.2)) (𝓝 p) (𝓝 (a, p.2)) := (by fun_prop : Continuous fun z : ℝ × ℝ => (a, z.2)).tendsto p
    filter_upwards [hc.eventually hva, Metric.closedBall_mem_nhds p (half_pos hr)] with z hz hzb hzU
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hzb
    have hseg : ∀ t ∈ uIcc a z.1, (t, z.2) ∈ Metric.closedBall p (r / 2) := fun t ht => by
      have h1 : uIcc a z.1 ⊆ Metric.closedBall p.1 (r / 2) := by
        rw [← segment_eq_uIcc]
        exact (convex_closedBall p.1 (r / 2)).segment_subset (by rwa [Metric.mem_closedBall, Real.dist_eq]) hzb.1
      rw [Metric.mem_closedBall, Prod.dist_eq]
      exact max_le (h1 ht) hzb.2
    have h0 : f (a, z.2) = 0 := by
      rw [hfv _ (hsub (hseg a left_mem_uIcc))]; exact hz _
    rw [← hfv z hzU]
    refine eq_zero_of_abs_deriv_le (f := fun s => f (s, z.2)) (f' := fun s => -(f (s, z.2) * fderiv ℝ f (s, z.2) (0, 1))) (K := K)
      (a := a) (b := z.1) (fun t ht => (hB _ (hsub (hseg t ht))).hasDerivAt) (fun t ht => ?_) h0
    rw [abs_neg, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK _ (hseg t ht)) (abs_nonneg _)
  have hmem : ∀ (p : ℝ × ℝ) (r a : ℝ), 0 < r → |a - p.1| ≤ r / 2 → (a, p.2) ∈ Metric.ball p r := fun p r a hr ha => by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt (by linarith) hr
  constructor
  · intro p N hN
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hN
    have h1 : |p.1 - r / 2 - p.1| ≤ r / 2 := by rw [show p.1 - r / 2 - p.1 = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr)]
    refine ⟨⟨Metric.ball p r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr, hb, fun v hv h => key p r hr v hv (p.1 - r / 2) h1 (h _ ?_ ?_)⟩
    · exact (rayCausality_one_zero_le_iff (convex_ball p r)).2 ⟨hmem p r _ hr h1, Metric.mem_ball_self hr, by simp only; linarith, rfl⟩
    · intro h2
      have := congrArg Prod.fst h2
      simp only at this; linarith
  · intro p N hN
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hN
    have h1 : |p.1 + r / 2 - p.1| ≤ r / 2 := by rw [show p.1 + r / 2 - p.1 = r / 2 by ring, abs_of_pos (half_pos hr)]
    refine ⟨⟨Metric.ball p r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr, hb, fun v hv h => key p r hr v hv (p.1 + r / 2) h1 (h _ ?_ ?_)⟩
    · exact (rayCausality_one_zero_le_iff (convex_ball p r)).2 ⟨Metric.mem_ball_self hr, hmem p r _ hr h1, by simp only; linarith, rfl⟩
    · intro h2
      have := congrArg Prod.fst h2
      simp only at this; linarith

end Smooth

/-! ### The shock -/

section Shock

/-- **The shock of speed `a` through `p`**: `2a` for `x - x(p) ≤ a (t - t(p))`, and `0` after. For `a = 1` and `p = 0` it is `2` for `x ≤ t` and
`0` for `x > t`. -/
noncomputable def shock (a : ℝ) (p z : ℝ × ℝ) : ℝ := if z.2 - p.2 ≤ a * (z.1 - p.1) then 2 * a else 0

variable {a : ℝ} {p : ℝ × ℝ}

theorem shock_eventuallyEq_left {z : ℝ × ℝ} (h : z.2 - p.2 < a * (z.1 - p.1)) : shock a p =ᶠ[𝓝 z] fun _ => 2 * a := by
  filter_upwards [(by fun_prop : Continuous fun z : ℝ × ℝ => z.2 - p.2).continuousAt.eventually_lt
    (by fun_prop : Continuous fun z : ℝ × ℝ => a * (z.1 - p.1)).continuousAt h] with y hy
  exact if_pos hy.le

theorem shock_eventuallyEq_right {z : ℝ × ℝ} (h : a * (z.1 - p.1) < z.2 - p.2) : shock a p =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(by fun_prop : Continuous fun z : ℝ × ℝ => a * (z.1 - p.1)).continuousAt.eventually_lt
    (by fun_prop : Continuous fun z : ℝ × ℝ => z.2 - p.2).continuousAt h] with y hy
  exact if_neg (not_le.2 hy)

/-- **It is a solution**: the speed `a` is `(2a + 0)/2`, and `2a > 0`. -/
theorem shock_isSolution (ha : 0 < a) : shockEquation.IsSolution (shock a p) := by
  refine localEquation_isSolution_iff.2 fun z => ?_
  rcases lt_trichotomy (z.2 - p.2) (a * (z.1 - p.1)) with h | h | h
  · exact Or.inl ((burgersAt_const _ z).congr (shock_eventuallyEq_left h).symm)
  · refine Or.inr ⟨fun t => p.2 + a * (t - p.1), fun _ => 2 * a, fun _ => 0, by simp only; linarith, by fun_prop,
      Eventually.of_forall fun y => ⟨burgersAt_const _ y, burgersAt_const _ y⟩,
      Eventually.of_forall fun y => ⟨fun h1 => if_pos (by linarith), fun h1 => if_neg (by linarith)⟩, Eventually.of_forall fun t => ?_⟩
    have : deriv (fun t => p.2 + a * (t - p.1)) t = a := by
      simp
    rw [this]
    exact ⟨by ring, by linarith⟩
  · exact Or.inl ((burgersAt_const _ z).congr (shock_eventuallyEq_right h).symm)

theorem shock_self : shock a p p = 2 * a := if_pos (by simp)

/-- **`u = 0` is not determined by the past**, for a causality whose past of `p` in one open set `N` is on the right of the line of speed
`a > 0` which ends at `p`: the shock of speed `a` is `0` near these points, and not near `p`. -/
theorem not_determinedByPast_shock (ha : 0 < a) {C : Causality (ℝ × ℝ)} (N : Opens (ℝ × ℝ)) (hpN : p ∈ N)
    (hC : ∀ y, C.le N y p → y ≠ p → a * (y.1 - p.1) < y.2 - p.2) : ¬ C.DeterminedByPast shockEquation fun _ => 0 :=
  not_determinedByPast_of_nhds (shock_isSolution ha) N hpN (fun y hy hne => shock_eventuallyEq_right (hC y hy hne)) fun h => by
    have := h.self_of_nhds
    rw [shock_self] at this
    linarith

theorem ray_past_right {N : Opens (ℝ × ℝ)} {y : ℝ × ℝ} (hy : (rayCausality (1, 0) (one_zero_ne_zero ℝ)).le N y p) (hne : y ≠ p) :
    1 * (y.1 - p.1) < y.2 - p.2 := by
  obtain ⟨k, hk, h⟩ := rayCausality_sub_mem hy
  have h1 : p.1 - y.1 = k := by simpa using congrArg Prod.fst h
  have h2 : p.2 - y.2 = 0 := by simpa using congrArg Prod.snd h
  have h3 : k ≠ 0 := fun h0 => hne (Prod.ext (by linarith) (by linarith))
  have h4 := lt_of_le_of_ne hk h3.symm
  linarith

/-- **The characteristics of `u = 0` are not enough if shocks are allowed**: the half-line of `(1, 0)` does not determine `u = 0` by the past,
although it dominates among the solutions of class `C¹` (`rayCausality_dominates_burgers`). -/
theorem rayCausality_not_determinedByPast_shock :
    ¬ (rayCausality (1, 0) (one_zero_ne_zero ℝ)).DeterminedByPast shockEquation fun _ => 0 :=
  not_determinedByPast_shock (p := 0) one_pos ⊤ trivial fun _ => ray_past_right

/-- A closed cone field with `dt > 0` on its cone at `p` has a bounded speed at `p`. -/
theorem exists_speed (P : ConePair (ℝ × ℝ) (ℝ × ℝ)) (hP : ∀ v : ℝ × ℝ, v ∈ coneAt P.causal.carrier p → 0 < v.1) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : ℝ × ℝ, v ∈ coneAt P.causal.carrier p → 0 < a * v.1 - v.2 := by
  have hcl : IsClosed {t : ℝ | ((t, 1) : ℝ × ℝ) ∈ coneAt P.causal.carrier p} := by
    have h1 : Continuous fun t : ℝ => (⟨p, ((t, 1) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
      (FiberBundle.continuous_totalSpaceMk (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).comp (by fun_prop : Continuous fun t : ℝ => ((t, 1) : ℝ × ℝ))
    convert P.causal.isClosed.preimage h1 using 1
    ext t
    refine ⟨fun h => Or.inl h, fun h => h.resolve_right fun h0 => ?_⟩
    have h0' : ((t, 1) : ℝ × ℝ) = 0 := h0
    exact one_ne_zero (congrArg Prod.snd h0')
  have h0 : (0 : ℝ) ∉ {t : ℝ | ((t, 1) : ℝ × ℝ) ∈ coneAt P.causal.carrier p} := fun h => lt_irrefl _ (hP _ h)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 0 h0
  refine ⟨δ⁻¹ + 1, by positivity, fun v hv => ?_⟩
  have h1 := hP v hv
  rcases le_or_gt v.2 0 with h2 | h2
  · have : 0 < (δ⁻¹ + 1) * v.1 := by positivity
    linarith
  · have h3 : ((v.2⁻¹ * v.1, 1) : ℝ × ℝ) ∈ coneAt P.causal.carrier p := by
      have := (P.causal.isCone p).smul (inv_pos.2 h2) hv
      have e : ((v.2⁻¹ * v.1, 1) : ℝ × ℝ) = v.2⁻¹ • v := Prod.ext rfl (by simp [h2.ne'])
      rw [e]; exact this
    have h4 : δ ≤ v.2⁻¹ * v.1 := by
      by_contra hc
      refine hb ?_ h3
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact not_le.1 hc
    have h5 : δ * v.2 ≤ v.1 := by
      have := mul_le_mul_of_nonneg_right h4 h2.le
      rwa [mul_comm v.2⁻¹, mul_assoc, inv_mul_cancel₀ h2.ne', mul_one] at this
    have h6 : v.2 ≤ δ⁻¹ * v.1 := by
      rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith
    linarith

/-- The past of `p`, near `p`, for a closed cone field with `dt > 0` on its cone at `p`: it is on the right of a line of bounded speed. -/
theorem exists_past_right (P : ConePair (ℝ × ℝ) (ℝ × ℝ)) (hP : ∀ v : ℝ × ℝ, v ∈ coneAt P.causal.carrier p → 0 < v.1) :
    ∃ a : ℝ, 0 < a ∧ ∃ N : Opens (ℝ × ℝ), p ∈ N ∧ ∀ y, P.causality.le N y p → y ≠ p → a * (y.1 - p.1) < y.2 - p.2 := by
  obtain ⟨a, ha, h⟩ := exists_speed P hP
  obtain ⟨N, hpN, hN⟩ := exists_opens_lt P (p := p) (a • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) h
  refine ⟨a, ha, N, hpN, fun y hy hne => ?_⟩
  have := hN y p hy hne
  simp at this
  linarith

/-- **With shocks, no closed cone field along which the time increases at one point determines `u = 0` by the past**: whatever its speed, there
are faster shocks. -/
theorem not_determinedByPast_shock_of_cone (P : ConePair (ℝ × ℝ) (ℝ × ℝ)) (hP : ∀ v : ℝ × ℝ, v ∈ coneAt P.causal.carrier p → 0 < v.1) :
    ¬ P.causality.DeterminedByPast shockEquation fun _ => 0 := by
  obtain ⟨a, ha, N, hpN, h⟩ := exists_past_right P hP
  exact not_determinedByPast_shock ha N hpN h

end Shock

end Causal.PdeNegative
