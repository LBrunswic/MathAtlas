import Causal.TransportHolder.Compare
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# A velocity of class `C^{0,1/2}` without divergence, and a solution which is not constant along a curve

Programme target `T-loc-transport-holder`, the instance. **No label is marked**: there is no paper and no ledger.

On `ℝ × ℂ`, with `x = X + i Y` and `ρ = |x|²`, let

`v = ρ^(-7/4) (2X⁴ + X²Y² + Y⁴, -X³Y - 3XY³)`, `v(0) = 0`, `T = X ρ^(-1/4)`, `u(t, x) = t - T(x)`.

`v = (∂_Y H, -∂_X H)` with `H = ρ^(-3/4) (2X²Y + (2/3)Y³)`, so `div v = 0`, and `v · ∇T = 1`. `v` and `T` are homogeneous of degree `1/2`.

* `velocity_holder`, `time_holder`, `locHolder_sol`: both are Hölder in `x` of exponent `1/2`, on the whole space. So `a = b = 1/2`, `a + b = 1` and `2a + b = 3/2`.
* `not_lipschitzOnWith_velocity`, `not_differentiableAt_sol`: `v` is Lipschitz near `0` for no constant, and `u` is not differentiable at the points `(t, 0)`.
* `hasWeakDiv_velocity`, **`isWeakTransport_sol`**: `v` has no divergence, and `u` is a solution, in the weak sense. Both are limits of smooth cases, with `ρ + e` in place of `ρ`.
* **`dominates_sol`**: the half-lines of `(1, v)` dominate the equation at `u`.
* **`sol_notMem_invariants`**: the constant curve `x = 0` is a solution of `x' = v(x)`, and `u(t, 0) = t`. So `u` is not constant along the causal curves: the condition `a + b > 1` of
  `mem_invariants_of_one_lt_add` cannot be replaced by `a + b ≥ 1`, and the domination is not a consequence of `Causal.dominatesEquation_halfLine_invariants`, nor of
  `Causal.dominatesEquation_halfLine_annihilated`.

## SCOPE (disclosed)

* The constancy along the curves fails here at `a = b = 1/2`, so for every `a, b ≤ 1/2`; the other points of `a + b = 1` are not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory Measure TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Causal.HolderTransport

attribute [local instance] isAddHaarMeasure_prod

/-! ### Homogeneous functions -/

/-- **A homogeneous function of degree `d ∈ (0, 1]`, of class `C¹` outside `0`, is Hölder of exponent `d`.** -/
theorem exists_holder_of_homogeneous {G X : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X] {F : G → X} {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hF : ∀ x ≠ 0, ContDiffAt ℝ 1 F x) (hh : ∀ l : ℝ, 0 < l → ∀ x, F (l • x) = l ^ d • F x) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x y, ‖F x - F y‖ ≤ A * ‖x - y‖ ^ d := by
  haveI : ProperSpace G := FiniteDimensional.proper_real G
  have hF0 : F 0 = 0 := by
    have h1 := hh 2 two_pos 0
    rw [smul_zero] at h1
    have h2 : (1 : ℝ) < 2 ^ d := Real.one_lt_rpow one_lt_two hd
    have h3 : ((2 : ℝ) ^ d - 1) • F 0 = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left (by linarith)
  have hc : ∀ x ≠ 0, ContinuousAt F x := fun x hx ↦ (hF x hx).continuousAt
  -- the two bounds
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : G) 1).exists_bound_of_continuousOn (f := F) fun x hx ↦
    (hc x fun h ↦ by rw [h] at hx; simp at hx).continuousWithinAt
  have hSc : IsCompact (Metric.closedBall (0 : G) 1 ∩ {x | 1 / 2 ≤ ‖x‖}) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨L, hL⟩ := hSc.exists_bound_of_continuousOn (f := fderiv ℝ F) fun x hx ↦
    ((hF x fun h ↦ by have := hx.2; rw [mem_setOf_eq, h, norm_zero] at this; linarith).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hM0 : 0 ≤ |M| := abs_nonneg _
  have hL0 : 0 ≤ |L| := abs_nonneg _
  have hMb : ∀ y, ‖y‖ ≤ 1 → ‖F y‖ ≤ |M| := fun y hy ↦ by
    rcases eq_or_ne y 0 with rfl | h0
    · rw [hF0, norm_zero]; exact hM0
    · have hy0 : 0 < ‖y‖ := norm_pos_iff.2 h0
      have h1 := hh ‖y‖ hy0 (‖y‖⁻¹ • y)
      rw [smul_smul, mul_inv_cancel₀ hy0.ne', one_smul] at h1
      rw [h1, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
      have h2 : ‖F (‖y‖⁻¹ • y)‖ ≤ |M| := (hM _ (by simp [norm_smul, hy0.ne'])).trans (le_abs_self _)
      exact (mul_le_mul (Real.rpow_le_one hy0.le hy hd.le) h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have key : ∀ x y, ‖x‖ = 1 → ‖y‖ ≤ 1 → ‖F x - F y‖ ≤ (4 * |M| + |L|) * ‖x - y‖ ^ d := fun x y hx hy ↦ by
    have hD0 : 0 ≤ ‖x - y‖ ^ d := Real.rpow_nonneg (norm_nonneg _) _
    rcases le_or_gt (1 / 2) ‖x - y‖ with h | h
    · have h1 : 1 ≤ 2 * ‖x - y‖ ^ d := by
        have h2 : (1 : ℝ) ≤ (2 * ‖x - y‖) ^ d := Real.one_le_rpow (by linarith) hd.le
        rw [Real.mul_rpow two_pos.le (norm_nonneg _)] at h2
        have h3 : (2 : ℝ) ^ d ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two hd1).trans_eq (Real.rpow_one 2)
        nlinarith
      have h2 := (norm_sub_le (F x) (F y)).trans (add_le_add (hMb x hx.le) (hMb y hy))
      nlinarith [mul_nonneg hL0 hD0]
    · have h1 : ∀ p ∈ segment ℝ x y, p ∈ Metric.closedBall (0 : G) 1 ∩ {x | 1 / 2 ≤ ‖x‖} := fun p hp ↦ by
        refine ⟨(convex_closedBall (0 : G) 1).segment_subset (by simp [hx]) (by simpa using hy) hp, ?_⟩
        have h2 : ‖x - p‖ ≤ ‖x - y‖ := by
          obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
          have e : x - (s • x + t • y) = t • (x - y) := by
            rw [show s = 1 - t by linarith]; module
          rw [e, norm_smul, Real.norm_of_nonneg ht]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        have h3 := norm_sub_norm_le x p
        show 1 / 2 ≤ ‖p‖
        linarith
      have h2 := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F) (C := |L|) (fun p hp ↦
        (hF p fun h0 ↦ by have := (h1 p hp).2; rw [mem_setOf_eq, h0, norm_zero] at this; linarith).differentiableAt one_ne_zero)
        (fun p hp ↦ (hL p (h1 p hp)).trans (le_abs_self _)) (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
      have h3 : ‖x - y‖ ≤ ‖x - y‖ ^ d := by
        rcases (norm_nonneg (x - y)).eq_or_lt with h0 | h0
        · rw [← h0, Real.zero_rpow hd.ne']
        · exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge h0 (by linarith) hd1)
      have h4 := mul_le_mul_of_nonneg_left h3 hL0
      nlinarith [mul_nonneg hM0 hD0]
  have key' : ∀ x y, ‖y‖ ≤ ‖x‖ → ‖F x - F y‖ ≤ (4 * |M| + |L|) * ‖x - y‖ ^ d := fun x y hxy ↦ by
    rcases eq_or_ne x 0 with rfl | h0
    · obtain rfl : y = 0 := norm_le_zero_iff.1 (by simpa using hxy)
      simp [Real.zero_rpow hd.ne']
    · have hx0 : 0 < ‖x‖ := norm_pos_iff.2 h0
      have ex : ‖x‖ • (‖x‖⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
      have ey : ‖x‖ • (‖x‖⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
      have h1 := key (‖x‖⁻¹ • x) (‖x‖⁻¹ • y) (by simp [norm_smul, hx0.ne']) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hx0, mul_one]; exact hxy)
      have h2 : F x - F y = ‖x‖ ^ d • (F (‖x‖⁻¹ • x) - F (‖x‖⁻¹ • y)) := by rw [smul_sub, ← hh _ hx0, ← hh _ hx0, ex, ey]
      have h3 : ‖x - y‖ ^ d = ‖x‖ ^ d * ‖‖x‖⁻¹ • x - ‖x‖⁻¹ • y‖ ^ d := by
        rw [← smul_sub, norm_smul, norm_inv, norm_norm, ← Real.mul_rpow hx0.le (by positivity), ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul]
      rw [h2, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), h3]
      have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx0.le d)
      linarith
  refine ⟨4 * |M| + |L|, by positivity, fun x y ↦ ?_⟩
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact key' x y h
  · rw [norm_sub_rev, norm_sub_rev x]; exact key' y x h

/-! ### A field `(∂_w H) v - (∂_v H) w` has no divergence -/

/-- `∫ (dH(w) dψ(v) - dH(v) dψ(w)) = 0`. -/
theorem integral_curl_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {μ : Measure V} [μ.IsAddHaarMeasure]
    {H ψ : V → ℝ} (hH : ContDiff ℝ 1 H) (hψ : IsTest ψ univ) (v w : V) : ∫ z, (fderiv ℝ ψ z v * fderiv ℝ H z w - fderiv ℝ ψ z w * fderiv ℝ H z v) ∂μ = 0 := by
  have hd2 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.contDiff.fderiv_right (by norm_cast)
  have hdH := hH.continuous_fderiv one_ne_zero
  have hs : ∀ v z, z ∉ tsupport ψ → fderiv ℝ ψ z v = 0 := fun v z hz ↦ by rw [fderiv_eq_zero_of_notMem hz]; rfl
  have hc : ∀ v, HasCompactSupport fun z ↦ fderiv ℝ ψ z v := fun v ↦ HasCompactSupport.intro hψ.compact.isCompact fun z hz ↦ hs v z hz
  have hd : ∀ v, ContDiff ℝ 1 fun z ↦ fderiv ℝ ψ z v := fun v ↦ hd2.clm_apply contDiff_const
  have hparts : ∀ v w, ∫ z, fderiv ℝ ψ z v * fderiv ℝ H z w ∂μ = -∫ z, fderiv ℝ (fderiv ℝ ψ) z w v * H z ∂μ := fun v w ↦ by
    have e : ∀ z, fderiv ℝ (fun z ↦ fderiv ℝ ψ z v) z w = fderiv ℝ (fderiv ℝ ψ) z w v := fun z ↦ by
      rw [fderiv_clm_apply (hd2.differentiable one_ne_zero z) (differentiableAt_const _)]; simp
    simp only [← e]
    have h1 := (hd v).continuous_fderiv one_ne_zero
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ (fun z _ ↦ (hd v).differentiable one_ne_zero z) fun z _ ↦ hH.differentiable one_ne_zero z
    · refine ((h1.clm_apply continuous_const).mul hH.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_right ?_)
      exact ((hc v).fderiv ℝ).mono fun z hz h ↦ hz (by simp only [h]; rfl)
    · exact ((hd v).continuous.mul (hdH.clm_apply continuous_const)).integrable_of_hasCompactSupport (hc v).mul_right
    · exact ((hd v).continuous.mul hH.continuous).integrable_of_hasCompactSupport (hc v).mul_right
  have hi : ∀ v w, Integrable (fun z ↦ fderiv ℝ ψ z v * fderiv ℝ H z w) μ := fun v w ↦
    ((hd v).continuous.mul (hdH.clm_apply continuous_const)).integrable_of_hasCompactSupport (hc v).mul_right
  rw [integral_sub (hi v w) (hi w v), hparts, hparts, sub_eq_zero]
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun z ↦ ?_))
  have h6 : IsSymmSndFDerivAt ℝ ψ z := hψ.contDiff.contDiffAt.isSymmSndFDerivAt (by
    simpa using (show ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) from WithTop.coe_le_coe.2 le_top))
  simp only
  rw [h6 w v]

/-! ### The velocity and the solution -/

/-- `X² + Y² + e`. -/
def rho (e : ℝ) (x : ℂ) : ℝ := x.re ^ 2 + x.im ^ 2 + e

/-- The first component of the velocity, without the power of `ρ`. -/
def num₁ (e : ℝ) (x : ℂ) : ℝ := 2 * (x.re ^ 2 + x.im ^ 2) * rho e x - 3 * x.re ^ 2 * x.im ^ 2 - x.im ^ 4

/-- The second component of the velocity, without the power of `ρ`. -/
def num₂ (e : ℝ) (x : ℂ) : ℝ := -(4 * x.re * x.im * rho e x - 3 * x.re ^ 3 * x.im - x.re * x.im ^ 3)

/-- The velocity, regularised by `e`. -/
def velocityReg (e : ℝ) (x : ℂ) : ℂ := (num₁ e x * rho e x ^ (-(7 / 4) : ℝ)) • (1 : ℂ) + (num₂ e x * rho e x ^ (-(7 / 4) : ℝ)) • Complex.I

/-- The function `T`, regularised by `e`. -/
def timeReg (e : ℝ) (x : ℂ) : ℝ := x.re * rho e x ^ (-(1 / 4) : ℝ)

/-- The stream function, regularised by `e`. -/
def streamReg (e : ℝ) (x : ℂ) : ℝ := (2 * x.re ^ 2 * x.im + 2 / 3 * x.im ^ 3) * rho e x ^ (-(3 / 4) : ℝ)

/-- **The velocity** `v = ρ^(-7/4) (2X⁴ + X²Y² + Y⁴, -X³Y - 3XY³)`, which does not depend on `t`. -/
def velocity (z : ℝ × ℂ) : ℂ := velocityReg 0 z.2

/-- **The solution** `u(t, x) = t - X ρ^(-1/4)`. -/
def sol (z : ℝ × ℂ) : ℝ := z.1 - timeReg 0 z.2

/-- The formula of the velocity. -/
theorem velocity_eq (z : ℝ × ℂ) : velocity z =
    ((2 * z.2.re ^ 4 + z.2.re ^ 2 * z.2.im ^ 2 + z.2.im ^ 4) * (z.2.re ^ 2 + z.2.im ^ 2) ^ (-(7 / 4) : ℝ)) • (1 : ℂ) +
      ((-(z.2.re ^ 3 * z.2.im) - 3 * z.2.re * z.2.im ^ 3) * (z.2.re ^ 2 + z.2.im ^ 2) ^ (-(7 / 4) : ℝ)) • Complex.I := by
  simp only [velocity, velocityReg, num₁, num₂, rho, add_zero]
  congr 2 <;> congr 1 <;> ring

theorem rho_zero_nonneg (x : ℂ) : 0 ≤ rho 0 x := by unfold rho; positivity

theorem rho_zero_pos {x : ℂ} (hx : x ≠ 0) : 0 < rho 0 x := by
  have h := Complex.normSq_pos.2 hx
  rw [Complex.normSq_apply] at h
  unfold rho; linarith [sq x.re, sq x.im]

theorem rho_pos {e : ℝ} (he : 0 < e) (x : ℂ) : 0 < rho e x := by unfold rho; positivity

theorem contDiff_rho (e : ℝ) : ContDiff ℝ ∞ (rho e) :=
  (((Complex.reCLM.contDiff).pow 2).add ((Complex.imCLM.contDiff).pow 2)).add contDiff_const

theorem contDiffAt_rpow_rho {e : ℝ} {x : ℂ} (h : 0 < rho e x) (s : ℝ) : ContDiffAt ℝ ∞ (fun x ↦ rho e x ^ s) x :=
  (contDiff_rho e).contDiffAt.rpow_const_of_ne h.ne'

theorem contDiff_re : ContDiff ℝ ∞ fun x : ℂ ↦ x.re := Complex.reCLM.contDiff
theorem contDiff_im : ContDiff ℝ ∞ fun x : ℂ ↦ x.im := Complex.imCLM.contDiff

theorem contDiff_num₁ (e : ℝ) : ContDiff ℝ ∞ (num₁ e) := by
  have h1 := contDiff_re; have h2 := contDiff_im; have h3 := contDiff_rho e
  unfold num₁; fun_prop

theorem contDiff_num₂ (e : ℝ) : ContDiff ℝ ∞ (num₂ e) := by
  have h1 := contDiff_re; have h2 := contDiff_im; have h3 := contDiff_rho e
  unfold num₂; fun_prop

theorem contDiffAt_velocityReg {e : ℝ} {x : ℂ} (h : 0 < rho e x) : ContDiffAt ℝ ∞ (velocityReg e) x :=
  (((contDiff_num₁ e).contDiffAt.mul (contDiffAt_rpow_rho h _)).smul contDiffAt_const).add
    (((contDiff_num₂ e).contDiffAt.mul (contDiffAt_rpow_rho h _)).smul contDiffAt_const)

theorem contDiffAt_timeReg {e : ℝ} {x : ℂ} (h : 0 < rho e x) : ContDiffAt ℝ ∞ (timeReg e) x := contDiff_re.contDiffAt.mul (contDiffAt_rpow_rho h _)

theorem contDiffAt_streamReg {e : ℝ} {x : ℂ} (h : 0 < rho e x) : ContDiffAt ℝ ∞ (streamReg e) x := by
  have h1 := contDiff_re; have h2 := contDiff_im
  exact (by fun_prop : ContDiff ℝ ∞ fun x : ℂ ↦ 2 * x.re ^ 2 * x.im + 2 / 3 * x.im ^ 3).contDiffAt.mul (contDiffAt_rpow_rho h _)

theorem rpow_rho_smul {l : ℝ} (hl : 0 < l) (x : ℂ) (s : ℝ) : rho 0 (l • x) ^ s = l ^ (2 * s) * rho 0 x ^ s := by
  have h : rho 0 (l • x) = l ^ (2 : ℝ) * rho 0 x := by
    rw [Real.rpow_two]; simp [rho]; ring
  rw [h, Real.mul_rpow (by positivity) (rho_zero_nonneg x), ← Real.rpow_mul hl.le]

theorem velocityReg_smul {l : ℝ} (hl : 0 < l) (x : ℂ) : velocityReg 0 (l • x) = l ^ (1 / 2 : ℝ) • velocityReg 0 x := by
  have h1 : l ^ (1 / 2 : ℝ) = l ^ 4 * l ^ (2 * (-(7 / 4)) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hl]; norm_num
  have h2 : num₁ 0 (l • x) = l ^ 4 * num₁ 0 x := by simp [num₁, rho]; ring
  have h3 : num₂ 0 (l • x) = l ^ 4 * num₂ 0 x := by simp [num₂, rho]; ring
  unfold velocityReg
  rw [rpow_rho_smul hl, h1, h2, h3]
  module

theorem timeReg_smul {l : ℝ} (hl : 0 < l) (x : ℂ) : timeReg 0 (l • x) = l ^ (1 / 2 : ℝ) • timeReg 0 x := by
  have h1 : l ^ (1 / 2 : ℝ) = l * l ^ (2 * (-(1 / 4)) : ℝ) := by
    nth_rw 2 [← Real.rpow_one l]
    rw [← Real.rpow_add hl]; norm_num
  unfold timeReg
  rw [rpow_rho_smul hl, h1]
  simp; ring

/-- **The velocity is Hölder in `x` of exponent `1/2`**, on the whole space. -/
theorem velocity_holder : ∃ A : ℝ, 0 ≤ A ∧ ∀ x y, ‖velocityReg 0 x - velocityReg 0 y‖ ≤ A * ‖x - y‖ ^ (1 / 2 : ℝ) :=
  exists_holder_of_homogeneous (by norm_num) (by norm_num) (fun _ hx ↦ (contDiffAt_velocityReg (rho_zero_pos hx)).of_le (by simp)) fun _ hl x ↦ velocityReg_smul hl x

/-- **`T` is Hölder of exponent `1/2`**, on the whole space. -/
theorem time_holder : ∃ A : ℝ, 0 ≤ A ∧ ∀ x y, ‖timeReg 0 x - timeReg 0 y‖ ≤ A * ‖x - y‖ ^ (1 / 2 : ℝ) :=
  exists_holder_of_homogeneous (by norm_num) (by norm_num) (fun _ hx ↦ (contDiffAt_timeReg (rho_zero_pos hx)).of_le (by simp)) fun _ hl x ↦ timeReg_smul hl x

theorem continuous_of_holder {G X : Type*} [NormedAddCommGroup G] [NormedAddCommGroup X] {F : G → X} {d : ℝ} (hd : 0 < d)
    (h : ∃ A : ℝ, 0 ≤ A ∧ ∀ x y, ‖F x - F y‖ ≤ A * ‖x - y‖ ^ d) : Continuous F := by
  obtain ⟨A, -, hA⟩ := h
  refine continuous_iff_continuousAt.2 fun x ↦ tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ hA y x) ?_)
  have h1 : Tendsto (fun y : G ↦ ‖y - x‖) (𝓝 x) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
  have h2 := (h1.rpow_const (p := d) (Or.inr hd.le)).const_mul A
  rwa [Real.zero_rpow hd.ne', mul_zero] at h2

theorem continuous_velocityReg : Continuous (velocityReg 0) := continuous_of_holder (by norm_num) velocity_holder
theorem continuous_timeReg : Continuous (timeReg 0) := continuous_of_holder (by norm_num) time_holder
theorem continuous_velocity : Continuous velocity := continuous_velocityReg.comp continuous_snd
theorem continuous_sol : Continuous sol := continuous_fst.sub (continuous_timeReg.comp continuous_snd)

theorem locHolder_velocity {W : Set (ℝ × ℂ)} : LocHolder (1 / 2) velocity W := fun _ _ ↦ by
  obtain ⟨A, hA, h⟩ := velocity_holder
  exact ⟨univ, univ_mem, A, hA, fun z _ z' _ _ ↦ h z.2 z'.2⟩

theorem locHolder_sol {W : Set (ℝ × ℂ)} : LocHolder (1 / 2) sol W := fun _ _ ↦ by
  obtain ⟨A, hA, h⟩ := time_holder
  refine ⟨univ, univ_mem, A, hA, fun z _ z' _ e ↦ ?_⟩
  have h1 : sol z - sol z' = -(timeReg 0 z.2 - timeReg 0 z'.2) := by simp only [sol, e]; ring
  rw [h1, norm_neg]
  exact h z.2 z'.2

/-! ### The weak equations -/

/-- The bounds of the numerators. -/
theorem abs_num_le {e : ℝ} (he : 0 ≤ e) (x : ℂ) : |num₁ e x| ≤ 2 * rho e x ^ 2 ∧ |num₂ e x| ≤ 4 * rho e x ^ 2 := by
  have h0 : x.re ^ 2 + x.im ^ 2 ≤ rho e x := by unfold rho; linarith
  have hX := sq_nonneg x.re
  have hY := sq_nonneg x.im
  have hr : 0 ≤ rho e x := by linarith
  have h1 : |x.re * x.im| ≤ rho e x / 2 := abs_le.2 ⟨by nlinarith [sq_nonneg (x.re + x.im)], by nlinarith [sq_nonneg (x.re - x.im)]⟩
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · unfold num₁; nlinarith [mul_nonneg hX hY, mul_nonneg hX hX, mul_nonneg hY hY, mul_nonneg hX hr, mul_nonneg hY hr]
  · unfold num₁; nlinarith [mul_nonneg hX hY, mul_nonneg hX hX, mul_nonneg hY hY, mul_nonneg hX hr, mul_nonneg hY hr]
  · have h2 : num₂ e x = -((x.re * x.im) * (4 * rho e x - 3 * x.re ^ 2 - x.im ^ 2)) := by unfold num₂; ring
    have h3 : |4 * rho e x - 3 * x.re ^ 2 - x.im ^ 2| ≤ 4 * rho e x := abs_le.2 ⟨by linarith, by linarith⟩
    rw [h2, abs_neg, abs_mul]
    have := mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
    nlinarith [sq_nonneg (rho e x)]

theorem rpow_neg_mul_sq {r : ℝ} (hr : 0 < r) : r ^ 2 * r ^ (-(7 / 4) : ℝ) = r ^ (1 / 4 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hr]; norm_num

theorem norm_velocityReg_le {e : ℝ} (he : 0 < e) (x : ℂ) : ‖velocityReg e x‖ ≤ 6 * rho e x ^ (1 / 4 : ℝ) := by
  have hr := rho_pos he x
  obtain ⟨h1, h2⟩ := abs_num_le he.le x
  have hp : 0 < rho e x ^ (-(7 / 4) : ℝ) := Real.rpow_pos_of_pos hr _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_one, Complex.norm_I, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp, ← rpow_neg_mul_sq hr]
  nlinarith

/-- The stream function gives the velocity. -/
theorem fderiv_stream {e : ℝ} (he : 0 < e) (z : ℝ × ℂ) : fderiv ℝ (fun z : ℝ × ℂ ↦ streamReg e z.2) z (0, Complex.I) = num₁ e z.2 * rho e z.2 ^ (-(7 / 4) : ℝ) ∧
    fderiv ℝ (fun z : ℝ × ℂ ↦ streamReg e z.2) z (0, 1) = -(num₂ e z.2 * rho e z.2 ^ (-(7 / 4) : ℝ)) := by
  have hr := rho_pos he z.2
  have hX : HasFDerivAt (fun z : ℝ × ℂ ↦ z.2.re) (Complex.reCLM.comp (.snd ℝ ℝ ℂ)) z := (Complex.reCLM.comp (.snd ℝ ℝ ℂ)).hasFDerivAt
  have hY : HasFDerivAt (fun z : ℝ × ℂ ↦ z.2.im) (Complex.imCLM.comp (.snd ℝ ℝ ℂ)) z := (Complex.imCLM.comp (.snd ℝ ℝ ℂ)).hasFDerivAt
  have hR : HasFDerivAt (fun z : ℝ × ℂ ↦ rho e z.2) _ z := ((hX.pow 2).add (hY.pow 2)).add_const e
  have hP := (((hX.pow 2).const_mul 2).mul hY).add ((hY.pow 3).const_mul (2 / 3))
  have h := hP.mul (hR.rpow_const (p := -(3 / 4)) (Or.inl hr.ne'))
  have h' : fderiv ℝ (fun z : ℝ × ℂ ↦ streamReg e z.2) z = _ := h.fderiv
  have e1 : rho e z.2 ^ (-(3 / 4) - 1 : ℝ) = rho e z.2 ^ (-(7 / 4) : ℝ) := by norm_num
  have e2 : rho e z.2 ^ (-(3 / 4) : ℝ) = rho e z.2 * rho e z.2 ^ (-(7 / 4) : ℝ) := by
    nth_rw 2 [← Real.rpow_one (rho e z.2)]
    rw [← Real.rpow_add hr]; norm_num
  rw [h', e1, e2]
  constructor
  · simp [num₁]; ring
  · simp [num₂]; ring

/-- The derivative of `T` along the velocity, regularised, is a rational function. -/
def ratio (e : ℝ) (x : ℂ) : ℝ := num₁ e x / rho e x ^ 2 - x.re * (x.re * num₁ e x + x.im * num₂ e x) / (2 * rho e x ^ 3)

theorem fderiv_time {e : ℝ} (he : 0 < e) (z : ℝ × ℂ) : fderiv ℝ (fun z : ℝ × ℂ ↦ timeReg e z.2) z (1, velocityReg e z.2) = ratio e z.2 := by
  have hr := rho_pos he z.2
  have hX : HasFDerivAt (fun z : ℝ × ℂ ↦ z.2.re) (Complex.reCLM.comp (.snd ℝ ℝ ℂ)) z := (Complex.reCLM.comp (.snd ℝ ℝ ℂ)).hasFDerivAt
  have hY : HasFDerivAt (fun z : ℝ × ℂ ↦ z.2.im) (Complex.imCLM.comp (.snd ℝ ℝ ℂ)) z := (Complex.imCLM.comp (.snd ℝ ℝ ℂ)).hasFDerivAt
  have hR : HasFDerivAt (fun z : ℝ × ℂ ↦ rho e z.2) _ z := ((hX.pow 2).add (hY.pow 2)).add_const e
  have h := hX.mul (hR.rpow_const (p := -(1 / 4)) (Or.inl hr.ne'))
  have h' : fderiv ℝ (fun z : ℝ × ℂ ↦ timeReg e z.2) z = _ := h.fderiv
  have e1 : rho e z.2 ^ (-(1 / 4) : ℝ) * rho e z.2 ^ (-(7 / 4) : ℝ) = (rho e z.2 ^ 2)⁻¹ := by
    rw [← Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]; norm_num
  have e2 : rho e z.2 ^ (-(1 / 4) - 1 : ℝ) * rho e z.2 ^ (-(7 / 4) : ℝ) = (rho e z.2 ^ 3)⁻¹ := by
    rw [← Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]; norm_num
  have v1 : (velocityReg e z.2).re = num₁ e z.2 * rho e z.2 ^ (-(7 / 4) : ℝ) := by simp [velocityReg]
  have v2 : (velocityReg e z.2).im = num₂ e z.2 * rho e z.2 ^ (-(7 / 4) : ℝ) := by simp [velocityReg]
  have e3 : ratio e z.2 = num₁ e z.2 * (rho e z.2 ^ (-(1 / 4) : ℝ) * rho e z.2 ^ (-(7 / 4) : ℝ)) -
      z.2.re * (z.2.re * num₁ e z.2 + z.2.im * num₂ e z.2) / 2 * (rho e z.2 ^ (-(1 / 4) - 1 : ℝ) * rho e z.2 ^ (-(7 / 4) : ℝ)) := by
    rw [e1, e2, ratio]; field_simp
  rw [h', e3]
  simp [v1, v2]
  ring

theorem ratio_zero {x : ℂ} (hx : x ≠ 0) : ratio 0 x = 1 := by
  have hr := rho_zero_pos hx
  have h : rho 0 x = x.re ^ 2 + x.im ^ 2 := by simp [rho]
  rw [ratio, num₁, num₂]
  field_simp
  rw [h]; ring

theorem abs_ratio_le {e : ℝ} (he : 0 < e) (x : ℂ) : |ratio e x| ≤ 5 := by
  have hr := rho_pos he x
  obtain ⟨h1, h2⟩ := abs_num_le he.le x
  have h0 : x.re ^ 2 + x.im ^ 2 ≤ rho e x := by unfold rho; linarith
  have hY := sq_nonneg x.im
  have hX := sq_nonneg x.re
  have h3 : |x.re * x.im| ≤ rho e x / 2 := abs_le.2 ⟨by nlinarith [sq_nonneg (x.re + x.im)], by nlinarith [sq_nonneg (x.re - x.im)]⟩
  have h4 : |num₁ e x / rho e x ^ 2| ≤ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < rho e x ^ 2), div_le_iff₀ (by positivity)]; exact h1
  have h5 : |x.re * (x.re * num₁ e x + x.im * num₂ e x) / (2 * rho e x ^ 3)| ≤ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * rho e x ^ 3), div_le_iff₀ (by positivity)]
    have e1 : x.re * (x.re * num₁ e x + x.im * num₂ e x) = x.re ^ 2 * num₁ e x + x.re * x.im * num₂ e x := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (x.re * x.im), abs_of_nonneg hX]
    have h6 := mul_le_mul (show x.re ^ 2 ≤ rho e x by linarith) h1 (abs_nonneg _) hr.le
    have h7 := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
    nlinarith [pow_pos hr 3]
  exact (abs_sub _ _).trans (by linarith)

theorem contDiff_reg {e : ℝ} (he : 0 < e) : ContDiff ℝ ∞ (fun z : ℝ × ℂ ↦ streamReg e z.2) ∧ ContDiff ℝ ∞ (fun z : ℝ × ℂ ↦ timeReg e z.2) ∧
    ContDiff ℝ ∞ (fun z : ℝ × ℂ ↦ velocityReg e z.2) :=
  ⟨(contDiff_iff_contDiffAt.2 fun x ↦ contDiffAt_streamReg (rho_pos he x)).comp contDiff_snd, (contDiff_iff_contDiffAt.2 fun x ↦ contDiffAt_timeReg (rho_pos he x)).comp contDiff_snd,
    (contDiff_iff_contDiffAt.2 fun x ↦ contDiffAt_velocityReg (rho_pos he x)).comp contDiff_snd⟩

/-- The regularised velocity has no divergence. -/
theorem integral_velocityReg {e : ℝ} (he : 0 < e) {ψ : ℝ × ℂ → ℝ} (hψ : IsTest ψ univ) : ∫ z, fderiv ℝ ψ z (0, velocityReg e z.2) = 0 := by
  have h := integral_curl_eq_zero (μ := (volume : Measure (ℝ × ℂ))) ((contDiff_reg he).1.of_le (by simp)) hψ (0, 1) (0, Complex.I)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)) h
  have h1 : ((0 : ℝ), velocityReg e z.2) = (num₁ e z.2 * rho e z.2 ^ (-(7 / 4) : ℝ)) • ((0 : ℝ), (1 : ℂ)) + (num₂ e z.2 * rho e z.2 ^ (-(7 / 4) : ℝ)) • ((0 : ℝ), Complex.I) := by
    simp [velocityReg]
  simp only
  rw [(fderiv_stream he z).1, (fderiv_stream he z).2, h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The equation for the regularised functions, with an error. -/
theorem integral_solReg {e : ℝ} (he : 0 < e) {ψ : ℝ × ℂ → ℝ} (hψ : IsTest ψ univ) :
    ∫ z, (z.1 - timeReg e z.2) * fderiv ℝ ψ z (1, velocityReg e z.2) = -∫ z, ψ z * (1 - ratio e z.2) := by
  obtain ⟨-, hT, hV⟩ := contDiff_reg he
  have hu : ContDiff ℝ ∞ fun z : ℝ × ℂ ↦ z.1 - timeReg e z.2 := contDiff_fst.sub hT
  have hχ : IsTest (fun z ↦ ψ z * (z.1 - timeReg e z.2)) univ := ⟨hψ.contDiff.mul hu, hψ.compact.mul_right, subset_univ _⟩
  have hdψ := hψ.contDiff.continuous_fderiv (by simp)
  have hdu := hu.continuous_fderiv (by simp)
  have hVc := hV.continuous
  have h0 : ∫ z, fderiv ℝ (fun z ↦ ψ z * (z.1 - timeReg e z.2)) z (1, velocityReg e z.2) = 0 := by
    have hχ1 := hχ.contDiff.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have h1 : ∀ z, fderiv ℝ (fun z ↦ ψ z * (z.1 - timeReg e z.2)) z (1, velocityReg e z.2) =
        fderiv ℝ (fun z ↦ ψ z * (z.1 - timeReg e z.2)) z (1, 0) + fderiv ℝ (fun z ↦ ψ z * (z.1 - timeReg e z.2)) z (0, velocityReg e z.2) := fun z ↦ by
      rw [← map_add]; simp
    simp only [h1]
    rw [integral_add (integrable_fderiv_apply (W := univ) continuousOn_const hχ1 hχ.compact (subset_univ _))
      (integrable_fderiv_apply (W := univ) (continuous_const.prodMk hVc).continuousOn hχ1 hχ.compact (subset_univ _)), integral_fderiv_eq_zero hχ1 hχ.compact,
      integral_velocityReg he hχ, add_zero]
  have hi : ∀ {F : ℝ × ℂ → ℝ}, Continuous F → (∀ z ∉ tsupport ψ, F z = 0) → Integrable F := fun hF h ↦
    hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hψ.compact.isCompact h)
  have hdu1 : ∀ z, fderiv ℝ (fun z : ℝ × ℂ ↦ z.1 - timeReg e z.2) z (1, velocityReg e z.2) = 1 - ratio e z.2 := fun z ↦ by
    rw [fderiv_fun_sub differentiableAt_fst (hT.differentiable (by simp) z), fderiv_fst, _root_.sub_apply, fderiv_time he]; rfl
  have h2 : ∀ z, fderiv ℝ (fun z ↦ ψ z * (z.1 - timeReg e z.2)) z (1, velocityReg e z.2) =
      (z.1 - timeReg e z.2) * fderiv ℝ ψ z (1, velocityReg e z.2) + ψ z * (1 - ratio e z.2) := fun z ↦ by
    rw [fderiv_fun_mul (hψ.contDiff.differentiable (by simp) z) (hu.differentiable (by simp) z), ← hdu1]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring
  have hrc : Continuous fun z : ℝ × ℂ ↦ 1 - ratio e z.2 := by
    have : Continuous fun z : ℝ × ℂ ↦ fderiv ℝ (fun z : ℝ × ℂ ↦ z.1 - timeReg e z.2) z (1, velocityReg e z.2) := by fun_prop
    simpa only [hdu1] using this
  simp only [h2] at h0
  rw [integral_add (f := fun z : ℝ × ℂ ↦ (z.1 - timeReg e z.2) * fderiv ℝ ψ z (1, velocityReg e z.2)) (g := fun z ↦ ψ z * (1 - ratio e z.2)) (hi (by have := hu.continuous; fun_prop) fun z hz ↦ by simp [fderiv_eq_zero_of_notMem hz])
    (hi (hψ.contDiff.continuous.mul hrc) fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz])] at h0
  linarith

/-- The widths `1/(n+1)`. -/
theorem tendsto_reg (x : ℂ) {F : ℝ → ℂ → ℝ} (hF : ContinuousAt (fun e ↦ F e x) 0) : Tendsto (fun n : ℕ ↦ F (1 / ((n : ℝ) + 1)) x) atTop (𝓝 (F 0 x)) :=
  hF.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_rpow_rho {x : ℂ} (hx : x ≠ 0) (s : ℝ) : Tendsto (fun n : ℕ ↦ rho (1 / ((n : ℝ) + 1)) x ^ s) atTop (𝓝 (rho 0 x ^ s)) := by
  refine tendsto_reg x (F := fun e x ↦ rho e x ^ s) ?_
  have h1 : ContinuousAt (fun e ↦ rho e x) 0 := by unfold rho; fun_prop
  exact h1.rpow_const (Or.inl (rho_zero_pos hx).ne')

theorem tendsto_num (x : ℂ) : Tendsto (fun n : ℕ ↦ num₁ (1 / ((n : ℝ) + 1)) x) atTop (𝓝 (num₁ 0 x)) ∧ Tendsto (fun n : ℕ ↦ num₂ (1 / ((n : ℝ) + 1)) x) atTop (𝓝 (num₂ 0 x)) :=
  ⟨tendsto_reg x (F := num₁) (by unfold num₁ rho; fun_prop), tendsto_reg x (F := num₂) (by unfold num₂ rho; fun_prop)⟩

theorem num_zero (e : ℝ) : num₁ e 0 = 0 ∧ num₂ e 0 = 0 := by simp [num₁, num₂]

theorem tendsto_velocityReg (x : ℂ) : Tendsto (fun n : ℕ ↦ velocityReg (1 / ((n : ℝ) + 1)) x) atTop (𝓝 (velocityReg 0 x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [velocityReg, (num_zero _).1, (num_zero _).2, zero_mul, zero_smul, add_zero]; exact tendsto_const_nhds
  · exact (((tendsto_num x).1.mul (tendsto_rpow_rho hx _)).smul_const _).add (((tendsto_num x).2.mul (tendsto_rpow_rho hx _)).smul_const _)

theorem tendsto_timeReg (x : ℂ) : Tendsto (fun n : ℕ ↦ timeReg (1 / ((n : ℝ) + 1)) x) atTop (𝓝 (timeReg 0 x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [timeReg, Complex.zero_re, zero_mul]; exact tendsto_const_nhds
  · exact (tendsto_rpow_rho hx _).const_mul _

/-- The bounds which do not depend on `n`. -/
theorem reg_bounds (n : ℕ) (x : ℂ) : ‖velocityReg (1 / ((n : ℝ) + 1)) x‖ ≤ 6 * rho 1 x ^ (1 / 4 : ℝ) ∧ |timeReg (1 / ((n : ℝ) + 1)) x| ≤ rho 1 x := by
  have he : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have he1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set e := 1 / ((n : ℝ) + 1) with hedef
  have hr := rho_pos he x
  have hr1 : rho e x ≤ rho 1 x := by unfold rho; linarith
  have h1r : 1 ≤ rho 1 x := by unfold rho; nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  refine ⟨(norm_velocityReg_le he x).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hr1 (by norm_num)) (by norm_num)), ?_⟩
  have h1 : |x.re| ≤ rho e x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.abs_le_sqrt (by unfold rho; nlinarith [sq_nonneg x.im])
  have hp : 0 < rho e x ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hr _
  rw [timeReg, abs_mul, abs_of_pos hp]
  calc |x.re| * rho e x ^ (-(1 / 4) : ℝ) ≤ rho e x ^ (1 / 2 : ℝ) * rho e x ^ (-(1 / 4) : ℝ) := mul_le_mul_of_nonneg_right h1 hp.le
    _ = rho e x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hr]; norm_num
    _ ≤ rho 1 x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hr.le hr1 (by norm_num)
    _ ≤ rho 1 x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1r (by norm_num)
    _ = rho 1 x := Real.rpow_one _

theorem continuous_rho_rpow : Continuous fun z : ℝ × ℂ ↦ rho 1 z.2 ^ (1 / 4 : ℝ) :=
  ((contDiff_rho 1).continuous.comp continuous_snd).rpow_const fun _ ↦ Or.inr (by norm_num)

theorem reg_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity

/-- **The velocity has no divergence in `x`, in the weak sense.** -/
theorem hasWeakDiv_velocity : HasWeakDiv velocity 0 (univ : Set (ℝ × ℂ)) := fun ψ hψ ↦ by
  have hdψ := hψ.contDiff.continuous_fderiv (by simp)
  have hdi : Integrable fun z : ℝ × ℂ ↦ ‖fderiv ℝ ψ z‖ * (6 * rho 1 z.2 ^ (1 / 4 : ℝ)) :=
    (hdψ.norm.mul (continuous_const.mul continuous_rho_rpow)).integrable_of_hasCompactSupport (hψ.compact.fderiv ℝ).norm.mul_right
  have h : Tendsto (fun n : ℕ ↦ ∫ z, fderiv ℝ ψ z (0, velocityReg (1 / ((n : ℝ) + 1)) z.2)) atTop (𝓝 (∫ z, fderiv ℝ ψ z (0, velocity z))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hdi (fun n ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · exact (hdψ.clm_apply (continuous_const.prodMk (contDiff_reg (reg_pos n)).2.2.continuous)).aestronglyMeasurable
    · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact (reg_bounds n z.2).1
    · exact ((fderiv ℝ ψ z).continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (tendsto_velocityReg z.2))
  simp only [integral_velocityReg (reg_pos _) hψ] at h
  rw [tendsto_nhds_unique h tendsto_const_nhds]
  simp

/-- The line `x = 0` is a null set. -/
theorem ae_snd_ne_zero : ∀ᵐ z : ℝ × ℂ, z.2 ≠ 0 := by
  have h1 : (volume : Measure (ℝ × ℂ)) ((LinearMap.ker (LinearMap.snd ℝ ℝ ℂ) : Submodule ℝ (ℝ × ℂ)) : Set (ℝ × ℂ)) = 0 := by
    haveI := isAddHaarMeasure_prod ℂ
    refine Measure.addHaar_submodule _ _ fun h ↦ ?_
    have h2 : ((0 : ℝ), (1 : ℂ)) ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℂ) := by rw [h]; trivial
    simp at h2
  rw [ae_iff]
  convert h1 using 2
  ext z; simp

/-- **`u = t - T` is a solution, in the weak sense**: `∂ₜu + div(v u) = 0`. -/
theorem isWeakTransport_sol : IsWeakTransport velocity 0 (1 / 2) sol (univ : Set (ℝ × ℂ)) := by
  refine ⟨continuous_sol.continuousOn, locHolder_sol, fun ψ hψ ↦ ?_⟩
  have hdψ := hψ.contDiff.continuous_fderiv (by simp)
  have hρ : Continuous fun z : ℝ × ℂ ↦ rho 1 z.2 := (contDiff_rho 1).continuous.comp continuous_snd
  have hdi : Integrable fun z : ℝ × ℂ ↦ (|z.1| + rho 1 z.2) * (‖fderiv ℝ ψ z‖ * (1 + 6 * rho 1 z.2 ^ (1 / 4 : ℝ))) :=
    ((continuous_fst.abs.add hρ).mul (hdψ.norm.mul (continuous_const.add (continuous_const.mul continuous_rho_rpow)))).integrable_of_hasCompactSupport
      (hψ.compact.fderiv ℝ).norm.mul_right.mul_left
  have h1 : Tendsto (fun n : ℕ ↦ ∫ z : ℝ × ℂ, (z.1 - timeReg (1 / ((n : ℝ) + 1)) z.2) * fderiv ℝ ψ z (1, velocityReg (1 / ((n : ℝ) + 1)) z.2)) atTop
      (𝓝 (∫ z, sol z * fderiv ℝ ψ z (1, velocity z))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hdi (fun n ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · obtain ⟨-, hT, hV⟩ := contDiff_reg (reg_pos n)
      exact ((continuous_fst.sub hT.continuous).mul (hdψ.clm_apply (continuous_const.prodMk hV.continuous))).aestronglyMeasurable
    · rw [norm_mul]
      have h2 := reg_bounds n z.2
      have h3 : 0 ≤ rho 1 z.2 := (rho_pos one_pos _).le
      refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add le_rfl h2.2)) ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
        (norm_nonneg _) (by positivity)
      rw [Prod.norm_def, norm_one]
      have h4 : 0 ≤ rho 1 z.2 ^ (1 / 4 : ℝ) := Real.rpow_nonneg h3 _
      exact max_le (by linarith) (h2.1.trans (by linarith))
    · exact (tendsto_const_nhds.sub (tendsto_timeReg z.2)).mul (((fderiv ℝ ψ z).continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (tendsto_velocityReg z.2)))
  have h2 : Tendsto (fun n : ℕ ↦ ∫ z : ℝ × ℂ, ψ z * (1 - ratio (1 / ((n : ℝ) + 1)) z.2)) atTop (𝓝 (∫ z : ℝ × ℂ, (0 : ℝ))) := by
    have hψi : Integrable fun z ↦ |ψ z| * 6 := (hψ.contDiff.continuous.integrable_of_hasCompactSupport hψ.compact).abs.mul_const 6
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hψi (fun n ↦ Eventually.of_forall fun z ↦ ?_) ?_
    · have hc : Continuous fun x ↦ ratio (1 / ((n : ℝ) + 1)) x := by
        have h3 := (contDiff_num₁ (1 / ((n : ℝ) + 1))).continuous
        have h4 := (contDiff_num₂ (1 / ((n : ℝ) + 1))).continuous
        have h5 := (contDiff_rho (1 / ((n : ℝ) + 1))).continuous
        have h6 := Complex.continuous_re
        have h7 := Complex.continuous_im
        have h8 := fun x ↦ (rho_pos (reg_pos n) x).ne'
        unfold ratio
        exact (h3.div (h5.pow 2) fun x ↦ pow_ne_zero _ (h8 x)).sub ((h6.mul ((h6.mul h3).add (h7.mul h4))).div (continuous_const.mul (h5.pow 3)) fun x ↦
          mul_ne_zero two_ne_zero (pow_ne_zero _ (h8 x)))
      exact (hψ.contDiff.continuous.mul (continuous_const.sub (hc.comp continuous_snd))).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      have := abs_ratio_le (reg_pos n) z.2
      rw [norm_one, Real.norm_eq_abs]; linarith
    · filter_upwards [ae_snd_ne_zero] with z hz
      have h3 : Tendsto (fun n : ℕ ↦ ratio (1 / ((n : ℝ) + 1)) z.2) atTop (𝓝 (ratio 0 z.2)) := by
        refine tendsto_reg z.2 (F := ratio) ?_
        have h4 : ContinuousAt (fun e ↦ rho e z.2) 0 := by unfold rho; fun_prop
        have h5 : ContinuousAt (fun e ↦ num₁ e z.2) 0 := by unfold num₁ rho; fun_prop
        have h6 : ContinuousAt (fun e ↦ num₂ e z.2) 0 := by unfold num₂ rho; fun_prop
        have h7 := (rho_zero_pos hz).ne'
        unfold ratio
        exact (h5.div (h4.pow 2) (pow_ne_zero _ h7)).sub ((continuousAt_const.mul ((continuousAt_const.mul h5).add (continuousAt_const.mul h6))).div
          (continuousAt_const.mul (h4.pow 3)) (mul_ne_zero two_ne_zero (pow_ne_zero _ h7)))
      have h4 := (h3.const_sub 1).const_mul (ψ z)
      rwa [ratio_zero hz, sub_self, mul_zero] at h4
  simp only [integral_solReg (reg_pos _) hψ] at h1
  rw [tendsto_nhds_unique h1 h2.neg]
  simp

/-! ### Regularity -/

theorem velocity_real {s : ℝ} (hs : 0 < s) : ‖velocityReg 0 (s : ℂ)‖ = 2 * s ^ (1 / 2 : ℝ) ∧ timeReg 0 (s : ℂ) = s ^ (1 / 2 : ℝ) := by
  have h1 : (s : ℂ) = s • (1 : ℂ) := by simp
  have h2 : velocityReg 0 (1 : ℂ) = 2 := by simp [velocityReg, num₁, num₂, rho]
  have h3 : timeReg 0 (1 : ℂ) = 1 := by simp [timeReg, rho]
  rw [h1, velocityReg_smul hs, timeReg_smul hs, h2, h3, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
  constructor
  · simp [mul_comm]
  · simp

theorem velocityReg_zero : velocityReg 0 0 = 0 := by simp [velocityReg, num₁, num₂]
theorem timeReg_zero (e : ℝ) : timeReg e 0 = 0 := by simp [timeReg]

/-- `√s ≤ K s` is false for `s > 0` small. -/
theorem not_eventually_sqrt_le (K : ℝ) : ¬ ∀ᶠ s : ℝ in 𝓝[>] 0, s ^ (1 / 2 : ℝ) ≤ K * s := fun h ↦ by
  have h1 : Tendsto (fun s : ℝ ↦ K * s ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
      have := (tendsto_id (α := ℝ) (x := 𝓝 0)).rpow_const (p := 1 / 2) (Or.inr (by norm_num))
      rwa [Real.zero_rpow (by norm_num)] at this
    simpa using (h2.mono_left nhdsWithin_le_nhds).const_mul K
  obtain ⟨s, ⟨h3, h4⟩, hs⟩ := ((h.and (h1.eventually (gt_mem_nhds one_pos))).and self_mem_nhdsWithin).exists
  have hs : 0 < s := hs
  have h5 : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs _
  have h6 : s = s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hs]; norm_num
  have h7 : K * s = K * s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) := by rw [mul_assoc, ← h6]
  rw [h7] at h3
  nlinarith

/-- **The velocity is not Lipschitz near `x = 0`**, at each time. -/
theorem not_lipschitzOnWith_velocity {K : NNReal} {N : Set ℂ} (hN : N ∈ 𝓝 0) (t : ℝ) : ¬ LipschitzOnWith K (fun x ↦ velocity (t, x)) N := fun h ↦ by
  refine not_eventually_sqrt_le (K / 2) ?_
  have h1 : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 0) (𝓝 0) := (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [h1 hN, self_mem_nhdsWithin] with s hs hs0
  have hs0 : 0 < s := hs0
  have h2 := h.dist_le_mul _ hs _ (mem_of_mem_nhds hN)
  simp only [velocity, velocityReg_zero, dist_zero_right, (velocity_real hs0).1] at h2
  rw [Complex.norm_real, Real.norm_of_nonneg hs0.le] at h2
  linarith

/-- **The solution is not differentiable at the points `(t, 0)`.** -/
theorem not_differentiableAt_sol (t : ℝ) : ¬ DifferentiableAt ℝ sol (t, 0) := fun h ↦ by
  have h1 : DifferentiableAt ℝ (fun s : ℝ ↦ sol (t, (s : ℂ))) 0 := by
    have h2 : DifferentiableAt ℝ (fun s : ℝ ↦ ((t, (s : ℂ)) : ℝ × ℂ)) 0 := (differentiableAt_const t).prodMk Complex.ofRealCLM.differentiableAt
    exact DifferentiableAt.comp (𝕜 := ℝ) 0 (g := sol) (by simpa using h) h2
  obtain ⟨K, hK⟩ := h1.hasDerivAt.isBigO_sub.bound
  refine not_eventually_sqrt_le K ?_
  filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with s hs hs0
  have hs0 : 0 < s := hs0
  simp only [sol, Complex.ofReal_zero, timeReg_zero, (velocity_real hs0).2, sub_zero] at hs
  rw [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _), Real.norm_of_nonneg hs0.le] at hs
  exact hs

/-! ### The domination, and the curve `x = 0` -/

/-- **The half-lines of `(1, v)` dominate the weak transport equation on `ℝ × ℂ`**, for the solutions of class `C^{0,a}` in `x`, `a > 1/4`. -/
theorem dominatesEquation_velocity {a : ℝ} (ha : 1 / 4 < a) :
    (halfLinePair (⊤ : Opens (ℝ × ℂ)) velocity continuous_velocity.continuousOn).causality.DominatesEquation (weakTransport ⊤ velocity 0 a) :=
  dominatesEquation_weakTransport (b := 1 / 2) (g := 0) _ locHolder_velocity .zero .zero (by simpa using hasWeakDiv_velocity) (by linarith) (by norm_num) (by linarith)

theorem isSolution_sol : (weakTransport (⊤ : Opens (ℝ × ℂ)) velocity 0 (1 / 2)).IsSolution fun p ↦ sol p :=
  (weakTransport_isSolution_iff continuous_velocity.continuousOn .zero).2 (by simpa using isWeakTransport_sol)

/-- **They dominate at the solution `u = t - T`**, with `a = b = 1/2`. -/
theorem dominates_sol : (halfLinePair (⊤ : Opens (ℝ × ℂ)) velocity continuous_velocity.continuousOn).causality.Dominates (weakTransport ⊤ velocity 0 (1 / 2)) fun p ↦ sol p :=
  dominatesEquation_velocity (by norm_num) _ isSolution_sol

/-- **The solution is not constant along the causal curves of `(1, v)`**: `s ↦ (s, 0)` is one, and `u(s, 0) = s`. Here `a + b = 1`. -/
theorem sol_notMem_invariants : (fun x : (⊤ : Opens (⊤ : Opens (ℝ × ℂ))) ↦ sol x.1.1) ∉
    ((halfLinePair (⊤ : Opens (ℝ × ℂ)) velocity continuous_velocity.continuousOn).causality.invariants ℝ).Sol ⊤ := fun h ↦ by
  have h1 := h ⟨⟨((0 : ℝ), (0 : ℂ)), trivial⟩, trivial⟩ ⟨⟨((1 : ℝ), (0 : ℂ)), trivial⟩, trivial⟩ <|
    halfLinePair_le_iff.2 ⟨zero_le_one, fun _ ↦ 0, rfl, rfl, fun t _ ↦ ⟨⟨(t, 0), trivial⟩, trivial, rfl, by
      have h2 : velocity (t, 0) = 0 := velocityReg_zero
      simp only [h2]
      exact hasDerivWithinAt_const _ _ _⟩⟩
  simp [sol, timeReg_zero] at h1

end Causal.HolderTransport
