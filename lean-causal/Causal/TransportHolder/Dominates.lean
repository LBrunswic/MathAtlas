import Causal.TransportHolder.Equation
import Causal.Cone.DominatingBridge

/-!
# If `2a + b > 1`, the half-lines of `(1, f)` dominate the weak transport equation

Programme target `T-loc-transport-holder` (`programme/roadmap.toml`), result R15 of `programme/pde/atlas.toml`. **No label is marked**: there is no paper and no ledger.

> Transport by a continuous divergence-free velocity of class `C^{0,b}`, solutions of class `C^{0,a}`: the half-line dominates if `2a + b > 1`.

`Ω` is open in `ℝ × E`, `f : Ω → E` is continuous and locally uniformly Hölder in `x`, of exponent `b`; the solutions are those of `HolderTransport.weakTransport Ω f c a`: continuous, locally
uniformly Hölder in `x` of exponent `a`, with `∂ₜu + div(f u) + c u = 0` in the weak sense.

* **`IsWeakTransport.exists_sq`**: if `w` is a solution and `div f = g`, near each point `∫ w² dψ(1, f) = ∫ (2c + g) w² ψ` for the `ψ` of class `C¹`: `w²` is a solution too, with `2c + g`.
* **`IsWeakTransport.eventually_eq_zero`**: if `w = 0` near `p` where `φ < φ(p)`, and `dφ_p(1, f(p)) ≠ 0`, then `w = 0` near `p`. The curves of `f` are not used.
* **`dominatesEquation_weakTransport`**: the causality of the half-lines of `(1, f)` dominates the equation, by the past and by the future, if `2a + b > 1`; `g` and `c` are measurable and
  locally bounded. **`dominatesEquation_weakTransport_of_divFree`**: the target, `g = c = 0`.

## Hypothesis checklist

| the target | here |
|---|---|
| `Ω` open in `ℝ × E`, `E` Euclidean of finite dimension | ⚠ weakened: `E` a normed space of finite dimension, with a Haar measure |
| `f` continuous, locally uniformly of class `C^{0,b}` in `x` | ✓; `b = 0` is allowed, and then `f` is only continuous, and `a > 1/2` |
| `f` without divergence in `x`, in the weak sense | ⚠ weakened: the divergence is locally bounded and measurable |
| `∂ₜu + div(f u) = 0` in the weak sense, test functions `C^∞` | ⚠ weakened: a term `c u`, `c` locally bounded and measurable. So `∂ₜu + f · ∇u = 0` is there too, with `c = -div f` |
| `u` continuous, locally uniformly of class `C^{0,a}` in `x` | ✓ |
| `2a + b > 1` | ✓ |

## SCOPE (disclosed)

* Nothing for `2a + b ≤ 1`, and nothing on the slowest dominating causality.
* A solution may be not constant along the curves of `(1, f)`: see `Causal.Model.TransportHolder`. If `a + b > 1` it is constant: `Causal.TransportHolder.Compare`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory Measure TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Causal.HolderTransport

/-- `e(x) = exp(-1/x)` for `x > 0`, and `0` for `x ≤ 0`: `e' = e / x²`. -/
theorem hasDerivAt_expNegInvGlue (x : ℝ) : HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  simpa using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {W : Set (ℝ × E)} {f : ℝ × E → E} {c g w : ℝ × E → ℝ} {a b : ℝ}

attribute [local instance] borelSpace_prod isAddHaarMeasure_prod

/-- **The equation of `w²`, near each point**: if `w` is a solution and `div f = g`, then `∂ₜ(w²) + div(f w²) + (2c + g) w² = 0` in the weak sense, with the test functions of class `C¹`. -/
theorem IsWeakTransport.exists_sq (hW : IsOpen W) (hf : ContinuousOn f W) (hfb : LocHolder b f W) (hg : LocBdd g W) (hc : LocBdd c W) (hdiv : HasWeakDiv f g W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 < 2 * a + b) (h : IsWeakTransport f c a w W) {p : ℝ × E} (hp : p ∈ W) :
    ∃ ρ > 0, Metric.ball p ρ ⊆ W ∧ ∀ ψ : ℝ × E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball p ρ →
      ∫ z, w z ^ 2 * fderiv ℝ ψ z (1, f z) = ∫ z, (2 * c z + g z) * w z ^ 2 * ψ z := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨R, hR, hRw⟩ := h.2.exists_cutoff hW h.1 hp
  obtain ⟨R', hR', hRf⟩ := hfb.exists_cutoff hW hf hp
  set r : ℝ := min R R' with hr
  have hr0 : 0 < r := lt_min hR hR'
  obtain ⟨h3W, w', A, hw'c, hw'k, hw'e, hA, hwH⟩ := hRw r hr0 (min_le_left _ _)
  obtain ⟨-, f', B, hf'c, hf'k, hf'e, hB, hfH⟩ := hRf r hr0 (min_le_right _ _)
  have hb3 : Metric.ball p (3 * r) ⊆ Metric.closedBall p (3 * r) := Metric.ball_subset_closedBall
  -- the terms of order zero
  set K := Metric.closedBall p (3 * r) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hi₁ : Integrable (K.indicator fun z ↦ c z * w z) := (integrable_indicator_iff hKc.measurableSet).2 (hc.integrableOn_mul h.1 h3W hKc)
  have hi₂ : Integrable (K.indicator g) := (integrable_indicator_iff hKc.measurableSet).2 (hg.integrableOn h3W hKc)
  have key := fun (ψ : ℝ × E → ℝ) (h1 : ContDiff ℝ 1 ψ) (h2 : HasCompactSupport ψ) (h3 : tsupport ψ ⊆ Metric.ball p (2 * r)) ↦
    integral_sq_fderiv (μ := volume) hw'c hw'k hf'c hf'k hr0 ha hb hab hA hB hwH hfH hi₁ hi₂
      (fun χ hχ ↦ by
        refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)) ((h.integral_eq' (hχ.mono (hb3.trans h3W))).trans
          (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)))
        · by_cases hz : z ∈ Metric.ball p (3 * r)
          · simp only [hw'e z hz, hf'e z hz, Prod.smul_mk, smul_eq_mul, mul_one]
          · simp only [hχ.fderiv_eq_zero hz, zero_apply]
        · by_cases hz : z ∈ Metric.ball p (3 * r)
          · simp only [indicator_of_mem (hb3 hz)]
          · simp only [hχ.eq_zero hz, zero_mul])
      (fun χ hχ ↦ by
        refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)) ((hdiv χ (hχ.mono (hb3.trans h3W))).trans
          (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun z ↦ ?_))))
        · by_cases hz : z ∈ Metric.ball p (3 * r)
          · simp only [hf'e z hz]
          · simp only [hχ.fderiv_eq_zero hz, zero_apply]
        · by_cases hz : z ∈ Metric.ball p (3 * r)
          · simp only [indicator_of_mem (hb3 hz), mul_comm]
          · simp only [hχ.eq_zero hz, zero_mul, mul_zero])
      h1 h2 h3
  refine ⟨2 * r, by positivity, (Metric.ball_subset_ball (by linarith)).trans (hb3.trans h3W), fun ψ h1 h2 h3 ↦ ?_⟩
  have h23 : Metric.ball p (2 * r) ⊆ Metric.ball p (3 * r) := Metric.ball_subset_ball (by linarith)
  have h4 : ∀ z ∉ Metric.ball p (3 * r), ψ z = 0 ∧ fderiv ℝ ψ z = 0 := fun z hz ↦
    ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hz (h23 (h3 h)), fderiv_eq_zero_of_notMem fun h ↦ hz (h23 (h3 h))⟩
  have h5 := key ψ h1 h2 h3
  have j1 : Integrable fun z ↦ ψ z * w' z * K.indicator (fun z ↦ c z * w z) z :=
    integrable_mul_test (W := univ) (fun _ _ _ ↦ hi₁.integrableOn) (h1.continuous.mul hw'c) h2.mul_right (subset_univ _)
  have j2 : Integrable fun z ↦ ψ z * w' z ^ 2 * K.indicator g z :=
    integrable_mul_test (W := univ) (fun _ _ _ ↦ hi₂.integrableOn) (h1.continuous.mul (hw'c.pow 2)) h2.mul_right (subset_univ _)
  rw [← integral_const_mul, ← integral_add (j1.const_mul 2) j2] at h5
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)) (h5.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)))
  · by_cases hz : z ∈ Metric.ball p (3 * r)
    · simp only [hw'e z hz, hf'e z hz]
    · simp only [(h4 z hz).2, zero_apply, mul_zero]
  · by_cases hz : z ∈ Metric.ball p (3 * r)
    · simp only [hw'e z hz, indicator_of_mem (hb3 hz)]; ring
    · simp only [(h4 z hz).1, mul_zero, zero_mul, add_zero]

/-- The sign of the integrand, where the test function is `e(s - Ψ)`. -/
private theorem sign_le {y t x s m Λ σ D q : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) (hx0 : 0 < x) (hxs : x ≤ s) (hs : s ^ 2 * (Λ + 1) ≤ m) (hΛ : 0 ≤ Λ) (hD : m ≤ σ * D)
    (hq : |σ * q| ≤ Λ) : y * t ≤ -σ * (y * (t * 0 - 1 * (x⁻¹ ^ 2 * t * D)) - q * y * t) := by
  have h7 : Λ + 1 ≤ x⁻¹ ^ 2 * m := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have : x ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hx0.le hxs 2
    nlinarith
  have h8 : x⁻¹ ^ 2 * m ≤ x⁻¹ ^ 2 * (σ * D) := mul_le_mul_of_nonneg_left hD (by positivity)
  have h9 : 1 ≤ x⁻¹ ^ 2 * (σ * D) + σ * q := by linarith [(abs_le.1 hq).1]
  have h10 := mul_le_mul_of_nonneg_left h9 (mul_nonneg hy ht)
  linarith

/-- **Uniqueness across a hypersurface.** Let `w` be a solution, `2a + b > 1`, with a divergence `g` and a coefficient `c` which are locally bounded. If `φ` is of class `C¹` at `p`, with
`dφ_p(1, f(p)) ≠ 0`, and `w = 0` near `p` where `φ < φ(p)`, then `w = 0` near `p`. -/
theorem IsWeakTransport.eventually_eq_zero (hW : IsOpen W) (hf : ContinuousOn f W) (hfb : LocHolder b f W) (hg : LocBdd g W) (hc : LocBdd c W) (hdiv : HasWeakDiv f g W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 < 2 * a + b) (h : IsWeakTransport f c a w W) {p : ℝ × E} (hp : p ∈ W) {φ : ℝ × E → ℝ} (hφ : ContDiffAt ℝ 1 φ p)
    (hne : fderiv ℝ φ p (1, f p) ≠ 0) (h0 : ∀ᶠ z in 𝓝 p, φ z < φ p → w z = 0) : ∀ᶠ z in 𝓝 p, w z = 0 := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨ρ₀, hρ₀, hρW, hsq⟩ := h.exists_sq hW hf hfb hg hc hdiv ha hb hab hp
  -- the sign
  obtain ⟨σ, hσ, hσ1⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 < σ * fderiv ℝ φ p (1, f p) := by
    rcases hne.lt_or_gt with h1 | h1
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  set m : ℝ := σ * fderiv ℝ φ p (1, f p) / 4 with hm
  have hm0 : 0 < m := by positivity
  have hXc : ContinuousOn (fun z ↦ ((1 : ℝ), f z)) W := continuousOn_const.prodMk hf
  have hXp : ContinuousAt (fun z ↦ ((1 : ℝ), f z)) p := hXc.continuousAt (hW.mem_nhds hp)
  have hφ1 : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ 1 φ z := hφ.eventually (by simp)
  have hDp : ContinuousAt (fun z ↦ σ * fderiv ℝ φ z (1, f z)) p := by
    have h1 : ContinuousAt (fderiv ℝ φ) p := (hφ.fderiv_right (m := 0) (by simp)).continuousAt
    exact continuousAt_const.mul (h1.clm_apply hXp)
  have hD : ∀ᶠ z in 𝓝 p, 2 * m < σ * fderiv ℝ φ z (1, f z) := hDp.eventually (lt_mem_nhds (by linarith))
  obtain ⟨Nc, hNc, Mc, hMc⟩ := hc.2 p hp
  obtain ⟨Ng, hNg, Mg, hMg⟩ := hg.2 p hp
  set Λ : ℝ := 2 * |Mc| + |Mg| with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hX1 : ∀ᶠ z in 𝓝 p, ‖((1 : ℝ), f z)‖ < ‖((1 : ℝ), f p)‖ + 1 := hXp.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ρ₁, hρ₁, hρ₁b⟩ := Metric.eventually_nhds_iff_ball.1 (hφ1.and (hD.and (h0.and (hX1.and ((show ∀ᶠ z in 𝓝 p, z ∈ Nc from hNc).and hNg)))))
  set ρ : ℝ := min ρ₀ ρ₁ / 3 with hρ
  have hρ0 : 0 < ρ := by have := lt_min hρ₀ hρ₁; positivity
  have h3ρ₀ : 3 * ρ ≤ ρ₀ := by have := min_le_left ρ₀ ρ₁; linarith
  have h3ρ₁ : 3 * ρ ≤ ρ₁ := by have := min_le_right ρ₀ ρ₁; linarith
  -- the two bumps
  let β : ContDiffBump p := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  let γ : ContDiffBump p := ⟨3 * ρ / 2, 2 * ρ, by positivity, by linarith⟩
  have hβs : ContDiff ℝ 1 β := β.contDiff
  have hγs : ContDiff ℝ 1 γ := γ.contDiff
  have hγt : tsupport γ = Metric.closedBall p (2 * ρ) := γ.tsupport_eq
  have h23 : Metric.closedBall p (2 * ρ) ⊆ Metric.ball p (3 * ρ) := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨Cβ, hCβ⟩ := (hβs.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (β.hasCompactSupport.fderiv ℝ)
  have hCβ0 : 0 ≤ Cβ := (norm_nonneg _).trans (hCβ p)
  set C : ℝ := Cβ * (‖((1 : ℝ), f p)‖ + 1) with hC
  have hC0 : 0 ≤ C := by positivity
  set η : ℝ := m / (C + 1) with hη
  have hη0 : 0 < η := by positivity
  have hηC : η * C ≤ m := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set s : ℝ := min (η / 2) (min 1 (m / (Λ + 1))) with hs
  have hs0 : 0 < s := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hsη : s < η := (min_le_left _ _).trans_lt (by linarith)
  have hsm : s ^ 2 * (Λ + 1) ≤ m := by
    have h1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : s ≤ m / (Λ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  -- the test function
  set Ψ : ℝ × E → ℝ := fun z ↦ φ z - φ p + η * (1 - β z) with hΨ
  set θ : ℝ × E → ℝ := fun z ↦ expNegInvGlue (s - Ψ z) with hθ
  set ψ : ℝ × E → ℝ := fun z ↦ γ z * θ z with hψ
  have hgood : ∀ z ∈ Metric.ball p (3 * ρ), ContDiffAt ℝ 1 φ z ∧ 2 * m < σ * fderiv ℝ φ z (1, f z) ∧ (φ z < φ p → w z = 0) ∧
      ‖((1 : ℝ), f z)‖ < ‖((1 : ℝ), f p)‖ + 1 ∧ z ∈ Nc ∧ z ∈ Ng := fun z hz ↦ hρ₁b z (Metric.ball_subset_ball h3ρ₁ hz)
  have hΨs : ∀ z ∈ Metric.ball p (3 * ρ), ContDiffAt ℝ 1 Ψ z := fun z hz ↦
    ((hgood z hz).1.sub contDiffAt_const).add (contDiffAt_const.mul (contDiffAt_const.sub hβs.contDiffAt))
  have hθs : ∀ z ∈ Metric.ball p (3 * ρ), ContDiffAt ℝ 1 θ z := fun z hz ↦
    (expNegInvGlue.contDiff (n := 1)).contDiffAt.comp z (contDiffAt_const.sub (hΨs z hz))
  have hψt : tsupport ψ ⊆ Metric.closedBall p (2 * ρ) := tsupport_mul_subset_left.trans hγt.subset
  have hψs : ContDiff ℝ 1 ψ := contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hz : z ∈ Metric.closedBall p (2 * ρ)
    · exact hγs.contDiffAt.mul (hθs z (h23 hz))
    · have h1 : ψ =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h ↦ hz (hψt h)] with y hy using image_eq_zero_of_notMem_tsupport hy
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have hψc : HasCompactSupport ψ := γ.hasCompactSupport.mul_right
  have hψb : tsupport ψ ⊆ Metric.ball p ρ₀ := (hψt.trans h23).trans (Metric.ball_subset_ball h3ρ₀)
  have hψ0 : ∀ z, 0 ≤ ψ z := fun z ↦ mul_nonneg γ.nonneg (expNegInvGlue.nonneg _)
  have hid := hsq ψ hψs hψc hψb
  have hψW := hψb.trans hρW
  have i1 : Integrable fun z ↦ w z ^ 2 * fderiv ℝ ψ z (1, f z) := by
    have h1 := integrable_fderiv_apply (μ := volume) (X := fun z ↦ w z ^ 2 • ((1 : ℝ), f z)) ((h.1.pow 2).smul hXc) hψs hψc hψW
    simpa only [map_smul, smul_eq_mul] using h1
  have i2 : Integrable fun z ↦ (2 * c z + g z) * w z ^ 2 * ψ z := by
    have h1 := integrable_mul_test (μ := volume) (h := fun z ↦ 2 * (c z * w z ^ 2) + g z * w z ^ 2)
      (fun K hK hKc ↦ IntegrableOn.add ((hc.integrableOn_mul (h.1.pow 2) hK hKc).const_mul 2) (hg.integrableOn_mul (h.1.pow 2) hK hKc)) hψs.continuous hψc hψW
    refine h1.congr (Eventually.of_forall fun z ↦ ?_)
    simp only; ring
  -- the sign of the integrand
  have key : ∀ z, w z ^ 2 * ψ z ≤ -σ * (w z ^ 2 * fderiv ℝ ψ z (1, f z) - (2 * c z + g z) * w z ^ 2 * ψ z) := fun z ↦ by
    by_cases hw0 : w z = 0
    · simp [hw0]
    by_cases hz : z ∈ tsupport ψ
    swap
    · simp [fderiv_eq_zero_of_notMem hz, image_eq_zero_of_notMem_tsupport hz]
    have hz3 := h23 (hψt hz)
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgood z hz3
    have hφp : φ p ≤ φ z := not_lt.1 fun h ↦ hw0 (g3 h)
    have hΨη : η * (1 - β z) ≤ Ψ z := by simp only [hΨ]; linarith
    have hβ1 : β z ≤ 1 := β.le_one
    have hΨ0 : 0 ≤ Ψ z := (mul_nonneg hη0.le (by linarith)).trans hΨη
    set x := s - Ψ z with hx
    have hdΨ : fderiv ℝ Ψ z (1, f z) = fderiv ℝ φ z (1, f z) - η * fderiv ℝ β z (1, f z) := by
      have h1 := ((g1.differentiableAt one_ne_zero).hasFDerivAt.sub_const (φ p)).add
        ((((hβs.differentiable one_ne_zero z).hasFDerivAt).const_sub 1).const_mul η)
      have h2 : fderiv ℝ Ψ z = _ := h1.fderiv
      rw [h2]; simp; ring
    have hdψ : fderiv ℝ ψ z (1, f z) = θ z * fderiv ℝ γ z (1, f z) - γ z * (x⁻¹ ^ 2 * θ z * fderiv ℝ Ψ z (1, f z)) := by
      have h1 := (hasDerivAt_expNegInvGlue x).comp_hasFDerivAt z (((hΨs z hz3).differentiableAt one_ne_zero).hasFDerivAt.const_sub s)
      have h2 := (hγs.differentiable one_ne_zero z).hasFDerivAt.mul h1
      have h3 : fderiv ℝ ψ z = _ := h2.fderiv
      rw [h3]; simp [hθ, hx]; ring
    rcases le_or_gt x 0 with hx0 | hx0
    · have h1 : θ z = 0 := expNegInvGlue.zero_of_nonpos hx0
      have h2 : ψ z = 0 := by simp [hψ, h1]
      rw [hdψ, h1, h2]; simp
    · have h1 : z ∈ Metric.ball p ρ := by
        have h2 : z ∈ Function.support β := fun h3 ↦ by
          rw [h3] at hΨη; linarith
        rwa [β.support_eq] at h2
      have h2 : ∀ᶠ y in 𝓝 z, γ y = 1 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds h1] with y hy
        exact γ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (show ρ ≤ 3 * ρ / 2 by linarith) (Metric.ball_subset_closedBall hy))
      have h3 : γ z = 1 := h2.self_of_nhds
      have h4 : fderiv ℝ γ z = 0 := by
        have : (γ : ℝ × E → ℝ) =ᶠ[𝓝 z] fun _ ↦ 1 := h2
        rw [this.fderiv_eq, fderiv_fun_const]; rfl
      have hψθ : ψ z = θ z := by simp [hψ, h3]
      have hθ0 : 0 ≤ θ z := expNegInvGlue.nonneg _
      rw [hdψ, h3, h4, hψθ]
      have h5 : m ≤ σ * fderiv ℝ Ψ z (1, f z) := by
        have h6 : |σ * (η * fderiv ℝ β z (1, f z))| ≤ m := by
          rw [abs_mul, hσ, one_mul, abs_mul, abs_of_pos hη0]
          refine (mul_le_mul_of_nonneg_left ?_ hη0.le).trans hηC
          exact ((fderiv ℝ β z).le_opNorm _).trans (mul_le_mul (hCβ z) g4.le (norm_nonneg _) hCβ0)
        rw [hdΨ, mul_sub]
        linarith [(abs_le.1 h6).2]
      have h6 : |σ * (2 * c z + g z)| ≤ Λ := by
        rw [abs_mul, hσ, one_mul]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two]
        have h7 := (hMc z g5).trans (le_abs_self _)
        have h8 := (hMg z g6).trans (le_abs_self _)
        linarith
      have hxs : x ≤ s := by linarith
      exact sign_le (sq_nonneg _) hθ0 hx0 (by linarith) hsm hΛ0 h5 h6
  have hint0 : ∫ z, w z ^ 2 * ψ z ≤ 0 := by
    have h1 := integral_mono_of_nonneg (Eventually.of_forall fun z ↦ mul_nonneg (sq_nonneg (w z)) (hψ0 z)) ((i1.sub i2).const_mul (-σ)) (Eventually.of_forall key)
    refine h1.trans_eq ?_
    have h2 := integral_sub i1 i2
    rw [integral_const_mul]
    simp only [Pi.sub_apply]
    rw [h2, hid, sub_self, mul_zero]
  have hcont : Continuous fun z ↦ w z ^ 2 * ψ z :=
    ((h.1.pow 2).mul hψs.continuous.continuousOn).continuous_of_tsupport_subset hW (tsupport_mul_subset_right.trans hψW)
  have hzero : (fun z ↦ w z ^ 2 * ψ z) = 0 := by
    have h1 : ∫ z, w z ^ 2 * ψ z = 0 := le_antisymm hint0 (integral_nonneg fun z ↦ mul_nonneg (sq_nonneg (w z)) (hψ0 z))
    rw [integral_eq_zero_iff_of_nonneg (fun z ↦ mul_nonneg (sq_nonneg (w z)) (hψ0 z)) (hcont.integrable_of_hasCompactSupport hψc.mul_left)] at h1
    exact hcont.ae_eq_iff_eq volume continuous_const |>.1 h1
  -- near `p` the test function is positive
  have hΨp : Ψ p = 0 := by
    have : β p = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    simp [hΨ, this]
  have hpb : p ∈ Metric.ball p (3 * ρ) := Metric.mem_ball_self (by positivity)
  have h1 : ∀ᶠ z in 𝓝 p, Ψ z < s := (hΨs p hpb).continuousAt.eventually (gt_mem_nhds (by rw [hΨp]; exact hs0))
  have h2 : ∀ᶠ z in 𝓝 p, z ∈ Metric.ball p (2 * ρ) := Metric.ball_mem_nhds p (by positivity)
  filter_upwards [h1, h2] with z hz1 hz2
  have h3 : 0 < ψ z := mul_pos (γ.pos_of_mem_ball hz2) (expNegInvGlue.pos_of_pos (by linarith))
  have h4 := congrFun hzero z
  simp only [Pi.zero_apply, mul_eq_zero, h3.ne', or_false] at h4
  exact pow_eq_zero_iff two_ne_zero |>.1 h4

/-! ### Functions on an open set -/

section Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Opens V} {φ : V → ℝ} {p : O}

theorem contDiffAt_of_contMDiffAt_opens (h : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) 1 (fun p : O ↦ φ p) p) : ContDiffAt ℝ 1 φ p := by
  rw [← contMDiffAt_iff_contDiffAt]
  set e := chartAt V p with he
  have hs : p ∈ e.source := mem_chart_source V p
  have ht : p.1 ∈ e.target := e.map_source hs
  have h2 : e.symm p.1 = p := e.left_inv hs
  have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) 1 (fun p : O ↦ φ p) (e.symm p.1) := by rwa [h2]
  refine (h3.comp p.1 (contMDiffAt_chart_symm (M := O) (y := p) ht)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds ht] with q hq
  exact congrArg φ (e.right_inv hq).symm

theorem dAt_opens (h : DifferentiableAt ℝ φ p) (v : V) : dAt (fun p : O ↦ φ p) (⟨p, v⟩ : TangentBundle 𝓘(ℝ, V) O) = fderiv ℝ φ p v := by
  have hval := (contMDiff_subtype_val (I := 𝓘(ℝ, V)) (n := 1) (U := O)) p
  have h5 := mfderiv_comp p (g := φ) h.mdifferentiableAt (hval.mdifferentiableAt one_ne_zero)
  rw [mfderiv_eq_fderiv] at h5
  refine (congrArg (fun L : V →L[ℝ] ℝ ↦ L v) h5).trans ?_
  exact congrArg (fderiv ℝ φ p) (mfderiv_subtype_val_apply O p v)

end Opens

/-! ### The domination -/

variable {Ω : Opens (ℝ × E)}

/-- **Two solutions which are equal where `φ < φ(p)` are equal near `p`**, if `dφ_p(1, f(p)) ≠ 0`. -/
theorem eventuallyEq_of_eq_of_lt (hf : ContinuousOn f Ω) (hfb : LocHolder b f Ω) (hg : LocBdd g Ω) (hc : LocBdd c Ω) (hdiv : HasWeakDiv f g Ω)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 < 2 * a + b) {u : Ω → ℝ} (hu : (weakTransport Ω f c a).IsSolution u) {V : Opens Ω} {p : Ω} (hp : p ∈ V) {v : V → ℝ}
    (hv : v ∈ (weakTransport Ω f c a).Sol V) {φ : Ω → ℝ} (hφ : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) 1 φ p)
    (hne : dAt φ (⟨p, ((1 : ℝ), f p)⟩ : TangentBundle 𝓘(ℝ, ℝ × E) Ω) ≠ 0) (h0 : ∀ z : V, φ z < φ p → v z = u z) : ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z := by
  set W : Set (ℝ × E) := Subtype.val '' (V : Set Ω) with hW
  have hWo : IsOpen W := Ω.isOpen.isOpenMap_subtype_val _ V.isOpen
  have hWΩ : W ⊆ Ω := by rintro _ ⟨z, -, rfl⟩; exact z.2
  have h1 := isWeakTransport_zeroExt hf hc hv
  have h2 := isWeakTransport_zeroExt hf hc (hu.restrict V)
  have h3 := h1.sub (hf.mono hWΩ) (hc.mono hWΩ) h2
  have hpW : p.1 ∈ W := ⟨p, hp, rfl⟩
  have hval : ∀ z (hz : z ∈ V), zeroExt Ω (zeroExt V v) z.1 - zeroExt Ω (zeroExt V fun x : V ↦ u x) z.1 = v ⟨z, hz⟩ - u z := fun z hz ↦ by
    rw [zeroExt_of_mem z.2, zeroExt_of_mem z.2, zeroExt_of_mem hz, zeroExt_of_mem hz]
  have eφ : φ = fun z : Ω ↦ zeroExt Ω φ z := by funext z; rw [zeroExt_of_mem z.2]
  have hφ' : ContDiffAt ℝ 1 (zeroExt Ω φ) p := contDiffAt_of_contMDiffAt_opens (by rwa [eφ] at hφ)
  have hne' : fderiv ℝ (zeroExt Ω φ) p (1, f p) ≠ 0 := by
    rw [← dAt_opens (hφ'.differentiableAt one_ne_zero), ← eφ]; exact hne
  have h4 := h3.eventually_eq_zero hWo (hf.mono hWΩ) (hfb.mono hWΩ) (hg.mono hWΩ) (hc.mono hWΩ) (hdiv.mono hWΩ) ha hb hab hpW hφ' hne' <| by
    filter_upwards [hWo.mem_nhds hpW] with z hz hlt
    obtain ⟨z, hzV, rfl⟩ := hz
    rw [hval z hzV, h0 ⟨z, hzV⟩, sub_self]
    rwa [zeroExt_of_mem z.2, zeroExt_of_mem p.2] at hlt
  filter_upwards [continuous_subtype_val.continuousAt.eventually h4] with z hz hzV
  rw [hval z hzV] at hz
  exact sub_eq_zero.1 hz

/-- **The theorem.** `Ω` is open in `ℝ × E`, `E` of finite dimension; `f` is continuous, locally uniformly Hölder in `x`, of exponent `b`, and its divergence in `x`, in the weak sense, is a
measurable and locally bounded `g`; `c` is measurable and locally bounded. If **`2a + b > 1`**, the causality of the half-lines of `(1, f)` dominates the equation `∂ₜu + div(f u) + c u = 0`,
in the weak sense, for the continuous `u` which are locally uniformly Hölder in `x`, of exponent `a`: at every solution, by the past and by the future. -/
theorem dominatesEquation_weakTransport (hf : ContinuousOn f Ω) (hfb : LocHolder b f Ω) (hg : LocBdd g Ω) (hc : LocBdd c Ω) (hdiv : HasWeakDiv f g Ω)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 < 2 * a + b) : (halfLinePair Ω f hf).causality.DominatesEquation (weakTransport Ω f c a) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  intro u hu
  have hmem : ∀ p : Ω, (⟨p, ((1 : ℝ), f p)⟩ : TangentBundle 𝓘(ℝ, ℝ × E) Ω) ∈ (halfLineField Ω f hf).carrier := fun p ↦
    mem_halfLineField.2 ⟨one_pos, (one_smul _ _).symm⟩
  have hd : ∀ {V : Opens Ω} {p : Ω} {φ : Ω → ℝ}, p ∈ V → ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ φ V → ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) 1 φ p := fun {V p φ} hp hφ ↦
    (hφ.contMDiffAt (V.isOpen.mem_nhds hp)).of_le (by simp)
  refine UniqueAcross.dominates (P := halfLinePair Ω f hf) (halfLineField_regular (hf := hf)) ⟨fun V p hp v hv φ hφ hinc h0 ↦ ?_, fun V p hp v hv φ hφ hinc h0 ↦ ?_⟩
  · exact eventuallyEq_of_eq_of_lt hf hfb hg hc hdiv ha hb hab hu hp hv (hd hp hφ) (hinc _ (hmem p)).ne' h0
  · have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) 1 (fun z ↦ -φ z) p := (hd hp hφ).neg
    have h2 : dAt (fun z ↦ -φ z) (⟨p, ((1 : ℝ), f p)⟩ : TangentBundle 𝓘(ℝ, ℝ × E) Ω) = -dAt φ (⟨p, ((1 : ℝ), f p)⟩ : TangentBundle 𝓘(ℝ, ℝ × E) Ω) := by
      unfold dAt
      have h3 : mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (fun z ↦ -φ z) p = -mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) φ p := mfderiv_neg
      exact congrArg (fun L : (ℝ × E) →L[ℝ] ℝ ↦ L (1, f p)) h3
    exact eventuallyEq_of_eq_of_lt hf hfb hg hc hdiv ha hb hab hu hp hv h1 (by rw [h2]; exact neg_ne_zero.2 (hinc _ (hmem p)).ne') fun z hz ↦ h0 z (neg_lt_neg_iff.1 hz)

/-- **The target `T-loc-transport-holder`**: `f` is continuous, without divergence in `x` in the weak sense, and locally uniformly of class `C^{0,b}` in `x`; the solutions of
`∂ₜu + div(f u) = 0`, in the weak sense, are continuous and locally uniformly of class `C^{0,a}` in `x` (`weakTransport_zero_isSolution_iff`). If `2a + b > 1`, the half-lines of `(1, f)` dominate. -/
theorem dominatesEquation_weakTransport_of_divFree (hf : ContinuousOn f Ω) (hfb : LocHolder b f Ω)
    (hdiv : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω → ∫ z, fderiv ℝ ψ z (0, f z) = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 < 2 * a + b) : (halfLinePair Ω f hf).causality.DominatesEquation (weakTransport Ω f 0 a) :=
  dominatesEquation_weakTransport (g := 0) hf hfb .zero .zero (fun ψ hψ ↦ (hdiv ψ hψ.1 hψ.2 hψ.3).trans (by simp)) ha hb hab

end Causal.HolderTransport
