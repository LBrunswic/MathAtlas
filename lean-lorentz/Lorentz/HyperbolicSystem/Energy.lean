import Lorentz.WaveUniqueness.Local

/-!
# A weighted energy inequality for symmetric hyperbolic systems

Programme target T-lor-hyperbolic-system-uniqueness (`programme/roadmap.toml`). **No label is marked.** Pure analysis, namespace
`SymmetricHyperbolic`: `V` is a real normed space of finite dimension, `W` a real normed space.

The principal part `A^i ∂_i U` of a system for `U : V → W` is given by its energy form, a field `A : V → W →L[ℝ] W →L[ℝ] V`: for a covector `p`,
`p (A x w w')` is `⟨A(p) w, w'⟩` at `x`. No inner product on `W` enters, so the inner product may depend on `x`. The pairing of `A^i ∂_i U` with
`w` is the trace of `(A x).flip w ∘ fderiv ℝ U x : V → V`.

* `current`, `traceL_fderiv_current`: the energy current `e^{-λ s} A(U, U)` and its divergence.
* `eq_zero_of_lt`: a C¹ function `U` with compact support vanishes where `s < δ`, if `ds(A(w, w)) ≥ c |w|²` and
  `⟨A^i ∂_i U, U⟩ ≤ C |U|²` where `s < δ`.

The divergence of the current has integral zero (`WaveUniqueness.integral_traceL_fderiv_eq_zero`). So
`∫ e^{λ (δ - s)} |U|²` stays bounded for `λ → ∞`, and `U = 0` where `s < δ`.

## Hypothesis checklist (`eq_zero_of_lt`)

| energy estimate | here |
|---|---|
| `A^i` C¹ and symmetric, `U` C¹ with compact support | ✓ carried; `A` and `s` on an open set that contains the support |
| `A(ds)` positive definite | ✓ carried, with a uniform constant on that open set |
| `A^i ∂_i U = O(|U|)` | ⚠ weakened: an upper bound of `⟨A^i ∂_i U, U⟩`, where `s < δ` |
| `W` of finite dimension | ⚠ weakened: any normed space |

## SCOPE (disclosed)

* No estimate is stated for a right-hand side, and no existence theorem.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module MeasureTheory WaveUniqueness
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The energy current** `e^{-λ s} A(U, U)` of `U`, with the weight `e^{-λ s}`. -/
def current (A : V → W →L[ℝ] W →L[ℝ] V) (s : V → ℝ) (l : ℝ) (U : V → W) (x : V) : V :=
  Real.exp (-l * s x) • A x (U x) (U x)

variable {A : V → W →L[ℝ] W →L[ℝ] V} {s : V → ℝ} {U : V → W} {l : ℝ} {x : V}

variable [FiniteDimensional ℝ V]

/-- **The divergence of the energy current**: the derivative of `U` enters only through the pairing of `A^i ∂_i U` with `U`. -/
theorem traceL_fderiv_current (hA : DifferentiableAt ℝ A x) (hs : DifferentiableAt ℝ s x) (hU : DifferentiableAt ℝ U x)
    (hsymm : ∀ w w', A x w w' = A x w' w) :
    traceL V (fderiv ℝ (current A s l U) x) = Real.exp (-l * s x) *
      (-l * fderiv ℝ s x (A x (U x) (U x)) + 2 * traceL V ((A x).flip (U x) ∘L fderiv ℝ U x)
        + traceL V (((fderiv ℝ A x).flip (U x)).flip (U x))) := by
  have h1 := (hA.hasFDerivAt.clm_apply hU.hasFDerivAt).clm_apply hU.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ Real.exp (-l * s y)) (Real.exp (-l * s x) • (-l) • fderiv ℝ s x) x :=
    (hs.hasFDerivAt.const_mul (-l)).exp
  have h3 : fderiv ℝ (current A s l U) x = Real.exp (-l * s x) • ((-l) • (fderiv ℝ s x).smulRight (A x (U x) (U x))
      + (2 : ℝ) • ((A x).flip (U x) ∘L fderiv ℝ U x) + ((fderiv ℝ A x).flip (U x)).flip (U x)) := by
    refine (h2.smul h1).fderiv.trans ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, hsymm (U x) (fderiv ℝ U x v), smul_eq_mul]
    module
  rw [h3]
  simp only [map_smul, map_add, traceL_smulRight, smul_eq_mul]

/-- **Vanishing from the energy inequality.** `U` is C¹ with compact support in the open set `O`. If `ds(A(w, w)) ≥ c |w|²` on `O`, the
divergence of `A` is bounded, and `⟨A^i ∂_i U, U⟩ ≤ C |U|²` where `s < δ`, then `U = 0` where `s < δ`. -/
theorem eq_zero_of_lt {O : Set V} (hO : IsOpen O) (hA : ContDiffOn ℝ 1 A O) (hs : ContDiffOn ℝ 1 s O)
    (hsymm : ∀ x ∈ O, ∀ w w', A x w w' = A x w' w) (hU : ContDiff ℝ 1 U) (hc : HasCompactSupport U)
    (hsO : tsupport U ⊆ O) {c M C δ : ℝ} (hc0 : 0 < c)
    (hpos : ∀ x ∈ O, ∀ w, c * ‖w‖ ^ 2 ≤ fderiv ℝ s x (A x w w))
    (hM : ∀ x ∈ O, ∀ w, traceL V (((fderiv ℝ A x).flip w).flip w) ≤ M * ‖w‖ ^ 2)
    (hL : ∀ x ∈ tsupport U, δ ≤ s x ∨ traceL V ((A x).flip (U x) ∘L fderiv ℝ U x) ≤ C * ‖U x‖ ^ 2)
    (hx : s x < δ) : U x = 0 := by
  borelize V
  let μ : Measure V := Measure.addHaar
  have hdU : Continuous (fderiv ℝ U) := hU.continuous_fderiv one_ne_zero
  have hoff : ∀ y ∉ tsupport U, U =ᶠ[𝓝 y] 0 := fun y hy ↦ notMem_tsupport_iff_eventuallyEq.1 hy
  set q : V → ℝ := fun y ↦ ‖U y‖ ^ 2 with hq
  have hqc : Continuous q := by have := hU.continuous; fun_prop
  have hq0 : ∀ y, 0 ≤ q y := fun y ↦ by positivity
  have hqs : ∀ y ∉ tsupport U, q y = 0 := fun y hy ↦ by simp [hq, (hoff y hy).eq_of_nhds]
  -- a bound of the principal part on the support
  obtain ⟨E, hE⟩ : ∃ E, ∀ y ∈ tsupport U, 2 * traceL V ((A y).flip (U y) ∘L fderiv ℝ U y) ≤ E := by
    have h1 : ContinuousOn (fun y ↦ 2 * traceL V ((A y).flip (U y) ∘L fderiv ℝ U y)) (tsupport U) := by
      have h2 : ContinuousOn (fun y ↦ (A y).flip) (tsupport U) :=
        (ContinuousLinearMap.flipₗᵢ ℝ W W V).continuous.comp_continuousOn (hA.continuousOn.mono hsO)
      exact continuousOn_const.mul ((traceL V).continuous.comp_continuousOn
        ((h2.clm_apply hU.continuous.continuousOn).clm_comp hdU.continuousOn))
    obtain ⟨E, hE⟩ := (IsCompact.image_of_continuousOn hc h1).bddAbove
    exact ⟨E, fun y hy ↦ hE ⟨y, hy, rfl⟩⟩
  -- the currents
  have hJs : ∀ l, ∀ y ∉ tsupport U, current A s l U =ᶠ[𝓝 y] 0 := fun l y hy ↦ by
    filter_upwards [hoff y hy] with z h1
    simp [current, h1]
  have hJ1 : ∀ l, ContDiff ℝ 1 (current A s l U) := fun l ↦ contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y ∈ tsupport U
    · have g1 := hA.contDiffAt (hO.mem_nhds (hsO hy))
      have g2 := hs.contDiffAt (hO.mem_nhds (hsO hy))
      have g3 := hU.contDiffAt (x := y)
      exact ((contDiffAt_const.mul g2).exp).smul ((g1.clm_apply g3).clm_apply g3)
    · exact contDiffAt_const.congr_of_eventuallyEq (hJs l y hy)
  have hJ2 : ∀ l, HasCompactSupport (current A s l U) := fun l ↦
    hc.mono' fun y hy ↦ by
      by_contra h
      exact hy (hJs l y h).eq_of_nhds
  -- the weighted integrand
  have hw : ∀ l : ℝ, Continuous fun y ↦ Real.exp (l * (δ - s y)) * q y := fun l ↦ by
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    by_cases hy : y ∈ tsupport U
    · have g2 := (hs.continuousOn).continuousAt (hO.mem_nhds (hsO hy))
      have := hqc.continuousAt (x := y)
      fun_prop
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport U).isOpen_compl.mem_nhds hy] with z hz
      rw [hqs z hz, mul_zero]
  have hwi : ∀ l : ℝ, Integrable (fun y ↦ Real.exp (l * (δ - s y)) * q y) μ := fun l ↦
    (hw l).integrable_of_hasCompactSupport (hc.mono' fun y hy ↦ by
      by_contra h
      exact hy (by simp [hqs y h]))
  -- the energy inequality
  set l₀ : ℝ := (|M| + 2 * |C| + 1) / c with hl₀
  have key : ∀ l, l₀ ≤ l → 0 ≤ l → ∫ y, Real.exp (l * (δ - s y)) * q y ∂μ ≤ |E| * μ.real (tsupport U) := fun l hl hl0 ↦ by
    have hl' : |M| + 2 * |C| + 1 ≤ l * c := (div_le_iff₀ hc0).1 hl
    have hpt : ∀ y, Real.exp (l * δ) * traceL V (fderiv ℝ (current A s l U) y) ≤
        (tsupport U).indicator (fun _ ↦ |E|) y - Real.exp (l * (δ - s y)) * q y := fun y ↦ by
      by_cases hy : y ∈ tsupport U
      · have hyO := hO.mem_nhds (hsO hy)
        rw [indicator_of_mem hy, traceL_fderiv_current ((hA.contDiffAt hyO).differentiableAt one_ne_zero)
          ((hs.contDiffAt hyO).differentiableAt one_ne_zero) (hU.differentiable one_ne_zero y) (hsymm y (hsO hy)),
          ← mul_assoc, ← Real.exp_add, show l * δ + -l * s y = l * (δ - s y) by ring]
        set L := traceL V ((A y).flip (U y) ∘L fderiv ℝ U y)
        have b1 := mul_le_mul_of_nonneg_left (hpos y (hsO hy) (U y)) hl0
        have b2 := (hM y (hsO hy) (U y)).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (hq0 y))
        have b4 : ∀ T, 2 * L ≤ 2 * |C| * q y + T → -l * fderiv ℝ s y (A y (U y) (U y)) + 2 * L
            + traceL V (((fderiv ℝ A y).flip (U y)).flip (U y)) ≤ T - q y := fun T hT ↦ by
          have h1 := mul_le_mul_of_nonneg_right hl' (hq0 y)
          have h2 : q y = ‖U y‖ ^ 2 := rfl
          rw [← h2] at b1 b2
          linarith
        have hCq : 0 ≤ 2 * |C| * q y := mul_nonneg (by positivity) (hq0 y)
        rcases hL y hy with h | h
        · have h1 := b4 |E| ((hE y hy).trans ((le_abs_self E).trans (le_add_of_nonneg_left hCq)))
          have h2 : Real.exp (l * (δ - s y)) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hl0 (by linarith))
          have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (l * (δ - s y))).le
          have h4 := mul_le_mul_of_nonneg_right h2 (abs_nonneg E)
          linarith
        · have h1 := b4 0 (by
            have := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hq0 y))
            linarith)
          have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (l * (δ - s y))).le
          have := abs_nonneg E
          linarith
      · rw [indicator_of_notMem hy, hqs y hy, (hJs l y hy).fderiv_eq]
        simp
    have hJi : Integrable (fun y ↦ traceL V (fderiv ℝ (current A s l U) y)) μ :=
      Continuous.integrable_of_hasCompactSupport ((traceL V).continuous.comp ((hJ1 l).continuous_fderiv one_ne_zero))
        (((hJ2 l).fderiv ℝ).comp_left (map_zero _))
    have hEi : Integrable ((tsupport U).indicator fun _ ↦ |E|) μ :=
      (integrable_indicator_iff (isClosed_tsupport U).measurableSet).2
        (integrableOn_const (IsCompact.measure_lt_top hc).ne)
    have h1 := integral_mono (hJi.const_mul (Real.exp (l * δ))) (hEi.sub (hwi l)) hpt
    simp only [Pi.sub_apply] at h1
    rw [integral_const_mul, integral_traceL_fderiv_eq_zero μ (hJ1 l) (hJ2 l), mul_zero, integral_sub hEi (hwi l),
      integral_indicator (isClosed_tsupport U).measurableSet, setIntegral_const, smul_eq_mul] at h1
    linarith
  -- `λ → ∞`
  by_contra hux
  have hxs : x ∈ tsupport U := subset_tsupport U hux
  have hqx : 0 < q x := by have := norm_pos_iff.2 hux; simp only [hq]; positivity
  set η := min (q x) (δ - s x) / 2 with hη
  have hη0 : 0 < η := by have := lt_min hqx (sub_pos.2 hx); positivity
  have hev : ∀ᶠ y in 𝓝 x, η ≤ q y ∧ η ≤ δ - s y := by
    have g2 : ContinuousAt s x := (hs.continuousOn).continuousAt (hO.mem_nhds (hsO hxs))
    have h1 : η < q x := (half_lt_self (lt_min hqx (sub_pos.2 hx))).trans_le (min_le_left _ _)
    have h2 : η < δ - s x := (half_lt_self (lt_min hqx (sub_pos.2 hx))).trans_le (min_le_right _ _)
    exact ((hqc.continuousAt.eventually_const_lt h1).mono fun _ ↦ le_of_lt).and
      (((continuousAt_const.sub g2).eventually_const_lt h2).mono fun _ ↦ le_of_lt)
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hm : 0 < μ.real (Metric.ball x r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne
  have hlow : ∀ l : ℝ, 0 ≤ l → (l * η + 1) * η * μ.real (Metric.ball x r) ≤ ∫ y, Real.exp (l * (δ - s y)) * q y ∂μ :=
    fun l hl ↦ by
      have h1 : ∫ y in Metric.ball x r, (l * η + 1) * η ∂μ ≤ ∫ y in Metric.ball x r, Real.exp (l * (δ - s y)) * q y ∂μ := by
        refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hwi l).integrableOn measurableSet_ball
          fun y hy ↦ ?_
        have h2 : l * η + 1 ≤ Real.exp (l * (δ - s y)) :=
          (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hB y hy).2 hl))
        exact mul_le_mul h2 (hB y hy).1 hη0.le (Real.exp_pos _).le
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1.trans (setIntegral_le_integral (hwi l) (Eventually.of_forall fun y ↦
        mul_nonneg (Real.exp_pos _).le (hq0 y)))
  set B := |E| * μ.real (tsupport U)
  set m := μ.real (Metric.ball x r)
  have hB0 : 0 ≤ B := by positivity
  have hd : 0 < η * η * m := by positivity
  set l₁ := max l₀ 0 + B / (η * η * m)
  have hl1 : 0 ≤ l₁ := by positivity
  have h1 := (hlow l₁ hl1).trans (key l₁ ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))) hl1)
  have h2 : B ≤ l₁ * (η * η * m) := by
    have : B / (η * η * m) * (η * η * m) = B := div_mul_cancel₀ _ hd.ne'
    have h3 : 0 ≤ max l₀ 0 * (η * η * m) := by positivity
    simp only [l₁, add_mul]; linarith
  have h3 : 0 < η * m := by positivity
  nlinarith

end SymmetricHyperbolic
