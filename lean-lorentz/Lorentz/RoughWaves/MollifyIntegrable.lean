import Lorentz.RoughWaves.Mollify

/-!
# Mollifying a continuous weak solution whose derivative is only integrable

Programme target `T-lor-waves-log-lipschitz`, the analysis. **No label is marked.**

* **`exists_mollified_integrable`**: `u` is continuous on a closed ball, with the weak derivative `D` in `L¹`, and the form `D ∘ S` is weakly closed, `S` continuous. As in `RoughWaves.Mollify`, `U = u * ρ_ε`, and `w` is
  a primitive of `(D ∘ S) * ρ_ε`. For the Lipschitz functions the derivatives are bounded by a constant; here by **one function `P = (1 + sup|S|) |D| * ρ_ε`, whose integral does not depend on `ε`**:
  `|dU(V) - σ dw(V)| ≤ |V| P` for each vector `V`, and `≤ osc_ε(S) |V| P` for the vectors with `σ S V = V`, `σ = ±1`. So no convergence in `L¹` is used.
* `exists_contDiff_eq`: a function of class `C¹` on a ball is, near each point of a smaller closed ball, equal to a function of class `C¹` on the plane.

## SCOPE (disclosed)

* `u` is continuous on the closed ball; this is used for the bound on `|U - u|` only. For `u` Lipschitz and bounds which are uniform, see `RoughWaves.Mollify`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped ContDiff NNReal Convolution

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.RoughWaves

local notation "ℝ²" => ℝ × ℝ

/-- A function of class `C¹` on a ball is equal to one of class `C¹` on the plane, near each point of the closed ball of half the radius. -/
theorem exists_contDiff_eq {f : ℝ² → ℝ} {f' : ℝ² → ℝ² →L[ℝ] ℝ} {p : ℝ²} {r : ℝ} (hr : 0 < r) (hf : ∀ x ∈ Metric.ball p r, HasFDerivAt f (f' x) x)
    (hf' : Continuous f') : ∃ g : ℝ² → ℝ, ContDiff ℝ 1 g ∧ ∀ x ∈ Metric.closedBall p (r / 2), g =ᶠ[𝓝 x] f := by
  let Θ : ContDiffBump p := ⟨3 / 4 * r, 7 / 8 * r, by positivity, by linarith⟩
  have hC : ContDiffOn ℝ 1 f (Metric.ball p r) := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) Metric.isOpen_ball).2 ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.2 (hf'.continuousOn.congr fun x hx ↦ (hf x hx).fderiv)
  refine ⟨fun x ↦ Θ x * f x, contDiff_iff_contDiffAt.2 fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ Metric.ball p r
    · exact Θ.contDiff.contDiffAt.mul (hC.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    · have h1 : x ∉ tsupport Θ := fun h ↦ by
        rw [Θ.tsupport_eq] at h
        have h2 : dist x p ≤ 7 / 8 * r := Metric.mem_closedBall.1 h
        exact hx (Metric.mem_ball.2 (by linarith))
      have h2 : (fun x ↦ Θ x * f x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport Θ).isOpen_compl.mem_nhds h1] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h2
  · have h1 : x ∈ Metric.ball p (3 / 4 * r) := Metric.mem_ball.2 ((Metric.mem_closedBall.1 hx).trans_lt (by linarith))
    filter_upwards [Metric.isOpen_ball.mem_nhds h1] with y hy
    rw [Θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]

/-- **The two mollified functions, for a derivative which is only integrable.** -/
theorem exists_mollified_integrable {u : ℝ² → ℝ} {D : ℝ² → ℝ² →L[ℝ] ℝ} {p : ℝ²} {r : ℝ} (hu : ContinuousOn u (Metric.closedBall p (2 * r)))
    (hD : IsWeakDeriv u D (Metric.ball p (2 * r))) {S : ℝ² → ℝ² →L[ℝ] ℝ²} (hS : ContinuousOn S (Metric.closedBall p (2 * r))) {c : ℝ}
    (hc : ∀ y ∈ Metric.closedBall p (2 * r), ‖S y‖ ≤ c)
    (heq : ∀ ψ, IsTest ψ (Metric.ball p (2 * r)) → ∫ x, (D x (S x (0, 1)) * fderiv ℝ ψ x (1, 0) - D x (S x (1, 0)) * fderiv ℝ ψ x (0, 1)) = 0)
    {ε : ℝ} (hε : 0 < ε) (hεr : ε < r) : ∃ U w P : ℝ² → ℝ, ContDiff ℝ 1 U ∧ ContDiff ℝ 1 w ∧ Continuous P ∧ (∀ x, 0 ≤ P x) ∧ Integrable P ∧
      ∫ x, P x = (1 + c) * ∫ x in Metric.ball p (2 * r), ‖D x‖ ∧ ∀ x ∈ Metric.closedBall p (r / 2),
      (∀ τ, (∀ y ∈ Metric.ball x ε, |u y - u x| ≤ τ) → |U x - u x| ≤ τ) ∧
      (∀ (σ : ℝ) (V : ℝ²), |σ| = 1 → |fderiv ℝ U x V - σ * fderiv ℝ w x V| ≤ ‖V‖ * P x) ∧
      (∀ (σ η : ℝ) (V : ℝ²), |σ| = 1 → σ • S x V = V → (∀ y ∈ Metric.ball x ε, ‖S y - S x‖ ≤ η) → |fderiv ℝ U x V - σ * fderiv ℝ w x V| ≤ η * ‖V‖ * P x) ∧
      ((∀ y ∈ Metric.ball x ε, u y = 0) → U x = 0 ∧ fderiv ℝ w x = 0) := by
  set B := Metric.ball p (2 * r) with hBdef
  have hr : 0 < r := hε.trans hεr
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBm : MeasurableSet B := hBo.measurableSet
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc p (Metric.mem_closedBall_self (by positivity)))
  have hsub : ∀ x ∈ Metric.ball p r, Metric.closedBall x ε ⊆ B := fun x hx ↦
    Metric.closedBall_subset_ball' (by have := Metric.mem_ball.1 hx; linarith)
  -- the bump
  let ρ : ContDiffBump (0 : ℝ²) := ⟨ε / 2, ε, by positivity, by linarith⟩
  set g : ℝ² → ℝ := ρ.normed volume with hg
  have hgs : ContDiff ℝ ∞ g := ρ.contDiff_normed
  have hgc : HasCompactSupport g := ρ.hasCompactSupport_normed
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ ρ.nonneg_normed y
  have hgi : Integrable g := ρ.integrable_normed
  -- the data, on the whole plane
  set v : ℝ² → ℝ := B.indicator u with hv
  have hvi : Integrable v := (integrable_indicator_iff hBm).2
    ((hu.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall)
  have hvy : ∀ y ∈ B, v y = u y := fun y hy ↦ indicator_of_mem hy _
  have hDS : IntegrableOn (fun y ↦ D y ∘L S y) B := by
    refine Integrable.mono' (g := fun y ↦ c * ‖D y‖) (hD.1.norm.const_mul c) ?_ ?_
    · exact isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
        (hD.1.aestronglyMeasurable.prodMk ((hS.mono Metric.ball_subset_closedBall).aestronglyMeasurable hBm))
    · refine (ae_restrict_iff' hBm).2 (Eventually.of_forall fun y hy ↦ ?_)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hc y (Metric.ball_subset_closedBall hy)) (norm_nonneg _)
  set F : ℝ² → ℝ² →L[ℝ] ℝ := B.indicator fun y ↦ D y ∘L S y with hFdef
  have hF : Integrable F := (integrable_indicator_iff hBm).2 hDS
  have hFy : ∀ y ∈ B, F y = D y ∘L S y := fun y hy ↦ indicator_of_mem hy _
  set D₀ : ℝ² → ℝ² →L[ℝ] ℝ := B.indicator D with hD₀
  have hD₀i : Integrable D₀ := (integrable_indicator_iff hBm).2 hD.1
  have hDy : ∀ y ∈ B, D₀ y = D y := fun y hy ↦ indicator_of_mem hy _
  set h : ℝ² → ℝ := fun y ↦ (1 + c) * ‖D₀ y‖ with hh
  have hhi : Integrable h := hD₀i.norm.const_mul _
  -- the derivatives
  have hU := fun x ↦ hasFDerivAt_mollify hgs hgc hvi.locallyIntegrable x
  have hΩ := fun x ↦ hasFDerivAt_mollify hgs hgc hF.locallyIntegrable x
  have hPd := fun x ↦ hasFDerivAt_mollify hgs hgc hhi.locallyIntegrable x
  choose U' hU' hUv using hU
  choose Ω' hΩ' hΩv using hΩ
  choose P' hP' _ using hPd
  set Ω : ℝ² → ℝ² →L[ℝ] ℝ := fun x ↦ ∫ y, g (x - y) • F y with hΩdef
  have hΩc : Continuous Ω := continuous_iff_continuousAt.2 fun x ↦ (hΩ' x).continuousAt
  have hUC : ContDiff ℝ 1 fun x ↦ ∫ y, g (x - y) • v y := by
    have h1 := hgc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hgs.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)) (hvi.locallyIntegrable (μ := volume))
    have h2 : (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) = fun x ↦ ∫ y, g (x - y) • v y := by
      funext x; rw [convolution_eq_swap]; rfl
    rwa [h2] at h1
  obtain ⟨Cg, hCg⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  have hgsub : ∀ x : ℝ², Continuous fun y ↦ g (x - y) := fun x ↦ hgs.continuous.comp (continuous_const.sub continuous_id)
  have hint : ∀ x, Integrable fun y ↦ g (x - y) • F y := fun x ↦
    hF.bdd_smul Cg (hgsub x).aestronglyMeasurable (Eventually.of_forall fun y ↦ hCg _)
  have hintD : ∀ x, Integrable fun y ↦ g (x - y) • D₀ y := fun x ↦
    hD₀i.bdd_smul Cg (hgsub x).aestronglyMeasurable (Eventually.of_forall fun y ↦ hCg _)
  have hinth : ∀ x, Integrable fun y ↦ g (x - y) * h y := fun x ↦
    hhi.bdd_mul (c := Cg) (hgsub x).aestronglyMeasurable (Eventually.of_forall fun y ↦ hCg _)
  have hΩz : ∀ x z, Ω x z = ∫ y, g (x - y) * F y z := fun x z ↦ by
    simp only [hΩdef]
    rw [ContinuousLinearMap.integral_apply (hint x)]
    rfl
  have hg'c : ∀ x v : ℝ², Continuous fun y ↦ fderiv ℝ g (x - y) v := fun x v ↦
    ((hgs.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply continuous_const
  have hg'b : ∀ v : ℝ², ∃ C, ∀ y, ‖fderiv ℝ g y v‖ ≤ C := fun v ↦ by
    obtain ⟨C', h⟩ := (hgs.continuous_fderiv (by simp)).bounded_above_of_compact_support (hgc.fderiv ℝ)
    exact ⟨C' * ‖v‖, fun y ↦ (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h y) (norm_nonneg _))⟩
  have hint' : ∀ x v, Integrable fun y ↦ fderiv ℝ g (x - y) v • F y := fun x v ↦ by
    obtain ⟨C', h⟩ := hg'b v
    exact hF.bdd_smul C' (hg'c x v).aestronglyMeasurable (Eventually.of_forall fun y ↦ h _)
  have hΩ'z : ∀ x v z, Ω' x v z = ∫ y, fderiv ℝ g (x - y) v * F y z := fun x v z ↦ by
    rw [hΩv, ContinuousLinearMap.integral_apply (hint' x v)]
    rfl
  -- `Ω` is closed on the ball
  have hclosed : ∀ x ∈ Metric.ball p r, Ω' x (1, 0) (0, 1) = Ω' x (0, 1) (1, 0) := fun x hx ↦ by
    obtain ⟨ht, hd⟩ := isTest_bump ρ (W := B) (x := x) (hsub x hx)
    have h1 := heq _ ht
    have hi : ∀ v z, Integrable fun y ↦ fderiv ℝ g (x - y) v * F y z := fun v z ↦ (hint' x v).apply_continuousLinearMap z
    rw [hΩ'z, hΩ'z, ← sub_eq_zero, ← integral_sub (hi _ _) (hi _ _), ← neg_eq_zero, ← integral_neg]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)) h1
    by_cases hy : y ∈ B
    · simp only [hd, hFy y hy, ContinuousLinearMap.comp_apply]; simp only [← hg]; ring
    · have h2 := ht.fderiv_eq_zero hy
      have h3 : F y = 0 := indicator_of_notMem hy _
      simp only [h2, h3, zero_apply, mul_zero, sub_self, neg_zero]
  have hsymm : ∀ x ∈ Metric.ball p r, ∀ v z, Ω' x v z = Ω' x z v := fun x hx v z ↦ by
    rw [form_eq (Ω' x) v z, form_eq (Ω' x) z v, hclosed x hx]; ring
  obtain ⟨w₀, hw₀⟩ := (convex_ball p r).exists_forall_hasFDerivAt_of_fderiv_symmetric Metric.isOpen_ball
    (show DifferentiableOn ℝ Ω _ from fun x _ ↦ (hΩ' x).differentiableAt.differentiableWithinAt) fun x hx v z ↦ by rw [(hΩ' x).fderiv]; exact hsymm x hx v z
  obtain ⟨w, hwC, hww⟩ := exists_contDiff_eq hr hw₀ hΩc
  have hconv : (fun x ↦ ∫ y, g (x - y) • h y) = (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) := by
    funext x; rw [convolution_eq_swap]; rfl
  refine ⟨fun x ↦ ∫ y, g (x - y) • v y, w, fun x ↦ ∫ y, g (x - y) • h y, hUC, hwC, continuous_iff_continuousAt.2 fun x ↦ (hP' x).continuousAt,
    fun x ↦ integral_nonneg fun y ↦ mul_nonneg (hg0 _) (by positivity), ?_, ?_, fun x hx ↦ ?_⟩
  · rw [hconv]; exact hgi.integrable_convolution _ hhi
  · rw [hconv, integral_convolution _ hgi hhi, hg, ρ.integral_normed]
    simp only [ContinuousLinearMap.lsmul_apply, one_smul, hh]
    rw [integral_const_mul, ← integral_indicator hBm]
    congr 2
    funext y
    by_cases hy : y ∈ B
    · rw [hDy y hy, indicator_of_mem hy]
    · rw [hD₀, indicator_of_notMem hy, indicator_of_notMem hy, norm_zero]
  have hxr : x ∈ Metric.ball p r := Metric.mem_ball.2 ((Metric.mem_closedBall.1 hx).trans_lt (by linarith))
  obtain ⟨ht, hd⟩ := isTest_bump ρ (W := B) (x := x) (hsub x hxr)
  have hxB : Metric.ball x ε ⊆ B := Metric.ball_subset_closedBall.trans (hsub x hxr)
  have hw' : fderiv ℝ w x = Ω x := by rw [(hww x hx).fderiv_eq, (hw₀ x hxr).fderiv]
  have hgy : ∀ y ∉ Metric.ball x ε, g (x - y) = 0 := fun y hy ↦ by
    by_contra hc
    have h5 : x - y ∈ Function.support (ρ.normed volume) := hc
    rw [ρ.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at h5
    exact hy h5
  have hUz : ∀ z, fderiv ℝ (fun x ↦ ∫ y, g (x - y) • v y) x z = ∫ y, g (x - y) * D₀ y z := fun z ↦ by
    have h1 := hD.2 _ ht z
    rw [(hU' x).fderiv, hUv]
    have h2 : ∫ y, fderiv ℝ g (x - y) z • v y = -∫ y, u y * fderiv ℝ (fun y ↦ ρ.normed volume (x - y)) y z := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ B
      · simp only [hd, hvy y hy, smul_eq_mul]; simp only [← hg]; ring
      · have h3 := ht.fderiv_eq_zero hy
        have h4 : v y = 0 := indicator_of_notMem hy _
        simp only [h3, h4, smul_zero, zero_apply, mul_zero, neg_zero]
    rw [h2, ← h1]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ B
    · simp only [hDy y hy]; rfl
    · have h3 : g (x - y) = 0 := ht.eq_zero hy
      simp only [← hg, h3, zero_mul]
  have hdiff : ∀ (σ : ℝ) (V : ℝ²), fderiv ℝ (fun x ↦ ∫ y, g (x - y) • v y) x V - σ * fderiv ℝ w x V = ∫ y, g (x - y) * (D₀ y V - σ * F y V) := fun σ V ↦ by
    have i1 : Integrable fun y ↦ g (x - y) * D₀ y V := (hintD x).apply_continuousLinearMap V
    have i2 : Integrable fun y ↦ g (x - y) * F y V := (hint x).apply_continuousLinearMap V
    rw [hUz, hw', hΩz, ← integral_const_mul, ← integral_sub i1 (i2.const_mul σ)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only; ring
  -- a mean value with the density `h`
  have hmean : ∀ (q : ℝ² → ℝ) (a : ℝ), (∀ y ∈ Metric.ball x ε, |q y| ≤ a * h y) → |∫ y, g (x - y) * q y| ≤ a * ∫ y, g (x - y) • h y := fun q a hq ↦ by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hinth x).const_mul a) (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hg0 _), Real.norm_eq_abs]
    by_cases hy : y ∈ Metric.ball x ε
    · have := mul_le_mul_of_nonneg_left (hq y hy) (hg0 (x - y))
      calc _ ≤ _ := this
        _ = _ := by rw [smul_eq_mul]; ring
    · rw [hgy y hy]; simp
  refine ⟨fun τ hτ ↦ ?_, fun σ V hσ ↦ ?_, fun σ η V hσ hV hη ↦ ?_, fun h0 ↦ ⟨?_, ?_⟩⟩
  · have h3 : Integrable fun y ↦ g (x - y) := hgi.comp_sub_left x
    have h2 : Integrable fun y ↦ g (x - y) * v y := hvi.bdd_mul (c := Cg) (hgsub x).aestronglyMeasurable (Eventually.of_forall fun y ↦ hCg _)
    have h1 : ∫ y, g (x - y) * (v y - u x) = (∫ y, g (x - y) • v y) - u x := by
      simp only [mul_sub, smul_eq_mul]
      rw [integral_sub h2 (h3.mul_const _), integral_mul_const, integral_sub_left_eq_self (fun y ↦ g y) volume x, hg, ρ.integral_normed, one_mul]
    rw [← h1]
    exact abs_mollify_le ρ (Eventually.of_forall fun y hy ↦ by rw [hvy y (hxB hy)]; exact hτ y hy)
  · rw [hdiff]
    refine hmean _ _ fun y hy ↦ ?_
    have hyB := hxB hy
    rw [hDy y hyB, hFy y hyB, ContinuousLinearMap.comp_apply, hh]
    simp only [hDy y hyB]
    have e1 : |D y V| ≤ ‖D y‖ * ‖V‖ := (D y).le_opNorm V
    have e2 : |D y (S y V)| ≤ ‖D y‖ * (c * ‖V‖) := ((D y).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((S y).le_opNorm V).trans (mul_le_mul_of_nonneg_right (hc y (Metric.ball_subset_closedBall hyB)) (norm_nonneg _))) (norm_nonneg _))
    have e3 : |D y V - σ * D y (S y V)| ≤ |D y V| + |D y (S y V)| := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, hσ, one_mul]
    calc _ ≤ _ := e3.trans (add_le_add e1 e2)
      _ = _ := by ring
  · rw [hdiff]
    refine hmean _ _ fun y hy ↦ ?_
    have hyB := hxB hy
    have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη y hy)
    rw [hDy y hyB, hFy y hyB, ContinuousLinearMap.comp_apply, hh]
    simp only [hDy y hyB]
    have e1 : D y V - σ * D y (S y V) = D y (V - σ • S y V) := by simp only [map_sub, map_smul, smul_eq_mul]
    have e2 : V - σ • S y V = -(σ • (S y - S x) V) := by
      rw [sub_apply, smul_sub, hV]; abel
    have e3 : ‖V - σ • S y V‖ ≤ η * ‖V‖ := by
      rw [e2, norm_neg, norm_smul, Real.norm_eq_abs, hσ, one_mul]
      exact ((S y - S x).le_opNorm V).trans (mul_le_mul_of_nonneg_right (hη y hy) (norm_nonneg _))
    rw [e1]
    refine ((D y).le_opNorm _).trans ((mul_le_mul_of_nonneg_left e3 (norm_nonneg _)).trans ?_)
    have : 0 ≤ η * ‖V‖ * (c * ‖D y‖) := by positivity
    linarith
  · have h1 : ∀ y, g (x - y) • v y = 0 := fun y ↦ by
      by_cases hy : y ∈ Metric.ball x ε
      · rw [hvy y (hxB hy), h0 y hy, smul_zero]
      · rw [hgy y hy, zero_smul]
    simp only [h1, integral_zero]
  · have hz : IsWeakDeriv u 0 (Metric.ball x ε) := by
      refine ⟨integrableOn_zero, fun ψ hψ z ↦ ?_⟩
      have h1 : ∀ y, u y * fderiv ℝ ψ y z = 0 := fun y ↦ by
        by_cases hy : y ∈ Metric.ball x ε
        · rw [h0 y hy, zero_mul]
        · rw [hψ.fderiv_eq_zero hy, zero_apply, mul_zero]
      simp only [h1, Pi.zero_apply, zero_apply, mul_zero, integral_zero, neg_zero]
    have h1 := (hD.mono hxB).ae_eq hz Metric.isOpen_ball
    rw [hw']
    refine ContinuousLinearMap.ext fun z ↦ ?_
    rw [hΩz]
    refine integral_eq_zero_of_ae (h1.mono fun y h2 ↦ ?_)
    by_cases hy : y ∈ Metric.ball x ε
    · simp only [hFy y (hxB hy), ContinuousLinearMap.comp_apply, h2 hy, Pi.zero_apply, zero_apply, mul_zero]
    · simp only [hgy y hy, zero_mul, Pi.zero_apply]

end Lorentz.RoughWaves
