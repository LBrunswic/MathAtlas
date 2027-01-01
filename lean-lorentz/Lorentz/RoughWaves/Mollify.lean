import Lorentz.RoughWaves.WeakWave
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Mollifying a Lipschitz weak solution

Programme target `T-lor-waves-lipschitz`, the analysis. **No label is marked.**

* `LipschitzWith.isWeakDeriv`, `IsWeakDeriv.ae_eq`, `IsWeakDeriv.ae_eq_fderiv`: the derivative of a Lipschitz function is its weak derivative, and the weak derivative is unique.
* **`exists_mollified`**: `u` is Lipschitz with the weak derivative `D`, and the form `D ∘ S` is weakly closed, `S` continuous. Let `U = u * ρ_ε`, and let `w` be a primitive of the mollified form
  `(D ∘ S) * ρ_ε`, which is closed (`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`, Poincaré's lemma). Then `|U - u| ≤ K ε`, and for the vectors with `σ S_x V = V`, `σ = ±1`,
  `|dU_x(V) - σ dw_x(V)| ≤ K sup_{|y - x| < ε} |S_y - S_x| |V|`: the integral of `D_y (V - σ S_y V) ρ_ε(x - y)`. This is the only place where « Lipschitz » is used, and it cannot be replaced by `W^{1,1}`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped ContDiff NNReal Convolution

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.RoughWaves

local notation "ℝ²" => ℝ × ℝ

variable {u : ℝ² → ℝ} {D : ℝ² → ℝ² →L[ℝ] ℝ} {W : Set ℝ²} {K : ℝ≥0}

/-! ### The weak derivative of a Lipschitz function -/

/-- A Lipschitz function has its derivative as a weak derivative. -/
theorem _root_.LipschitzWith.isWeakDeriv (hu : LipschitzWith K u) (hW : volume W ≠ ⊤) : IsWeakDeriv u (fderiv ℝ u) W := by
  refine ⟨?_, fun ψ hψ v ↦ ?_⟩
  · refine Measure.integrableOn_of_bounded (M := K) hW (measurable_fderiv ℝ u).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ norm_fderiv_le_of_lipschitz ℝ hu)
  · obtain ⟨L, hL⟩ := (hψ.contDiff.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)).lipschitzWith_of_hasCompactSupport hψ.compact one_ne_zero
    have h1 := hu.integral_lineDeriv_mul_eq (μ := volume) hL hψ.compact v
    have h2 : ∀ᵐ x, lineDeriv ℝ u x v = fderiv ℝ u x v := hu.ae_differentiableAt.mono fun x hx ↦ hx.lineDeriv_eq_fderiv
    have h3 : ∀ x, lineDeriv ℝ ψ x (-v) * u x = -(u x * fderiv ℝ ψ x v) := fun x ↦ by
      rw [((hψ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, map_neg]; ring
    rw [← integral_neg, ← integral_congr_ae (Eventually.of_forall h3), ← h1]
    exact integral_congr_ae (h2.mono fun x hx ↦ by simp only [hx, mul_comm])

/-- **Uniqueness of the weak derivative**, almost everywhere on an open set. -/
theorem IsWeakDeriv.ae_eq {D₁ : ℝ² → ℝ² →L[ℝ] ℝ} (h : IsWeakDeriv u D W) (h1 : IsWeakDeriv u D₁ W) (hW : IsOpen W) : ∀ᵐ x, x ∈ W → D x = D₁ x := by
  have key : ∀ v : ℝ², ∀ᵐ x, x ∈ W → (D x - D₁ x) v = 0 := fun v ↦ by
    have hi : ∀ {D'}, IntegrableOn D' W → IntegrableOn (fun x ↦ (D' x : ℝ² →L[ℝ] ℝ) v) W := fun h ↦ h.apply_continuousLinearMap v
    refine hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero (show IntegrableOn (fun x ↦ (D x - D₁ x) v) W volume from
      (h.1.sub h1.1).apply_continuousLinearMap v).locallyIntegrableOn fun ψ h2 h3 h4 ↦ ?_
    have hψ : IsTest ψ W := ⟨h2, h3, h4⟩
    have hint : ∀ {D' : ℝ² → ℝ² →L[ℝ] ℝ}, IntegrableOn D' W → Integrable fun x ↦ ψ x * D' x v := fun {D'} hD ↦ by
      have h5 : IntegrableOn (fun x ↦ ψ x * D' x v) W := by
        obtain ⟨C, hC⟩ := h2.continuous.bounded_above_of_compact_support h3
        exact Integrable.bdd_mul (c := C) (hi hD) h2.continuous.aestronglyMeasurable (Eventually.of_forall hC)
      exact (integrableOn_iff_integrable_of_support_subset fun x hx ↦ by
        by_contra hc; exact hx (by simp only [hψ.eq_zero hc, zero_mul])).1 h5
    have h6 := h.2 ψ hψ v
    rw [← h1.2 ψ hψ v] at h6
    simp only [smul_eq_mul, sub_apply, mul_sub]
    rw [integral_sub (hint h.1) (hint h1.1), h6, sub_self]
  filter_upwards [key (1, 0), key (0, 1)] with x h2 h3 hx
  rw [← sub_eq_zero]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [eq_smul_add v, map_add, map_smul, map_smul, h2 hx, h3 hx]
  simp

/-- For a Lipschitz function it is the derivative. -/
theorem IsWeakDeriv.ae_eq_fderiv (h : IsWeakDeriv u D W) (hW : IsOpen W) (hW' : volume W ≠ ⊤) (hu : LipschitzWith K u) :
    ∀ᵐ x, x ∈ W → D x = fderiv ℝ u x := h.ae_eq (hu.isWeakDeriv hW') hW

/-! ### Mollification -/

section Mollify

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The derivative of a mollified function. -/
theorem hasFDerivAt_mollify {ρ : ℝ² → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) {F : ℝ² → X} (hF : LocallyIntegrable F volume) (x : ℝ²) :
    ∃ A : ℝ² →L[ℝ] X, HasFDerivAt (fun x ↦ ∫ y, ρ (x - y) • F y) A x ∧ ∀ v, A v = ∫ y, fderiv ℝ ρ (x - y) v • F y := by
  have h1 := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hρ.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)) hF x
  have h2 : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) = fun x ↦ ∫ y, ρ (x - y) • F y := by
    funext x; rw [convolution_eq_swap]; rfl
  rw [h2] at h1
  refine ⟨_, h1, fun v ↦ ?_⟩
  have h3 : ConvolutionExistsAt (fderiv ℝ ρ) F x ((ContinuousLinearMap.lsmul ℝ ℝ).precompL ℝ²) volume :=
    (hc.fderiv ℝ).convolutionExists_left _ (hρ.continuous_fderiv (by simp)) hF x
  rw [convolution_eq_swap, ContinuousLinearMap.integral_apply h3.integrable_swap]
  rfl

end Mollify

/-- A normalised bump function seen from `x` is a test function. -/
theorem isTest_bump (ρ : ContDiffBump (0 : ℝ²)) {x : ℝ²} (hx : Metric.closedBall x ρ.rOut ⊆ W) :
    IsTest (fun y ↦ ρ.normed volume (x - y)) W ∧ ∀ y v, fderiv ℝ (fun y ↦ ρ.normed volume (x - y)) y v = -fderiv ℝ (ρ.normed volume) (x - y) v := by
  refine ⟨⟨ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id), ?_, ?_⟩, fun y v ↦ ?_⟩
  · exact ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  · refine (closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall).trans hx
    have h1 : x - y ∈ Function.support (ρ.normed volume) := hy
    rw [ρ.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at h1
    exact Metric.mem_closedBall.2 h1.le
  · have h1 : HasFDerivAt (ρ.normed volume) (fderiv ℝ (ρ.normed volume) (x - y)) (x - y) :=
      ((ρ.contDiff_normed (n := 1)).differentiable (by simp) _).hasFDerivAt
    have h2 := h1.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
    have h3 : fderiv ℝ (fun y ↦ ρ.normed volume (x - y)) y = _ := h2.fderiv
    rw [h3]
    simp

/-- A mean value is bounded by a bound on the ball. -/
theorem abs_mollify_le (ρ : ContDiffBump (0 : ℝ²)) {x : ℝ²} {F : ℝ² → ℝ} {M : ℝ} (hF : ∀ᵐ y, y ∈ Metric.ball x ρ.rOut → |F y| ≤ M) :
    |∫ y, ρ.normed volume (x - y) * F y| ≤ M := by
  have h1 : Integrable fun y ↦ ρ.normed volume (x - y) := (ρ.integrable_normed (μ := volume)).comp_sub_left x
  have h2 : ∫ y, ρ.normed volume (x - y) * M = M := by
    rw [integral_mul_const, integral_sub_left_eq_self (fun y ↦ ρ.normed volume y) volume x, ρ.integral_normed, one_mul]
  rw [← h2, ← Real.norm_eq_abs, h2]
  refine (norm_integral_le_of_norm_le (h1.mul_const M) ?_).trans_eq h2
  filter_upwards [hF] with y hy
  rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed _)]
  by_cases h3 : y ∈ Metric.ball x ρ.rOut
  · exact mul_le_mul_of_nonneg_left (hy h3) (ρ.nonneg_normed _)
  · have h4 : ρ.normed volume (x - y) = 0 := by
      by_contra hc
      have h5 : x - y ∈ Function.support (ρ.normed volume) := hc
      rw [ρ.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at h5
      exact h3 h5
    simp [h4]

/-- **The two mollified functions.** Let `u` be Lipschitz with the weak derivative `D`, and let `D ∘ S` be weakly closed: then on a ball there are `U`, close to `u`, and `w`,
with `dU(V) = σ dw(V)` up to the oscillation of `S`, for the vectors `V = σ S V`, `σ = ±1`; both have derivative zero where `u` is zero near. -/
theorem exists_mollified {p : ℝ²} {r : ℝ} (hu : LipschitzWith K u) (hD : IsWeakDeriv u D (Metric.ball p (2 * r)))
    {S : ℝ² → ℝ² →L[ℝ] ℝ²} (hS : ContinuousOn S (Metric.closedBall p (2 * r)))
    (heq : ∀ ψ, IsTest ψ (Metric.ball p (2 * r)) → ∫ x, (D x (S x (0, 1)) * fderiv ℝ ψ x (1, 0) - D x (S x (1, 0)) * fderiv ℝ ψ x (0, 1)) = 0)
    {ε : ℝ} (hε : 0 < ε) (hεr : ε < r) : ∃ (U w : ℝ² → ℝ) (U' w' : ℝ² → ℝ² →L[ℝ] ℝ), ∀ x ∈ Metric.ball p r,
      HasFDerivAt U (U' x) x ∧ HasFDerivAt w (w' x) x ∧ |U x - u x| ≤ K * ε ∧
      (∀ (σ η : ℝ) (V : ℝ²), |σ| = 1 → σ • S x V = V → (∀ y ∈ Metric.ball x ε, ‖S y - S x‖ ≤ η) → |U' x V - σ * w' x V| ≤ K * (η * ‖V‖)) ∧
      ((∀ y ∈ Metric.ball x ε, u y = 0) → U x = 0 ∧ U' x = 0 ∧ w' x = 0) := by
  set B := Metric.ball p (2 * r) with hBdef
  have hr : 0 < r := hε.trans hεr
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBv : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hBm : MeasurableSet B := hBo.measurableSet
  have hsub : ∀ x ∈ Metric.ball p r, Metric.closedBall x ε ⊆ B := fun x hx ↦
    Metric.closedBall_subset_ball' (by have := Metric.mem_ball.1 hx; linarith)
  have hae := hD.ae_eq_fderiv hBo hBv hu
  have hbound : ∀ᵐ y, y ∈ B → ‖D y‖ ≤ K := hae.mono fun y hy hyB ↦ by rw [hy hyB]; exact norm_fderiv_le_of_lipschitz ℝ hu
  -- the bump
  let ρ : ContDiffBump (0 : ℝ²) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hρO : ρ.rOut = ε := rfl
  set g : ℝ² → ℝ := ρ.normed volume with hg
  have hgs : ContDiff ℝ ∞ g := ρ.contDiff_normed
  have hgc : HasCompactSupport g := ρ.hasCompactSupport_normed
  -- the two forms, on the whole plane
  obtain ⟨C, hC⟩ := (isCompact_closedBall p (2 * r)).exists_bound_of_continuousOn hS
  have hDS : IntegrableOn (fun y ↦ D y ∘L S y) B := by
    refine Integrable.mono' (g := fun y ↦ C * ‖D y‖) (hD.1.norm.const_mul C) ?_ ?_
    · exact isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
        (hD.1.aestronglyMeasurable.prodMk ((hS.mono Metric.ball_subset_closedBall).aestronglyMeasurable hBm))
    · refine (ae_restrict_iff' hBm).2 (Eventually.of_forall fun y hy ↦ ?_)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hC y (Metric.ball_subset_closedBall hy)) (norm_nonneg _)
  set F : ℝ² → ℝ² →L[ℝ] ℝ := B.indicator fun y ↦ D y ∘L S y with hFdef
  have hF : Integrable F := (integrable_indicator_iff hBm).2 hDS
  have hFy : ∀ y ∈ B, F y = D y ∘L S y := fun y hy ↦ indicator_of_mem hy _
  -- the derivatives
  have hU := fun x ↦ hasFDerivAt_mollify hgs hgc hu.continuous.locallyIntegrable x
  have hΩ := fun x ↦ hasFDerivAt_mollify hgs hgc hF.locallyIntegrable x
  choose U' hU' hUv using hU
  choose Ω' hΩ' hΩv using hΩ
  set Ω : ℝ² → ℝ² →L[ℝ] ℝ := fun x ↦ ∫ y, g (x - y) • F y with hΩdef
  obtain ⟨Cg, hCg⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  have hgsub : ∀ x : ℝ², Continuous fun y ↦ g (x - y) := fun x ↦ hgs.continuous.comp (continuous_const.sub continuous_id)
  have hint : ∀ x, Integrable fun y ↦ g (x - y) • F y := fun x ↦
    hF.bdd_smul Cg (hgsub x).aestronglyMeasurable (Eventually.of_forall fun y ↦ hCg _)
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
  obtain ⟨w, hw⟩ := (convex_ball p r).exists_forall_hasFDerivAt_of_fderiv_symmetric Metric.isOpen_ball
    (show DifferentiableOn ℝ Ω _ from fun x _ ↦ (hΩ' x).differentiableAt.differentiableWithinAt) fun x hx v z ↦ by rw [(hΩ' x).fderiv]; exact hsymm x hx v z
  refine ⟨fun x ↦ ∫ y, g (x - y) • u y, w, U', Ω, fun x hx ↦ ?_⟩
  obtain ⟨ht, hd⟩ := isTest_bump ρ (W := B) (x := x) (hsub x hx)
  have hxB : Metric.ball x ε ⊆ B := Metric.ball_subset_closedBall.trans (hsub x hx)
  have hUz : ∀ v, U' x v = ∫ y, g (x - y) * D y v := fun v ↦ by
    have h1 := hD.2 _ ht v
    rw [hUv, h1, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [hd, smul_eq_mul]; ring
  have hΩD : ∀ z, Ω x z = ∫ y, g (x - y) * D y (S y z) := fun z ↦ by
    rw [hΩz]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ B
    · simp only [hFy y hy, ContinuousLinearMap.comp_apply]
    · have h2 : g (x - y) = 0 := ht.eq_zero hy
      simp only [h2, zero_mul]
  have hDi : ∀ v, Integrable fun y ↦ g (x - y) * D y v := fun v ↦ by
    have h1 : Integrable fun y ↦ g (x - y) * (B.indicator D y) v :=
      (((integrable_indicator_iff hBm).2 hD.1).apply_continuousLinearMap v).bdd_mul (c := Cg) (hgsub x).aestronglyMeasurable (Eventually.of_forall fun y ↦ hCg _)
    refine h1.congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ B
    · simp only [indicator_of_mem hy]
    · have h2 : g (x - y) = 0 := ht.eq_zero hy
      simp only [h2, zero_mul]
  refine ⟨hU' x, hw x hx, ?_, fun σ η V hσ hV hη ↦ ?_, fun h0 ↦ ?_⟩
  · have h1 : ∫ y, g (x - y) * (u y - u x) = (∫ y, g (x - y) • u y) - u x := by
      have h2 : Integrable fun y ↦ g (x - y) * u y :=
        ((hgsub x).mul hu.continuous).integrable_of_hasCompactSupport (ht.compact.mul_right)
      have h3 : Integrable fun y ↦ g (x - y) := (hgsub x).integrable_of_hasCompactSupport ht.compact
      simp only [mul_sub, smul_eq_mul]
      rw [integral_sub h2 (h3.mul_const _), integral_mul_const, integral_sub_left_eq_self (fun y ↦ g y) volume x, hg, ρ.integral_normed, one_mul]
    rw [← h1]
    refine abs_mollify_le ρ (Eventually.of_forall fun y hy ↦ ?_)
    have h2 := hu.dist_le_mul y x
    rw [Real.dist_eq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hy).le K.2)
  · have h1 : U' x V - σ * Ω x V = ∫ y, g (x - y) * D y (V - σ • S y V) := by
      have h2 : Integrable fun y ↦ g (x - y) * D y (S y V) := by
        refine ((hint x).apply_continuousLinearMap V).congr (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ B
        · simp only [hFy y hy, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
        · have h2 : g (x - y) = 0 := ht.eq_zero hy
          simp only [h2, zero_mul, zero_smul, zero_apply]
      rw [hUz, hΩD, ← integral_const_mul, ← integral_sub (hDi V) (h2.const_mul σ)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [map_sub, map_smul, smul_eq_mul]; ring
    rw [h1]
    refine abs_mollify_le ρ (hbound.mono fun y hy hyb ↦ ?_)
    refine ((D y).le_opNorm _).trans (mul_le_mul (hy (hxB hyb)) ?_ (norm_nonneg _) K.2)
    have h3 : V - σ • S y V = -(σ • (S y - S x) V) := by
      rw [sub_apply, smul_sub, hV]; abel
    rw [h3, norm_neg, norm_smul, Real.norm_eq_abs, hσ, one_mul]
    exact ((S y - S x).le_opNorm V).trans (mul_le_mul_of_nonneg_right (hη y hyb) (norm_nonneg _))
  · have h1 : ∀ᵐ y, y ∈ Metric.ball x ε → D y = 0 := hae.mono fun y hy hyb ↦ by
      rw [hy (hxB hyb)]
      have h2 : u =ᶠ[𝓝 y] fun _ ↦ 0 := by filter_upwards [Metric.isOpen_ball.mem_nhds hyb] with z hz using h0 z hz
      rw [h2.fderiv_eq, fderiv_fun_const]; rfl
    refine ⟨?_, ContinuousLinearMap.ext fun v ↦ ?_, ContinuousLinearMap.ext fun v ↦ ?_⟩
    · refine abs_nonpos_iff.1 (abs_mollify_le ρ (F := u) (Eventually.of_forall fun y hy ↦ ?_))
      rw [h0 y hy, abs_zero]
    · rw [hUz]
      refine abs_nonpos_iff.1 (abs_mollify_le ρ (F := fun y ↦ D y v) (h1.mono fun y h2 hy ↦ ?_))
      rw [h2 hy]; simp
    · rw [hΩD]
      refine abs_nonpos_iff.1 (abs_mollify_le ρ (F := fun y ↦ D y (S y v)) (h1.mono fun y h2 hy ↦ ?_))
      rw [h2 hy]; simp

end Lorentz.RoughWaves
