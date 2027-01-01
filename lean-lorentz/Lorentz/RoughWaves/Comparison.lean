import Lorentz.RoughWaves.Lipschitz
import Lorentz.Dominating.LinearWave

/-!
# For a metric of class `C¹` the weak equation is `□_g u = 0`

Programme targets `T-lor-waves-lipschitz` and `T-lor-waves-below-osgood`: the definition of `WeakWave` is the right one. **No label is marked.**

* `div_flux`: `∂_i (√|g| g^{ij} ∂_j u) = √|g| □_g u` at a point, for `g` of class `C¹` and `u` of class `C²`; `□_g u = g^{ij} (∂_i ∂_j u - Γ^k_{ij} ∂_k u)`.
* `weakWaveAt_contDiff_two_iff`: near a point of the plane, the weak equation for `u` of class `C²` is `□_g u = 0` at each point near it.
* **`weakWaveEquation_eq_linearWaveEquation`**: on a surface of class `C²`, for a metric of class `C¹`, `weakWaveEquation g (.contDiff 2)` and `Lorentz.linearWaveEquation g 0 0 0 2` have the same solutions on
  each open set.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.RoughWaves

local notation "ℝ²" => ℝ × ℝ

/-! ### The trace, and the divergence form of `□_g` -/

/-- `det b · b^{ij} T_{ij} = c T₁₁ - b T₁₂ - b T₂₁ + a T₂₂`. -/
theorem formDet_mul_formTrace {B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} (hB : IsLorentzForm B) (T : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) :
    formDet B * formTrace B T = B (0, 1) (0, 1) * T (1, 0) (1, 0) - B (1, 0) (0, 1) * (T (1, 0) (0, 1) + T (0, 1) (1, 0)) + B (1, 0) (1, 0) * T (0, 1) (0, 1) := by
  have hs := hB.symm (0, 1) (1, 0)
  have h1 := fun v w ↦ raise_spec hB.isInvertible T v w
  have h2 : formTrace B T = (raise B T (1, 0)).1 + (raise B T (0, 1)).2 := by
    rw [formTrace, LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.finTwoProd ℝ), Matrix.trace_fin_two]
    simp [LinearMap.toMatrix_apply]
  have e11 := h1 (1, 0) (1, 0)
  have e12 := h1 (1, 0) (0, 1)
  have e21 := h1 (0, 1) (1, 0)
  have e22 := h1 (0, 1) (0, 1)
  rw [form_eq B] at e11 e12 e21 e22
  simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add, hs] at e11 e12 e21 e22
  rw [h2, formDet, hs, ← e11, ← e12, ← e21, ← e22]
  ring

/-- `□_G u = G^{ij} (∂_i ∂_j u - Γ^k_{ij} ∂_k u)` in the plane, for the metric with the coefficients `G`. -/
def waveOp (G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  formTrace (G x) (fderiv ℝ (fderiv ℝ u) x - (compL ℝ ℝ² ℝ² ℝ (fderiv ℝ u x)) ∘L christoffel G x)

/-- The first component of `√|g| g^{ij} ∂_j u`. -/
def flux₁ (G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ := fderiv ℝ u x (star (G x) (0, 1))
/-- The second component. -/
def flux₂ (G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ := -fderiv ℝ u x (star (G x) (1, 0))

variable {G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} {u : ℝ² → ℝ} {x p : ℝ²}

theorem contDiffAt_star (hG : ContDiffAt ℝ 1 G x) (hL : IsLorentzForm (G x)) (z : ℝ²) : ContDiffAt ℝ 1 (fun x ↦ star (G x) z) x := by
  have h : ∀ v w : ℝ², ContDiffAt ℝ 1 (fun x ↦ G x v w) x := fun v w ↦ (hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have h1 : ContDiffAt ℝ 1 (fun x ↦ formDet (G x)) x := ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
  have h2 : ContDiffAt ℝ 1 (fun x ↦ (√|formDet (G x)|)⁻¹) x := by
    refine ContDiffAt.inv (ContDiffAt.sqrt (h1.abs (formDet_neg hL).ne) (abs_pos.2 (formDet_neg hL).ne).ne') (sqrt_formDet_pos hL).ne'
  simp only [star_apply]
  exact (h2.mul (h _ _)).neg.prodMk (h2.mul (h _ _))

theorem contDiffAt_flux (hG : ContDiffAt ℝ 1 G x) (hL : IsLorentzForm (G x)) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (flux₁ G u) x ∧ ContDiffAt ℝ 1 (flux₂ G u) x := by
  have h := hu.fderiv_right (m := 1) (by norm_num)
  exact ⟨h.clm_apply (contDiffAt_star hG hL _), (h.clm_apply (contDiffAt_star hG hL _)).neg⟩

/-- **The divergence form**: `∂_i (√|g| g^{ij} ∂_j u) = √|g| □_g u`, for a metric of class `C¹` and `u` of class `C²`. -/
theorem div_flux (hG : ContDiffAt ℝ 1 G x) (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (G y)) (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (flux₁ G u) x (1, 0) + fderiv ℝ (flux₂ G u) x (0, 1) = √|formDet (G x)| * waveOp G u x := by
  have hLx := hL.self_of_nhds
  have hGd : DifferentiableAt ℝ G x := hG.differentiableAt one_ne_zero
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) x := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsym : ∀ z v w : ℝ², fderiv ℝ G x z v w = fderiv ℝ G x z w v := fderiv_symm hGd (hL.mono fun y hy ↦ hy.symm)
  have hs0 := (sqrt_formDet_pos hLx).ne'
  -- the derivatives of the components
  have dG : ∀ v w : ℝ², HasFDerivAt (fun y ↦ G y v w) (fderiv ℝ (fun y ↦ G y v w) x) x := fun v w ↦
    ((hGd.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)).hasFDerivAt
  have dGv : ∀ z v w : ℝ², fderiv ℝ (fun y ↦ G y v w) x z = fderiv ℝ G x z v w := fun z v w ↦ (fderiv_apply_apply hGd z v w).symm
  have dU : ∀ v : ℝ², HasFDerivAt (fun y ↦ fderiv ℝ u y v) (fderiv ℝ (fun y ↦ fderiv ℝ u y v) x) x := fun v ↦
    (hdu.clm_apply (differentiableAt_const v)).hasFDerivAt
  have dUv : ∀ z v : ℝ², fderiv ℝ (fun y ↦ fderiv ℝ u y v) x z = fderiv ℝ (fderiv ℝ u) x z v := fun z v ↦ by
    rw [fderiv_clm_apply hdu (differentiableAt_const _)]; simp
  obtain ⟨hF1, hF2⟩ := contDiffAt_flux hG hLx hu
  have dF1 := (hF1.differentiableAt one_ne_zero).hasFDerivAt
  have dF2 := (hF2.differentiableAt one_ne_zero).hasFDerivAt
  set r : ℝ² → ℝ := fun y ↦ √|formDet (G y)| with hr
  have hdet : ContDiffAt ℝ 1 (fun y ↦ formDet (G y)) x := by
    have h : ∀ v w : ℝ², ContDiffAt ℝ 1 (fun x ↦ G x v w) x := fun v w ↦ (hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const
    exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
  have dr : HasFDerivAt r (fderiv ℝ r x) x :=
    ((ContDiffAt.sqrt (hdet.abs (formDet_neg hLx).ne) (abs_pos.2 (formDet_neg hLx).ne).ne').differentiableAt one_ne_zero).hasFDerivAt
  -- the three identities near `x`
  have i1 : (fun y ↦ flux₁ G u y * r y) =ᶠ[𝓝 x] fun y ↦ -(G y (0, 1) (0, 1) * fderiv ℝ u y (1, 0)) + G y (0, 1) (1, 0) * fderiv ℝ u y (0, 1) := by
    filter_upwards [hL] with y hy
    have h0 := (sqrt_formDet_pos hy).ne'
    have e : ∀ α : ℝ² →L[ℝ] ℝ, ∀ z : ℝ², α z = z.1 * α (1, 0) + z.2 * α (0, 1) := fun α z ↦ by
      conv_lhs => rw [eq_smul_add z, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [flux₁, hr]
    rw [e _ (star _ _), star_apply]
    field_simp
  have i2 : (fun y ↦ flux₂ G u y * r y) =ᶠ[𝓝 x] fun y ↦ G y (1, 0) (0, 1) * fderiv ℝ u y (1, 0) - G y (1, 0) (1, 0) * fderiv ℝ u y (0, 1) := by
    filter_upwards [hL] with y hy
    have h0 := (sqrt_formDet_pos hy).ne'
    have e : ∀ α : ℝ² →L[ℝ] ℝ, ∀ z : ℝ², α z = z.1 * α (1, 0) + z.2 * α (0, 1) := fun α z ↦ by
      conv_lhs => rw [eq_smul_add z, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [flux₂, hr]
    rw [e _ (star _ _), star_apply]
    field_simp
    ring
  have i3 : (fun y ↦ r y * r y) =ᶠ[𝓝 x] fun y ↦ -(G y (1, 0) (1, 0) * G y (0, 1) (0, 1) - G y (1, 0) (0, 1) * G y (0, 1) (1, 0)) := by
    filter_upwards [hL] with y hy using sq_sqrt_formDet hy
  have j1 := ((dF1.mul dr).congr_of_eventuallyEq i1.symm).unique
    (((dG (0, 1) (0, 1)).mul (dU (1, 0))).neg.add ((dG (0, 1) (1, 0)).mul (dU (0, 1))))
  have j2 := ((dF2.mul dr).congr_of_eventuallyEq i2.symm).unique
    (((dG (1, 0) (0, 1)).mul (dU (1, 0))).sub ((dG (1, 0) (1, 0)).mul (dU (0, 1))))
  have j3 := ((dr.mul dr).congr_of_eventuallyEq i3.symm).unique
    ((((dG (1, 0) (1, 0)).mul (dG (0, 1) (0, 1))).sub ((dG (1, 0) (0, 1)).mul (dG (0, 1) (1, 0)))).neg)
  have k1 := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (1, 0)) j1
  have k2 := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (0, 1)) j2
  have k3 := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (1, 0)) j3
  have k4 := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (0, 1)) j3
  have v1 := i1.self_of_nhds
  have v2 := i2.self_of_nhds
  have v3 := i3.self_of_nhds
  -- the vector `n` with `G(n, ·) = du`
  obtain ⟨n, hn⟩ := hLx.isInvertible.bijective.2 (fderiv ℝ u x)
  have hK : ∀ v w : ℝ², fderiv ℝ u x (christoffel G x v w) = 1 / 2 * (fderiv ℝ G x v w n + fderiv ℝ G x w v n - fderiv ℝ G x n v w) := fun v w ↦ by
    rw [← hn, hLx.symm, christoffel_koszul hLx.isInvertible]
  have hT := formDet_mul_formTrace hLx (fderiv ℝ (fderiv ℝ u) x - (compL ℝ ℝ² ℝ² ℝ (fderiv ℝ u x)) ∘L christoffel G x)
  have hT' : ∀ v w : ℝ², (fderiv ℝ (fderiv ℝ u) x - (compL ℝ ℝ² ℝ² ℝ (fderiv ℝ u x)) ∘L christoffel G x) v w =
      fderiv ℝ (fderiv ℝ u) x v w - 1 / 2 * (fderiv ℝ G x v w n + fderiv ℝ G x w v n - fderiv ℝ G x n v w) := fun v w ↦ by rw [← hK]; rfl
  have l1 : ∀ v w : ℝ², fderiv ℝ G x v w n = n.1 * fderiv ℝ G x v w (1, 0) + n.2 * fderiv ℝ G x v w (0, 1) := fun v w ↦ by
    conv_lhs => rw [eq_smul_add n, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have l2 : ∀ v w : ℝ², fderiv ℝ G x n v w = n.1 * fderiv ℝ G x (1, 0) v w + n.2 * fderiv ℝ G x (0, 1) v w := fun v w ↦ by
    conv_lhs => rw [eq_smul_add n, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have l3 : ∀ w : ℝ², fderiv ℝ u x w = n.1 * G x (1, 0) w + n.2 * G x (0, 1) w := fun w ↦ by
    rw [← hn]
    conv_lhs => rw [eq_smul_add n, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simp only [hT', l1, l2] at hT
  change _ = r x * waveOp G u x
  change formDet (G x) * waveOp G u x = _ at hT
  have hr0 : r x ≠ 0 := hs0
  rw [formDet] at hT
  simp only [add_apply, smul_apply, sub_apply, neg_apply, smul_eq_mul, dGv, dUv, l3] at k1 k2 k3 k4 v1 v2
  have h10 := hLx.symm (0, 1) (1, 0)
  simp only [h10, hsym _ (0, 1) (1, 0)] at k1 k2 k3 k4 v1 v2 v3 hT
  generalize fderiv ℝ (flux₁ G u) x (1, 0) = F11 at *
  generalize fderiv ℝ (flux₂ G u) x (0, 1) = F22 at *
  generalize waveOp G u x = Wv at *
  generalize fderiv ℝ r x (1, 0) = r1 at *
  generalize fderiv ℝ r x (0, 1) = r2 at *
  generalize flux₁ G u x = f1 at *
  generalize flux₂ G u x = f2 at *
  generalize r x = rx at *
  generalize G x (1, 0) (1, 0) = a at *
  generalize G x (1, 0) (0, 1) = b at *
  generalize G x (0, 1) (0, 1) = c at *
  have m1 : f1 = rx * n.1 := by
    apply mul_right_cancel₀ hr0; linear_combination v1 - n.1 * v3
  have m2 : f2 = rx * n.2 := by
    apply mul_right_cancel₀ hr0; linear_combination v2 - n.2 * v3
  subst m1 m2
  apply mul_right_cancel₀ hr0
  linear_combination k1 + k2 - n.1 / 2 * k3 - n.2 / 2 * k4 - Wv * v3 + hT

/-! ### The weak equation and the classical one -/

/-- A function which is of class `C¹` near a closed ball has its derivative as a weak derivative on the open ball. -/
theorem isWeakDeriv_of_contDiffAt {f : ℝ² → ℝ} {r : ℝ} (hf : ∀ y ∈ Metric.closedBall p r, ContDiffAt ℝ 1 f y) :
    IsWeakDeriv f (fderiv ℝ f) (Metric.ball p r) ∧
      ∀ {D : ℝ² → ℝ² →L[ℝ] ℝ} {W : Set ℝ²}, IsOpen W → W ⊆ Metric.ball p r → IsWeakDeriv f D W → ∀ᵐ y, y ∈ W → D y = fderiv ℝ f y := by
  have hc : ContinuousOn (fderiv ℝ f) (Metric.closedBall p r) := fun y hy ↦ ((hf y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn hc
  have hL : LipschitzOnWith C.toNNReal f (Metric.closedBall p r) :=
    (convex_closedBall p r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (fun y hy ↦ ((hf y hy).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      fun y hy ↦ by rw [← NNReal.coe_le_coe]; exact (hC y hy).trans (Real.le_coe_toNNReal C)
  obtain ⟨g, hg, hfg⟩ := hL.extend_real
  have he : ∀ y ∈ Metric.ball p r, fderiv ℝ g y = fderiv ℝ f y := fun y hy ↦
    EventuallyEq.fderiv_eq (by filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz using (hfg (Metric.ball_subset_closedBall hz)).symm)
  have hgw := hg.isWeakDeriv (W := Metric.ball p r) measure_ball_lt_top.ne
  constructor
  · have h1 := hgw.congr (v := f) fun y hy ↦ (hfg (Metric.ball_subset_closedBall hy)).symm
    refine ⟨h1.1.congr_fun he measurableSet_ball, fun ψ hψ v ↦ Eq.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)) (h1.2 ψ hψ v)⟩
    by_cases hy : y ∈ Metric.ball p r
    · simp only [he y hy]
    · simp only [hψ.eq_zero hy, zero_mul]
  · intro D W hW hWr hD
    filter_upwards [(hD.congr fun y hy ↦ hfg (Metric.ball_subset_closedBall (hWr hy))).ae_eq_fderiv hW
      ((measure_mono hWr).trans_lt measure_ball_lt_top).ne hg] with y h1 hy
    rw [h1 hy, he y (hWr hy)]

/-- **For a metric of class `C¹` and a function of class `C²`, the weak equation near `p` is the equation `□_g u = 0` at each point near `p`.** -/
theorem weakWaveAt_contDiff_two_iff (hG : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 1 G y) (hL : ∀ᶠ y in 𝓝 p, IsLorentzForm (G y)) :
    WeakWaveAt G (.contDiff 2) u p ↔ ContDiffAt ℝ 2 u p ∧ ∀ᶠ y in 𝓝 p, waveOp G u y = 0 := by
  refine and_congr_right fun hu ↦ ?_
  have hu : ContDiffAt ℝ 2 u p := hu
  have hev := (hG.and (hL.and (hu.eventually (by simp)))).eventually_nhds
  -- Green's formula on a small ball
  have green : ∀ r, (∀ y ∈ Metric.closedBall p r, ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 1 G z ∧ IsLorentzForm (G z) ∧ ContDiffAt ℝ 2 u z) → ∀ ψ, IsTest ψ (Metric.ball p r) →
      ∫ y, fluxForm (G y) (fderiv ℝ u y) (fderiv ℝ ψ y) = -∫ y, ψ y * (fderiv ℝ (flux₁ G u) y (1, 0) + fderiv ℝ (flux₂ G u) y (0, 1)) := by
    intro r hr ψ hψ
    have h1 := (isWeakDeriv_of_contDiffAt (f := flux₁ G u) fun y hy ↦ (contDiffAt_flux (hr y hy).self_of_nhds.1 (hr y hy).self_of_nhds.2.1 (hr y hy).self_of_nhds.2.2).1).1
    have h2 := (isWeakDeriv_of_contDiffAt (f := flux₂ G u) fun y hy ↦ (contDiffAt_flux (hr y hy).self_of_nhds.1 (hr y hy).self_of_nhds.2.1 (hr y hy).self_of_nhds.2.2).2).1
    have c1 : ContinuousOn (flux₁ G u) (Metric.ball p r) := fun y hy ↦ by
      have hy' := (hr y (Metric.ball_subset_closedBall hy)).self_of_nhds
      exact (contDiffAt_flux hy'.1 hy'.2.1 hy'.2.2).1.continuousAt.continuousWithinAt
    have c2 : ContinuousOn (flux₂ G u) (Metric.ball p r) := fun y hy ↦ by
      have hy' := (hr y (Metric.ball_subset_closedBall hy)).self_of_nhds
      exact (contDiffAt_flux hy'.1 hy'.2.1 hy'.2.2).2.continuousAt.continuousWithinAt
    simp only [mul_add]
    rw [integral_add (h1.integrable_mul hψ _) (h2.integrable_mul hψ _), h1.2 ψ hψ, h2.2 ψ hψ, ← neg_add, neg_neg,
      ← integral_add (integrable_mul_fderiv c1 hψ _) (integrable_mul_fderiv c2 hψ _)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Metric.ball p r
    · simp only [fluxForm_eq (hr y (Metric.ball_subset_closedBall hy)).self_of_nhds.2.1, flux₁, flux₂]; ring
    · simp only [hψ.fderiv_eq_zero hy, fluxForm_zero_right, zero_apply, mul_zero, add_zero]
  constructor
  · rintro ⟨W, D, hW, hpW, hw⟩
    obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hev.and (hW.mem_nhds hpW))
    have hsub : Metric.ball p r ⊆ W := fun y hy ↦ (hr (Metric.ball_subset_closedBall hy)).2
    have hrG := green r fun y hy ↦ (hr hy).1
    have hw' := hw.mono hsub
    have hD := (isWeakDeriv_of_contDiffAt (f := u) fun y hy ↦ (hr hy).1.self_of_nhds.2.2.of_le (by norm_num)).2 Metric.isOpen_ball Subset.rfl hw'.2
    set V : ℝ² → ℝ := fun y ↦ fderiv ℝ (flux₁ G u) y (1, 0) + fderiv ℝ (flux₂ G u) y (0, 1) with hV
    have hVc : ContinuousOn V (Metric.ball p r) := fun y hy ↦ by
      have hy' := (hr (Metric.ball_subset_closedBall hy)).1.self_of_nhds
      obtain ⟨h1, h2⟩ := contDiffAt_flux hy'.1 hy'.2.1 hy'.2.2
      exact (((h1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).add
        ((h2.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)).continuousWithinAt
    have h0 : ∀ᵐ y, y ∈ Metric.ball p r → V y = 0 := by
      refine Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hVc.locallyIntegrableOn measurableSet_ball) fun ψ h1 h2 h3 ↦ ?_
      have hψ : IsTest ψ (Metric.ball p r) := ⟨h1, h2, h3⟩
      rw [← neg_eq_zero]
      refine (hrG ψ hψ).symm.trans (Eq.trans (integral_congr_ae ?_) (hw'.3 ψ hψ))
      filter_upwards [hD] with y hy
      by_cases hyb : y ∈ Metric.ball p r
      · simp only [hy hyb]
      · simp only [hψ.fderiv_eq_zero hyb, fluxForm_zero_right]
    have h1 := Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' measurableSet_ball).2 h0) Metric.isOpen_ball hVc continuousOn_const
    filter_upwards [Metric.ball_mem_nhds p hr0] with y hy
    have hy' := (hr (Metric.ball_subset_closedBall hy)).1
    have h2 := div_flux hy'.self_of_nhds.1 (hy'.mono fun z hz ↦ hz.2.1) hy'.self_of_nhds.2.2
    exact (mul_eq_zero.1 (h2.symm.trans (h1 hy))).resolve_left (sqrt_formDet_pos hy'.self_of_nhds.2.1).ne'
  · intro h
    obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hev.and h)
    have hrG := green r fun y hy ↦ (hr hy).1
    refine ⟨_, fderiv ℝ u, Metric.isOpen_ball, Metric.mem_ball_self hr0, fun y hy ↦ ?_, (isWeakDeriv_of_contDiffAt fun y hy ↦ ?_).1, fun ψ hψ ↦ ?_⟩
    · exact (hr (Metric.ball_subset_closedBall hy)).1.self_of_nhds.2.2.continuousAt.continuousWithinAt
    · exact (hr hy).1.self_of_nhds.2.2.of_le (by norm_num)
    · rw [hrG ψ hψ, neg_eq_zero]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Metric.ball p r
      · obtain ⟨hy', hy0⟩ := hr (Metric.ball_subset_closedBall hy)
        simp only [div_flux hy'.self_of_nhds.1 (hy'.mono fun z hz ↦ hz.2.1) hy'.self_of_nhds.2.2, hy0, mul_zero, Pi.zero_apply]
      · simp only [hψ.eq_zero hy, zero_mul, Pi.zero_apply]

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ² M] [IsManifold 𝓘(ℝ, ℝ²) 1 M] {g : Metric ℝ² M}

open Causal (Equation zeroExt dAt)

/-- **For a metric of class `C¹` and the solutions of class `C²`, the weak equation is `□_g u = 0`**: the two equations have the same solutions on every open set. -/
theorem weakWaveEquation_eq_linearWaveEquation [IsManifold 𝓘(ℝ, ℝ²) 2 M] (hg : g.IsCkMetric 1) (U : Opens M) :
    (weakWaveEquation g (.contDiff 2)).Sol U = (linearWaveEquation g (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 2).Sol U := by
  have hmax : ∀ e ∈ atlas ℝ² M, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ²) 2 M := fun e he ↦ IsManifold.subset_maximalAtlas he
  have hmax1 : ∀ e ∈ atlas ℝ² M, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ²) 1 M := fun e he ↦ IsManifold.subset_maximalAtlas he
  have key : ∀ (f : M → ℝ), ∀ e ∈ atlas ℝ² M, ∀ p ∈ e.source, WeakWaveAt (g.coordIn e) (.contDiff 2) (f ∘ e.symm) (e p) ↔
      ContDiffAt ℝ 2 (f ∘ e.symm) (e p) ∧ ∀ᶠ y in 𝓝 (e p), g.dAlembertIn e f y = 0 := fun f e he p hp ↦ by
    have ht := e.open_target.mem_nhds (e.map_source hp)
    exact weakWaveAt_contDiff_two_iff (by filter_upwards [ht] with y hy using hg.contDiffAt_coordIn (by norm_num) (hmax e he) hy)
      (by filter_upwards [ht] with y hy using g.isLorentzForm_coordIn (hmax1 e he) hy)
  have hz : ∀ (f : M → ℝ) x, dAt f (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, ℝ²) M) = 0 := fun f x ↦ map_zero (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) f x : ℝ² →L[ℝ] ℝ)
  ext u
  constructor
  · intro hu p hp
    have he := chart_mem_atlas ℝ² p
    have hps := mem_chart_source ℝ² p
    obtain ⟨h1, h2⟩ := (key _ _ he p hps).1 (hu p hp _ he hps)
    refine ⟨?_, ?_⟩
    · have h3 : ContMDiffAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) 2 ((zeroExt U u ∘ (chartAt ℝ² p).symm) ∘ chartAt ℝ² p) p :=
        (contMDiffAt_iff_contDiffAt.2 h1).comp p (contMDiffAt_of_mem_maximalAtlas (hmax _ he) hps)
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [(chartAt ℝ² p).open_source.mem_nhds hps] with x hx
      simp only [Function.comp_apply, (chartAt ℝ² p).left_inv hx]
    · rw [hz, zero_mul, add_zero, add_zero]
      exact h2.self_of_nhds
  · intro hu p hp e he hps
    have hpt := e.map_source hps
    have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
      have := e.continuousAt_symm hpt
      rwa [ContinuousAt, e.left_inv hps] at this
    refine (key _ _ he p hps).2 ⟨Metric.contDiffAt_comp_symm (hmax e he) hpt (by rw [e.left_inv hps]; exact (hu p hp).1), ?_⟩
    filter_upwards [e.open_target.mem_nhds hpt, ht.eventually (U.isOpen.mem_nhds hp)] with y hy hyU
    obtain ⟨h1, h2⟩ := hu _ hyU
    rw [hz, zero_mul, add_zero, add_zero] at h2
    rw [← Metric.dAlembert_eq hg (hmax e he) hy h1]
    exact h2

end Surface

end Lorentz.RoughWaves
