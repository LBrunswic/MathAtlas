import Lorentz.OsgoodDuality.Scale
import Lorentz.OsgoodDuality.Energy
import Lorentz.OsgoodDuality.Reduction

/-!
# The pairing of a weak solution with the solution of the dual problem

Programme target `T-lor-osgood-duality`, step 4.

* `integral_scale_le`: `∫_0^T ω(δ)² √r/√δ ≤ 2 r ω(r) / K`, the integral which tends to `0`; with the energy estimate it gives the exact bound
  `C ‖W‖ (r ω(r) / K)^{1/2}` of the pairing, `r ≥ δ(T)`.
* `integral_dual_eq_zero`: the dual solution paired with a curve `v`, `v 0 = 0`, by integration over the time.
* `pointwise_bound`: at one time, the bound of the comparison of `⟪h, w⟫` with the errors of the coefficients and of the approximation of `w`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Lorentz.OsgoodDuality

/-- **The integral of the errors at the moving scale.** -/
theorem integral_scale_le {ω : ℝ → ℝ} (hω : IsModulus ω) {δ : ℝ → ℝ} (hδ : ContDiff ℝ 1 δ) (h0 : ∀ t, 0 < δ t) {K T r : ℝ} (hK : 0 < K)
    (hT : 0 ≤ T) (hr : 0 < r) (hδr : ∀ t ∈ Icc 0 T, δ t ≤ r) (h : ∀ t ∈ Icc 0 T, K * ω (δ t) ≤ deriv δ t) :
    ∫ t in Ioc 0 T, ω (δ t) ^ 2 * (√r / √(δ t)) ≤ 2 * (r * ω r) / K := by
  have hd := contDiff_one_iff_deriv.1 hδ
  have hc : Continuous fun x ↦ ω (δ x) := hω.continuousOn.comp_continuous hδ.continuous fun x ↦ (h0 x).le
  have hsc : Continuous fun x ↦ √(δ x) := hδ.continuous.sqrt
  have hs0 : ∀ x, 0 < √(δ x) := fun x ↦ Real.sqrt_pos.2 (h0 x)
  have hωr := (hω.pos r hr).le
  have h1 : ∫ t in (0 : ℝ)..T, deriv δ t / (2 * √(δ t)) = √(δ T) - √(δ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ √(δ x)) (fun x _ ↦ (hd.1 x).hasDerivAt.sqrt (h0 x).ne')
      ((hd.2.div (hsc.const_mul 2) fun x ↦ (mul_pos two_pos (hs0 x)).ne').intervalIntegrable _ _)
  rw [← intervalIntegral.integral_of_le hT]
  have h2 : ∫ t in (0 : ℝ)..T, ω (δ t) ^ 2 * (√r / √(δ t)) ≤ ∫ t in (0 : ℝ)..T, (2 * (ω r * √r) / K) * (deriv δ t / (2 * √(δ t))) := by
    refine intervalIntegral.integral_mono_on hT
      (((hc.pow 2).mul (continuous_const.div hsc fun x ↦ (hs0 x).ne')).intervalIntegrable _ _)
      ((continuous_const.mul (hd.2.div (hsc.const_mul 2) fun x ↦ (mul_pos two_pos (hs0 x)).ne')).intervalIntegrable _ _) fun t ht ↦ ?_
    have h3 : ω (δ t) ≤ ω r := hω.monotoneOn (mem_Ici.2 (h0 t).le) (mem_Ici.2 hr.le) (hδr t ht)
    have h4 := hω.nonneg (h0 t).le
    have h5 : ω (δ t) ≤ deriv δ t / K := by rw [le_div_iff₀ hK, mul_comm]; exact h t ht
    have h6 : 0 ≤ √r / √(δ t) := by positivity
    calc _ = ω (δ t) * ω (δ t) * (√r / √(δ t)) := by ring
      _ ≤ ω r * (deriv δ t / K) * (√r / √(δ t)) := by gcongr
      _ = _ := by have := (hs0 t).ne'; field_simp
  refine h2.trans ?_
  rw [intervalIntegral.integral_const_mul, h1]
  have h7 : √(δ T) - √(δ 0) ≤ √r := by
    have := Real.sqrt_le_sqrt (hδr T ⟨hT, le_rfl⟩)
    linarith [hs0 0]
  calc _ ≤ 2 * (ω r * √r) / K * √r := by gcongr
    _ = 2 * (ω r * (√r * √r)) / K := by ring
    _ = _ := by rw [Real.mul_self_sqrt hr.le]; ring

variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {J D : U →L[ℝ] H} {A B C : ℝ → H →L[ℝ] H} {h : ℝ → H} {T : ℝ}

/-- **The dual solution, integrated against a curve** `v` with `v 0 = 0`. Nothing is asked of `v` at `T`. -/
theorem integral_dual_eq_zero (hT : 0 ≤ T) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hC : Continuous C) (hh : Continuous h)
    {ψ : ℝ → U} (hψ : ContDiff ℝ 2 ψ) (hψT : ∀ t, T ≤ t → ψ t = 0)
    (heq : ∀ t u, HasDerivAt (fun s ↦ ⟪A s (J (deriv ψ s) + D (ψ s)), J u⟫ - ⟪J u, B s (J (ψ s))⟫)
        (⟪A t (J (deriv ψ t) + D (ψ t)), D u⟫ - ⟪D u, B t (J (ψ t))⟫ - ⟪C t (J u), J (ψ t)⟫ + ⟪h t, J u⟫) t)
    {v : ℝ → U} (hv : ContDiff ℝ 1 v) (hv0 : v 0 = 0) :
    ∫ t in Ioc 0 T, (⟪A t (J (deriv ψ t) + D (ψ t)), J (deriv v t) + D (v t)⟫ - ⟪J (deriv v t) + D (v t), B t (J (ψ t))⟫
      - ⟪C t (J (v t)), J (ψ t)⟫ + ⟪h t, J (v t)⟫) = 0 := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψ2 : ContDiff ℝ 1 (deriv ψ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hψ
    exact hψ.2.2
  have hp : ContDiff ℝ 1 fun t ↦ A t (J (deriv ψ t) + D (ψ t)) :=
    hA.clm_apply ((J.contDiff.comp hψ2).add (D.contDiff.comp hψ1))
  have hz : ContDiff ℝ 1 fun t ↦ B t (J (ψ t)) := hB.clm_apply (J.contDiff.comp hψ1)
  have hdv : ∀ t, HasDerivAt v (deriv v t) t := fun t ↦ (hv.differentiable one_ne_zero t).hasDerivAt
  have hdv' : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hd : ∀ t, HasDerivAt (fun s ↦ ⟪A s (J (deriv ψ s) + D (ψ s)), J (v s)⟫ - ⟪J (v s), B s (J (ψ s))⟫)
      (⟪A t (J (deriv ψ t) + D (ψ t)), J (deriv v t) + D (v t)⟫ - ⟪J (deriv v t) + D (v t), B t (J (ψ t))⟫
      - ⟪C t (J (v t)), J (ψ t)⟫ + ⟪h t, J (v t)⟫) t := by
    intro t
    have d1 := (hp.differentiable one_ne_zero t).hasDerivAt
    have d2 := (hz.differentiable one_ne_zero t).hasDerivAt
    have d3 : HasDerivAt (fun s ↦ J (v s)) (J (deriv v t)) t := J.hasFDerivAt.comp_hasDerivAt t (hdv t)
    have k1 := (d1.inner ℝ d3).sub (d3.inner ℝ d2)
    have k2 := ((d1.inner ℝ (hasDerivAt_const t (J (v t)))).sub ((hasDerivAt_const t (J (v t))).inner ℝ d2)).unique (heq t (v t))
    refine k1.congr_deriv ?_
    simp only [inner_zero_left, inner_zero_right, zero_add, add_zero] at k2
    simp only [inner_add_left, inner_add_right] at k2 ⊢
    linarith
  have hψc := hψ1.continuous
  have hψ'c := hψ2.continuous
  have hvc := hv.continuous
  have hAc := hA.continuous
  have hBc := hB.continuous
  rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous fun t ↦ _).intervalIntegrable _ _)]
  have hdT : deriv ψ T = 0 := by
    have h3 : HasDerivWithinAt ψ 0 (Ici T) T :=
      (hasDerivWithinAt_const T (Ici T) (0 : U)).congr (fun t ht ↦ hψT t ht) (hψT T le_rfl)
    exact (uniqueDiffWithinAt_Ici T).eq_deriv _ (hψ1.differentiable one_ne_zero T).hasDerivAt.hasDerivWithinAt h3
  simp [hdT, hψT T le_rfl, hv0]

/-- The pointwise comparison. `p, z` are the gradient and the value of the dual solution, `P, v` those of the approximation. -/
theorem pointwise_bound {G₀ A₀ B₀ B₁ C₁ : H →L[ℝ] H} {W w Cw h p z P v : H} {a₀ β γ S s m : ℝ} (hsymm : ∀ x y, ⟪A₀ x, y⟫ = ⟪x, A₀ y⟫)
    (hG : ‖A₀ - G₀‖ ≤ s) (hB : ‖B₁ - B₀‖ ≤ s) (hA : ‖A₀‖ ≤ a₀) (hB₁ : ‖B₁‖ ≤ β) (hC : ‖C₁‖ ≤ γ) (hp : ‖p‖ ≤ S) (hz : ‖z‖ ≤ S) (hh : ‖h‖ ≤ m) :
    |⟪h, w⟫ - (⟪A₀ p, P⟫ - ⟪P, B₁ z⟫ - ⟪C₁ v, z⟫ + ⟪h, v⟫) + (⟪G₀ W, p⟫ - ⟪W, B₀ z⟫ - ⟪Cw, z⟫)| ≤
      s * ‖W‖ * (‖p‖ + ‖z‖) + (m + (a₀ + β + γ + 1) * S) * (‖w - v‖ + ‖W - P‖ + ‖Cw - C₁ w‖) := by
  have e : ⟪h, w⟫ - (⟪A₀ p, P⟫ - ⟪P, B₁ z⟫ - ⟪C₁ v, z⟫ + ⟪h, v⟫) + (⟪G₀ W, p⟫ - ⟪W, B₀ z⟫ - ⟪Cw, z⟫) =
      ⟪h, w - v⟫ + ⟪A₀ (W - P), p⟫ - ⟪(A₀ - G₀) W, p⟫ - ⟪W - P, B₁ z⟫ + ⟪W, (B₁ - B₀) z⟫ - ⟪C₁ (w - v), z⟫ - ⟪Cw - C₁ w, z⟫ := by
    have h1 := hsymm P p
    have h2 := real_inner_comm P (A₀ p)
    simp only [map_sub, sub_apply, inner_sub_left, inner_sub_right]
    linarith
  have hs : 0 ≤ s := (norm_nonneg _).trans hG
  have ha0 : 0 ≤ a₀ := (norm_nonneg _).trans hA
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hB₁
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans hC
  have hS : 0 ≤ S := (norm_nonneg _).trans hp
  have b1 : |⟪h, w - v⟫| ≤ m * ‖w - v‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
  have b2 : |⟪A₀ (W - P), p⟫| ≤ a₀ * ‖W - P‖ * S := (abs_real_inner_le_norm _ _).trans (by gcongr; exact A₀.le_of_opNorm_le hA _)
  have b3 : |⟪(A₀ - G₀) W, p⟫| ≤ s * ‖W‖ * ‖p‖ :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact (A₀ - G₀).le_of_opNorm_le hG _)
  have b4 : |⟪W - P, B₁ z⟫| ≤ ‖W - P‖ * (β * S) :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact (B₁.le_of_opNorm_le hB₁ _).trans (by gcongr))
  have b5 : |⟪W, (B₁ - B₀) z⟫| ≤ ‖W‖ * (s * ‖z‖) :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact (B₁ - B₀).le_of_opNorm_le hB _)
  have b6 : |⟪C₁ (w - v), z⟫| ≤ γ * ‖w - v‖ * S := (abs_real_inner_le_norm _ _).trans (by gcongr; exact C₁.le_of_opNorm_le hC _)
  have b7 : |⟪Cw - C₁ w, z⟫| ≤ ‖Cw - C₁ w‖ * S := (abs_real_inner_le_norm _ _).trans (by gcongr)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hh
  rw [e]
  have n1 := norm_nonneg (w - v)
  have n2 := norm_nonneg (W - P)
  have n3 := norm_nonneg (Cw - C₁ w)
  have q1 : 0 ≤ (a₀ + β + 1) * S * ‖w - v‖ := by positivity
  have q2 : 0 ≤ (m + (γ + 1) * S) * ‖W - P‖ := by positivity
  have q3 : 0 ≤ (m + (a₀ + β + γ) * S) * ‖Cw - C₁ w‖ := by positivity
  rw [abs_le] at b1 b2 b3 b4 b5 b6 b7 ⊢
  have e1 : s * ‖W‖ * (‖p‖ + ‖z‖) + (m + (a₀ + β + γ + 1) * S) * (‖w - v‖ + ‖W - P‖ + ‖Cw - C₁ w‖) =
      m * ‖w - v‖ + a₀ * ‖W - P‖ * S + s * ‖W‖ * ‖p‖ + ‖W - P‖ * (β * S) + ‖W‖ * (s * ‖z‖) + γ * ‖w - v‖ * S + ‖Cw - C₁ w‖ * S +
      ((a₀ + β + 1) * S * ‖w - v‖ + (m + (γ + 1) * S) * ‖W - P‖ + (m + (a₀ + β + γ) * S) * ‖Cw - C₁ w‖) := by ring
  rw [e1]
  obtain ⟨b1, b1'⟩ := b1
  obtain ⟨b2, b2'⟩ := b2
  obtain ⟨b3, b3'⟩ := b3
  obtain ⟨b4, b4'⟩ := b4
  obtain ⟨b5, b5'⟩ := b5
  obtain ⟨b6, b6'⟩ := b6
  obtain ⟨b7, b7'⟩ := b7
  constructor <;> linarith

end Lorentz.OsgoodDuality
