import Lorentz.Osgood.Modulus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The moving scale

Programme target `T-lor-osgood-duality`, step 1. `OsgoodDuality.exists_scale`: under Osgood's condition, for each `K`, `T` and `r > 0`, there is
`δ : ℝ → ℝ` of class `C¹`, positive, with `δ ≤ r` and `K ω(δ) ≤ δ' ≤ K ω(δ) + r` on `[0, T]`.
`OsgoodDuality.integral_div_le_log`: then `∫_s^t ω(δ)/δ ≤ log (δ t / δ s) / K`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory

noncomputable section

namespace Lorentz.OsgoodDuality

variable {ω : ℝ → ℝ}

/-- **The moving scale.** -/
theorem exists_scale (hω : IsModulus ω) (hO : Osgood ω) {K T r : ℝ} (hK : 0 < K) (hT : 0 ≤ T) (hr : 0 < r) :
    ∃ δ : ℝ → ℝ, ContDiff ℝ 1 δ ∧ (∀ t, 0 < δ t) ∧
      ∀ t ∈ Icc 0 T, δ t ≤ r ∧ K * ω (δ t) ≤ deriv δ t ∧ deriv δ t ≤ K * ω (δ t) + r := by
  obtain ⟨ε₀, hε₀, H⟩ := hO.solutions_tendsto hω hK (T + 1) hr
  obtain ⟨⟨f, hf0, hf⟩, -⟩ := H (min ε₀ r) ⟨lt_min hε₀ hr, min_le_left _ _⟩
  set ε := min ε₀ r with hε
  have hεpos : 0 < ε := lt_min hε₀ hr
  -- `f` is positive on `[1, T+1]`
  have hfc : ContinuousOn f (Icc 0 (T + 1)) := fun t ht ↦ (hf t ht).2.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Icc 0 (T + 1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hfc fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [(hf t ht').2.deriv]
    have := mul_nonneg hK.le (hω.nonneg (hf t ht').1.1)
    linarith
  have hpos : ∀ t ∈ Icc 1 (T + 1), 0 < f t := fun t ht ↦ by
    rw [← hf0]
    exact hmono ⟨le_rfl, by linarith⟩ ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1])
  let p : ℝ → ℝ := fun s ↦ (projIcc 0 T hT s : ℝ)
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpm : ∀ s, p s ∈ Icc 0 T := fun s ↦ (projIcc 0 T hT s).2
  have hpe : ∀ s ∈ Icc 0 T, p s = s := fun s hs ↦ by simp [p, projIcc_of_mem hT hs]
  have hq : ∀ s, p s + 1 ∈ Icc 1 (T + 1) := fun s ↦ ⟨by linarith [(hpm s).1], by linarith [(hpm s).2]⟩
  have hq' : ∀ s, p s + 1 ∈ Icc 0 (T + 1) := fun s ↦ ⟨by linarith [(hpm s).1], by linarith [(hpm s).2]⟩
  have hfp : Continuous fun s ↦ f (p s + 1) := hfc.comp_continuous (by fun_prop) hq'
  have hωp : Continuous fun s ↦ ω (f (p s + 1)) := hω.continuousOn.comp_continuous hfp fun s ↦ (hpos _ (hq s)).le
  let g : ℝ → ℝ := fun s ↦ (K * ω (f (p s + 1)) + ε) / f (p s + 1)
  have hg : Continuous g := ((hωp.const_mul K).add continuous_const).div hfp fun s ↦ (hpos _ (hq s)).ne'
  have hI : ∀ t, HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  let δ : ℝ → ℝ := fun t ↦ f 1 * Real.exp (∫ s in (0 : ℝ)..t, g s)
  have hδ : ∀ t, HasDerivAt δ (δ t * g t) t := fun t ↦ by
    have := ((hI t).exp).const_mul (f 1)
    exact this.congr_deriv (by simp only [δ]; ring)
  have h1 : 0 < f 1 := hpos 1 ⟨le_rfl, by linarith⟩
  have hδpos : ∀ t, 0 < δ t := fun t ↦ mul_pos h1 (Real.exp_pos _)
  have hδc : Continuous δ := continuous_iff_continuousAt.2 fun t ↦ (hδ t).continuousAt
  have hδe : ∀ t ∈ Icc 0 T, δ t = f (t + 1) := by
    intro t ht
    have h2 : ∫ s in (0 : ℝ)..t, g s = Real.log (f (t + 1)) - Real.log (f (0 + 1)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.log (f (s + 1))) (fun s hs ↦ ?_) (hg.intervalIntegrable _ _)
      rw [uIcc_of_le ht.1] at hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have h3 : s + 1 ∈ Icc 1 (T + 1) := by simpa [hpe s hs'] using hq s
      have h4 := ((hf (s + 1) ⟨by linarith [h3.1], h3.2⟩).2.comp_add_const s 1).log (hpos _ h3).ne'
      refine h4.congr_deriv ?_
      simp only [g, hpe s hs']
    have h3 : t + 1 ∈ Icc 1 (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [δ]
    rw [h2, zero_add, Real.exp_sub, Real.exp_log (hpos _ h3), Real.exp_log h1]
    field_simp
  refine ⟨δ, contDiff_one_iff_deriv.2 ⟨fun t ↦ (hδ t).differentiableAt, ?_⟩, hδpos, fun t ht ↦ ?_⟩
  · rw [show deriv δ = fun t ↦ δ t * g t from funext fun t ↦ (hδ t).deriv]
    exact hδc.mul hg
  · have h3 : t + 1 ∈ Icc 1 (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h4 : deriv δ t = K * ω (δ t) + ε := by
      rw [(hδ t).deriv, hδe t ht]
      simp only [g, hpe t ht]
      field_simp [(hpos _ h3).ne']
    refine ⟨(hδe t ht).trans_le (hf (t + 1) ⟨by linarith [h3.1], h3.2⟩).1.2, by rw [h4]; linarith, ?_⟩
    rw [h4]; linarith [min_le_right ε₀ r]

/-- **The loss of the energy estimate**: the integral of `ω(δ)/δ` is at most `log (δ t / δ s) / K`. -/
theorem integral_div_le_log (hω : IsModulus ω) {δ : ℝ → ℝ} (hδ : ContDiff ℝ 1 δ) (h0 : ∀ t, 0 < δ t) {K s t : ℝ} (hK : 0 < K) (hst : s ≤ t)
    (h : ∀ x ∈ Icc s t, K * ω (δ x) ≤ deriv δ x) : ∫ x in s..t, ω (δ x) / δ x ≤ Real.log (δ t / δ s) / K := by
  have hd := (contDiff_one_iff_deriv.1 hδ)
  have hc : Continuous fun x ↦ ω (δ x) := hω.continuousOn.comp_continuous hδ.continuous fun x ↦ (h0 x).le
  have h1 : ∫ x in s..t, deriv δ x / δ x = Real.log (δ t) - Real.log (δ s) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ Real.log (δ x))
      (fun x _ ↦ (hd.1 x).hasDerivAt.log (h0 x).ne') ((hd.2.div hδ.continuous fun x ↦ (h0 x).ne').intervalIntegrable _ _)
  rw [Real.log_div (h0 t).ne' (h0 s).ne', ← h1, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_mono_on hst ((hc.div hδ.continuous fun x ↦ (h0 x).ne').intervalIntegrable _ _)
    (((hd.2.div hδ.continuous fun x ↦ (h0 x).ne').div_const K).intervalIntegrable _ _) fun x hx ↦ ?_
  rw [div_div, div_le_div_iff₀ (h0 x) (mul_pos (h0 x) hK)]
  nlinarith [h x hx, h0 x]

end Lorentz.OsgoodDuality
