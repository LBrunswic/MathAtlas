import Lorentz.OsgoodDuality.Pairing
import Lorentz.OsgoodDuality.TimeApprox
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Uniqueness for second order equations under Osgood's condition in time

Programme target `T-lor-osgood-duality`, the conclusion. Definitions and the dictionary with the wave equation: file `Statement`.

* **`ae_eq_zero`**: a weak solution in the sense of `IsWeakSolution`, which is an energy limit in the sense of `IsEnergyLimit`, is `0` a.e. on `[0, T]`, when the coefficients have in time a modulus
  which satisfies Osgood's condition. `integral_inner_eq_zero` is the vanishing of its pairing with each `h` continuous, `h = 0` for `t ≥ T`.
* **`ae_eq_zero_lower`**, `integral_inner_eq_zero_lower`: the same with terms of lower order.

No partial differential equation is solved: the dual problem is solved in the finite dimensional spaces of the approximation of `w`, for the coefficients
replaced by their mean in time at the scale `δ`, `δ' ≥ K ω(δ)`, `K = 32/c`.
The order of the choices: `c`, `K`; then `r`, which bounds `δ` on `[0, T]` (Osgood's condition is used there, and only there); then the approximation of `w`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Lorentz.OsgoodDuality

variable {𝒱 H : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ω : ℝ → ℝ} {T c τ γ : ℝ} {J D : 𝒱 →ₗ[ℝ] H} {G B C : ℝ → H →L[ℝ] H} {w W : ℝ → H}

/-- The mean of the coefficients, at a scale adapted to `c`: the bounds which the energy estimate uses. -/
private theorem exists_coefficients (hω : IsModulus ω) (hO : Osgood ω) (hT : 0 ≤ T) (hc : 0 < c) (hG : Coefficients ω T c J D G)
    (hB : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖B t - B s‖ ≤ ω |t - s|) {β : ℝ} (hβ : ∀ t ∈ Icc 0 T, ‖B t‖ ≤ β) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r ∈ Ioc 0 r₀, ω r ≤ 1 ∧ ∃ (δ : ℝ → ℝ) (A₁ B₁ : ℝ → H →L[ℝ] H), ContDiff ℝ 1 δ ∧ (∀ t, 0 < δ t) ∧ (∀ t ∈ Icc 0 T, δ t ≤ r) ∧
      (∀ t ∈ Icc 0 T, 32 / c * ω (δ t) ≤ deriv δ t) ∧ ContDiff ℝ 1 A₁ ∧ ContDiff ℝ 1 B₁ ∧ (∀ s x y, ⟪A₁ s x, y⟫ = ⟪x, A₁ s y⟫) ∧
      (∀ t e, ⟪A₁ t (J e), J e⟫ ≤ -c * ‖J e‖ ^ 2) ∧ (∀ t e, c * ‖D e‖ ^ 2 ≤ ⟪A₁ t (D e), D e⟫) ∧ (∀ t, ‖B₁ t‖ ≤ β) ∧
      (∀ t ∈ Icc 0 T, ‖A₁ t - G t‖ ≤ ω (δ t)) ∧ (∀ t ∈ Icc 0 T, ‖B₁ t - B t‖ ≤ ω (δ t)) ∧
      ∀ t ∈ Icc 0 T, 8 * (‖deriv A₁ t‖ + ‖deriv B₁ t‖) * δ t ≤ c * deriv δ t := by
  have hK : 0 < 32 / c := by positivity
  -- the bound of the scale
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r ∈ Ioc 0 r₀, 32 / c * ω r + r ≤ 1 ∧ ω r ≤ 1 := by
    have h1 : Tendsto (fun s ↦ ω |s|) (𝓝 0) (𝓝 0) := by simpa [hω.zero] using hω.continuous_abs.tendsto 0
    have h2 : Tendsto (fun s ↦ 32 / c * ω |s| + s) (𝓝 0) (𝓝 0) := by simpa using (h1.const_mul (32 / c)).add tendsto_id
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), 32 / c * ω |s| + s < 1 ∧ ω |s| < 1 :=
      (h2.eventually (gt_mem_nhds one_pos)).and (h1.eventually (gt_mem_nhds one_pos))
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (32 / c * ω |s| + s < 1 ∧ ω |s| < 1) ∧ s ∈ Ioc 0 r₀ :=
      (h3.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT hr₀)
    obtain ⟨s, ⟨h4, h5⟩, h6⟩ := h3.exists
    rw [abs_of_pos h6.1] at h4 h5
    exact ⟨s, h6, h4.le, h5.le⟩
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := exists_scale hω hO hK hT hr.1
  let G₁ : ℝ → H →L[ℝ] H := fun t ↦ G (clampTime hT t)
  let B₀ : ℝ → H →L[ℝ] H := fun t ↦ B (clampTime hT t)
  have mG : ∀ s t, ‖G₁ t - G₁ s‖ ≤ ω |t - s| := norm_comp_clampTime_sub_le hT hω hG.modulus
  have mB : ∀ s t, ‖B₀ t - B₀ s‖ ≤ ω |t - s| := norm_comp_clampTime_sub_le hT hω hB
  have cG : Continuous G₁ := continuous_of_modulus hω mG
  have cB : Continuous B₀ := continuous_of_modulus hω mB
  have eval : ∀ (x y : H), ∃ l : (H →L[ℝ] H) →L[ℝ] ℝ, ∀ a, l a = ⟪a x, y⟫ := fun x y ↦
    ⟨(innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ H x), fun a ↦ by simp [real_inner_comm]⟩
  have hmid : ∀ t, t ∈ Icc (t - δ t / 2) (t + δ t / 2) := fun t ↦ ⟨by linarith [hδ0 t], by linarith [hδ0 t]⟩
  have hdδ : ∀ t, HasDerivAt δ (deriv δ t) t := fun t ↦ (hδ.differentiable one_ne_zero t).hasDerivAt
  refine ⟨r, hr, hr2, δ, movingMean G₁ δ, movingMean B₀ δ, hδ, hδ0, fun t ht ↦ (hδ1 t ht).1, fun t ht ↦ (hδ1 t ht).2.1,
    contDiff_movingMean cG hδ hδ0, contDiff_movingMean cB hδ hδ0, fun t x y ↦ ?_, fun t e ↦ ?_, fun t e ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · obtain ⟨l, hl⟩ := eval x y
    obtain ⟨l', hl'⟩ := eval y x
    have := apply_movingMean_eq cG (hδ0 t) (l - l') fun s ↦ by
      rw [sub_apply, hl, hl', real_inner_comm x (G₁ s y)]
      exact sub_eq_zero.2 (hG.symm _ (clampTime_mem hT s) x y)
    rw [sub_apply, hl, hl', sub_eq_zero] at this
    rw [this, real_inner_comm]
  · obtain ⟨l, hl⟩ := eval (J e) (J e)
    rw [← hl]
    exact apply_movingMean_le cG (hδ0 t) l fun s ↦ by rw [hl]; exact hG.time _ (clampTime_mem hT s) e
  · obtain ⟨l, hl⟩ := eval (D e) (D e)
    have := apply_movingMean_le cG (hδ0 t) (-l) (m := -(c * ‖D e‖ ^ 2)) fun s ↦ by
      rw [neg_apply, hl]; exact neg_le_neg (hG.space _ (clampTime_mem hT s) e)
    rw [neg_apply, hl] at this
    linarith
  · simpa using norm_movingMean_sub_le cB (hδ0 t) (x := 0) (C := β) fun s _ ↦ by simpa using hβ _ (clampTime_mem hT s)
  · simpa [G₁, clampTime_of_mem hT ht] using norm_movingMean_sub_le_modulus hω cG mG (hδ0 t) (hmid t)
  · simpa [B₀, clampTime_of_mem hT ht] using norm_movingMean_sub_le_modulus hω cB mB (hδ0 t) (hmid t)
  · obtain ⟨h1, h2, h3⟩ := hδ1 t ht
    have hωδ := hω.nonneg (hδ0 t).le
    have h4 : 0 ≤ deriv δ t := le_trans (by positivity) h2
    have h5 : |deriv δ t| ≤ 1 := by
      rw [abs_of_nonneg h4]
      have h6 : ω (δ t) ≤ ω r := hω.monotoneOn (mem_Ici.2 (hδ0 t).le) (mem_Ici.2 hr.1.le) h1
      have h7 : 32 / c * ω (δ t) ≤ 32 / c * ω r := by gcongr
      linarith
    have key : ∀ {a : ℝ → H →L[ℝ] H}, Continuous a → (∀ s t, ‖a t - a s‖ ≤ ω |t - s|) →
        ‖deriv (movingMean a δ) t‖ * δ t ≤ 2 * ω (δ t) := by
      intro a ca ma
      have h8 := norm_deriv_movingMean_le hω ca ma (hδ0 t) (hdδ t)
      rw [le_div_iff₀ (hδ0 t)] at h8
      exact h8.trans (by gcongr; linarith)
    have h9 : 32 * ω (δ t) ≤ c * deriv δ t := by
      have := mul_le_mul_of_nonneg_left h2 hc.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at this
    linarith [key cG mG, key cB mB]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The mean of the norm is small when the mean of the square is. -/
private theorem integral_norm_le {f : ℝ → H} (hT : 0 ≤ T) (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) {ε : ℝ} (hε : 0 < ε)
    (h : ∫ t in Ioc 0 T, ‖f t‖ ^ 2 ≤ ε ^ 2) : ∫ t in Ioc 0 T, ‖f t‖ ≤ ε * (T + 1) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  have h1 : Integrable (fun t ↦ ‖f t‖) (volume.restrict (Ioc 0 T)) := (hf.integrable one_le_two).norm
  have h2 : Integrable (fun t ↦ ‖f t‖ ^ 2) (volume.restrict (Ioc 0 T)) := hf.norm.integrable_sq
  have h3 : ∫ t in Ioc 0 T, ‖f t‖ ≤ ∫ t in Ioc 0 T, (ε + ε⁻¹ * ‖f t‖ ^ 2) := by
    refine integral_mono h1 ((integrable_const ε).add (h2.const_mul _)) fun t ↦ ?_
    have h4 : ε + ε⁻¹ * ‖f t‖ ^ 2 - ‖f t‖ = ε⁻¹ * ((ε - ‖f t‖ / 2) ^ 2 + 3 / 4 * ‖f t‖ ^ 2) := by field_simp; ring
    have h5 : 0 ≤ ε⁻¹ * ((ε - ‖f t‖ / 2) ^ 2 + 3 / 4 * ‖f t‖ ^ 2) := by positivity
    simp only; linarith
  refine h3.trans ?_
  rw [integral_add (integrable_const ε) (h2.const_mul _), integral_const_mul, integral_const]
  have h6 : ε⁻¹ * ∫ t in Ioc 0 T, ‖f t‖ ^ 2 ≤ ε := by
    rw [inv_mul_le_iff₀ hε]; exact h.trans_eq (by ring)
  simp only [measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero, max_eq_left hT, smul_eq_mul]
  linarith

private theorem size_bound {a b z p N S : ℝ} (hp : 0 ≤ p) (hS : 0 ≤ S) (hpn : p ≤ a + b) (hN : a ^ 2 + b ^ 2 + z ^ 2 ≤ N) (hNS : N ≤ S) :
    p ≤ 2 * (S + 1) ∧ z ≤ 2 * (S + 1) ∧ (p + z) ^ 2 ≤ 4 * N := by
  have h1 : p ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have h2 : p ^ 2 ≤ (a + b) ^ 2 := by gcongr
    linarith [two_mul_le_add_sq a b, h2.trans_eq (by ring : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2)]
  have hz := sq_nonneg z
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  refine ⟨?_, ?_, ?_⟩
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (2 * (S + 1)) ^ 2 = 4 * S ^ 2 + 8 * S + 4 := by ring
    linarith [sq_nonneg S]
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (2 * (S + 1)) ^ 2 = 4 * S ^ 2 + 8 * S + 4 := by ring
    linarith [sq_nonneg S]
  · have : (p + z) ^ 2 = p ^ 2 + 2 * p * z + z ^ 2 := by ring
    linarith [two_mul_le_add_sq p z]

private theorem young_bound {l q x u N : ℝ} (hl : 0 < l) (hu : u ^ 2 ≤ 4 * N) :
    q * x * u ≤ l / 2 * x ^ 2 + 2 / l * (q ^ 2 * N) := by
  have h3 : l / 2 * x ^ 2 + 1 / (2 * l) * (q ^ 2 * u ^ 2) - q * x * u = (l * x - q * u) ^ 2 / (2 * l) := by field_simp; ring
  have h4 : 0 ≤ (l * x - q * u) ^ 2 / (2 * l) := by positivity
  have h5 : 1 / (2 * l) * (q ^ 2 * u ^ 2) ≤ 1 / (2 * l) * (q ^ 2 * (4 * N)) := by gcongr
  have h6 : 1 / (2 * l) * (q ^ 2 * (4 * N)) = 2 / l * (q ^ 2 * N) := by field_simp; ring
  linarith

/-- **The pairing vanishes**, with terms of lower order. -/
theorem integral_inner_eq_zero_lower (hω : IsModulus ω) (hO : Osgood ω) (hT : 0 ≤ T) (hc : 0 < c) (hτ : 0 < τ) (hJ : Function.Injective J)
    (hG : Coefficients ω T c J D G) (hL : LowerOrder ω T γ B C)
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) (hW : MemLp W 2 (volume.restrict (Ioc 0 T)))
    (hsol : IsWeakSolutionLower J D G B C T τ w W) (hlim : IsEnergyLimit J D T w W)
    {h : ℝ → H} (hh : Continuous h) (hhT : ∀ t, T ≤ t → h t = 0) : ∫ t in (0 : ℝ)..T, ⟪h t, w t⟫ = 0 := by
  rcases hT.eq_or_lt with rfl | hT'
  · simp
  rw [intervalIntegral.integral_of_le hT]
  have hγ : 0 ≤ γ := (norm_nonneg _).trans (hL.bound T ⟨hT', le_rfl⟩)
  set μ := volume.restrict (Ioc 0 T) with hμ
  haveI : IsFiniteMeasure μ := ⟨by simp [hμ]⟩
  -- the clamped coefficients
  let G₁ : ℝ → H →L[ℝ] H := fun t ↦ G (clampTime hT t)
  let B₀ : ℝ → H →L[ℝ] H := fun t ↦ B (clampTime hT t)
  have cG : Continuous G₁ := continuous_of_modulus hω (norm_comp_clampTime_sub_le hT hω hG.modulus)
  have cB : Continuous B₀ := continuous_of_modulus hω (norm_comp_clampTime_sub_le hT hω hL.modulus)
  have eG : ∀ t ∈ Ioc 0 T, G₁ t = G t := fun t ht ↦ by simp [G₁, clampTime_of_mem hT (Ioc_subset_Icc_self ht)]
  have eB : ∀ t ∈ Ioc 0 T, B₀ t = B t := fun t ht ↦ by simp [B₀, clampTime_of_mem hT (Ioc_subset_Icc_self ht)]
  have hsol₁ : IsWeakSolutionLower J D G₁ B₀ C T τ w W := by
    intro e k h1 h2 h3
    have h4 := hsol e k h1 h2 h3
    rw [intervalIntegral.integral_of_le hT] at h4 ⊢
    refine Eq.trans ?_ h4
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    simp only [eG t ht, eB t ht]
  have hCw : MemLp (fun t ↦ C t (w t)) 2 μ := memLp_timeApprox hγ hL hw
  obtain ⟨β, hβ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn cB.continuousOn
  replace hβ : ∀ t ∈ Icc 0 T, ‖B t‖ ≤ β := fun t ht ↦ by simpa [B₀, clampTime_of_mem hT ht] using hβ t ht
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hh.continuousOn
  set E := energyConst c β γ T m with hE
  have hE0 : 0 ≤ E := by rw [hE, energyConst]; positivity
  set X := ∫ t in Ioc 0 T, ‖W t‖ ^ 2 with hX
  have hX0 : 0 ≤ X := integral_nonneg fun t ↦ by positivity
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (abs_nonneg _))
  rw [zero_add]
  -- the weight of Young's inequality, then the scale
  set l := η / (2 * (X + 1)) with hl
  have hl0 : 0 < l := by positivity
  have hlX : l / 2 * X ≤ η / 4 := by
    rw [hl, div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set r₀ := η / (4 * (E * c / (8 * l) + 1)) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  obtain ⟨r, hr, hr1, δ, A₁, B₁, hδ, hδ0, hδr, hδ', hA₁, hB₁, hsymm, htime, hspace, hB₁β, dG, dB, hder⟩ :=
    exists_coefficients hω hO hT hc hG hL.modulus hβ hr₀0
  -- the gradient of the dual solution, for a fixed scale, is bounded
  obtain ⟨S₀, hS₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (f := fun t ↦ E * (√r / √(δ t))) (continuous_const.mul (continuous_const.div hδ.continuous.sqrt
      fun t ↦ (Real.sqrt_pos.2 (hδ0 t)).ne')).continuousOn
  set S := 2 * (S₀ + 1) with hS
  have hS₀0 : 0 ≤ S₀ := (norm_nonneg _).trans (hS₀ 0 ⟨le_rfl, hT⟩)
  obtain ⟨a₀, ha₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hA₁.continuous.continuousOn
  have ha₀0 : 0 ≤ a₀ := (norm_nonneg _).trans (ha₀ 0 ⟨le_rfl, hT⟩)
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0 ⟨le_rfl, hT⟩)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 ⟨le_rfl, hT⟩)
  set M := m + (a₀ + β + γ + 1) * S with hM
  have hM0 : 0 ≤ M := by positivity
  set ε := η / (12 * ((M + 1) * (T + 1))) with hε
  have hε0 : 0 < ε := by positivity
  -- the approximation
  obtain ⟨C₁, hC₁, hC₁γ, hC₁ε⟩ := exists_timeApprox hγ hL hw (show 0 < ε ^ 2 by positivity)
  obtain ⟨n, e, k, hk, hk0, hwε, hWε⟩ := hlim (ε ^ 2) (by positivity)
  rw [intervalIntegral.integral_of_le hT] at hwε hWε
  obtain ⟨d, L, x, hLi, hLx⟩ := exists_chart e
  let v : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ∑ i, k i t • x i
  have hv : ContDiff ℝ 1 v := ContDiff.sum fun i _ ↦ (hk i).smul contDiff_const
  have hv0 : v 0 = 0 := by simp [v, hk0]
  have hv' : ∀ t, deriv v t = ∑ i, deriv (k i) t • x i := fun t ↦
    (HasDerivAt.fun_sum fun i _ ↦ (((hk i).differentiable one_ne_zero t).hasDerivAt.smul_const (x i))).deriv
  let J₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] H := LinearMap.toContinuousLinearMap (J ∘ₗ L)
  let D₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] H := LinearMap.toContinuousLinearMap (D ∘ₗ L)
  have eJ : ∀ u, J₁ u = J (L u) := fun _ ↦ rfl
  have eD : ∀ u, D₁ u = D (L u) := fun _ ↦ rfl
  have evw : ∀ t, ∑ i, k i t • J (e i) = J₁ (v t) := fun t ↦ by simp [eJ, v, hLx]
  have evW : ∀ t, ∑ i, (deriv (k i) t • J (e i) + k i t • D (e i)) = J₁ (deriv v t) + D₁ (v t) := fun t ↦ by
    rw [hv' t]; simp [eJ, eD, v, hLx, Finset.sum_add_distrib]
  simp only [evw] at hwε
  simp only [evW] at hWε
  -- the dual solution
  have hJ₁ : Function.Injective J₁ := hJ.comp hLi
  obtain ⟨ψ, hψ, hψT, heq⟩ := exists_galerkin (J := J₁) (D := D₁) (A := A₁) (B := B₁) (C := C₁) hc hJ₁ hA₁ hB₁ hC₁ (fun t u ↦ htime t (L u)) hh hhT
  have hen := energy_bound hT hc hA₁ hB₁ hsymm (fun t u ↦ htime t (L u)) (fun t u ↦ hspace t (L u)) (fun t _ ↦ hB₁β t) (fun t _ ↦ hC₁γ t)
    hm hψ hψT heq hδ hδ0 hδr hder
  rw [← hE] at hen
  have hweak := weak_curve hT hτ hsol₁ cG cB hW hCw L hψ hψT
  have hdual := integral_dual_eq_zero hT hA₁ hB₁ hC₁ hh hψ hψT heq hv hv0
  have hψc : Continuous ψ := hψ.continuous
  have hψ'c : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
  have hvc : Continuous v := hv.continuous
  have hv'c : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hA₁c := hA₁.continuous
  have hB₁c := hB₁.continuous
  let p : ℝ → H := fun t ↦ J₁ (deriv ψ t) + D₁ (ψ t)
  let z : ℝ → H := fun t ↦ J₁ (ψ t)
  let P : ℝ → H := fun t ↦ J₁ (deriv v t) + D₁ (v t)
  let y : ℝ → H := fun t ↦ J₁ (v t)
  have cp : Continuous p := (J₁.continuous.comp hψ'c).add (D₁.continuous.comp hψc)
  have cz : Continuous z := J₁.continuous.comp hψc
  have cP : Continuous P := (J₁.continuous.comp hv'c).add (D₁.continuous.comp hvc)
  have cy : Continuous y := J₁.continuous.comp hvc
  have mwy : MemLp (fun t ↦ w t - y t) 2 μ := hw.sub (memLp_of_continuous cy)
  have mWP : MemLp (fun t ↦ W t - P t) 2 μ := hW.sub (memLp_of_continuous cP)
  have mC : MemLp (fun t ↦ C t (w t) - C₁ t (w t)) 2 μ := hCw.sub (MemLp.clm_apply_continuous hC₁ hw)
  have i1 : Integrable (fun t ↦ ⟪h t, w t⟫) μ := integrable_inner_of_memLp (memLp_of_continuous hh) hw
  have i2 : Integrable (fun t ↦ ⟪A₁ t (p t), P t⟫ - ⟪P t, B₁ t (z t)⟫ - ⟪C₁ t (y t), z t⟫ + ⟪h t, y t⟫) μ :=
    (integrable_weak (memLp_of_continuous (hA₁c.clm_apply cp)) (memLp_of_continuous cP) (memLp_of_continuous (hC₁.clm_apply cy))
      (memLp_of_continuous cP) (memLp_of_continuous (hB₁c.clm_apply cz)) (memLp_of_continuous cz)).add
      (integrable_inner_of_memLp (memLp_of_continuous hh) (memLp_of_continuous cy))
  have i3 : Integrable (fun t ↦ ⟪G₁ t (W t), p t⟫ - ⟪W t, B₀ t (z t)⟫ - ⟪C t (w t), z t⟫) μ :=
    integrable_weak (MemLp.clm_apply_continuous cG hW) hW hCw (memLp_of_continuous cp) (memLp_of_continuous (cB.clm_apply cz)) (memLp_of_continuous cz)
  have hsum : ∫ t in Ioc 0 T, ⟪h t, w t⟫ = ∫ t in Ioc 0 T, (⟪h t, w t⟫ - (⟪A₁ t (p t), P t⟫ - ⟪P t, B₁ t (z t)⟫ - ⟪C₁ t (y t), z t⟫ + ⟪h t, y t⟫)
      + (⟪G₁ t (W t), p t⟫ - ⟪W t, B₀ t (z t)⟫ - ⟪C t (w t), z t⟫)) := by
    refine Eq.symm ((integral_add (i1.sub i2) i3).trans ?_)
    have h0 := integral_sub i1 i2
    have h1 : ∫ t in Ioc 0 T, (⟪A₁ t (p t), P t⟫ - ⟪P t, B₁ t (z t)⟫ - ⟪C₁ t (y t), z t⟫ + ⟪h t, y t⟫) = 0 := hdual
    have h2 : ∫ t in Ioc 0 T, (⟪G₁ t (W t), p t⟫ - ⟪W t, B₀ t (z t)⟫ - ⟪C t (w t), z t⟫) = 0 := hweak
    rw [h2, add_zero]
    exact h0.trans (by rw [h1, sub_zero])
  rw [hsum]
  -- the bound of the integrand
  have hWsq : Integrable (fun t ↦ ‖W t‖ ^ 2) μ := hW.norm.integrable_sq
  have hcω : Continuous fun t ↦ ω (δ t) := hω.continuousOn.comp_continuous hδ.continuous fun t ↦ (hδ0 t).le
  have hQ : Integrable (fun t ↦ ω (δ t) ^ 2 * (√r / √(δ t))) μ :=
    (((hcω.pow 2).mul (continuous_const.div hδ.continuous.sqrt fun t ↦ (Real.sqrt_pos.2 (hδ0 t)).ne')).continuousOn.integrableOn_Icc
      (a := 0) (b := T)).mono_set Ioc_subset_Icc_self
  have n1 : Integrable (fun t ↦ ‖w t - y t‖) μ := (mwy.integrable one_le_two).norm
  have n2 : Integrable (fun t ↦ ‖W t - P t‖) μ := (mWP.integrable one_le_two).norm
  have n3 : Integrable (fun t ↦ ‖C t (w t) - C₁ t (w t)‖) μ := (mC.integrable one_le_two).norm
  have hbd : ∀ t ∈ Ioc 0 T, ‖⟪h t, w t⟫ - (⟪A₁ t (p t), P t⟫ - ⟪P t, B₁ t (z t)⟫ - ⟪C₁ t (y t), z t⟫ + ⟪h t, y t⟫)
      + (⟪G₁ t (W t), p t⟫ - ⟪W t, B₀ t (z t)⟫ - ⟪C t (w t), z t⟫)‖ ≤
      (l / 2 * ‖W t‖ ^ 2 + 2 * E / l * (ω (δ t) ^ 2 * (√r / √(δ t)))) + M * (‖w t - y t‖ + ‖W t - P t‖ + ‖C t (w t) - C₁ t (w t)‖) := by
    intro t ht
    have ht' := Ioc_subset_Icc_self ht
    have hN := hen t ht'
    have hNS : E * (√r / √(δ t)) ≤ S₀ := (le_abs_self _).trans (hS₀ t ht')
    have hpn : ‖p t‖ ≤ ‖J₁ (deriv ψ t)‖ + ‖D₁ (ψ t)‖ := norm_add_le _ _
    obtain ⟨hpS, hzS, hpz⟩ := size_bound (norm_nonneg (p t)) hS₀0 hpn hN hNS
    rw [Real.norm_eq_abs]
    refine (pointwise_bound (s := ω (δ t)) (w := w t) (W := W t) (Cw := C t (w t)) (hsymm t) (by rw [eG t ht]; exact dG t ht') (by rw [eB t ht]; exact dB t ht')
      (ha₀ t ht') (hB₁β t) (hC₁γ t) hpS hzS (hm t ht')).trans ?_
    refine add_le_add ?_ le_rfl
    have h2 := young_bound (q := ω (δ t)) (x := ‖W t‖) hl0 hpz
    exact h2.trans (le_of_eq (by ring))
  have hWi : Integrable (fun t ↦ l / 2 * ‖W t‖ ^ 2 + 2 * E / l * (ω (δ t) ^ 2 * (√r / √(δ t)))) μ := (hWsq.const_mul _).add (hQ.const_mul _)
  have hNi : Integrable (fun t ↦ M * (‖w t - y t‖ + ‖W t - P t‖ + ‖C t (w t) - C₁ t (w t)‖)) μ := ((n1.add n2).add n3).const_mul M
  have hfin := norm_integral_le_of_norm_le (hWi.add hNi) ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hbd))
  rw [Real.norm_eq_abs] at hfin
  refine hfin.trans ?_
  have s1 : ∫ t in Ioc 0 T, ((l / 2 * ‖W t‖ ^ 2 + 2 * E / l * (ω (δ t) ^ 2 * (√r / √(δ t)))) +
      M * (‖w t - y t‖ + ‖W t - P t‖ + ‖C t (w t) - C₁ t (w t)‖)) =
      (l / 2 * X + 2 * E / l * ∫ t in Ioc 0 T, ω (δ t) ^ 2 * (√r / √(δ t))) +
      M * ((∫ t in Ioc 0 T, ‖w t - y t‖) + (∫ t in Ioc 0 T, ‖W t - P t‖) + ∫ t in Ioc 0 T, ‖C t (w t) - C₁ t (w t)‖) := by
    refine (integral_add hWi hNi).trans (congrArg₂ _ ?_ ?_)
    · refine (integral_add (hWsq.const_mul _) (hQ.const_mul _)).trans ?_
      rw [integral_const_mul, integral_const_mul]
    · rw [integral_const_mul]
      exact congrArg _ ((integral_add (n1.add n2) n3).trans (congrArg (· + _) (integral_add n1 n2)))
  refine s1.trans_le ?_
  have t1 := integral_norm_le hT mwy hε0 hwε
  have t2 := integral_norm_le hT mWP hε0 hWε
  have t3 := integral_norm_le hT mC hε0 hC₁ε
  have t4 : 2 * E / l * ∫ t in Ioc 0 T, ω (δ t) ^ 2 * (√r / √(δ t)) ≤ η / 4 := by
    have h1 := integral_scale_le hω hδ hδ0 (show 0 < 32 / c by positivity) hT hr.1 hδr hδ'
    have h2 : 2 * (r * ω r) / (32 / c) ≤ r₀ * c / 16 := by
      have h3 : r * ω r ≤ r₀ * 1 := mul_le_mul hr.2 hr1 (hω.nonneg hr.1.le) hr₀0.le
      have h4 : 2 * (r * ω r) / (32 / c) = (r * ω r) * (c / 16) := by field_simp; ring
      rw [h4]
      calc _ ≤ r₀ * 1 * (c / 16) := by gcongr
        _ = _ := by ring
    calc _ ≤ 2 * E / l * (r₀ * c / 16) := by gcongr; exact h1.trans h2
      _ = r₀ * (E * c / (8 * l)) := by field_simp; ring
      _ ≤ r₀ * (E * c / (8 * l) + 1) := by gcongr; linarith
      _ = η / 4 := by rw [hr₀]; field_simp
  have t5 : M * ((∫ t in Ioc 0 T, ‖w t - y t‖) + (∫ t in Ioc 0 T, ‖W t - P t‖) + ∫ t in Ioc 0 T, ‖C t (w t) - C₁ t (w t)‖) ≤ η / 4 := by
    calc _ ≤ M * (ε * (T + 1) + ε * (T + 1) + ε * (T + 1)) := by gcongr
      _ ≤ (M + 1) * (ε * (T + 1) + ε * (T + 1) + ε * (T + 1)) := by gcongr; linarith
      _ = η / 4 := by rw [hε]; field_simp; norm_num
  linarith

/-- A square integrable curve whose pairings with the continuous curves, `0` for `t ≥ T`, vanish is `0`. -/
private theorem ae_eq_zero_of_pairing (hT : 0 ≤ T) (hw : MemLp w 2 (volume.restrict (Ioc 0 T)))
    (hp : ∀ h : ℝ → H, Continuous h → (∀ t, T ≤ t → h t = 0) → ∫ t in (0 : ℝ)..T, ⟪h t, w t⟫ = 0) : w =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  have hi : Integrable w (volume.restrict (Ioc 0 T)) := hw.integrable one_le_two
  have h1 : ∀ᵐ t, t ∈ Ioo 0 T → w t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun g hg hgc hgs ↦ ?_
    · exact (IntegrableOn.mono_set (show IntegrableOn w (Ioc 0 T) volume from hi) Ioo_subset_Ioc_self).locallyIntegrableOn
    have hg0 : ∀ t, t ∉ Ioo 0 T → g t = 0 := fun t ht ↦ image_eq_zero_of_notMem_tsupport fun h ↦ ht (hgs h)
    have h2 : ∫ t, g t • w t = ∫ t in Ioc 0 T, g t • w t := by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioc 0 T
      · simp [indicator_of_mem ht]
      · simp [indicator_of_notMem ht, hg0 t fun h ↦ ht (Ioo_subset_Ioc_self h)]
    rw [h2]
    have hgi : Integrable (fun t ↦ g t • w t) (volume.restrict (Ioc 0 T)) := by
      obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg.continuous
      exact hi.bdd_smul M hg.continuous.aestronglyMeasurable (Eventually.of_forall hM)
    refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hgi fun x ↦ ?_
    have h3 := hp (fun t ↦ g t • x) (hg.continuous.smul continuous_const) fun t ht ↦ by
      rw [hg0 t fun h ↦ absurd h.2 (not_lt.2 ht), zero_smul]
    rw [intervalIntegral.integral_of_le hT] at h3
    refine Eq.trans ?_ h3
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp [inner_smul_left, inner_smul_right]
  rw [EventuallyEq, ← restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioo]
  exact h1

/-- **Uniqueness under Osgood's condition in time, with terms of lower order.** -/
theorem ae_eq_zero_lower (hω : IsModulus ω) (hO : Osgood ω) (hT : 0 ≤ T) (hc : 0 < c) (hτ : 0 < τ) (hJ : Function.Injective J)
    (hG : Coefficients ω T c J D G) (hL : LowerOrder ω T γ B C)
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) (hW : MemLp W 2 (volume.restrict (Ioc 0 T)))
    (hsol : IsWeakSolutionLower J D G B C T τ w W) (hlim : IsEnergyLimit J D T w W) : w =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
  ae_eq_zero_of_pairing hT hw fun _ hh hhT ↦ integral_inner_eq_zero_lower hω hO hT hc hτ hJ hG hL hw hW hsol hlim hh hhT

omit [CompleteSpace H] in
private theorem lowerOrder_zero (hω : IsModulus ω) : LowerOrder ω T 0 (fun _ ↦ (0 : H →L[ℝ] H)) fun _ ↦ 0 :=
  ⟨fun _ _ _ _ ↦ by simpa using hω.nonneg (abs_nonneg _), fun _ _ ↦ by simp, fun _ ↦ by simpa using aestronglyMeasurable_const⟩

omit [CompleteSpace H] in
private theorem isWeakSolutionLower_zero (hsol : IsWeakSolution J D G T τ W) :
    IsWeakSolutionLower J D G (fun _ ↦ 0) (fun _ ↦ 0) T τ w W := fun e k h1 h2 h3 ↦ by
  simpa using hsol e k h1 h2 h3

/-- **The pairing vanishes.** -/
theorem integral_inner_eq_zero (hω : IsModulus ω) (hO : Osgood ω) (hT : 0 ≤ T) (hc : 0 < c) (hτ : 0 < τ) (hJ : Function.Injective J)
    (hG : Coefficients ω T c J D G) (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) (hW : MemLp W 2 (volume.restrict (Ioc 0 T)))
    (hsol : IsWeakSolution J D G T τ W) (hlim : IsEnergyLimit J D T w W)
    {h : ℝ → H} (hh : Continuous h) (hhT : ∀ t, T ≤ t → h t = 0) : ∫ t in (0 : ℝ)..T, ⟪h t, w t⟫ = 0 :=
  integral_inner_eq_zero_lower hω hO hT hc hτ hJ hG (lowerOrder_zero hω) hw hW (isWeakSolutionLower_zero hsol) hlim hh hhT

/-- **Uniqueness under Osgood's condition in time.** -/
theorem ae_eq_zero (hω : IsModulus ω) (hO : Osgood ω) (hT : 0 ≤ T) (hc : 0 < c) (hτ : 0 < τ) (hJ : Function.Injective J)
    (hG : Coefficients ω T c J D G) (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) (hW : MemLp W 2 (volume.restrict (Ioc 0 T)))
    (hsol : IsWeakSolution J D G T τ W) (hlim : IsEnergyLimit J D T w W) : w =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
  ae_eq_zero_of_pairing hT hw fun _ hh hhT ↦ integral_inner_eq_zero hω hO hT hc hτ hJ hG hw hW hsol hlim hh hhT

end Lorentz.OsgoodDuality
