import Lorentz.OsgoodDuality.Main
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Instances of the setting

Programme target `T-lor-osgood-duality`.

**With infinitely many degrees of freedom**: `coefficients_operator`, for `H = H₀ ⊕ H₀` and `a = 1 + logModulus |t| M`, `M` symmetric, `0 ≤ M ≤ 1`. For `H₀ = L²(S¹)`,
`D₀ = ∂_x`, `M` the multiplication by `m(x)`, it is `∂_t² w = ∂_x (a ∂_x w)`. Only the hypotheses on the coefficients are proved for it here.

**With one degree of freedom**: these instances test the definitions and not the strength of the theorem, as in this case uniqueness holds for every bounded
coefficient, without Osgood's condition. `H = ℂ`, `𝒱 = ℝ`, `J e = e`, `D e = e i`, `G t z = -re z + a(t) (im z) i`. The equation is `u'' + a u = 0`.

* `coefficients_osc`: for `a t = 1 + logModulus |t|`, which is not Lipschitz at `0`, the hypotheses on the coefficients hold with the modulus
  `s log (1/s)`, which satisfies Osgood's condition.
* `isWeakSolution_osc`: a classical solution with `u'(0) = 0` is a weak solution. The weak equation contains the condition on the first derivative at `t = 0`, and
  not the condition on `u`.
* `osc_eq_zero`: the theorem applied to a classical solution with zero data.
* `cos_isWeakSolution`: `cos` is a weak solution for `a = 1`; so the hypothesis `IsEnergyLimit` (which contains `w = 0` at `t = 0`) cannot be removed
  (`not_isEnergyLimit_cos`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Lorentz.OsgoodDuality

/-- The time part. -/
def oscJ : ℝ →ₗ[ℝ] ℂ := Complex.ofRealCLM

/-- The space part. -/
def oscD : ℝ →ₗ[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℝ Complex.I : ℝ →L[ℝ] ℂ)

/-- The coefficients `diag (-1, a)`. -/
def oscG (a : ℝ → ℝ) (t : ℝ) : ℂ →L[ℝ] ℂ := -(Complex.reCLM.smulRight (1 : ℂ)) + a t • Complex.imCLM.smulRight Complex.I

/-- The gradient of `u`. -/
def oscW (u : ℝ → ℝ) (t : ℝ) : ℂ := oscJ (deriv u t) + oscD (u t)

@[simp] theorem oscJ_apply (e : ℝ) : oscJ e = (e : ℂ) := rfl

@[simp] theorem oscD_apply (e : ℝ) : oscD e = e * Complex.I := by simp [oscD]

theorem oscG_apply (a : ℝ → ℝ) (t : ℝ) (z : ℂ) : oscG a t z = ⟨-z.re, a t * z.im⟩ := by
  apply Complex.ext <;> simp [oscG]

theorem inner_eq (z z' : ℂ) : ⟪z, z'⟫ = z.re * z'.re + z.im * z'.im := by
  rw [Complex.inner]; simp; ring

variable {T : ℝ}

/-- **The hypotheses on the coefficients hold for a coefficient which is not Lipschitz.** -/
theorem coefficients_osc : Coefficients logModulus T 1 oscJ oscD (oscG fun t ↦ 1 + logModulus |t|) where
  modulus s _ t _ := by
    have h1 : oscG (fun t ↦ 1 + logModulus |t|) t - oscG (fun t ↦ 1 + logModulus |t|) s =
        (logModulus |t| - logModulus |s|) • Complex.imCLM.smulRight Complex.I := by
      simp only [oscG]; module
    rw [h1, norm_smul, ContinuousLinearMap.norm_smulRight_apply, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_im_le_norm z)).trans (isConcaveModulus_logModulus.abs_sub_le t s)
  symm t _ x y := by simp only [oscG_apply, inner_eq]; ring
  time t _ e := by simp [oscG_apply, sq]
  space t _ e := by
    have h1 := isConcaveModulus_logModulus.isModulus.nonneg (abs_nonneg t)
    simp only [oscG_apply, inner_eq, oscD_apply, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp
    nlinarith [sq_nonneg e, mul_nonneg h1 (sq_nonneg e)]

/-- **A classical solution with `u'(0) = 0` is a weak solution.** -/
theorem isWeakSolution_osc {a u : ℝ → ℝ} (hT : 0 ≤ T) (ha : Continuous a) (hu : ContDiff ℝ 2 u) (h0 : deriv u 0 = 0)
    (heq : ∀ t ∈ Icc 0 T, deriv (deriv u) t = -(a t * u t)) {τ : ℝ} : IsWeakSolution oscJ oscD (oscG a) T τ (oscW u) := by
  intro e c hc _ hcT
  have hu' : ContDiff ℝ 1 (deriv u) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hu
    exact hu.2.2
  have hc1 := hc.continuous_deriv (by norm_num)
  have huc := hu.continuous
  have hu'c := hu'.continuous
  have hcc := hc.continuous
  have h1 : ∀ t ∈ uIcc 0 T, HasDerivAt (fun t ↦ -(deriv u t * c t) * e)
      ⟪oscG a t (oscW u t), deriv c t • oscJ e + c t • oscD e⟫ t := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have d1 := (hu'.differentiable one_ne_zero t).hasDerivAt
    have d2 := (hc.differentiable two_ne_zero t).hasDerivAt
    refine ((d1.mul d2).neg.mul_const e).congr_deriv ?_
    rw [heq t ht]
    simp [oscG_apply, oscW]
    ring
  have h2 : (fun t ↦ ⟪oscG a t (oscW u t), deriv c t • oscJ e + c t • oscD e⟫) =
      fun t ↦ -(deriv u t) * (deriv c t * e) + a t * u t * (c t * e) := by
    funext t; simp [oscG_apply, oscW]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (by rw [h2]; exact (by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp [h0, hcT T le_rfl]

/-- A function of class `C¹`, `0` at `0`, is an energy limit: one term is enough. -/
theorem isEnergyLimit_osc {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (h0 : u 0 = 0) : IsEnergyLimit oscJ oscD T (fun t ↦ oscJ (u t)) (oscW u) := by
  refine fun ε hε ↦ ⟨1, fun _ ↦ 1, fun _ ↦ u, fun _ ↦ hu, fun _ ↦ h0, ?_, ?_⟩
  · simpa using hε.le
  · simpa [oscW] using hε.le

theorem memLp_osc {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) : MemLp (fun t ↦ oscJ (u t)) 2 (volume.restrict (Ioc 0 T)) ∧
    MemLp (oscW u) 2 (volume.restrict (Ioc 0 T)) := by
  have huc := hu.continuous
  have huc' := hu.continuous_deriv le_rfl
  refine ⟨memLp_of_continuous (by simp only [oscJ_apply]; fun_prop), memLp_of_continuous ?_⟩
  change Continuous fun t ↦ oscJ (deriv u t) + oscD (u t)
  simp only [oscJ_apply, oscD_apply]
  fun_prop

/-- **The theorem, applied**: a classical solution of `u'' + (1 + |t| log (1/|t|)) u = 0` with zero data is zero. -/
theorem osc_eq_zero (hT : 0 < T) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (h0 : u 0 = 0) (h1 : deriv u 0 = 0)
    (heq : ∀ t ∈ Icc 0 T, deriv (deriv u) t = -((1 + logModulus |t|) * u t)) : ∀ t ∈ Icc 0 T, u t = 0 := by
  have hω := isConcaveModulus_logModulus.isModulus
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have h2 := ae_eq_zero hω osgood_logModulus hT.le one_pos one_pos (fun x y h ↦ Complex.ofReal_injective h) coefficients_osc
    (memLp_osc hu1).1 (memLp_osc hu1).2 (isWeakSolution_osc hT.le (continuous_const.add hω.continuous_abs) hu h1 heq) (isEnergyLimit_osc hu1 h0)
  rw [restrict_Ioc_eq_restrict_Icc] at h2
  have h3 : EqOn (fun t ↦ oscJ (u t)) 0 (Icc 0 T) :=
    Measure.eqOn_Icc_of_ae_eq volume hT.ne h2 (by simp only [oscJ_apply]; have := hu.continuous; fun_prop) continuousOn_const
  intro t ht
  simpa using h3 ht

/-- `cos` is a weak solution for the constant coefficient `1`: the weak equation alone does not give `w = 0`. -/
theorem cos_isWeakSolution (hT : 0 ≤ T) {τ : ℝ} : IsWeakSolution oscJ oscD (oscG fun _ ↦ 1) T τ (oscW Real.cos) :=
  isWeakSolution_osc hT continuous_const Real.contDiff_cos (by simp) fun t _ ↦ by simp [Real.deriv_cos', deriv.fun_neg]

/-- So the hypothesis of energy limit does not hold for `cos`, and cannot be removed from the theorem. -/
theorem not_isEnergyLimit_cos (hT : 0 < T) : ¬ IsEnergyLimit oscJ oscD T (fun t ↦ oscJ (Real.cos t)) (oscW Real.cos) := by
  intro h
  have hG : Coefficients (fun s ↦ s) T 1 oscJ oscD (oscG fun _ ↦ 1) :=
    { modulus := fun s _ t _ ↦ by simp [oscG]
      symm := fun t _ x y ↦ by simp only [oscG_apply, inner_eq]; ring
      time := fun t _ e ↦ by simp [oscG_apply, sq]
      space := fun t _ e ↦ by simp [oscG_apply, sq] }
  have h2 := ae_eq_zero isConcaveModulus_id.isModulus osgood_id hT.le one_pos one_pos (fun x y h ↦ Complex.ofReal_injective h) hG
    (memLp_osc Real.contDiff_cos).1 (memLp_osc Real.contDiff_cos).2 (cos_isWeakSolution hT.le) h
  rw [restrict_Ioc_eq_restrict_Icc] at h2
  have h3 := Measure.eqOn_Icc_of_ae_eq volume hT.ne h2 (by simp only [oscJ_apply]; fun_prop) continuousOn_const ⟨le_rfl, hT.le⟩
  simp at h3

/-! ## Infinitely many degrees of freedom -/

section Operator

variable {𝒱 H₀ : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱] [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

/-- The sum of two copies of `H₀`: the time part and the space part. -/
abbrev PairSpace (H₀ : Type*) := WithLp 2 (H₀ × H₀)

/-- The time part. -/
def pairFst : PairSpace H₀ →L[ℝ] H₀ := ContinuousLinearMap.fst ℝ H₀ H₀ ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ H₀ H₀ : PairSpace H₀ →L[ℝ] H₀ × H₀)

/-- The space part. -/
def pairSnd : PairSpace H₀ →L[ℝ] H₀ := ContinuousLinearMap.snd ℝ H₀ H₀ ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ H₀ H₀ : PairSpace H₀ →L[ℝ] H₀ × H₀)

/-- `J e = (J₀ e, 0)`. -/
def pairJ (J₀ : 𝒱 →ₗ[ℝ] H₀) : 𝒱 →ₗ[ℝ] PairSpace H₀ := (WithLp.linearEquiv 2 ℝ (H₀ × H₀)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ H₀ H₀ ∘ₗ J₀

/-- `D e = (0, D₀ e)`. -/
def pairD (D₀ : 𝒱 →ₗ[ℝ] H₀) : 𝒱 →ₗ[ℝ] PairSpace H₀ := (WithLp.linearEquiv 2 ℝ (H₀ × H₀)).symm.toLinearMap ∘ₗ LinearMap.inr ℝ H₀ H₀ ∘ₗ D₀

/-- The diagonal operator. -/
def pairOp (A B : H₀ →L[ℝ] H₀) : PairSpace H₀ →L[ℝ] PairSpace H₀ :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ H₀ H₀).symm : H₀ × H₀ →L[ℝ] PairSpace H₀) ∘L ((A ∘L pairFst).prod (B ∘L pairSnd))

theorem pairOp_inner (A B : H₀ →L[ℝ] H₀) (x y : PairSpace H₀) : ⟪pairOp A B x, y⟫ = ⟪A x.fst, y.fst⟫ + ⟪B x.snd, y.snd⟫ := by
  rw [WithLp.prod_inner_apply]; rfl

/-- **The hypotheses on the coefficients hold with infinitely many degrees of freedom**: `a = 1 + logModulus |t| M`, `M` any symmetric bounded operator with
`0 ≤ M ≤ 1`, for instance the multiplication by a function `m(x)`, which couples the modes; `J₀`, `D₀` any linear maps, for instance `D₀ = ∂_x`, which is not
bounded. -/
theorem coefficients_operator (J₀ D₀ : 𝒱 →ₗ[ℝ] H₀) (M : H₀ →L[ℝ] H₀) (hM : ‖M‖ ≤ 1) (hs : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) (hp : ∀ x, 0 ≤ ⟪M x, x⟫) (T : ℝ) :
    Coefficients logModulus T 1 (pairJ J₀) (pairD D₀) (fun t ↦ pairOp (-1) (1 + logModulus |t| • M)) where
  modulus s _ t _ := by
    have h1 : ∀ x : PairSpace H₀, (pairOp (-1 : H₀ →L[ℝ] H₀) (1 + logModulus |t| • M) - pairOp (-1 : H₀ →L[ℝ] H₀) (1 + logModulus |s| • M) : PairSpace H₀ →L[ℝ] PairSpace H₀) x =
        WithLp.toLp 2 (0, (logModulus |t| - logModulus |s|) • M x.snd) := by
      intro x
      have : ∀ A B : H₀ →L[ℝ] H₀, pairOp A B x = WithLp.toLp 2 (A x.fst, B x.snd) := fun _ _ ↦ rfl
      rw [sub_apply, this, this, ← WithLp.toLp_sub, Prod.mk_sub_mk]
      congr 2
      · simp
      · simp [sub_smul]
    refine (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg (logModulus |t| - logModulus |s|)) fun x ↦ ?_).trans (isConcaveModulus_logModulus.abs_sub_le t s)
    rw [h1, WithLp.prod_norm_eq_of_L2]
    change √(‖(0 : H₀)‖ ^ 2 + ‖(logModulus |t| - logModulus |s|) • M x.snd‖ ^ 2) ≤ _
    rw [norm_zero, norm_smul, Real.norm_eq_abs]
    have h2 : ‖M x.snd‖ ≤ ‖x‖ := by
      refine (M.le_of_opNorm_le hM _).trans ?_
      rw [one_mul, WithLp.prod_norm_eq_of_L2]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x.fst‖])
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity)]
    gcongr
  symm t _ x y := by
    rw [pairOp_inner, ← real_inner_comm x (pairOp (-1) (1 + logModulus |t| • M) y), pairOp_inner]
    simp only [add_apply, smul_apply, inner_add_left, inner_smul_left, neg_apply, one_apply_eq_self, inner_neg_left]
    rw [hs, real_inner_comm y.fst, real_inner_comm y.snd, real_inner_comm (M y.snd) x.snd]
  time t _ e := by
    rw [pairOp_inner]
    have h : ‖pairJ J₀ e‖ ^ 2 = ‖J₀ e‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [pairJ]
    rw [h]; simp [pairJ]
  space t _ e := by
    rw [pairOp_inner]
    have h : ‖pairD D₀ e‖ ^ 2 = ‖D₀ e‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [pairD]
    have h1 := mul_nonneg (isConcaveModulus_logModulus.isModulus.nonneg (abs_nonneg t)) (hp (D₀ e))
    rw [h]; simp [pairD, inner_add_left, inner_smul_left]
    exact h1

end Operator

end Lorentz.OsgoodDuality
