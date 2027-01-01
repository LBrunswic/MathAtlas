import Causal.TransportHolder.Mollify

/-!
# The equation of `w²`, for a weak solution `w` of `∂ₜw + div(f w) + h₁ = 0`

Programme target `T-loc-transport-holder`, the key step. **No label is marked**: there is no paper and no ledger.

`V = ℝ × E`, `w : V → ℝ` and `f : V → E` continuous, Hölder in `x` near a ball, of exponents `a` and `b`, with `2a + b > 1`.

* `IsTest χ W`: a test function, `C^∞`, with compact support in `W`.
* `norm_moll_sub_le`, `abs_fderiv_moll_le`, `norm_commutator_le`: with the oscillations `α` of `w` and `β` of `f` on the support of the kernel, `|W - w| ≤ α`, `|dW(0, e)| ≤ α (C/ε) ‖e‖`,
  `‖(w f)_ε - W F‖ ≤ 2 α β` (Constantin, E and Titi). `α` is of size `ε^a` and `β` of size `ε^b`.
* `integral_sq_moll`: the exact identity for the mollified functions.
* **`integral_sq_fderiv`**: `∫ w² dψ(1, f) = 2 ∫ ψ w h₁ + ∫ ψ w² h₂` for `ψ` of class `C¹` with support in the ball, where `h₂ = div f`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory Measure
open scoped ContDiff

noncomputable section

namespace Causal.HolderTransport

/-- A test function on `W`: of class `C^∞`, with compact support in `W`. -/
structure IsTest {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ψ : V → ℝ) (W : Set V) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  subset : tsupport ψ ⊆ W

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure (ℝ × E)} [μ.IsAddHaarMeasure] {k : ℝ × E → ℝ} {δ ε C : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-! ### The estimates -/

omit [CompleteSpace X] in
private theorem integral_sub3 {S : Type*} [MeasurableSpace S] {μ : Measure S} {F₁ F₂ F₃ F₄ : S → X} (i₁ : Integrable F₁ μ) (i₂ : Integrable F₂ μ) (i₃ : Integrable F₃ μ) (i₄ : Integrable F₄ μ) :
    ∫ z, (F₁ z - F₂ z - F₃ z - F₄ z) ∂μ = ∫ z, F₁ z ∂μ - ∫ z, F₂ z ∂μ - ∫ z, F₃ z ∂μ - ∫ z, F₄ z ∂μ := by
  rw [integral_sub (f := fun z ↦ F₁ z - F₂ z - F₃ z) ((i₁.sub i₂).sub i₃) i₄, integral_sub (f := fun z ↦ F₁ z - F₂ z) (i₁.sub i₂) i₃, integral_sub i₁ i₂]

omit [CompleteSpace X] in
theorem IsKernel.integrable_smul (hk : IsKernel μ k δ ε C) {G : ℝ × E → X} (hG : Continuous G) : Integrable (fun y ↦ k y • G y) μ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  exact integrable_kernel_smul hk.contDiff.continuous hk.compact hG

theorem IsKernel.integrable (hk : IsKernel μ k δ ε C) : Integrable k μ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  exact hk.contDiff.continuous.integrable_of_hasCompactSupport hk.compact

/-- A mean value is in every ball which contains the values. -/
theorem IsKernel.norm_integral_sub_le (hk : IsKernel μ k δ ε C) {G : ℝ × E → X} (hG : Continuous G) {c : X} {α : ℝ} (h : ∀ y ∈ tsupport k, ‖G y - c‖ ≤ α) :
    ‖(∫ y, k y • G y ∂μ) - c‖ ≤ α := by
  have h1 : (∫ y, k y • G y ∂μ) - c = ∫ y, k y • (G y - c) ∂μ := by
    simp only [smul_sub]
    rw [integral_sub (hk.integrable_smul hG) (hk.integrable.smul_const c), integral_smul_const, hk.integral_eq, one_smul]
  rw [h1]
  have h2 : ∫ y, k y * α ∂μ = α := by rw [integral_mul_const, hk.integral_eq, one_mul]
  refine (norm_integral_le_of_norm_le (hk.integrable.mul_const α) (Eventually.of_forall fun y ↦ ?_)).trans_eq h2
  rw [norm_smul, Real.norm_of_nonneg (hk.nonneg y)]
  by_cases hy : y ∈ tsupport k
  · exact mul_le_mul_of_nonneg_left (h y hy) (hk.nonneg y)
  · simp [image_eq_zero_of_notMem_tsupport hy]

theorem norm_moll_sub_le (hk : IsKernel μ k δ ε C) {F : ℝ × E → X} (hF : Continuous F) {z : ℝ × E} {α : ℝ}
    (h : ∀ y ∈ tsupport k, ‖F (z - y) - F z‖ ≤ α) : ‖moll μ k F z - F z‖ ≤ α :=
  hk.norm_integral_sub_le (G := fun y ↦ F (z - y)) (by fun_prop) h

theorem norm_moll_le (hk : IsKernel μ k δ ε C) {F : ℝ × E → X} (hF : Continuous F) {z : ℝ × E} {M : ℝ} (h : ∀ y, ‖F y‖ ≤ M) : ‖moll μ k F z‖ ≤ M := by
  have := hk.norm_integral_sub_le (G := fun y ↦ F (z - y)) (by fun_prop) (c := 0) (α := M) fun y _ ↦ by simpa using h _
  simpa [moll] using this

theorem norm_adj_sub_le (hk : IsKernel μ k δ ε C) {F : ℝ × E → X} (hF : Continuous F) {z : ℝ × E} {c : X} {α : ℝ}
    (h : ∀ y ∈ tsupport k, ‖F (z + y) - c‖ ≤ α) : ‖adj μ k F z - c‖ ≤ α :=
  hk.norm_integral_sub_le (G := fun y ↦ F (z + y)) (by fun_prop) h

/-- The derivative of a kernel in `x`, with a vector which depends on the point. -/
theorem IsKernel.abs_integral_fderiv_le (hk : IsKernel μ k δ ε C) {G : ℝ × E → ℝ} {e : ℝ × E → E} {α β : ℝ} (hα : 0 ≤ α)
    (h : ∀ y ∈ tsupport k, |G y| ≤ α) (he : ∀ y ∈ tsupport k, ‖e y‖ ≤ β) : |∫ y, fderiv ℝ k y (0, e y) * G y ∂μ| ≤ α * (C / ε * β) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  by_cases hne : (tsupport k).Nonempty
  swap
  · have h0 : tsupport k = ∅ := not_nonempty_iff_eq_empty.1 hne
    have h1 := hk.integral_eq
    have h2 : ∀ y, k y = 0 := fun y ↦ image_eq_zero_of_notMem_tsupport (by simp [h0])
    simp [h2] at h1
  obtain ⟨y₀, hy₀⟩ := hne
  have hβ : 0 ≤ β := (norm_nonneg _).trans (he _ hy₀)
  have hd : Continuous fun y ↦ ‖(fderiv ℝ k y).comp (.inr ℝ ℝ E)‖ := ((hk.contDiff.continuous_fderiv (by simp)).clm_comp continuous_const).norm
  have hdc : HasCompactSupport fun y ↦ ‖(fderiv ℝ k y).comp (.inr ℝ ℝ E)‖ := (hk.compact.fderiv ℝ).mono fun z hz h ↦ hz (by simp only [h]; simp)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hd.integrable_of_hasCompactSupport hdc).mul_const (β * α)) (Eventually.of_forall fun y ↦ ?_)).trans ?_
  · by_cases hy : y ∈ tsupport k
    · rw [norm_mul, ← mul_assoc]
      refine mul_le_mul ?_ (h y hy) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hβ)
      exact (((fderiv ℝ k y).comp (.inr ℝ ℝ E)).le_opNorm (e y)).trans (mul_le_mul_of_nonneg_left (he y hy) (norm_nonneg _))
    · have : fderiv ℝ k y = 0 := by
        by_contra hc; exact hy (support_fderiv_subset ℝ hc)
      simp [this]
  · rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right hk.deriv_le (mul_nonneg hβ hα)).trans_eq (by ring)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem IsKernel.continuous_fderiv_apply (hk : IsKernel μ k δ ε C) (v : ℝ × E) : Continuous fun y ↦ fderiv ℝ k y v :=
  (hk.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const

theorem IsKernel.integral_fderiv_sub (hk : IsKernel μ k δ ε C) {G : ℝ × E → ℝ} (hG : Continuous G) (c : ℝ) (v : ℝ × E) :
    ∫ y, fderiv ℝ k y v * G y ∂μ = ∫ y, fderiv ℝ k y v * (G y - c) ∂μ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  have hd := hk.continuous_fderiv_apply v
  have hdc : HasCompactSupport fun y ↦ fderiv ℝ k y v := (hk.compact.fderiv ℝ).mono fun z hz h ↦ hz (by simp only [h]; rfl)
  simp only [mul_sub]
  rw [integral_sub (f := fun y ↦ fderiv ℝ k y v * G y) ((hd.mul hG).integrable_of_hasCompactSupport hdc.mul_right)
    ((hd.integrable_of_hasCompactSupport hdc).mul_const c), integral_mul_const, integral_fderiv_eq_zero (hk.contDiff.of_le (by simp)) hk.compact, zero_mul, sub_zero]

theorem abs_fderiv_moll_le (hk : IsKernel μ k δ ε C) {w : ℝ × E → ℝ} (hw : Continuous w) {z : ℝ × E} {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ y ∈ tsupport k, |w (z - y) - w z| ≤ α) (e : E) : |fderiv ℝ (moll μ k w) z (0, e)| ≤ α * (C / ε * ‖e‖) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨A, h1, h2⟩ := hasFDerivAt_moll (μ := μ) hk.contDiff hk.compact hw z
  rw [h1.fderiv, h2]
  simp only [smul_eq_mul]
  rw [hk.integral_fderiv_sub (G := fun y ↦ w (z - y)) (by fun_prop) (w z)]
  exact hk.abs_integral_fderiv_le (G := fun y ↦ w (z - y) - w z) (e := fun _ ↦ e) hα h fun _ _ ↦ le_rfl

/-- **The commutator of Constantin, E and Titi**: `‖(w f)_ε - w_ε f_ε‖ ≤ 2 α β`, at a point where the oscillations are `α` and `β`. -/
theorem norm_commutator_le (hk : IsKernel μ k δ ε C) {w : ℝ × E → ℝ} (hw : Continuous w) {f : ℝ × E → E} (hf : Continuous f) {z : ℝ × E} {α β : ℝ}
    (hα : 0 ≤ α) (h : ∀ y ∈ tsupport k, |w (z - y) - w z| ≤ α) (h' : ∀ y ∈ tsupport k, ‖f (z - y) - f z‖ ≤ β) :
    ‖moll μ k (fun z ↦ w z • f z) z - moll μ k w z • moll μ k f z‖ ≤ 2 * (α * β) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hw' : Continuous fun y ↦ w (z - y) := by fun_prop
  have hf' : Continuous fun y ↦ f (z - y) := by fun_prop
  have h1 : moll μ k (fun z ↦ w z • f z) z - moll μ k w z • moll μ k f z =
      (∫ y, k y • ((w (z - y) - w z) • (f (z - y) - f z)) ∂μ) - (moll μ k w z - w z) • (moll μ k f z - f z) := by
    have h2 : ∫ y, k y • ((w (z - y) - w z) • (f (z - y) - f z)) ∂μ = moll μ k (fun z ↦ w z • f z) z - w z • moll μ k f z - moll μ k w z • f z + w z • f z := by
      have i1 := hk.integrable_smul (hw'.smul hf')
      have i2 := (hk.integrable_smul hf').smul (w z)
      have i3 := (hk.integrable_smul hw').smul_const (f z)
      have i4 := hk.integrable.smul_const (w z • f z)
      have e1 : ∀ y, k y • ((w (z - y) - w z) • (f (z - y) - f z)) =
          k y • (w (z - y) • f (z - y)) - w z • (k y • f (z - y)) - (k y • w (z - y)) • f z - -(k y • (w z • f z)) := fun y ↦ by
        simp only [smul_eq_mul]; module
      rw [integral_congr_ae (Eventually.of_forall e1), integral_sub3 i1 (F₂ := fun y ↦ w z • (k y • f (z - y))) i2 i3 (F₄ := fun y ↦ -(k y • (w z • f z))) i4.neg, integral_neg, sub_neg_eq_add,
        integral_smul, integral_smul_const, integral_smul_const, hk.integral_eq, one_smul]
      rfl
    rw [h2]; module
  have h3 : ‖∫ y, k y • ((w (z - y) - w z) • (f (z - y) - f z)) ∂μ‖ ≤ α * β := by
    have := hk.norm_integral_sub_le (G := fun y ↦ (w (z - y) - w z) • (f (z - y) - f z)) (by fun_prop) (c := 0) (α := α * β) fun y hy ↦ by
      rw [sub_zero, norm_smul]
      exact mul_le_mul (h y hy) (h' y hy) (norm_nonneg _) hα
    simpa using this
  have h4 : ‖(moll μ k w z - w z) • (moll μ k f z - f z)‖ ≤ α * β := by
    rw [norm_smul]
    exact mul_le_mul (norm_moll_sub_le hk hw h) (norm_moll_sub_le hk hf h') (norm_nonneg _) hα
  rw [h1]
  linarith [norm_sub_le (∫ y, k y • ((w (z - y) - w z) • (f (z - y) - f z)) ∂μ) ((moll μ k w z - w z) • (moll μ k f z - f z))]

/-! ### The identity for the mollified functions -/

theorem moll_pair (hk : IsKernel μ k δ ε C) {w : ℝ × E → ℝ} (hw : Continuous w) {g : ℝ × E → E} (hg : Continuous g) (z : ℝ × E) :
    moll μ k (fun z ↦ (w z, g z)) z = (moll μ k w z, moll μ k g z) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  unfold moll
  exact integral_pair (hk.integrable_smul (G := fun y ↦ w (z - y)) (by fun_prop)) (hk.integrable_smul (G := fun y ↦ g (z - y)) (by fun_prop))

/-- **The identity for the mollified functions.** With `W = w_ε`, `F = f_ε` and `R = (w f)_ε - W F`:
`∫ W² dψ(1, F) = 2 ∫ (ψ W)~ h₁ + ∫ (ψ W²)~ h₂ - 2 ∫ (W dψ(0, R) + ψ dW(0, R))`, with `χ~ = adj k χ`. -/
theorem integral_sq_moll (hk : IsKernel μ k δ ε C) {w : ℝ × E → ℝ} (hw : Continuous w) {f : ℝ × E → E} (hf : Continuous f) {h₁ h₂ ψ : ℝ × E → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (e1 : ∫ z, fderiv ℝ (adj μ k fun z ↦ ψ z * moll μ k w z) z (w z, w z • f z) ∂μ = ∫ z, adj μ k (fun z ↦ ψ z * moll μ k w z) z * h₁ z ∂μ)
    (e2 : ∫ z, fderiv ℝ (adj μ k fun z ↦ ψ z * moll μ k w z ^ 2) z (0, f z) ∂μ = -∫ z, adj μ k (fun z ↦ ψ z * moll μ k w z ^ 2) z * h₂ z ∂μ) :
    ∫ z, moll μ k w z ^ 2 * fderiv ℝ ψ z (1, moll μ k f z) ∂μ =
      2 * ∫ z, adj μ k (fun z ↦ ψ z * moll μ k w z) z * h₁ z ∂μ + ∫ z, adj μ k (fun z ↦ ψ z * moll μ k w z ^ 2) z * h₂ z ∂μ -
      2 * ∫ z, (moll μ k w z * fderiv ℝ ψ z (0, moll μ k (fun z ↦ w z • f z) z - moll μ k w z • moll μ k f z) +
        ψ z * fderiv ℝ (moll μ k w) z (0, moll μ k (fun z ↦ w z • f z) z - moll μ k w z • moll μ k f z)) ∂μ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set W := moll μ k w with hWdef
  set F := moll μ k f with hFdef
  set G := moll μ k fun z ↦ w z • f z with hGdef
  have hW : ContDiff ℝ 1 W := (contDiff_moll hk.contDiff hk.compact hw).of_le (by simp)
  have hFc : Continuous F := (contDiff_moll (μ := μ) hk.contDiff hk.compact hf).continuous
  have hGc : Continuous G := (contDiff_moll (μ := μ) hk.contDiff hk.compact (hw.smul hf)).continuous
  have hkc := hk.contDiff.continuous
  have hχ : ContDiff ℝ 1 fun z ↦ ψ z * W z := hψ.mul hW
  have hχ' : ContDiff ℝ 1 fun z ↦ ψ z * W z ^ 2 := hψ.mul (hW.pow 2)
  have hχc : HasCompactSupport fun z ↦ ψ z * W z := hψc.mul_right
  have hχc' : HasCompactSupport fun z ↦ ψ z * W z ^ 2 := hψc.mul_right
  have hdψ := hψ.continuous_fderiv one_ne_zero
  have hdW := hW.continuous_fderiv one_ne_zero
  have hdψ0 : ∀ z ∉ tsupport ψ, fderiv ℝ ψ z = 0 := fun z hz ↦ by
    by_contra hc; exact hz (support_fderiv_subset ℝ hc)
  have hd : ∀ z v, fderiv ℝ (fun z ↦ ψ z * W z) z v = W z * fderiv ℝ ψ z v + ψ z * fderiv ℝ W z v := fun z v ↦ by
    rw [fderiv_fun_mul (hψ.differentiable one_ne_zero z) (hW.differentiable one_ne_zero z)]
    simp; ring
  have hd' : ∀ z v, fderiv ℝ (fun z ↦ ψ z * W z ^ 2) z v = W z ^ 2 * fderiv ℝ ψ z v + 2 * (ψ z * W z * fderiv ℝ W z v) := fun z v ↦ by
    have h1 := (hψ.differentiable one_ne_zero z).hasFDerivAt.mul ((hW.differentiable one_ne_zero z).hasFDerivAt.pow 2)
    have h2 : fderiv ℝ (fun z ↦ ψ z * W z ^ 2) z = _ := h1.fderiv
    rw [h2]
    simp; ring
  rw [← integral_fderiv_moll hkc hk.compact hχ hχc (hw.prodMk (hw.smul hf))] at e1
  rw [← integral_fderiv_moll hkc hk.compact hχ' hχc' (continuous_const.prodMk hf)] at e2
  have e3 := integral_fderiv_eq_zero (μ := μ) hχ' hχc' (1, 0)
  have h0 : ∀ z, moll μ k (fun _ ↦ (0 : ℝ)) z = 0 := fun z ↦ by simp [moll]
  simp only [moll_pair hk hw (hw.smul hf), moll_pair hk continuous_const hf, h0, hd, hd', ← hWdef, ← hFdef, ← hGdef] at e1 e2 e3
  have hi : ∀ {H : ℝ × E → ℝ}, Continuous H → (∀ z ∉ tsupport ψ, H z = 0) → Integrable H μ := fun hH h ↦
    hH.integrable_of_hasCompactSupport (HasCompactSupport.intro hψc.isCompact h)
  have hz : ∀ z ∉ tsupport ψ, ψ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have i1 : Integrable (fun z ↦ W z * fderiv ℝ ψ z (W z, G z) + ψ z * fderiv ℝ W z (W z, G z)) μ :=
    hi (by fun_prop) fun z h ↦ by simp [hdψ0 z h, hz z h]
  have i2 : Integrable (fun z ↦ W z ^ 2 * fderiv ℝ ψ z (0, F z) + 2 * (ψ z * W z * fderiv ℝ W z (0, F z))) μ :=
    hi (by fun_prop) fun z h ↦ by simp [hdψ0 z h, hz z h]
  have i3 : Integrable (fun z ↦ W z ^ 2 * fderiv ℝ ψ z (1, 0) + 2 * (ψ z * W z * fderiv ℝ W z (1, 0))) μ :=
    hi (by fun_prop) fun z h ↦ by simp [hdψ0 z h, hz z h]
  have i4 : Integrable (fun z ↦ W z * fderiv ℝ ψ z (0, G z - W z • F z) + ψ z * fderiv ℝ W z (0, G z - W z • F z)) μ :=
    hi (by fun_prop) fun z h ↦ by simp [hdψ0 z h, hz z h]
  have key : ∀ z, W z ^ 2 * fderiv ℝ ψ z (1, F z) = 2 * (W z * fderiv ℝ ψ z (W z, G z) + ψ z * fderiv ℝ W z (W z, G z)) -
      (W z ^ 2 * fderiv ℝ ψ z (0, F z) + 2 * (ψ z * W z * fderiv ℝ W z (0, F z))) -
      (W z ^ 2 * fderiv ℝ ψ z (1, 0) + 2 * (ψ z * W z * fderiv ℝ W z (1, 0))) -
      2 * (W z * fderiv ℝ ψ z (0, G z - W z • F z) + ψ z * fderiv ℝ W z (0, G z - W z • F z)) := fun z ↦ by
    have v1 : ((1 : ℝ), F z) = (1, 0) + (0, F z) := by simp
    have v2 : (W z, G z) = W z • ((1 : ℝ), (0 : E)) + W z • ((0 : ℝ), F z) + (0, G z - W z • F z) := by simp
    rw [v2, v1]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  rw [integral_congr_ae (Eventually.of_forall key), integral_sub3 (i1.const_mul 2) i2 i3 (i4.const_mul 2), integral_const_mul, integral_const_mul, e1, e2, e3]
  ring

/-! ### The limit -/

/-- `adj k_n χ_n → χ`, if `χ_n → χ` uniformly. -/
theorem tendsto_adj {k : ℕ → ℝ × E → ℝ} {δ ε : ℕ → ℝ} (hk : ∀ n, IsKernel μ (k n) (δ n) (ε n) C) (hδ : ∀ n, δ n ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    {χ : ℝ × E → X} {χn : ℕ → ℝ × E → X} (hχn : ∀ n, Continuous (χn n)) (hχ : UniformContinuous χ) (h : ∀ η > 0, ∀ᶠ n in atTop, ∀ z, ‖χn n z - χ z‖ ≤ η) (z : ℝ × E) :
    Tendsto (fun n ↦ adj μ (k n) (χn n) z) atTop (𝓝 (χ z)) := by
  rw [Metric.tendsto_atTop']
  intro η hη
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuous_iff.1 hχ (η / 3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h (η / 3) (by positivity)).and (hε.eventually (gt_mem_nhds hρ)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine (norm_adj_sub_le (hk n) (hχn n) (α := 2 * (η / 3)) fun y hy ↦ ?_).trans_lt (by linarith)
  obtain ⟨h1, h2⟩ := (hk n).small y hy
  have h3 : dist (z + y) z < ρ := by
    rw [dist_eq_norm, add_sub_cancel_left, Prod.norm_def, max_lt_iff]
    exact ⟨(h1.trans (hδ n)).trans_lt (hN n hn.le).2, h2.trans_lt (hN n hn.le).2⟩
  have h4 := hu h3
  rw [dist_eq_norm] at h4
  calc ‖χn n (z + y) - χ z‖ = ‖(χn n (z + y) - χ (z + y)) + (χ (z + y) - χ z)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by linarith [(hN n hn.le).1 (z + y)])

/-- `k_n * F → F` uniformly, if `F` is uniformly continuous. -/
theorem eventually_moll_sub_le {k : ℕ → ℝ × E → ℝ} {δ ε : ℕ → ℝ} (hk : ∀ n, IsKernel μ (k n) (δ n) (ε n) C) (hδ : ∀ n, δ n ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    {F : ℝ × E → X} (hF : UniformContinuous F) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, ∀ z, ‖moll μ (k n) F z - F z‖ ≤ η := by
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuous_iff.1 hF η hη
  filter_upwards [hε.eventually (gt_mem_nhds hρ)] with n hn z
  refine norm_moll_sub_le (hk n) hF.continuous fun y hy ↦ ?_
  obtain ⟨h1, h2⟩ := (hk n).small y hy
  rw [← dist_eq_norm]
  refine (hu ?_).le
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, Prod.norm_def, max_lt_iff]
  exact ⟨(h1.trans (hδ n)).trans_lt hn, h2.trans_lt hn⟩

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ X] [CompleteSpace X] in
/-- The oscillation on the support of a kernel, at the points well inside the ball. -/
theorem osc_le {F : ℝ × E → X} {p : ℝ × E} {r a A : ℝ} (hεr : ε < r) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hH : ∀ z ∈ Metric.ball p (3 * r), ∀ z' ∈ Metric.ball p (3 * r), z.1 = z'.1 → ‖F z - F z'‖ ≤ A * ‖z.2 - z'.2‖ ^ a)
    (hT : ∀ z z' : ℝ × E, z.2 = z'.2 → |z.1 - z'.1| ≤ δ → ‖F z - F z'‖ ≤ ε ^ a) {z y : ℝ × E} (hz : z ∈ Metric.ball p (2 * r)) (hy : |y.1| ≤ δ ∧ ‖y.2‖ ≤ ε) :
    ‖F (z - y) - F z‖ ≤ (A + 1) * ε ^ a := by
  have h0 : ‖((0 : ℝ), y.2)‖ ≤ ε := by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]; exact hy.2
  have hz3 : z ∈ Metric.ball p (3 * r) := Metric.ball_subset_ball (by linarith [norm_nonneg ((0 : ℝ), y.2)]) hz
  have hz' : z - (0, y.2) ∈ Metric.ball p (3 * r) := by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have := norm_sub_le (z - p) ((0 : ℝ), y.2)
    rw [show z - (0, y.2) - p = z - p - ((0 : ℝ), y.2) by abel]
    linarith
  have h1 := hT (z - y) (z - (0, y.2)) (by simp) (by simpa using hy.1)
  have h2 := hH _ hz' z hz3 (by simp)
  have h3 : ‖(z - ((0 : ℝ), y.2)).2 - z.2‖ ^ a ≤ ε ^ a := Real.rpow_le_rpow (norm_nonneg _) (by simpa using hy.2) ha
  have h4 := mul_le_mul_of_nonneg_left h3 hA
  calc ‖F (z - y) - F z‖ = ‖(F (z - y) - F (z - (0, y.2))) + (F (z - (0, y.2)) - F z)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- **The kernels**: of width `ε n → 0` in `x`, and of a width `δ n ≤ ε n` in `t` for which the oscillations in `t` are at most `(ε n)^a` and `(ε n)^b`. -/
theorem exists_kernels {w : ℝ × E → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) {f : ℝ × E → E} (hf : Continuous f) (hfc : HasCompactSupport f)
    {r : ℝ} (hr : 0 < r) (a b : ℝ) : ∃ (C : ℝ) (ε δ : ℕ → ℝ) (k : ℕ → ℝ × E → ℝ), 0 ≤ C ∧ (∀ n, 0 < ε n) ∧ (∀ n, ε n < r) ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, δ n ≤ ε n) ∧
      (∀ n, ∀ z z' : ℝ × E, z.2 = z'.2 → |z.1 - z'.1| ≤ δ n → ‖w z - w z'‖ ≤ ε n ^ a) ∧
      (∀ n, ∀ z z' : ℝ × E, z.2 = z'.2 → |z.1 - z'.1| ≤ δ n → ‖f z - f z'‖ ≤ ε n ^ b) ∧ ∀ n, IsKernel μ (k n) (δ n) (ε n) C := by
  have hwu := hwc.uniformContinuous_of_continuous hw
  have hfu := hfc.uniformContinuous_of_continuous hf
  obtain ⟨C, hC, hker⟩ := exists_isKernel μ
  -- the widths
  set ε : ℕ → ℝ := fun n ↦ r / (n + 2) with hεdef
  have hε0 : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hεr : ∀ n, ε n < r := fun n ↦ by
    rw [hεdef, div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact h1.const_div_atTop r
  have hδ : ∀ n, ∃ δ, 0 < δ ∧ δ ≤ ε n ∧ (∀ z z' : ℝ × E, z.2 = z'.2 → |z.1 - z'.1| ≤ δ → ‖w z - w z'‖ ≤ ε n ^ a) ∧
      ∀ z z' : ℝ × E, z.2 = z'.2 → |z.1 - z'.1| ≤ δ → ‖f z - f z'‖ ≤ ε n ^ b := fun n ↦ by
    obtain ⟨δ₁, h1, h2⟩ := Metric.uniformContinuous_iff.1 hwu (ε n ^ a) (Real.rpow_pos_of_pos (hε0 n) _)
    obtain ⟨δ₂, h3, h4⟩ := Metric.uniformContinuous_iff.1 hfu (ε n ^ b) (Real.rpow_pos_of_pos (hε0 n) _)
    have hd : ∀ {z z' : ℝ × E}, z.2 = z'.2 → dist z z' = |z.1 - z'.1| := fun {z z'} h ↦ by
      rw [Prod.dist_eq, h, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    refine ⟨min (ε n) (min (δ₁ / 2) (δ₂ / 2)), lt_min (hε0 n) (lt_min (by positivity) (by positivity)), min_le_left _ _, fun z z' h h' ↦ ?_, fun z z' h h' ↦ ?_⟩
    · rw [← dist_eq_norm]
      refine (h2 ?_).le
      rw [hd h]
      have := h'.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
    · rw [← dist_eq_norm]
      refine (h4 ?_).le
      rw [hd h]
      have := h'.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  choose δ hδ0 hδε hδw hδf using hδ
  choose k hk using fun n ↦ hker (δ n) (ε n) (hδ0 n) (hε0 n)
  exact ⟨C, ε, δ, k, hC, hε0, hεr, hεt, hδε, hδw, hδf, hk⟩

/-- **The equation of `w²`.** `w` and `f` are continuous on `ℝ × E`, with compact support, and Hölder in `x` on the ball `B(p, 3r)`, of exponents `a` and `b` with `2a + b > 1`. If
`∂ₜw + div(f w) + h₁ = 0` and `div f = h₂` on this ball, in the weak sense, then `∂ₜ(w²) + div(f w²) + 2 w h₁ + w² h₂ = 0` on `B(p, 2r)`, in the weak sense, with `ψ` of class `C¹`. -/
theorem integral_sq_fderiv {w : ℝ × E → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) {f : ℝ × E → E} (hf : Continuous f) (hfc : HasCompactSupport f)
    {p : ℝ × E} {r a b A B : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 < 2 * a + b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hwH : ∀ z ∈ Metric.ball p (3 * r), ∀ z' ∈ Metric.ball p (3 * r), z.1 = z'.1 → ‖w z - w z'‖ ≤ A * ‖z.2 - z'.2‖ ^ a)
    (hfH : ∀ z ∈ Metric.ball p (3 * r), ∀ z' ∈ Metric.ball p (3 * r), z.1 = z'.1 → ‖f z - f z'‖ ≤ B * ‖z.2 - z'.2‖ ^ b)
    {h₁ h₂ : ℝ × E → ℝ} (hi₁ : Integrable h₁ μ) (hi₂ : Integrable h₂ μ)
    (e₁ : ∀ χ, IsTest χ (Metric.ball p (3 * r)) → ∫ z, fderiv ℝ χ z (w z, w z • f z) ∂μ = ∫ z, χ z * h₁ z ∂μ)
    (e₂ : ∀ χ, IsTest χ (Metric.ball p (3 * r)) → ∫ z, fderiv ℝ χ z (0, f z) ∂μ = -∫ z, χ z * h₂ z ∂μ)
    {ψ : ℝ × E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Metric.ball p (2 * r)) :
    ∫ z, w z ^ 2 * fderiv ℝ ψ z (1, f z) ∂μ = 2 * ∫ z, ψ z * w z * h₁ z ∂μ + ∫ z, ψ z * w z ^ 2 * h₂ z ∂μ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hwu := hwc.uniformContinuous_of_continuous hw
  have hfu := hfc.uniformContinuous_of_continuous hf
  obtain ⟨Mw, hMw⟩ := hw.bounded_above_of_compact_support hwc
  obtain ⟨Mf, hMf⟩ := hf.bounded_above_of_compact_support hfc
  obtain ⟨Mψ, hMψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans (hMw 0)
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0)
  have hMψ0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
  obtain ⟨C, ε, δ, k, hC, hε0, hεr, hεt, hδε, hδw, hδf, hk⟩ := exists_kernels (μ := μ) hw hwc hf hfc hr a b
  -- the mollified functions
  set W : ℕ → ℝ × E → ℝ := fun n ↦ moll μ (k n) w with hW
  set F : ℕ → ℝ × E → E := fun n ↦ moll μ (k n) f with hF
  set R : ℕ → ℝ × E → E := fun n z ↦ moll μ (k n) (fun z ↦ w z • f z) z - W n z • F n z with hR
  have hWs : ∀ n, ContDiff ℝ ∞ (W n) := fun n ↦ contDiff_moll (hk n).contDiff (hk n).compact hw
  have hWcont : ∀ n, Continuous (W n) := fun n ↦ (hWs n).continuous
  have hFcont : ∀ n, Continuous (F n) := fun n ↦ (contDiff_moll (μ := μ) (hk n).contDiff (hk n).compact hf).continuous
  have hWM : ∀ n z, |W n z| ≤ Mw := fun n z ↦ norm_moll_le (hk n) hw hMw
  have hFM : ∀ n z, ‖F n z‖ ≤ Mf := fun n z ↦ norm_moll_le (hk n) hf hMf
  have hWu : ∀ η > 0, ∀ᶠ n in atTop, ∀ z, |W n z - w z| ≤ η := fun η hη ↦ eventually_moll_sub_le hk hδε hεt hwu hη
  have hWt : ∀ z, Tendsto (fun n ↦ W n z) atTop (𝓝 (w z)) := fun z ↦ by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hWu (η / 2) (by positivity)] with n hn
    rw [Real.dist_eq]; linarith [hn z]
  have hFt : ∀ z, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) := fun z ↦ by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [eventually_moll_sub_le hk hδε hεt hfu (half_pos hη)] with n hn
    rw [dist_eq_norm]; exact (hn z).trans_lt (by linarith)
  -- the supports
  have htest : ∀ n (χ : ℝ × E → ℝ), Continuous χ → (∀ z ∉ tsupport ψ, χ z = 0) → IsTest (adj μ (k n) χ) (Metric.ball p (3 * r)) ∧
      ∀ z ∉ Metric.ball p (3 * r), adj μ (k n) χ z = 0 := fun n χ hχ h0 ↦ by
    have hχc : HasCompactSupport χ := HasCompactSupport.intro hψc.isCompact h0
    set K : Set (ℝ × E) := (fun q : (ℝ × E) × (ℝ × E) ↦ q.1 - q.2) '' (tsupport ψ ×ˢ tsupport (k n)) with hK
    have hKc : IsCompact K := (hψc.isCompact.prod (hk n).compact.isCompact).image (by fun_prop)
    have h1 : ∀ z ∉ K, adj μ (k n) χ z = 0 := fun z hz ↦ adj_eq_zero fun y hy ↦ h0 _ fun h ↦ hz ⟨(z + y, y), ⟨h, subset_tsupport _ hy⟩, by simp⟩
    have h2 : K ⊆ Metric.ball p (3 * r) := by
      rintro _ ⟨⟨z, y⟩, ⟨hz, hy⟩, rfl⟩
      obtain ⟨h3, h4⟩ := (hk n).small y hy
      have h5 := hψs hz
      rw [Metric.mem_ball, dist_eq_norm] at h5 ⊢
      have h6 : ‖y‖ ≤ ε n := by rw [Prod.norm_def]; exact max_le (h3.trans (hδε n)) h4
      have h7 := norm_sub_le (z - p) y
      rw [show z - y - p = z - p - y by abel]
      linarith [hεr n]
    have h3 : tsupport (adj μ (k n) χ) ⊆ K := closure_minimal (fun z hz ↦ by by_contra h; exact hz (h1 z h)) hKc.isClosed
    exact ⟨⟨contDiff_adj (hk n).contDiff (hk n).compact hχ, hKc.of_isClosed_subset (isClosed_tsupport _) h3, h3.trans h2⟩, fun z hz ↦ h1 z fun h ↦ hz (h2 h)⟩
  have hz : ∀ z ∉ tsupport ψ, ψ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have hdψ0 : ∀ z ∉ tsupport ψ, fderiv ℝ ψ z = 0 := fun z hz ↦ by
    by_contra hc; exact hz (support_fderiv_subset ℝ hc)
  have hdψ := hψ.continuous_fderiv one_ne_zero
  have hc1 : ∀ n, Continuous fun z ↦ ψ z * W n z := fun n ↦ hψ.continuous.mul (hWcont n)
  have hc2 : ∀ n, Continuous fun z ↦ ψ z * W n z ^ 2 := fun n ↦ hψ.continuous.mul ((hWcont n).pow 2)
  have hid := fun n ↦ integral_sq_moll (hk n) hw hf (h₁ := h₁) (h₂ := h₂) hψ hψc
    (e₁ _ (htest n _ (hc1 n) fun z h ↦ by simp [hz z h]).1) (e₂ _ (htest n _ (hc2 n) fun z h ↦ by simp [hz z h]).1)
  -- the limit of the terms with `h₁`, `h₂`
  have hlim : ∀ (χ : ℕ → ℝ × E → ℝ) (χ₀ h : ℝ × E → ℝ) (M : ℝ), (∀ n, Continuous (χ n)) → UniformContinuous χ₀ → (∀ η > 0, ∀ᶠ n in atTop, ∀ z, |χ n z - χ₀ z| ≤ η) →
      (∀ n z, |χ n z| ≤ M) → Integrable h μ → Tendsto (fun n ↦ ∫ z, adj μ (k n) (χ n) z * h z ∂μ) atTop (𝓝 (∫ z, χ₀ z * h z ∂μ)) := by
    intro χ χ₀ h M h1 h2 h3 h4 h5
    refine tendsto_integral_of_dominated_convergence (fun z ↦ M * |h z|) (fun n ↦ ?_) (h5.abs.const_mul M) (fun n ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ (tendsto_adj hk hδε hεt h1 h2 h3 z).mul_const _)
    · exact (contDiff_adj (μ := μ) (hk n).contDiff (hk n).compact (h1 n)).continuous.aestronglyMeasurable.mul h5.aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := norm_adj_sub_le (hk n) (h1 n) (z := z) (c := 0) (α := M) fun y _ ↦ by simpa using h4 n _
      simpa using this
  have hl1 := hlim (fun n z ↦ ψ z * W n z) (fun z ↦ ψ z * w z) h₁ (Mψ * Mw) hc1
    ((hψc.mul_right).uniformContinuous_of_continuous (hψ.continuous.mul hw)) (fun η hη ↦ by
      filter_upwards [hWu (η / (Mψ + 1)) (by positivity)] with n hn z
      rw [← mul_sub, abs_mul]
      calc |ψ z| * |W n z - w z| ≤ Mψ * (η / (Mψ + 1)) := mul_le_mul (hMψ z) (hn z) (abs_nonneg _) hMψ0
        _ ≤ (Mψ + 1) * (η / (Mψ + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η := by field_simp)
    (fun n z ↦ by rw [abs_mul]; exact mul_le_mul (hMψ z) (hWM n z) (abs_nonneg _) hMψ0) hi₁
  have hl2 := hlim (fun n z ↦ ψ z * W n z ^ 2) (fun z ↦ ψ z * w z ^ 2) h₂ (Mψ * Mw ^ 2) hc2
    ((hψc.mul_right).uniformContinuous_of_continuous (hψ.continuous.mul (hw.pow 2))) (fun η hη ↦ by
      filter_upwards [hWu (η / (Mψ * (2 * Mw) + 1)) (by positivity)] with n hn z
      have h1 : |W n z + w z| ≤ 2 * Mw := (abs_add_le _ _).trans (by have := hMw z; rw [Real.norm_eq_abs] at this; linarith [hWM n z])
      have h2 : ψ z * W n z ^ 2 - ψ z * w z ^ 2 = ψ z * (W n z + w z) * (W n z - w z) := by ring
      rw [h2, abs_mul, abs_mul]
      calc |ψ z| * |W n z + w z| * |W n z - w z| ≤ Mψ * (2 * Mw) * (η / (Mψ * (2 * Mw) + 1)) :=
            mul_le_mul (mul_le_mul (hMψ z) h1 (abs_nonneg _) hMψ0) (hn z) (abs_nonneg _) (by positivity)
        _ ≤ (Mψ * (2 * Mw) + 1) * (η / (Mψ * (2 * Mw) + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η := by field_simp)
    (fun n z ↦ by rw [abs_mul, abs_pow]; exact mul_le_mul (hMψ z) (pow_le_pow_left₀ (abs_nonneg _) (hWM n z) 2) (by positivity) hMψ0) hi₂
  -- the limit of the left-hand side
  have hdψi : Integrable (fun z ↦ ‖fderiv ℝ ψ z‖) μ := hdψ.norm.integrable_of_hasCompactSupport (hψc.fderiv ℝ).norm
  have hl0 : Tendsto (fun n ↦ ∫ z, W n z ^ 2 * fderiv ℝ ψ z (1, F n z) ∂μ) atTop (𝓝 (∫ z, w z ^ 2 * fderiv ℝ ψ z (1, f z) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ Mw ^ 2 * (‖fderiv ℝ ψ z‖ * (1 + Mf))) (fun n ↦ ?_) ((hdψi.mul_const _).const_mul _)
      (fun n ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · have h1 := hWcont n
      have h2 := hFcont n
      exact (by fun_prop : Continuous fun z ↦ W n z ^ 2 * fderiv ℝ ψ z (1, F n z)).aestronglyMeasurable
    · rw [norm_mul, norm_pow]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hWM n z) 2) ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
        (norm_nonneg _) (by positivity)
      rw [Prod.norm_def, norm_one]
      exact max_le (by linarith) ((hFM n z).trans (by linarith))
    · exact ((hWt z).pow 2).mul (((fderiv ℝ ψ z).continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hFt z)))
  -- the error
  set α : ℕ → ℝ := fun n ↦ (A + 1) * ε n ^ a with hα
  set β : ℕ → ℝ := fun n ↦ (B + 1) * ε n ^ b with hβ
  have hα0 : ∀ n, 0 ≤ α n := fun n ↦ mul_nonneg (by linarith) (Real.rpow_nonneg (hε0 n).le _)
  have hβ0 : ∀ n, 0 ≤ β n := fun n ↦ mul_nonneg (by linarith) (Real.rpow_nonneg (hε0 n).le _)
  have herr : ∀ n, |∫ z, (W n z * fderiv ℝ ψ z (0, R n z) + ψ z * fderiv ℝ (W n) z (0, R n z)) ∂μ| ≤
      (∫ z, (Mw * ‖fderiv ℝ ψ z‖ + |ψ z|) ∂μ) * (2 * (α n * β n) + α n * (C / ε n * (2 * (α n * β n)))) := fun n ↦ by
    rw [← Real.norm_eq_abs, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (((hdψi.const_mul _).add (hψ.continuous.integrable_of_hasCompactSupport hψc).abs).mul_const _) (Eventually.of_forall fun z ↦ ?_)
    have hρ0 : 0 ≤ 2 * (α n * β n) := by have := hα0 n; have := hβ0 n; positivity
    have hρ1 : 0 ≤ α n * (C / ε n * (2 * (α n * β n))) := by have := hα0 n; have := hε0 n; positivity
    by_cases h : z ∈ tsupport ψ
    · have h2r := hψs h
      have hosc : ∀ y ∈ tsupport (k n), |w (z - y) - w z| ≤ α n := fun y hy ↦ osc_le (hεr n) ha hA hwH (hδw n) h2r ((hk n).small y hy)
      have hosc' : ∀ y ∈ tsupport (k n), ‖f (z - y) - f z‖ ≤ β n := fun y hy ↦ osc_le (hεr n) hb hB hfH (hδf n) h2r ((hk n).small y hy)
      have hRz : ‖R n z‖ ≤ 2 * (α n * β n) := norm_commutator_le (hk n) hw hf (hα0 n) hosc hosc'
      have h1 : |fderiv ℝ ψ z (0, R n z)| ≤ ‖fderiv ℝ ψ z‖ * (2 * (α n * β n)) :=
        ((fderiv ℝ ψ z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]; exact hRz) (norm_nonneg _))
      have h2 : |fderiv ℝ (W n) z (0, R n z)| ≤ α n * (C / ε n * (2 * (α n * β n))) :=
        (abs_fderiv_moll_le (hk n) hw (hα0 n) hosc (R n z)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRz (by have := hε0 n; positivity)) (hα0 n))
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, add_mul, mul_assoc]
      have h3 : |W n z| * |fderiv ℝ ψ z (0, R n z)| ≤ Mw * (‖fderiv ℝ ψ z‖ * (2 * (α n * β n))) := mul_le_mul (hWM n z) h1 (abs_nonneg _) hMw0
      have h4 : |ψ z| * |fderiv ℝ (W n) z (0, R n z)| ≤ |ψ z| * (α n * (C / ε n * (2 * (α n * β n)))) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h5 : 0 ≤ Mw * (‖fderiv ℝ ψ z‖ * (α n * (C / ε n * (2 * (α n * β n))))) := by positivity
      have h6 : 0 ≤ |ψ z| * (2 * (α n * β n)) := by positivity
      linarith
    · simp [hz z h, hdψ0 z h]
  have hrate : Tendsto (fun n ↦ 2 * (α n * β n) + α n * (C / ε n * (2 * (α n * β n)))) atTop (𝓝 0) := by
    have h1 : ∀ s : ℝ, 0 < s → Tendsto (fun n ↦ ε n ^ s) atTop (𝓝 0) := fun s hs ↦ by
      have := hεt.rpow_const (p := s) (Or.inr hs.le)
      rwa [Real.zero_rpow hs.ne'] at this
    have h2 := ((h1 (a + b) (by by_contra h; linarith)).const_mul (2 * (A + 1) * (B + 1))).add ((h1 (2 * a + b - 1) (by linarith)).const_mul (2 * C * (A + 1) ^ 2 * (B + 1)))
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun n ↦ ?_
    have h0 := hε0 n
    have e1 : ε n ^ (a + b) = ε n ^ a * ε n ^ b := Real.rpow_add h0 _ _
    have e2 : ε n ^ (2 * a + b - 1) = ε n ^ a * ε n ^ a * ε n ^ b / ε n := by
      rw [Real.rpow_sub h0, Real.rpow_add h0, two_mul, Real.rpow_add h0, Real.rpow_one]
    simp only [hα, hβ, e1, e2]
    field_simp
  have hl3 : Tendsto (fun n ↦ ∫ z, (W n z * fderiv ℝ ψ z (0, R n z) + ψ z * fderiv ℝ (W n) z (0, R n z)) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ (Real.norm_eq_abs _).trans_le (herr n)) ?_
    have := hrate.const_mul (∫ z, (Mw * ‖fderiv ℝ ψ z‖ + |ψ z|) ∂μ)
    rwa [mul_zero] at this
  have hfin := ((hl1.const_mul 2).add hl2).sub (hl3.const_mul 2)
  rw [mul_zero, sub_zero] at hfin
  exact tendsto_nhds_unique hl0 (hfin.congr fun n ↦ (hid n).symm)

end Causal.HolderTransport
