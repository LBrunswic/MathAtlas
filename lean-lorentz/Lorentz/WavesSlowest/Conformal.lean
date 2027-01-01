import Lorentz.WavesSlowest.Reduction
import Lorentz.Geodesic.Conformal
import Lorentz.BornInfeldCutoff.Theorems
import Lorentz.VacuumRestart.Flat

/-!
# Spatially flat FLRW spacetimes in conformal time, in every dimension

Target `T-lor-waves-slowest` (`programme/roadmap.toml`). **No label is marked**: no label of `ETT.tex`.

`b` is a constant form, `λ = b(T, ·)`, `g = e^{2 f(λ)} b`, and `X`, `a` are functions of `λ`. For a null vector `n` of `b`, `ξ = b(n, ·)` and `η = b(n', ·)`, `n'` the other null vector of the plane of
`n` and `T`, have null differentials; `λ` is a combination of `ξ` and `η`, and `□ξ`, `□η` are functions of `λ`. So `hasSolutionAcross_of_pair` applies.

* `boxIn_linear`: `□ℓ = (N - 2) f'(λ) ℓ(T) e^{-2f(λ)}` for a linear form `ℓ`, `N` the dimension.
* **`hasSolutionAcross_of_conformallyFlat`**: on a manifold where `g`, `X` and `a` have this form in the chart at `p`.
* `timeSlab F J`, `conformalSlab F J hf`: `J × F` with `e^{2 f(t)} (-dt² + |dx|²)`; `conformalSlabTime`, `conformalSlabTime_isFutureCausal_iff`; **`conformalSlab_hasSolutionAcross`**.

## Hypothesis checklist

| R4 | here |
|---|---|
| any smooth metric | ✗ **strengthened**: `e^{2 f(λ)} b`, `b` constant |
| `X`, `a` functions on `M` | ✗ **strengthened**: functions of `λ` |
| smooth | ⚠ weakened: `f` of class `C^{m+1}`, `X` and `a` of class `C^m`, solutions `C^k`, `2 ≤ k ≤ m + 1`, `1 ≤ m ≤ ∞` |
| any dimension | ✓ |

## SCOPE (disclosed)

* The coefficients `X` and `a` depend on the time only. The time is the conformal one: the metric `-dt² + a(t)² |dx|²` of `Lorentz.WarpedProduct` is not treated, nor are the changes of time.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### `□` of a linear form, for `e^{2f} b` -/

/-- **`□ℓ` for `B = e^{2 f(λ)} b`**, `b` constant, `λ = b(T, ·)` and `ℓ` a linear form: `□ℓ = (N - 2) f'(λ) ℓ(T) e^{-2f(λ)}`, `N` the dimension. -/
theorem boxIn_linear {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : b.IsInvertible) (hs : ∀ v w, b v w = b w v) {B : E → E →L[ℝ] E →L[ℝ] ℝ} {f : ℝ → ℝ} {T y : E} (hf : DifferentiableAt ℝ f (b T y))
    (hB : B =ᶠ[𝓝 y] fun z ↦ Real.exp (2 * f (b T z)) • b) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    boxIn B (fun z ↦ ℓ z + c) y = ((finrank ℝ E : ℝ) - 2) * deriv f (b T y) * ℓ T * (Real.exp (2 * f (b T y)))⁻¹ := by
  set c₀ := Real.exp (2 * f (b T y)) with hc
  have hc0 : c₀ ≠ 0 := (Real.exp_pos _).ne'
  have hF : HasFDerivAt (fun z ↦ f (b T z)) (deriv f (b T y) • b T) y := hf.hasDerivAt.comp_hasFDerivAt y (b T).hasFDerivAt
  have h1 : fderiv ℝ (fun z ↦ ℓ z + c) = fun _ ↦ ℓ := funext fun z ↦ by rw [fderiv_add_const]; exact ℓ.fderiv
  have h2 : (fderiv ℝ (fun _ : E ↦ ℓ) y) = 0 := fderiv_const_apply ℓ
  have hinvT : b.inverse (deriv f (b T y) • b T) = deriv f (b T y) • T := by rw [map_smul, hb.inverse_apply_eq.2 (rfl : b T = b T)]
  have hΓ : (compL ℝ E E ℝ ℓ) ∘L christoffel B y = deriv f (b T y) • (ℓ.smulRight (b T) + (b T).smulRight ℓ - ℓ T • b) := by
    ext v w
    have h3 := christoffel_conformal hb (f := fun z ↦ f (b T z)) hF.differentiableAt v w
    rw [← christoffel_congr hB, hF.fderiv, hinvT] at h3
    change ℓ (christoffel B y v w) = _
    rw [h3]
    simp only [map_sub, map_add, map_smul, smul_apply, sub_apply, add_apply, smulRight_apply, smul_eq_mul]
    ring
  have hBy : B y = c₀ • b := hB.self_of_nhds
  have hinv' : (c₀ • b).IsInvertible := by
    obtain ⟨A, hA⟩ := hb
    refine ⟨A.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hc0)), ?_⟩
    ext v w
    simp [← hA, Units.smul_def]
  have hiT : b.inverse (b T) = T := hb.inverse_apply_eq.2 rfl
  have hiℓ : b T (b.inverse ℓ) = ℓ T := by rw [hs, hb.self_apply_inverse]
  rw [boxIn, h1, h2, hΓ, hBy, Quasilinear.formTrace_pos_smul hb hc0 hinv']
  simp only [zero_sub, formTrace_neg, formTrace_smul, formTrace_sub, formTrace_add, formTrace_tensor, formTrace_self hb, hiT, hiℓ]
  ring

omit [FiniteDimensional ℝ E] in
/-- The product of the differentials of two linear forms, for `B = c₀ b`. -/
theorem dProd_linear {b : E →L[ℝ] E →L[ℝ] ℝ} {B : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E} {c₀ : ℝ} (hc : c₀ ≠ 0) (hB : B y = c₀ • b)
    (hinv : (B y).IsInvertible) (v w : E) (c c' : ℝ) : dProd B (fun z ↦ b v z + c) (fun z ↦ b w z + c') y = c₀⁻¹ * b v w := by
  have h1 : ∀ (v : E) (c : ℝ), fderiv ℝ (fun z ↦ b v z + c) y = b v := fun v c ↦ by rw [fderiv_add_const]; exact (b v).fderiv
  have h2 : (B y).inverse (b w) = c₀⁻¹ • w := hinv.inverse_apply_eq.2 (by rw [hB, map_smul, smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul])
  rw [dProd, h1, h1, h2, map_smul, smul_eq_mul]

variable {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] {g : Metric E M}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {a : M → ℝ} {k : ℕ∞ω} {m : ℕ∞}

/-- **Conformally flat, with coefficients which depend on `λ = b(T, ·)` only**: in the chart at `p`, `g = e^{2 f(λ)} b` with `b` constant, `X = X₁(λ)`, `a = a₁(λ)`. For a null vector `n`
of `b` with `b(T, n) ≠ 0`, the homogeneous equation has a solution which starts on a hypersurface of conormal `b(n, ·)`. In every dimension. -/
theorem hasSolutionAcross_of_conformallyFlat (hg : g.IsCkMetric 1) (hk : 2 ≤ k) (hkm : k ≤ m + 1) {p : M} {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : b.IsInvertible)
    (hs : ∀ v w, b v w = b w v) {T n : E} (hnn : b n n = 0) (hTn : b T n ≠ 0) {f a₁ : ℝ → ℝ} {X₁ : ℝ → E}
    (hf : ∀ᶠ s in 𝓝 (b T (chartAt E p p)), ContDiffAt ℝ (m + 1) f s) (hX₁ : ∀ᶠ s in 𝓝 (b T (chartAt E p p)), ContDiffAt ℝ m X₁ s)
    (ha₁ : ∀ᶠ s in 𝓝 (b T (chartAt E p p)), ContDiffAt ℝ m a₁ s)
    (hB : ∀ᶠ y in 𝓝 (chartAt E p p), g.coordIn (chartAt E p) y = Real.exp (2 * f (b T y)) • b)
    (hX : ∀ᶠ y in 𝓝 (chartAt E p p), chartField X p y = X₁ (b T y)) (ha : ∀ᶠ y in 𝓝 (chartAt E p p), a ((chartAt E p).symm y) = a₁ (b T y))
    {σ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ} (hσ : ∀ z, σ z = b n (Causal.chartCoord p ⟨p, z⟩)) : HasSolutionAcross g X a k p σ := by
  set e := chartAt E p with he
  set q := e p with hq
  have hqt : q ∈ e.target := mem_chart_target E p
  have hc1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas p
  have hm0 : (m : ℕ∞ω) + 1 ≠ 0 := fun h ↦ by rw [h] at hkm; have := hk.trans hkm; simp at this
  -- the partner of `n` in the plane of `n` and `T`
  set d := b T n with hd
  have hnT : b n T = d := hs _ _
  set κ := b T T / (2 * d) with hκ
  set n' := T - κ • n with hn'
  have h12 : b n n' = d := by simp [hn', hnn, hnT]
  have h21 : b n' n = d := by rw [hs, h12]
  have h22 : b n' n' = 0 := by
    simp only [hn', map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hnn, hnT, ← hd, hκ]
    field_simp
    ring
  have hℓ : ∀ (v : E) y, fderiv ℝ (fun z ↦ b v z + -(b v q)) y = b v := fun v y ↦ by rw [fderiv_add_const]; exact (b v).fderiv
  have hCℓ : ∀ (v : E) y, ContDiffAt ℝ k (fun z ↦ b v z + -(b v q)) y := fun v y ↦ ((b v).contDiff.add contDiff_const).contDiffAt
  -- `λ` as a function of the two null functions
  set S : ℝ × ℝ → ℝ := fun z ↦ b T q + z.2 + κ * z.1 with hS
  have hSe : ∀ y, S (b n y + -(b n q), b n' y + -(b n' q)) = b T y := fun y ↦ by
    simp only [hS, hn', map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    ring
  have hSC : ContDiff ℝ ∞ S := by fun_prop
  have hS0 : Tendsto S (𝓝 0) (𝓝 (b T q)) := by
    have := hSC.continuous.tendsto 0
    simpa [hS] using this
  have hTq : Tendsto (fun y ↦ b T y) (𝓝 q) (𝓝 (b T q)) := (b T).continuous.tendsto q
  have hmle : (m : ℕ∞ω) ≤ m + 1 := le_self_add
  have hmt : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hinv : ∀ᶠ y in 𝓝 q, (g.coordIn e y).IsInvertible := by
    filter_upwards [e.open_target.mem_nhds hqt] with y hy using g.isInvertible_coordIn hc1 hy
  -- the coefficients
  set N : ℝ := (finrank ℝ E : ℝ) - 2 with hN
  let c₀ : ℝ → ℝ := fun s ↦ Real.exp (2 * f s)
  let co : E → ℝ → ℝ := fun v s ↦ -(N * deriv f s * b v T + c₀ s * b v (X₁ s)) / (2 * d)
  have hcoC : ∀ v, ∀ᶠ z in 𝓝 0, ContDiffAt ℝ m (fun z ↦ co v (S z)) z := fun v ↦ by
    filter_upwards [hS0.eventually hf, hS0.eventually hX₁] with z z1 z2
    have h1 : ContDiffAt ℝ m (deriv f) (S z) := by
      have h3 : deriv f = fun s ↦ fderiv ℝ f s 1 := funext fun s ↦ fderiv_apply_one_eq_deriv.symm
      rw [h3]
      exact (z1.fderiv_right (m := m) le_rfl).clm_apply contDiffAt_const
    have h2 : ContDiffAt ℝ m (co v) (S z) := (((contDiffAt_const.mul h1).mul contDiffAt_const).add
      (((contDiffAt_const.mul (z1.of_le hmle)).exp).mul ((b v).contDiff.contDiffAt.comp (S z) z2))).neg.div_const _
    exact h2.comp z (hSC.contDiffAt.of_le hmt)
  have hγC : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ m (fun z ↦ -(c₀ (S z) * a₁ (S z)) / (2 * d)) z := by
    filter_upwards [hS0.eventually hf, hS0.eventually ha₁] with z z1 z2
    have h2 : ContDiffAt ℝ m (fun s ↦ -(c₀ s * a₁ s) / (2 * d)) (S z) := (((contDiffAt_const.mul (z1.of_le hmle)).exp).mul z2).neg.div_const _
    exact h2.comp z (hSC.contDiffAt.of_le hmt)
  have hprod : ∀ᶠ y in 𝓝 q, ∀ v w : E, dProd (g.coordIn e) (fun z ↦ b v z + -(b v q)) (fun z ↦ b w z + -(b w q)) y = (c₀ (b T y))⁻¹ * b v w := by
    filter_upwards [hB, hinv] with y y1 y2 v w
    exact dProd_linear (Real.exp_pos _).ne' y1 y2 v w _ _
  have hbox : ∀ᶠ y in 𝓝 q, ∀ v : E, boxIn (g.coordIn e) (fun z ↦ b v z + -(b v q)) y = N * deriv f (b T y) * b v T * (c₀ (b T y))⁻¹ := by
    filter_upwards [hB.eventually_nhds, hTq.eventually hf] with y y1 y2 v
    exact boxIn_linear hb hs (y2.differentiableAt hm0) y1 (b v) _
  have heq : ∀ v : E, ∀ᶠ y in 𝓝 q, boxIn (g.coordIn e) (fun z ↦ b v z + -(b v q)) y + fderiv ℝ (fun z ↦ b v z + -(b v q)) y (chartField X p y) =
      -(2 * dProd (g.coordIn e) (fun z ↦ b n z + -(b n q)) (fun z ↦ b n' z + -(b n' q)) y * co v (S (b n y + -(b n q), b n' y + -(b n' q)))) := fun v ↦ by
    filter_upwards [hprod, hbox, hX] with y y1 y2 y3
    have hc : c₀ (b T y) ≠ 0 := (Real.exp_pos _).ne'
    rw [y1, y2, y3, hℓ, hSe, h12]
    simp only [co]
    field_simp
  obtain ⟨r, hr, hball⟩ := _root_.Metric.eventually_nhds_iff_ball.1 ((hcoC n).and ((hcoC n').and hγC))
  refine hasSolutionAcross_of_pair (ξ := fun y ↦ b n y + -(b n q)) (η := fun y ↦ b n' y + -(b n' q)) (α := fun z ↦ co n (S z)) (β := fun z ↦ co n' (S z))
    (γ := fun z ↦ -(c₀ (S z) * a₁ (S z)) / (2 * d)) hg hk hkm (Eventually.of_forall (hCℓ n)) (Eventually.of_forall (hCℓ n')) (add_neg_cancel _)
    (add_neg_cancel _) (fun z ↦ ?_) (hprod.mono fun y h ↦ by rw [h, hnn, mul_zero]) (hprod.mono fun y h ↦ by rw [h, h22, mul_zero]) hr
    (fun z hz ↦ (hball z hz).1.contDiffWithinAt) (fun z hz ↦ (hball z hz).2.1.contDiffWithinAt) (fun z hz ↦ (hball z hz).2.2.contDiffWithinAt)
    (heq n) (heq n') ?_ fun z ↦ ?_
  · refine ⟨(z.1 / d) • n' + (z.2 / d) • n, ?_⟩
    simp only [← he, ← hq, hℓ, ContinuousLinearMap.prod_apply, map_add, map_smul, h12, h21, h22, hnn]
    ext <;> simp <;> field_simp
  · filter_upwards [hprod, ha] with y y1 y2
    have hc : c₀ (b T y) ≠ 0 := (Real.exp_pos _).ne'
    rw [y1, y2, h12, hSe]
    field_simp
  · rw [hσ, ← he, ← hq, hℓ]

/-! ### `e^{2 f(t)} (-dt² + |dx|²)` over an open set of times -/

section Slab

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (J : Opens ℝ)

variable (F) in
/-- `J × F`, an open set of `ℝ × F`. -/
def timeSlab : Opens (ℝ × F) := ⟨Prod.fst ⁻¹' J, J.isOpen.preimage continuous_fst⟩

variable (F) in
/-- **The metric `e^{2 f(t)} (-dt² + |dx|²)`** on `J × F`, `J ⊆ ℝ` open: a spatially flat FLRW spacetime in conformal time, of scale factor `e^f`. -/
def conformalSlab {f : ℝ → ℝ} (hf : ContinuousOn f J) : Metric (ℝ × F) (timeSlab F J) :=
  Metric.ofFormOn (timeSlab F J) (fun y ↦ Real.exp (2 * f y.1) • minkowskiForm F) (fun _ _ ↦ isLorentzForm_minkowskiForm.pos_smul (Real.exp_pos _))
    (((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hf).comp continuousOn_fst fun _ h ↦ h)).smul continuousOn_const))

variable (F) in
/-- Its time orientation by `∂ₜ`. -/
def conformalSlabTime {f : ℝ → ℝ} (hf : ContinuousOn f J) : TimeOrientation (conformalSlab F J hf) :=
  .ofFieldOn (fun _ ↦ (1, 0)) continuousOn_const fun x ↦ mul_neg_of_pos_of_neg (Real.exp_pos _) (by simp)

variable {J} {f : ℝ → ℝ} {hf : ContinuousOn f J} {n : ℕ∞ω}

theorem conformalSlab_isCkMetric (h : ContDiffOn ℝ n f J) : (conformalSlab F J hf).IsCkMetric n :=
  (Metric.ofFormOn_isCkMetric_iff _ _ _ n).2 (((contDiffOn_const.mul (h.comp contDiffOn_fst fun _ h ↦ h)).exp).smul contDiffOn_const)

theorem conformalSlab_val (p : timeSlab F J) (v w : TangentSpace 𝓘(ℝ, ℝ × F) p) :
    (conformalSlab F J hf).val p v w = Real.exp (2 * f p.1.1) * minkowskiForm F v w := rfl

/-- The future causal vectors are those of Minkowski space. -/
theorem conformalSlabTime_isFutureCausal_iff {p : timeSlab F J} {z : TangentSpace 𝓘(ℝ, ℝ × F) p} :
    (conformalSlabTime F J hf).IsFutureCausal z ↔ (z : ℝ × F) ∈ Causal.slopeClosed F 1 := by
  have hc : 0 < Real.exp (2 * f p.1.1) := Real.exp_pos _
  let z' : ℝ × F := z
  have h1 : (conformalSlab F J hf).val p z z = Real.exp (2 * f p.1.1) * (-(z'.1 * z'.1) + ‖z'.2‖ ^ 2) := by
    rw [conformalSlab_val, minkowskiForm_apply, real_inner_self_eq_norm_sq]
  have h2 : (conformalSlab F J hf).val p ((conformalSlabTime F J hf).field p) z = Real.exp (2 * f p.1.1) * -z'.1 := by
    rw [conformalSlab_val, minkowskiForm_apply]
    change _ * (-(1 * z'.1) + inner ℝ (0 : F) z'.2) = _
    rw [inner_zero_left, one_mul, add_zero]
  change ((z ≠ 0 ∧ (conformalSlab F J hf).val p z z ≤ 0) ∧ (conformalSlab F J hf).val p ((conformalSlabTime F J hf).field p) z < 0) ↔ (z' ≠ 0 ∧ ‖z'.2‖ ≤ 1 * z'.1)
  rw [h1, h2, one_mul]
  have h0 := norm_nonneg z'.2
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    have h6 : 0 < z'.1 := by by_contra hcon; exact absurd h5 (not_lt.2 (mul_nonneg hc.le (by linarith)))
    have h7 : -(z'.1 * z'.1) + ‖z'.2‖ ^ 2 ≤ 0 := by by_contra hcon; exact absurd h4 (not_le.2 (mul_pos hc (not_le.1 hcon)))
    exact ⟨h3, abs_le_of_sq_le_sq' (by nlinarith) h6.le |>.2⟩
  · rintro ⟨h3, h4⟩
    have h6 : 0 < z'.1 := lt_of_le_of_ne (h0.trans h4) fun h ↦ h3 (Prod.ext h.symm (norm_le_zero_iff.1 (h4.trans h.symm.le)))
    exact ⟨⟨h3, mul_nonpos_of_nonneg_of_nonpos hc.le (by nlinarith)⟩, mul_neg_of_pos_of_neg hc (by linarith)⟩

/-- The charts of `J × F` are the inclusion. -/
theorem timeSlab_chartCoord (p : timeSlab F J) (x : TangentBundle 𝓘(ℝ, ℝ × F) (timeSlab F J)) : Causal.chartCoord p x = x.2 :=
  Causal.mfderiv_subtype_val_apply _ _ _

theorem conformalSlab_coordIn (p : timeSlab F J) {y : ℝ × F} (hy : y ∈ (chartAt (ℝ × F) p).target) :
    (conformalSlab F J hf).coordIn (chartAt (ℝ × F) p) y = Real.exp (2 * f y.1) • minkowskiForm F := by
  set e := chartAt (ℝ × F) p with he
  have he1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × F) 1 (timeSlab F J) := IsManifold.chart_mem_maximalAtlas p
  have hy1 : (e.symm y).1 = y := e.right_inv hy
  have h1 : ∀ v : ℝ × F, Metric.dsymm e y v = v := fun v ↦ by
    have h2 := congrArg (fun L : ℝ × F →L[ℝ] ℝ × F ↦ L v) (Metric.dchart_comp_dsymm he1 hy)
    exact (timeSlab_chartCoord p ⟨e.symm y, Metric.dsymm e y v⟩).symm.trans h2
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  change (conformalSlab F J hf).val (e.symm y) (Metric.dsymm e y v) (Metric.dsymm e y w) = _
  rw [h1, h1, conformalSlab_val, hy1]
  rfl

variable [FiniteDimensional ℝ F] {X₁ : ℝ → ℝ × F} {a₁ : ℝ → ℝ} {k : ℕ∞ω} {m : ℕ∞}

theorem conformalSlab_hasSolutionAcross (hk : 2 ≤ k) (hkm : k ≤ m + 1) (hfC : ContDiffOn ℝ (m + 1) f J) (hX : ContDiffOn ℝ m X₁ J) (ha : ContDiffOn ℝ m a₁ J)
    (p : timeSlab F J) {n : TangentSpace 𝓘(ℝ, ℝ × F) p} (hn : n ≠ 0) (hnn : (conformalSlab F J hf).val p n n = 0) :
    HasSolutionAcross (conformalSlab F J hf) (fun x ↦ X₁ x.1.1) (fun x ↦ a₁ x.1.1) k p ((conformalSlab F J hf).val p n) := by
  have hnT : ∀ z : ℝ × F, minkowskiForm F ((-1, 0) : ℝ × F) z = z.1 := fun z ↦ by simp
  have hpJ : (chartAt (ℝ × F) p p).1 ∈ J := p.2
  have hJ : ∀ᶠ s in 𝓝 (minkowskiForm F ((-1, 0) : ℝ × F) (chartAt (ℝ × F) p p)), s ∈ J := by rw [hnT]; exact J.isOpen.mem_nhds hpJ
  have hpt : chartAt (ℝ × F) p p ∈ (chartAt (ℝ × F) p).target := mem_chart_target _ p
  have hc : Real.exp (2 * f p.1.1) ≠ 0 := (Real.exp_pos _).ne'
  let n₁ : ℝ × F := n
  have hnn' : minkowskiForm F n₁ n₁ = 0 := by
    rw [conformalSlab_val] at hnn
    exact (mul_eq_zero.1 hnn).resolve_left hc
  have hn1 : n₁.1 ≠ 0 := fun h ↦ hn (by
    rw [minkowskiForm_apply, h, mul_zero, neg_zero, zero_add, real_inner_self_eq_norm_sq] at hnn'
    exact Prod.ext h (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hnn')))
  refine hasSolutionAcross_of_conformallyFlat (T := (-1, 0)) (n := Real.exp (2 * f p.1.1) • n₁) (f := f) (a₁ := a₁) (X₁ := X₁)
    ((conformalSlab_isCkMetric hfC).of_le le_add_self) hk hkm (isLorentzForm_minkowskiForm (F := F)).isInvertible (isLorentzForm_minkowskiForm (F := F)).symm
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun z ↦ ?_
  · rw [map_smul, map_smul, smul_apply, hnn', smul_zero, smul_zero]
  · rw [hnT]; exact mul_ne_zero hc hn1
  · filter_upwards [hJ] with s hs using hfC.contDiffAt (J.isOpen.mem_nhds hs)
  · filter_upwards [hJ] with s hs using hX.contDiffAt (J.isOpen.mem_nhds hs)
  · filter_upwards [hJ] with s hs using ha.contDiffAt (J.isOpen.mem_nhds hs)
  · filter_upwards [(chartAt (ℝ × F) p).open_target.mem_nhds hpt] with y hy
    rw [hnT]; exact conformalSlab_coordIn p hy
  · filter_upwards [(chartAt (ℝ × F) p).open_target.mem_nhds hpt] with y hy
    have hy1 : ((chartAt (ℝ × F) p).symm y).1 = y := (chartAt (ℝ × F) p).right_inv hy
    rw [chartField, timeSlab_chartCoord, hnT, hy1]
  · filter_upwards [(chartAt (ℝ × F) p).open_target.mem_nhds hpt] with y hy
    have hy1 : ((chartAt (ℝ × F) p).symm y).1 = y := (chartAt (ℝ × F) p).right_inv hy
    rw [hnT, hy1]
  · rw [timeSlab_chartCoord, conformalSlab_val, map_smul]; rfl

end Slab

end Lorentz
