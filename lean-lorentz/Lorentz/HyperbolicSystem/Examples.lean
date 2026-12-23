import Lorentz.HyperbolicSystem.System

/-!
# Uniqueness for symmetric hyperbolic systems: positivity of `A(dφ)` is needed

Programme target T-lor-hyperbolic-system-uniqueness (`programme/roadmap.toml`). **No label is marked.**

* `characteristic_smul`: constant coefficients, `p` a covector with `A(p) w = 0`, `w ≠ 0`, `p ≠ 0`: `U = p(·) w` solves `A^i ∂_i U = 0`, `U = 0` on
  `{p = 0}`, and `U` vanishes near no point of `{p = 0}`. So uniqueness fails on every characteristic hyperplane, for every such system.
* `not_uniqueness_of_semidefinite`: `eventuallyEq_zero_of_norm_le` is false when `A(dφ)` is only positive semidefinite and not zero: on
  `ℝ × ℝ`, for `(u₁, u₂)`, the equations `(∂_t + ∂_x) u₁ = 0`, `∂_t u₂ = 0` and the hypersurface `{x = 0}`. The first block is positive, the second is a
  characteristic transport equation.
* `not_uniqueness_of_characteristic_transport`: the same for the coupled theorem `eventuallyEq_zero_transport`, with `dφ(Y) = 0`, `Y ≠ 0`, and the
  hyperbolic block positive.
* `transport_eventuallyEq_zero`: an application, one transport equation `∂_Y v = O(|v|)`.
* `wave_firstOrder_eventuallyEq`: an application of `eventuallyEq_of_linear`, the wave equation on `ℝ × ℝ` as a first order system.

## SCOPE (disclosed)

* The counterexamples have `A(dφ)` degenerate. An invertible `A(dφ)` with both signs is not treated: nothing is claimed there.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic

/-- **On a characteristic hyperplane uniqueness fails**, for every system with constant coefficients: `U = p(·) w`, `A(p) w = 0`. -/
theorem characteristic_smul {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Fintype ι] (S : ι → W →L[ℝ] W) (X : ι → V) {p : V →L[ℝ] ℝ} (hp : p ≠ 0) {w : W} (hw : w ≠ 0)
    (hchar : ∑ i, p (X i) • S i w = 0) :
    (∀ x, ∑ i, S i (fderiv ℝ (fun y ↦ p y • w) x (X i)) = 0) ∧ (∀ x, p x = 0 → p x • w = 0) ∧
      ∀ x₀, p x₀ = 0 → ¬ (fun y ↦ p y • w) =ᶠ[𝓝 x₀] 0 := by
  refine ⟨fun x ↦ ?_, fun x hx ↦ by simp [hx], fun x₀ hx₀ h ↦ ?_⟩
  · rw [(p.hasFDerivAt.smul_const w).fderiv]
    simpa using hchar
  · obtain ⟨v, hv⟩ : ∃ v, p v ≠ 0 := by
      by_contra! h
      exact hp (ContinuousLinearMap.ext h)
    have h2 : Tendsto (fun t : ℝ ↦ x₀ + t • v) (𝓝[≠] 0) (𝓝 x₀) := by
      have : ContinuousAt (fun t : ℝ ↦ x₀ + t • v) 0 := by fun_prop
      simpa [ContinuousAt] using this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((h2.eventually h).and self_mem_nhdsWithin).exists
    have h3 : p (x₀ + t • v) • w = 0 := ht
    rw [map_add, hx₀, map_smul, zero_add, smul_eq_mul] at h3
    exact smul_ne_zero (mul_ne_zero ht0 hv) hw h3

/-- **`eventuallyEq_zero_of_norm_le` is false when `A(dφ)` is only positive semidefinite**, even if it is not `0`. -/
theorem not_uniqueness_of_semidefinite :
    ¬ ∀ (A : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (φ : ℝ × ℝ → ℝ) (U : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ i, (A i : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric) → ContDiff ℝ ∞ φ → φ 0 = 0 →
      (∀ w, 0 ≤ ∑ i, fderiv ℝ φ 0 (![(1, 0), (0, 1)] i) * ⟪A i w, w⟫) →
      (∃ w, 0 < ∑ i, fderiv ℝ φ 0 (![(1, 0), (0, 1)] i) * ⟪A i w, w⟫) → ContDiff ℝ ∞ U →
      (∀ x, ∑ i, A i (fderiv ℝ U x (![(1, 0), (0, 1)] i)) = 0) → (∀ x, φ x = 0 → U x = 0) → U =ᶠ[𝓝 0] 0 := fun H ↦ by
  -- `A₀ = 1`, `A₁` the projection on the first component
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1)
  have hP : ∀ w w' : EuclideanSpace ℝ (Fin 2), ⟪P w, w'⟫ = w 0 * w' 0 := fun w w' ↦ by
    simp [P, inner_smul_left, EuclideanSpace.inner_single_left]
  let A : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ![ContinuousLinearMap.id ℝ _, P]
  set p : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hd : fderiv ℝ p 0 = p := p.fderiv
  set w₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hw₁ : w₁ ≠ 0 := fun h ↦ by simpa [w₁] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
  have hp : p ≠ 0 := fun h ↦ by simpa [p] using congrArg (fun q : ℝ × ℝ →L[ℝ] ℝ ↦ q (0, 1)) h
  obtain ⟨h1, h2, h3⟩ := characteristic_smul A ![(1, 0), (0, 1)] hp hw₁ (by simp [Fin.sum_univ_two, A, P, p, w₁])
  refine h3 0 (map_zero p) (H A p (fun y ↦ p y • w₁) (fun i ↦ ?_) p.contDiff (map_zero p) (fun w ↦ ?_) ⟨EuclideanSpace.single 0 1, ?_⟩
    (p.contDiff.smul contDiff_const) h1 h2)
  · fin_cases i
    · exact fun w w' ↦ rfl
    · intro w w'
      change ⟪P w, w'⟫ = ⟪w, P w'⟫
      rw [hP, real_inner_comm, hP, mul_comm]
  · rw [hd]
    simp only [Fin.sum_univ_two, A, p, Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_snd', zero_mul, one_mul,
      zero_add, hP]
    exact mul_self_nonneg _
  · rw [hd]
    simp [Fin.sum_univ_two, A, p, hP]

/-- **The coupled theorem is false for a characteristic transport equation**: `Y ≠ 0` with `dφ(Y) = 0`, the hyperbolic block being positive. -/
theorem not_uniqueness_of_characteristic_transport :
    ¬ ∀ (Y X : ℝ × ℝ) (φ v r : ℝ × ℝ → ℝ), Y ≠ 0 → ContDiff ℝ ∞ φ → φ 0 = 0 → fderiv ℝ φ 0 Y = 0 → 0 < fderiv ℝ φ 0 X →
      ContDiff ℝ ∞ v → ContDiff ℝ ∞ r → (∀ x, fderiv ℝ v x Y = 0) → (∀ x, fderiv ℝ r x X = 0) →
      (∀ x, φ x = 0 → v x = 0 ∧ r x = 0) → v =ᶠ[𝓝 0] 0 ∧ r =ᶠ[𝓝 0] 0 := fun H ↦ by
  set p : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hd : ∀ x, fderiv ℝ p x = p := fun x ↦ p.fderiv
  have hp : p ≠ 0 := fun h ↦ by simpa [p] using congrArg (fun q : ℝ × ℝ →L[ℝ] ℝ ↦ q (0, 1)) h
  obtain ⟨-, -, h3⟩ := characteristic_smul (W := ℝ) (ι := Unit) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ ((1, 0) : ℝ × ℝ)) hp
    one_ne_zero (by simp [p])
  refine h3 0 (map_zero p) ?_
  have := (H (1, 0) (0, 1) p p (fun _ ↦ 0) (by simp) p.contDiff (map_zero p) (by rw [hd]; simp [p]) (by rw [hd]; simp [p]) p.contDiff
    contDiff_const (fun x ↦ by rw [hd]; simp [p]) (by simp) fun x hx ↦ ⟨hx, rfl⟩).1
  simpa using this

/-- **An application**: a C¹ function with `|∂_Y v| ≤ C |v|` near `x₀` that vanishes on a hypersurface transversal to `Y` vanishes near `x₀`. -/
theorem transport_eventuallyEq_zero {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {Y : V → V} {φ : V → ℝ} {v : V → W} {x₀ : V} {C : ℝ}
    (hY : ContDiffAt ℝ 1 Y x₀) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0) (hYpos : 0 < fderiv ℝ φ x₀ (Y x₀))
    (hv : ContDiffAt ℝ 1 v x₀) (heq : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ v x (Y x)‖ ≤ C * ‖v x‖) (hdata : ∀ᶠ x in 𝓝 x₀, φ x = 0 → v x = 0) :
    v =ᶠ[𝓝 x₀] 0 := by
  obtain ⟨q, hq, hq0⟩ := exists_symm_posDef W
  exact eventuallyEq_zero_of_symmetrizer (ι := Unit) (h := fun _ ↦ q) (S := fun _ _ ↦ ContinuousLinearMap.id ℝ W) (X := fun _ ↦ Y)
    (fun _ ↦ hY) continuousAt_const (fun _ ↦ contDiffAt_const) (Eventually.of_forall fun x p w w' ↦ by simp [hq w w']) hφ h0
    (fun w hw ↦ by simpa using mul_pos hYpos (hq0 w hw)) hv (by simpa using heq) hdata

/-- **An application**: the wave equation on `ℝ × ℝ` as a first order system, `∂_t u₀ = ∂_x u₁ + f₀`, `∂_t u₁ = ∂_x u₀ + f₁`. Two C¹ solutions near
`x₀` that are equal on the slice of `x₀` are equal near `x₀`. -/
theorem wave_firstOrder_eventuallyEq {U₁ U₂ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {x₀ : ℝ × ℝ} (h₁ : ContDiffAt ℝ 1 U₁ x₀)
    (h₂ : ContDiffAt ℝ 1 U₂ x₀)
    (e₁ : ∀ᶠ x in 𝓝 x₀, fderiv ℝ U₁ x (1, 0) 0 = fderiv ℝ U₁ x (0, 1) 1 + f x 0 ∧
      fderiv ℝ U₁ x (1, 0) 1 = fderiv ℝ U₁ x (0, 1) 0 + f x 1)
    (e₂ : ∀ᶠ x in 𝓝 x₀, fderiv ℝ U₂ x (1, 0) 0 = fderiv ℝ U₂ x (0, 1) 1 + f x 0 ∧
      fderiv ℝ U₂ x (1, 0) 1 = fderiv ℝ U₂ x (0, 1) 0 + f x 1)
    (hdata : ∀ᶠ x in 𝓝 x₀, x.1 = x₀.1 → U₁ x = U₂ x) : U₁ =ᶠ[𝓝 x₀] U₂ := by
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (-1)) +
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 1 (-1))
  have hP : ∀ w w' : EuclideanSpace ℝ (Fin 2), ⟪P w, w'⟫ = -(w 1 * w' 0) - w 0 * w' 1 := fun w w' ↦ by
    simp [P, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
    ring
  have hd : fderiv ℝ (fun x : ℝ × ℝ ↦ x.1 - x₀.1) x₀ = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (hasFDerivAt_fst.sub_const x₀.1).fderiv
  have hsys : ∀ D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), ∀ x, (D (1, 0) 0 = D (0, 1) 1 + f x 0 ∧ D (1, 0) 1 = D (0, 1) 0 + f x 1) →
      ∑ i, (![ContinuousLinearMap.id ℝ _, P] : Fin 2 → _) i (D (![(1, 0), (0, 1)] i)) = f x := fun D x h ↦ by
    ext i
    fin_cases i
    · simp [Fin.sum_univ_two, P, h.1]
    · simp [Fin.sum_univ_two, P, h.2]
  refine eventuallyEq_of_linear (A := fun i _ ↦ (![ContinuousLinearMap.id ℝ _, P] : Fin 2 → _) i)
    (X := fun i _ ↦ (![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ) i) (B := fun _ ↦ 0) (f := f) (φ := fun x ↦ x.1 - x₀.1)
    (fun _ ↦ contDiffAt_const) (fun _ ↦ contDiffAt_const) (fun i ↦ Eventually.of_forall fun x ↦ ?_) continuousAt_const (by fun_prop)
    (sub_self _) (fun w hw ↦ ?_) h₁ h₂ ?_ ?_ (hdata.mono fun x hx h ↦ hx (sub_eq_zero.1 h))
  · fin_cases i
    · exact fun w w' ↦ rfl
    · intro w w'
      change ⟪P w, w'⟫ = ⟪w, P w'⟫
      rw [hP, real_inner_comm, hP]
      ring
  · rw [hd]
    simpa [Fin.sum_univ_two] using pow_pos (norm_pos_iff.2 hw) 2
  · filter_upwards [e₁] with x hx
    rw [hsys _ x hx]
    simp
  · filter_upwards [e₂] with x hx
    rw [hsys _ x hx]
    simp

end SymmetricHyperbolic
