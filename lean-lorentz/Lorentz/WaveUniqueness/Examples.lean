import Lorentz.WaveUniqueness.Linear
import Lorentz.QuasilinearEquation.Examples

/-!
# Uniqueness across a hypersurface: the hypothesis on the gradient is needed

Programme target T-lor-linear-wave-uniqueness (`programme/roadmap.toml`). **No label is marked.**

* `characteristic_cube`: for any Lorentzian form `b` and any null vector `n ≠ 0`, `φ = b(n, ·)`: `w = φ³` solves `b^{ij} ∂_i ∂_j w = 0`, `w = 0`
  and `dw = 0` on `{φ = 0}`, and `w` vanishes near no point of `{φ = 0}`.
* `not_uniqueness_of_null_gradient`: so `linearWave_eventuallyEq_zero` is false for the wave equation of `ℝ × ℝ` when `b(n, n) < 0` is
  replaced by `b(n, n) = 0`, `n ≠ 0`.
* `Quasilinear.semilinear_eventuallyEq_zero`: an application, `m^{μν} ∂_μ ∂_ν u = F(u, du)` with `F(0, 0) = 0`.
* `variable_speed_eventuallyEq_zero`: an application with coefficients that are not constant, `-∂_t² w + a(t, x) ∂_x² w = 0`.

## SCOPE (disclosed)

* The counterexamples have a null gradient. A hypersurface with a spacelike gradient is not treated: nothing is claimed there.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **On a characteristic hypersurface uniqueness fails**: `w = φ³`, `φ = b(n, ·)`, `n` null. -/
theorem characteristic_cube {b : V →L[ℝ] V →L[ℝ] ℝ} (hb : IsLorentzForm b) {n : V} (hn : n ≠ 0) (hnn : b n n = 0) :
    (∀ x, formTrace b (fderiv ℝ (fderiv ℝ fun y ↦ b n y ^ 3) x) = 0) ∧
    (∀ x, b n x = 0 → b n x ^ 3 = 0 ∧ fderiv ℝ (fun y ↦ b n y ^ 3) x = 0) ∧
    ∀ x₀, b n x₀ = 0 → ¬ (fun y ↦ b n y ^ 3) =ᶠ[𝓝 x₀] 0 := by
  have e1 : ∀ x, HasFDerivAt (fun y ↦ b n y ^ 3) ((3 * b n x ^ 2) • b n) x := fun x ↦ by
    simpa using (b n).hasFDerivAt.pow 3
  have e2 : ∀ x, fderiv ℝ (fderiv ℝ fun y ↦ b n y ^ 3) x = (b n).smulRight ((6 * b n x) • b n) := fun x ↦ by
    rw [show fderiv ℝ (fun y ↦ b n y ^ 3) = fun y ↦ (3 * b n y ^ 2) • b n from funext fun y ↦ (e1 y).fderiv]
    refine ((((b n).hasFDerivAt.pow 2).const_mul 3).smul_const (b n)).fderiv.trans ?_
    ext v v'
    simp
    ring
  refine ⟨fun x ↦ ?_, fun x hx ↦ ⟨by simp [hx], by rw [(e1 x).fderiv, hx]; simp⟩, fun x₀ hx₀ h ↦ ?_⟩
  · rw [e2, formTrace_smulRight hb.isInvertible rfl, hnn, mul_zero]
  · have h1 : b n ≠ 0 := fun h ↦ hn (hb.isInvertible.injective (by rw [h, map_zero]))
    obtain ⟨v, hv⟩ : ∃ v, b n v ≠ 0 := by
      by_contra! h
      exact h1 (ContinuousLinearMap.ext h)
    have h2 : Tendsto (fun t : ℝ ↦ x₀ + t • v) (𝓝[≠] 0) (𝓝 x₀) := by
      have : ContinuousAt (fun t : ℝ ↦ x₀ + t • v) 0 := by fun_prop
      simpa [ContinuousAt] using this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((h2.eventually h).and self_mem_nhdsWithin).exists
    have h3 : (b n (x₀ + t • v)) ^ 3 = 0 := ht
    rw [map_add, hx₀, map_smul, zero_add, smul_eq_mul] at h3
    exact mul_ne_zero ht0 hv (pow_eq_zero_iff (by norm_num) |>.1 h3)

/-- **`linearWave_eventuallyEq_zero` is false with a null gradient**, for the wave equation on `ℝ × ℝ`. -/
theorem not_uniqueness_of_null_gradient :
    ¬ ∀ (w φ : ℝ × ℝ → ℝ) (n : ℝ × ℝ), ContDiff ℝ ∞ w → ContDiff ℝ ∞ φ → φ 0 = 0 →
      minkowskiForm ℝ n = fderiv ℝ φ 0 → n ≠ 0 → minkowskiForm ℝ n n = 0 →
      (∀ x, formTrace (minkowskiForm ℝ) (fderiv ℝ (fderiv ℝ w) x) = 0) →
      (∀ x, φ x = 0 → w x = 0 ∧ fderiv ℝ w x = 0) → w =ᶠ[𝓝 0] 0 := fun H ↦ by
  have hb : IsLorentzForm (minkowskiForm ℝ) := Quasilinear.waveG_isLorentzForm ℝ 0 0
  have hn : ((1, 1) : ℝ × ℝ) ≠ 0 := by simp
  have hnn : minkowskiForm ℝ (1, 1) (1, 1) = 0 := by simp
  obtain ⟨h1, h2, h3⟩ := characteristic_cube hb hn hnn
  exact h3 0 (map_zero _) (H _ (minkowskiForm ℝ (1, 1)) (1, 1) ((minkowskiForm ℝ (1, 1)).contDiff.pow 3)
    (minkowskiForm ℝ (1, 1)).contDiff (map_zero _) (ContinuousLinearMap.fderiv _).symm hn hnn h1 h2)

/-- **An application with variable coefficients**: `-∂_t² w + a(t, x) ∂_x² w = 0` on `ℝ × ℝ`, `a` C¹ and positive at `x₀`, with no data on
`{t = t₀}`. -/
theorem variable_speed_eventuallyEq_zero {a w : ℝ × ℝ → ℝ} {x₀ : ℝ × ℝ} (ha : ContDiffAt ℝ 1 a x₀) (ha0 : 0 < a x₀)
    (hw : ContDiffAt ℝ 2 w x₀)
    (heq : ∀ᶠ x in 𝓝 x₀, -fderiv ℝ (fun y ↦ fderiv ℝ w y (1, 0)) x (1, 0) + a x * fderiv ℝ (fun y ↦ fderiv ℝ w y (0, 1)) x (0, 1) = 0)
    (hdata : ∀ᶠ x in 𝓝 x₀, x.1 = x₀.1 → w x = 0 ∧ fderiv ℝ w x = 0) : w =ᶠ[𝓝 x₀] 0 := by
  let b : Fin 2 → Fin 2 → ℝ × ℝ → ℝ := ![![fun _ ↦ -1, fun _ ↦ 0], ![fun _ ↦ 0, a]]
  have hd : fderiv ℝ (fun x : ℝ × ℝ ↦ x.1 - x₀.1) x₀ = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (hasFDerivAt_fst.sub_const x₀.1).fderiv
  refine linearWave_eventuallyEq_zero_of_basis (Basis.finTwoProd ℝ) (b := b) (B := fun _ _ ↦ 0) (c := fun _ ↦ 0)
    (φ := fun x ↦ x.1 - x₀.1) ?_ ?_ ⟨![1, 0], ?_, fun ξ h1 h2 ↦ ?_⟩ (fun _ ↦ continuousAt_const) continuousAt_const hw
    (by fun_prop) (sub_self _) ?_ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [b, contDiffAt_const, ha]
  · refine Eventually.of_forall fun x i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [b]
  · simp [b, Fin.sum_univ_two]
  · have h3 : ξ 0 = 0 := by simpa [b, Fin.sum_univ_two] using h1
    have h4 : ξ 1 ≠ 0 := fun h ↦ h2 (by ext i; fin_cases i <;> simp [h3, h])
    have : 0 < ξ 1 ^ 2 := by positivity
    simp [b, Fin.sum_univ_two, h3]
    nlinarith
  · simp [b, Fin.sum_univ_two, hd]
  · filter_upwards [heq] with x hx
    simpa [b, Fin.sum_univ_two] using hx
  · filter_upwards [hdata] with x hx h
    exact hx (sub_eq_zero.1 h)

namespace Quasilinear

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- **An application**: a solution of `m^{μν} ∂_μ ∂_ν u = F(u, du)`, `F` smooth with `F(0, 0) = 0`, that has no data on `{t = 0}` vanishes near
each point of `{t = 0}` in its domain. -/
theorem semilinear_eventuallyEq_zero {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ F p.1 p.2)) (hF0 : F 0 0 = 0) {W : Opens (ℝ × X)} {u : ℝ × X → ℝ}
    (hu : IsSolution (waveG X) F W u) (hdata : ∀ x ∈ W, x.1 = 0 → u x = 0 ∧ fderiv ℝ u x = 0) {x₀ : ℝ × X} (hx₀ : x₀ ∈ W)
    (h0 : x₀.1 = 0) : u =ᶠ[𝓝 x₀] 0 := by
  have h2 : IsSolution (waveG X) F W 0 := by
    refine ⟨contDiffOn_const, fun _ _ ↦ waveG_isLorentzForm X _ _, fun x _ ↦ ?_⟩
    simp [hF0]
  refine smoothUniqueNear (ℝ × X) (waveG X) F (contDiff_waveG X _) hF W u 0 Prod.fst hu h2 contDiff_fst.contDiffOn
    (fun x hx h ↦ by simpa using hdata x hx h) x₀ hx₀ h0 ⟨(-1, 0), ?_, ?_⟩
  · change minkowskiForm X (-1, 0) (-1, 0) < 0
    simp
  · change minkowskiForm X (-1, 0) = _
    rw [fderiv_fst]
    ext v <;> simp

end Quasilinear

end Lorentz
