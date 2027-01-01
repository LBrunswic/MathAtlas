import Lorentz.MaxwellGauge.Gauge

/-!
# The potential of Maxwell up to gauge: a plane wave, and a source

Target `T-lor-maxwell-gauge` (`programme/roadmap.toml`; `programme/pde/QUESTIONS.md`, Q7, « first step »). **No label is marked**: there is no label.

* `planeWave`, `curvature_planeWave`, `planeWave_isSolution`, `curvature_planeWave_ne_zero`: `A = sin(x₀ - t) dx₁` in `ℝ × ℝ^{n+2}`, of field
  `cos(x₀ - t) (dx₀ - dt) ∧ dx₁`.
* **`planeWave_example`**: `A` and `A' = A + d(t x₀)`, with an equivalence `χ₀` which is known near the slice `{t = 0}` only. All the hypotheses of
  `maxwell_exists_gauge_of_slice` hold, the field is not `0`, and `A' ≠ A`.
* `curvature_eq_planeWave`: every solution which is `A + dχ₀` near the slice has the field of the plane wave.
* `ramp_example`: `t² dx₀` in `ℝ × ℝ^{n+1}`, with the source `J = -2 dx₀`.

## Hypothesis checklist

| the target | here |
|---|---|
| two potentials which differ by `dχ` near the slice, with a field which is not `0` | ✓ `planeWave_example`, every dimension of space `≥ 2`; in dimension 1 the field of a solution without source is constant |

## SCOPE (disclosed)

* Examples only. In `planeWave_example`, `A'` is defined as `A + d(t x₀)`, so its conclusion is clear by itself: it shows that the hypotheses hold together.
  `curvature_eq_planeWave` and the last part of `ramp_example` are for every `A'`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace Module
open scoped ContDiff
open Causal.PdeNegative (curvature maxwellEquation fieldDivergence potentialEquation_isSolution_iff)

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic.Maxwell

variable {n : ℕ}

/-- The coordinate `x_i` of `ℝ × ℝⁿ`, a linear form. -/
def coordX (i : Fin n) : ℝ × (Fin n → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))

theorem coordX_apply (i : Fin n) (v : ℝ × (Fin n → ℝ)) : coordX i v = v.2 i := rfl

/-- The phase `x₀ - t`. -/
def phase (n : ℕ) : ℝ × (Fin (n + 2) → ℝ) →L[ℝ] ℝ := coordX 0 - ContinuousLinearMap.fst ℝ ℝ (Fin (n + 2) → ℝ)

theorem phase_apply (v : ℝ × (Fin (n + 2) → ℝ)) : phase n v = v.2 0 - v.1 := rfl

/-- **A plane wave** in `ℝ × ℝ^{n+2}`: the potential `A = sin(x₀ - t) dx₁`. -/
def planeWave (n : ℕ) (z : ℝ × (Fin (n + 2) → ℝ)) : ℝ × (Fin (n + 2) → ℝ) →L[ℝ] ℝ := Real.sin (phase n z) • coordX 1

theorem contDiff_planeWave : ContDiff ℝ ∞ (planeWave n) := (Real.contDiff_sin.comp (phase n).contDiff).smul contDiff_const

/-- Its field: `F = cos(x₀ - t) (dx₀ - dt) ∧ dx₁`. -/
theorem curvature_planeWave (z v w : ℝ × (Fin (n + 2) → ℝ)) :
    curvature (planeWave n) z v w = Real.cos (phase n z) * (phase n v * w.2 1 - phase n w * v.2 1) := by
  have h : HasFDerivAt (planeWave n) ((Real.cos (phase n z) • phase n).smulRight (coordX 1)) z := ((phase n).hasFDerivAt.sin).smul_const _
  simp only [curvature, h.fderiv, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul, coordX_apply]
  ring

/-- It is a solution of Maxwell's equation without source. -/
theorem planeWave_isSolution : (maxwellEquation (n + 2)).IsSolution (planeWave n) := by
  refine potentialEquation_isSolution_iff.2 ⟨contDiff_planeWave, fun z w ↦ ?_⟩
  have h : ∀ v u, fderiv ℝ (fun y ↦ curvature (planeWave n) y v w) z u =
      -(Real.sin (phase n z) * phase n u * (phase n v * w.2 1 - phase n w * v.2 1)) := fun v u ↦ by
    have h1 : HasFDerivAt (fun y ↦ curvature (planeWave n) y v w) ((phase n v * w.2 1 - phase n w * v.2 1) • (-Real.sin (phase n z)) • phase n) z := by
      simp only [curvature_planeWave]
      exact (phase n).hasFDerivAt.cos.mul_const _
    rw [h1.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ j : Fin (n + 2), phase n (0, Pi.single j 1) = if j = 0 then 1 else 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [phase_apply]
    · simp [phase_apply, hj]
  simp only [fieldDivergence, h, h2]
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp [phase_apply]

/-- Its field is not `0`: at the origin `F(∂ₜ, ∂₁) = -1`. -/
theorem curvature_planeWave_ne_zero : curvature (planeWave n) 0 (1, 0) (0, Pi.single 1 1) = -1 := by
  rw [curvature_planeWave]; simp [phase_apply]

/-- **An instance with a field which is not `0`**, in every dimension `n + 2 ≥ 2`. The potentials `A = sin(x₀ - t) dx₁` and `A' = A + dχ`, `χ = t x₀`, are two different solutions of Maxwell's
equation; the equivalence is known only near the slice, as `χ₀`, which is `t x₀` for `|t| < 1` and `0` elsewhere, and is not continuous. All the hypotheses of `maxwell_exists_gauge_of_slice` hold. -/
theorem planeWave_example (n : ℕ) :
    let A := planeWave n
    let χ : ℝ × (Fin (n + 2) → ℝ) → ℝ := fun z ↦ z.1 * z.2 0
    let A' : ℝ × (Fin (n + 2) → ℝ) → ℝ × (Fin (n + 2) → ℝ) →L[ℝ] ℝ := fun z ↦ A z + fderiv ℝ χ z
    (maxwellEquation (n + 2)).IsSolution A ∧ (maxwellEquation (n + 2)).IsSolution A' ∧ A' ≠ A ∧ curvature A 0 ≠ 0 ∧
    ∃ (O₀ : Opens (ℝ × (Fin (n + 2) → ℝ))) (χ₀ : ℝ × (Fin (n + 2) → ℝ) → ℝ), {p : ℝ × (Fin (n + 2) → ℝ) | p.1 = 0} ⊆ O₀ ∧ ¬ Continuous χ₀ ∧
      (∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) ∧
      ∃ χ' : ℝ × (Fin (n + 2) → ℝ) → ℝ, ContDiff ℝ ∞ χ' ∧ (∀ z, A' z = A z + fderiv ℝ χ' z) ∧ ∀ s, s.1 = 0 → χ' =ᶠ[𝓝 s] χ₀ := by
  intro A χ A'
  have hA := planeWave_isSolution (n := n)
  have hχ : ContDiff ℝ ∞ χ := contDiff_fst.mul (coordX 0).contDiff
  have hA' : (maxwellEquation (n + 2)).IsSolution A' := Causal.PdeNegative.potentialEquation_isGaugeInvariant _ _ _ hA χ hχ
  have hO : IsOpen {z : ℝ × (Fin (n + 2) → ℝ) | |z.1| < 1} := isOpen_lt (by fun_prop) (by fun_prop)
  set χ₀ : ℝ × (Fin (n + 2) → ℝ) → ℝ := fun z ↦ if |z.1| < 1 then χ z else 0 with hχ₀
  have h1 : ∀ z ∈ {z : ℝ × (Fin (n + 2) → ℝ) | |z.1| < 1}, χ₀ =ᶠ[𝓝 z] χ := fun z hz ↦ by
    filter_upwards [hO.mem_nhds hz] with y hy using if_pos hy
  have h2 : ∀ z ∈ {z : ℝ × (Fin (n + 2) → ℝ) | |z.1| < 1}, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z := fun z hz ↦
    ⟨hχ.contDiffAt.congr_of_eventuallyEq (h1 z hz), by rw [(h1 z hz).fderiv_eq]⟩
  have h3 : {p : ℝ × (Fin (n + 2) → ℝ) | p.1 = 0} ⊆ {z : ℝ × (Fin (n + 2) → ℝ) | |z.1| < 1} := fun p hp ↦ by
    have hp : p.1 = 0 := hp
    simp [hp]
  refine ⟨hA, hA', fun h ↦ ?_, fun h ↦ ?_, ⟨_, hO⟩, χ₀, h3, fun h ↦ ?_, h2, maxwell_exists_gauge_of_slice hA hA' 0 (O₀ := ⟨_, hO⟩) h3 h2⟩
  · have h4 : fderiv ℝ χ (0, Pi.single 0 1) = 0 := by
      have h5 : A (0, Pi.single 0 1) + fderiv ℝ χ (0, Pi.single 0 1) = A (0, Pi.single 0 1) := congrFun h _
      simpa using h5
    have h5 : HasFDerivAt χ _ (0, Pi.single 0 1) := (hasFDerivAt_fst (𝕜 := ℝ)).mul (coordX (n := n + 2) 0).hasFDerivAt
    have h6 := congrArg (fun L : ℝ × (Fin (n + 2) → ℝ) →L[ℝ] ℝ ↦ L (1, 0)) (h5.fderiv.symm.trans h4)
    simp at h6
  · have h4 := congrFun (congrFun h (1, 0)) (0, Pi.single 1 1)
    rw [curvature_planeWave_ne_zero] at h4
    norm_num at h4
  · -- along `s ↦ (s, e₀)`, at `s = 1`
    have h4 : Continuous fun s : ℝ ↦ χ₀ (s, Pi.single 0 1) := h.comp (by fun_prop)
    have h5 : Tendsto (fun s : ℝ ↦ χ₀ (s, Pi.single 0 1)) (𝓝[<] 1) (𝓝 0) := by
      have h6 := (h4.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa [hχ₀] using h6
    have h7 : Tendsto (fun s : ℝ ↦ χ₀ (s, Pi.single 0 1)) (𝓝[<] 1) (𝓝 1) := by
      refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
      have h8 : |s| < 1 := abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
      simp [hχ₀, h8, χ]
    exact zero_ne_one (tendsto_nhds_unique h5 h7)

/-- **A consequence**: every solution `A'` of Maxwell's equation which is `sin(x₀ - t) dx₁ + dχ₀` near the slice `{t = 0}` has the field of the plane wave everywhere. -/
theorem curvature_eq_planeWave {A' : ℝ × (Fin (n + 2) → ℝ) → ℝ × (Fin (n + 2) → ℝ) →L[ℝ] ℝ} (hA' : (maxwellEquation (n + 2)).IsSolution A') {O₀ : Opens (ℝ × (Fin (n + 2) → ℝ))}
    (hO₀ : {p : ℝ × (Fin (n + 2) → ℝ) | p.1 = 0} ⊆ O₀) {χ₀ : ℝ × (Fin (n + 2) → ℝ) → ℝ}
    (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = planeWave n z + fderiv ℝ χ₀ z) (z v w : ℝ × (Fin (n + 2) → ℝ)) :
    curvature A' z v w = Real.cos (z.2 0 - z.1) * ((v.2 0 - v.1) * w.2 1 - (w.2 0 - w.1) * v.2 1) := by
  obtain ⟨χ, hχ, h, -⟩ := maxwell_exists_gauge_of_slice planeWave_isSolution hA' 0 hO₀ hχ₀
  rw [show A' = fun z ↦ planeWave n z + fderiv ℝ χ z from funext h, Causal.PdeNegative.curvature_add_fderiv contDiff_planeWave hχ, curvature_planeWave]
  rfl

/-! ### With a source -/

/-- The potential `t² dx₀` in `ℝ × ℝ^{n+1}`; the field is `2 t dt ∧ dx₀`. -/
def rampPotential (n : ℕ) (z : ℝ × (Fin (n + 1) → ℝ)) : ℝ × (Fin (n + 1) → ℝ) →L[ℝ] ℝ := z.1 ^ 2 • coordX 0

/-- **An instance with a source**: `A = t² dx₀` is a solution of `d*dA = J` with the constant current `J = -2 dx₀`, which is not `0`. Every solution `A'` with this source which is
`A + dχ₀` near the slice is `A + dχ` everywhere, with `χ = χ₀` near the slice. -/
theorem ramp_example (n : ℕ) :
    let J : ℝ × (Fin (n + 1) → ℝ) → ℝ × (Fin (n + 1) → ℝ) → ℝ := fun _ w ↦ -2 * w.2 0
    J ≠ 0 ∧ (maxwellPotentialEquation (Pi.basisFun ℝ (Fin (n + 1))) J).IsSolution (rampPotential n) ∧
    ∀ (A' : ℝ × (Fin (n + 1) → ℝ) → ℝ × (Fin (n + 1) → ℝ) →L[ℝ] ℝ), (maxwellPotentialEquation (Pi.basisFun ℝ (Fin (n + 1))) J).IsSolution A' →
      ∀ (O₀ : Opens (ℝ × (Fin (n + 1) → ℝ))) (χ₀ : ℝ × (Fin (n + 1) → ℝ) → ℝ), {p : ℝ × (Fin (n + 1) → ℝ) | p.1 = 0} ⊆ O₀ →
      (∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = rampPotential n z + fderiv ℝ χ₀ z) →
      ∃ χ : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, A' z = rampPotential n z + fderiv ℝ χ z) ∧ ∀ s, s.1 = 0 → χ =ᶠ[𝓝 s] χ₀ := by
  intro J
  have hc : ∀ z v w : ℝ × (Fin (n + 1) → ℝ), curvature (rampPotential n) z v w = 2 * z.1 * (v.1 * w.2 0 - w.1 * v.2 0) := fun z v w ↦ by
    have h : HasFDerivAt (rampPotential n) (((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ (Fin (n + 1) → ℝ)).smulRight (coordX 0)) z := by
      have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2).smul_const (coordX (n := n + 1) 0)
      have e : (2 • z.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ (Fin (n + 1) → ℝ) = (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ (Fin (n + 1) → ℝ) := by simp
      exact e ▸ h1
    simp only [curvature, h.fderiv, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul, coordX_apply, ContinuousLinearMap.coe_fst']
    ring
  have hA : (maxwellPotentialEquation (Pi.basisFun ℝ (Fin (n + 1))) J).IsSolution (rampPotential n) := by
    refine potentialEquation_isSolution_iff.2 ⟨(contDiff_fst.pow 2).smul contDiff_const, fun z w ↦ ?_⟩
    have h : ∀ v u, fderiv ℝ (fun y ↦ curvature (rampPotential n) y v w) z u = 2 * u.1 * (v.1 * w.2 0 - w.1 * v.2 0) := fun v u ↦ by
      have h1 : HasFDerivAt (fun y ↦ curvature (rampPotential n) y v w) ((v.1 * w.2 0 - w.1 * v.2 0) • (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (Fin (n + 1) → ℝ)) z := by
        simp only [hc]
        exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul 2).mul_const _
      rw [h1.fderiv]
      simp only [_root_.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst']
      ring
    simp [divergence, h, J]
  refine ⟨fun h ↦ ?_, hA, fun A' hA' O₀ χ₀ hO₀ hχ₀ ↦ exists_gauge_of_slice hA hA' 0 hO₀ hχ₀⟩
  have h1 := congrFun (congrFun h 0) (0, Pi.single 0 1)
  simp [J] at h1

end SymmetricHyperbolic.Maxwell
