import Lorentz.OsgoodDuality.LinearOde
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The backward dual problem in finite dimension

Programme target `T-lor-osgood-duality`, step 3. `U` has finite dimension, `J, D : U → H` are linear, `J` is injective, `A, B : ℝ → L(H)` are of class `C¹`,
`C : ℝ → L(H)` and `h : ℝ → H` are continuous, `⟪A (J u), J u⟫ ≤ -c ‖J u‖²`.

`OsgoodDuality.exists_galerkin`: if `h = 0` for `t ≥ T`, there is `ψ : ℝ → U` of class `C²`, `ψ = 0` for `t ≥ T`, such that for each `u`, with `p = J ψ' + D ψ`,
`(d/dt) (⟪A p, J u⟫ - ⟪J u, B (J ψ)⟫) = ⟪A p, D u⟫ - ⟪D u, B (J ψ)⟫ - ⟪C (J u), J ψ⟫ + ⟪h, J u⟫`.
It is a linear system of the first order for `ψ` and for the momentum `J*(A p - B J ψ)`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter
open scoped RealInnerProductSpace

noncomputable section

namespace Lorentz.OsgoodDuality

variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {J D : U →L[ℝ] H} {A B C : ℝ → H →L[ℝ] H} {h : ℝ → H} {T c : ℝ}

/-- The mass operator. -/
private def mass (J : U →L[ℝ] H) (A : ℝ → H →L[ℝ] H) (t : ℝ) : U →L[ℝ] U := -(J.adjoint ∘L A t ∘L J)

omit [FiniteDimensional ℝ U] in
private theorem inner_mass (t : ℝ) (u v : U) : ⟪mass J A t u, v⟫ = -⟪A t (J u), J v⟫ := by
  simp [mass, ContinuousLinearMap.adjoint_inner_left]

private theorem isUnit_mass (hc : 0 < c) (hJ : Function.Injective J) {t : ℝ} (hA : ∀ u, ⟪A t (J u), J u⟫ ≤ -c * ‖J u‖ ^ 2) :
    IsUnit (mass J A t) := by
  have h1 : LinearMap.ker (mass J A t : U →ₗ[ℝ] U) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun u hu ↦ ?_
    have h2 : ⟪mass J A t u, u⟫ = 0 := by
      rw [show mass J A t u = 0 from hu, inner_zero_left]
    rw [inner_mass] at h2
    have h3 := hA u
    have h4 : ‖J u‖ ^ 2 ≤ 0 := by nlinarith
    have h5 : J u = 0 := by
      have : ‖J u‖ = 0 := by nlinarith [norm_nonneg (J u)]
      exact norm_eq_zero.1 this
    exact hJ (by rw [h5, map_zero])
  have h2 := (LinearMap.isUnit_iff_ker_eq_bot _).2 h1
  obtain ⟨e, he⟩ := h2
  refine ⟨⟨mass J A t, LinearMap.toContinuousLinearMap (e⁻¹ : (U →ₗ[ℝ] U)ˣ).1, ?_, ?_⟩, rfl⟩
  · ext u
    have := LinearMap.congr_fun e.mul_inv u
    rw [he] at this
    simpa using this
  · ext u
    have := LinearMap.congr_fun e.inv_mul u
    rw [he] at this
    simpa using this

/-- **The Galerkin solution of the backward problem.** -/
theorem exists_galerkin (hc : 0 < c) (hJ : Function.Injective J) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hC : Continuous C)
    (hAt : ∀ t u, ⟪A t (J u), J u⟫ ≤ -c * ‖J u‖ ^ 2) (hh : Continuous h) (hhT : ∀ t, T ≤ t → h t = 0) :
    ∃ ψ : ℝ → U, ContDiff ℝ 2 ψ ∧ (∀ t, T ≤ t → ψ t = 0) ∧ ∀ t u,
      HasDerivAt (fun s ↦ ⟪A s (J (deriv ψ s) + D (ψ s)), J u⟫ - ⟪J u, B s (J (ψ s))⟫)
        (⟪A t (J (deriv ψ t) + D (ψ t)), D u⟫ - ⟪D u, B t (J (ψ t))⟫ - ⟪C t (J u), J (ψ t)⟫ + ⟪h t, J u⟫) t := by
  let S : ℝ → U →L[ℝ] U := fun t ↦ Ring.inverse (mass J A t)
  have hU : ∀ t, IsUnit (mass J A t) := fun t ↦ isUnit_mass hc hJ (hAt t)
  have hm : ContDiff ℝ 1 (mass J A) := (contDiff_const.clm_comp (hA.clm_comp contDiff_const)).neg
  have hS : ContDiff ℝ 1 S := contDiff_iff_contDiffAt.2 fun t ↦ by
    obtain ⟨e, he⟩ := hU t
    have h1 := contDiffAt_ringInverse (𝕜 := ℝ) (n := 1) e
    rw [he] at h1
    exact h1.comp t hm.contDiffAt
  let R : ℝ → U →L[ℝ] U := fun t ↦ S t ∘L (J.adjoint ∘L A t ∘L D - J.adjoint ∘L B t ∘L J)
  have hR : ContDiff ℝ 1 R := hS.clm_comp ((contDiff_const.clm_comp (hA.clm_comp contDiff_const)).sub
    (contDiff_const.clm_comp (hB.clm_comp contDiff_const)))
  let P : ℝ → (U × U) →L[ℝ] U := fun t ↦ R t ∘L ContinuousLinearMap.fst ℝ U U - S t ∘L ContinuousLinearMap.snd ℝ U U
  have hP : Continuous P := (hR.continuous.clm_comp continuous_const).sub (hS.continuous.clm_comp continuous_const)
  let Q : ℝ → (U × U) →L[ℝ] U := fun t ↦ D.adjoint ∘L A t ∘L (J ∘L P t + D ∘L ContinuousLinearMap.fst ℝ U U)
    - (D.adjoint ∘L B t ∘L J) ∘L ContinuousLinearMap.fst ℝ U U - (J.adjoint ∘L (C t).adjoint ∘L J) ∘L ContinuousLinearMap.fst ℝ U U
  have hCa : Continuous fun t ↦ (C t).adjoint := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous.comp hC
  have hAc := hA.continuous
  have hBc := hB.continuous
  have hQ : Continuous Q := ((continuous_const.clm_comp (hAc.clm_comp ((continuous_const.clm_comp hP).add continuous_const))).sub
    ((continuous_const.clm_comp (hBc.clm_comp continuous_const)).clm_comp continuous_const)).sub
    ((continuous_const.clm_comp (hCa.clm_comp continuous_const)).clm_comp continuous_const)
  obtain ⟨ψ, q, hψ0, hψ₀, hq⟩ := exists_linearSystem_backward hP hQ (b := fun t ↦ J.adjoint (h t)) (T := T)
    (J.adjoint.continuous.comp hh) (fun t ht ↦ by rw [hhT t ht, map_zero])
  have hψ : ∀ t, HasDerivAt ψ (R t (ψ t) - S t (q t)) t := fun t ↦ (hψ₀ t).congr_deriv (by simp [P])
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t ↦ (hψ t).continuousAt
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun t ↦ (hq t).continuousAt
  have hψ' : deriv ψ = fun t ↦ R t (ψ t) - S t (q t) := funext fun t ↦ (hψ t).deriv
  have hψ1 : ContDiff ℝ 1 ψ := contDiff_one_iff_deriv.2 ⟨fun t ↦ (hψ t).differentiableAt, by
    rw [hψ']
    exact (hR.continuous.clm_apply hψc).sub (hS.continuous.clm_apply hqc)⟩
  have hq1 : ContDiff ℝ 1 q := contDiff_one_iff_deriv.2 ⟨fun t ↦ (hq t).differentiableAt, by
    rw [show deriv q = _ from funext fun t ↦ (hq t).deriv]
    exact (hQ.clm_apply (hψc.prodMk hqc)).add (J.adjoint.continuous.comp hh)⟩
  have hψ2 : ContDiff ℝ 2 ψ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hψ t).differentiableAt, by simp, ?_⟩
    rw [hψ']
    exact (hR.clm_apply hψ1).sub (hS.clm_apply hq1)
  -- the momentum
  have hqe : ∀ t u, ⟪A t (J (deriv ψ t) + D (ψ t)), J u⟫ - ⟪J u, B t (J (ψ t))⟫ = ⟪q t, u⟫ := by
    intro t u
    have h1 : mass J A t (deriv ψ t) = J.adjoint (A t (D (ψ t))) - J.adjoint (B t (J (ψ t))) - q t := by
      have h2 : deriv ψ t = S t (J.adjoint (A t (D (ψ t))) - J.adjoint (B t (J (ψ t))) - q t) := by
        rw [hψ']; simp [R]
      have h3 := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hU t)) (J.adjoint (A t (D (ψ t))) - J.adjoint (B t (J (ψ t))) - q t)
      rw [h2]
      exact h3
    have h2 := inner_mass (J := J) (A := A) t (deriv ψ t) u
    rw [h1, inner_sub_left, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left] at h2
    rw [map_add, inner_add_left, real_inner_comm (B t (J (ψ t))) (J u)]
    linarith
  refine ⟨ψ, hψ2, hψ0, fun t u ↦ ?_⟩
  rw [show (fun s ↦ ⟪A s (J (deriv ψ s) + D (ψ s)), J u⟫ - ⟪J u, B s (J (ψ s))⟫) = fun s ↦ ⟪q s, u⟫ from funext fun s ↦ hqe s u]
  refine ((hq t).inner ℝ (hasDerivAt_const t u)).congr_deriv ?_
  have h4 : P t (ψ t, q t) = deriv ψ t := (hψ₀ t).deriv.symm
  simp only [Q, sub_apply, ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.coe_fst', h4,
    inner_add_left, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, inner_zero_right, zero_add]
  rw [real_inner_comm (D u) (B t (J (ψ t))), ← real_inner_comm (C t (J u)) (J (ψ t))]

end Lorentz.OsgoodDuality
