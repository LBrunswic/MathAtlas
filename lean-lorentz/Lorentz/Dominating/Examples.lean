import Lorentz.Dominating.Transport

/-!
# The energy current is causal: a quasilinear equation, and two coupled fields

Target `T-loc-dominating-energy` (`programme/roadmap.toml`, DEC-386). **No label is marked**: no label of `ETT.tex`. Lecture notes:
`lectures/ett/16-dominating.tex`; their labels are given between brackets. Instances of `cor:states` and of `prop:several`.

* `burgersSystem`, **`burgers_dominates_of_abs_le_one`**, `burgers_const` [`cor:states`]: Burgers' equation `∂ₜ u + u ∂ₓ u = 0`, whose cones depend on the solution, and the
  set of states `|u| ≤ 1`: the light cones dominate it at all the solutions with these values.
* `variableSymmetrizer`, `isSymmetrization_variableSymmetrizer`, **`scaledBurgers_dominates`**: an instance of `dominates_of_isSymmetrization` where the symmetrizer depends on the
  point and on the state, and is not continuous: Burgers' equation divided by `c(p, z)`, which is `1` or `2`.
* `twoWaySystem`, **`twoWay_dominates`**, `twoWay_energyCurrent`, `twoWay_isSolution_exp` [`prop:several`]: `∂ₜ a + ∂ₓ a = b`, `∂ₜ b - ∂ₓ b = a`. The half-lines of the two
  fields are `(1, 1)` and `(1, -1)`, and `E(a, b) = a² (1, 1) + b² (1, -1)`; the light cone, their convex hull, dominates the pair.

## Hypothesis checklist

| the text | here |
|---|---|
| `cor:states`: `G`, `E_{x,z}(w) ∈ C(x)` for `(x, z) ∈ G` | ✓ `G = {(p, z) : |z| ≤ 1}` |
| `prop:several`: `W₁`, `W₂` orthogonal, preserved, not `0` | ✓ the two axes of `ℝ²` |

## SCOPE (disclosed)

* The solutions of Burgers' equation on the whole of `ℝ²` which are given here are constants. A solution which is not constant, on `]0, ∞[ × ℝ`, is in `Dominating.Slab`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace
open Causal (ConePair IsRegularCone coneAt slopeClosed slopePair)

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic

/-- The light cones of `ℝ × F` have no full fibre. -/
theorem lightCone_regular {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℝ × F) :
    IsRegularCone (coneAt (slopePair F 1 1 one_pos le_rfl).causal.carrier p) := Causal.slopeClosed_isRegular one_pos

theorem mem_lightCone {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p v : ℝ × F} (h0 : 0 < v.1) (h : ‖v.2‖ ≤ v.1) :
    (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) ∈ (slopePair F 1 1 one_pos le_rfl).causal.carrier :=
  show v ≠ 0 ∧ ‖v.2‖ ≤ 1 * v.1 from ⟨fun h' ↦ by simp [h'] at h0, by rwa [one_mul]⟩

/-! ### Burgers' equation -/

/-- **Burgers' equation** `∂ₜ u + u ∂ₓ u = 0`, a symmetric system on `ℝ²` whose coefficients depend on the solution. -/
def burgersSystem : SymmetricSystem (ℝ × ℝ) (ℝ × ℝ) ℝ :=
  transportSystem (fun _ z ↦ (1, z)) (fun _ _ ↦ 0) (contDiff_const.prodMk contDiff_snd) contDiff_const

theorem burgers_isSolution_iff {u : ℝ × ℝ → ℝ} : burgersSystem.equation.IsSolution u ↔
    ContDiff ℝ 1 u ∧ ∀ p, fderiv ℝ u p (1, 0) + u p * fderiv ℝ u p (0, 1) = 0 := by
  rw [burgersSystem, transportSystem_isSolution_iff]
  refine and_congr Iff.rfl (forall_congr' fun p ↦ ?_)
  rw [← smul_eq_mul, ← map_smul, ← map_add]
  simp

/-- The energy currents of Burgers' equation, for the states `|z| ≤ 1`, are in the light cones. -/
theorem burgers_mem_lightCone {z : ℝ} (hz : |z| ≤ 1) (p : ℝ × ℝ) {w : ℝ} (hw : w ≠ 0) :
    (⟨p, burgersSystem.energyCurrent p z w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ (slopePair ℝ 1 1 one_pos le_rfl).causal.carrier := by
  have h1 : (burgersSystem.energyCurrent p z w : ℝ × ℝ) = ‖w‖ ^ 2 • ((1 : ℝ), z) := transportSystem_energyCurrent p z w
  have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h3 := mem_lightCone (F := ℝ) (p := p) (v := ‖w‖ ^ 2 • ((1 : ℝ), z)) (by simp; positivity) (by
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one, norm_mul, norm_pow, Real.norm_eq_abs, abs_abs]
    exact mul_le_of_le_one_right (by positivity) hz)
  exact h1.symm ▸ h3

/-- **A set of states** (`cor:states`): the light cones of slope `1` dominate Burgers' equation at every solution with `|u| ≤ 1`. The cones are the same for all these
solutions. -/
theorem burgers_dominates_of_abs_le_one {u : ℝ × ℝ → ℝ} (hu : burgersSystem.equation.IsSolution u) (h : ∀ p, |u p| ≤ 1) :
    (slopePair ℝ 1 1 one_pos le_rfl).causality.Dominates burgersSystem.equation u :=
  SymmetricSystem.dominates_of_states lightCone_regular (G := {p | |p.2| ≤ 1}) (fun p _ _ hz hw ↦ burgers_mem_lightCone hz p hw) hu h

/-- **An instance**: the constants `c`, `|c| ≤ 1`, are such solutions. -/
theorem burgers_const {c : ℝ} (hc : |c| ≤ 1) : burgersSystem.equation.IsSolution (fun _ ↦ c) ∧
    (slopePair ℝ 1 1 one_pos le_rfl).causality.Dominates burgersSystem.equation fun _ ↦ c := by
  have h : burgersSystem.equation.IsSolution (fun _ ↦ c) := burgers_isSolution_iff.2 ⟨contDiff_const, fun p ↦ by simp⟩
  exact ⟨h, burgers_dominates_of_abs_le_one h fun _ ↦ hc⟩

/-! ### A symmetrizer which is not constant -/

/-- A factor which depends on the point and on the state, and is not continuous. -/
def variableSymmetrizer (p : ℝ × ℝ) (z : ℝ) : ℝ := if p.1 + z ≤ 0 then 1 else 2

theorem variableSymmetrizer_ne_zero (p : ℝ × ℝ) (z : ℝ) : variableSymmetrizer p z ≠ 0 := by
  unfold variableSymmetrizer; split <;> norm_num

/-- **Burgers' equation divided by `c(p, u)`** is symmetrized by the forms `c(p, z) w w'`. Its own symbol is not continuous. -/
theorem isSymmetrization_variableSymmetrizer : IsSymmetrization burgersSystem.toForm (fun p z ↦ variableSymmetrizer p z • Lorentz.innerForm ℝ)
    (fun p z ↦ (variableSymmetrizer p z)⁻¹ • burgersSystem.symbol p z) (fun _ _ ↦ 0) where
  form p z σ w w' := by
    refine (burgersSystem.isSymmetrization_toForm.form p z σ w w').trans ?_
    change _ = variableSymmetrizer p z • Lorentz.innerForm ℝ ((variableSymmetrizer p z)⁻¹ • burgersSystem.symbol p z σ w) w'
    rw [map_smul]
    change _ = variableSymmetrizer p z • ((variableSymmetrizer p z)⁻¹ • Lorentz.innerForm ℝ (burgersSystem.symbol p z σ w) w')
    rw [smul_inv_smul₀ (variableSymmetrizer_ne_zero p z)]
  source p z w' := by
    change (Lorentz.innerForm ℝ (0 : ℝ)) w' = variableSymmetrizer p z • (Lorentz.innerForm ℝ (0 : ℝ)) w'
    simp

/-- **An instance with a symmetrizer which is not constant**: the light cones dominate Burgers' equation divided by `c(p, u)` at its
constant solutions `c`, `|c| ≤ 1`. -/
theorem scaledBurgers_dominates {c : ℝ} (hc : |c| ≤ 1) :
    (systemEquation (fun p z ↦ (variableSymmetrizer p z)⁻¹ • burgersSystem.symbol p z) (fun _ _ ↦ 0)).IsSolution (fun _ ↦ c) ∧
    (slopePair ℝ 1 1 one_pos le_rfl).causality.Dominates
      (systemEquation (fun p z ↦ (variableSymmetrizer p z)⁻¹ • burgersSystem.symbol p z) (fun _ _ ↦ 0)) fun _ ↦ c := by
  have h : (systemEquation (fun p z ↦ (variableSymmetrizer p z)⁻¹ • burgersSystem.symbol p z) (fun _ _ ↦ 0)).IsSolution fun _ ↦ c := by
    refine systemEquation_isSolution_iff.2 ⟨contMDiff_const, fun p ↦ ?_⟩
    have h0 : dMap (E := ℝ × ℝ) (fun _ : ℝ × ℝ ↦ c) p = 0 := by rw [dMap_eq_fderiv]; simp
    rw [h0]
    simp [principal]
  exact ⟨h, dominates_of_isSymmetrization isSymmetrization_variableSymmetrizer lightCone_regular h fun p w hw ↦ burgers_mem_lightCone hc p hw⟩

/-! ### Two fields which act on each other by the terms without derivative -/

/-- The projection of `ℝ²` onto the axis `i`. -/
def axisProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i 1)

theorem axisProj_apply (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) : axisProj i w = EuclideanSpace.single i (w i) := by
  ext j
  by_cases h : j = i <;> simp [axisProj, h]

theorem inner_axisProj (i : Fin 2) (w w' : EuclideanSpace ℝ (Fin 2)) : ⟪axisProj i w, w'⟫ = w i * w' i := by
  rw [axisProj_apply, EuclideanSpace.inner_single_left]
  simp

/-- The symbol of `(∂ₜ a + ∂ₓ a, ∂ₜ b - ∂ₓ b)`. -/
def twoWaySymbol : NormedSymbol (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)) := fun _ _ ↦
  (ContinuousLinearMap.apply ℝ ℝ ((1, 1) : ℝ × ℝ)).smulRight (axisProj 0) + (ContinuousLinearMap.apply ℝ ℝ ((1, -1) : ℝ × ℝ)).smulRight (axisProj 1)

theorem twoWaySymbol_apply (p : ℝ × ℝ) (z w : EuclideanSpace ℝ (Fin 2)) (σ : ℝ × ℝ →L[ℝ] ℝ) :
    twoWaySymbol p z σ w = σ (1, 1) • axisProj 0 w + σ (1, -1) • axisProj 1 w := rfl

/-- The exchange of the two unknowns. -/
def swapCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1) + (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1)

/-- **The system `∂ₜ a + ∂ₓ a = b`, `∂ₜ b - ∂ₓ b = a`**: two transports in opposite directions, coupled by the terms without derivative. -/
def twoWaySystem : SymmetricSystem (ℝ × ℝ) (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)) :=
  .ofNormed twoWaySymbol (fun _ z ↦ swapCoord z) (fun p z σ w w' ↦ by
    change ⟪twoWaySymbol p z σ w, w'⟫ = ⟪w, twoWaySymbol p z σ w'⟫
    rw [real_inner_comm _ w]
    simp only [twoWaySymbol_apply, inner_add_left, real_inner_smul_left, inner_axisProj]
    ring) contDiff_const (swapCoord.contDiff.comp contDiff_snd)

theorem twoWay_isSolution_iff {u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} : twoWaySystem.equation.IsSolution u ↔ ContDiff ℝ 1 u ∧
    ∀ p, fderiv ℝ u p (1, 1) 0 = u p 1 ∧ fderiv ℝ u p (1, -1) 1 = u p 0 := by
  rw [twoWaySystem, SymmetricSystem.ofNormed_isSolution_iff]
  refine and_congr Iff.rfl (forall_congr' fun p ↦ ?_)
  have key : ∀ (D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)), ∑ i, twoWaySymbol p (u p) (coordForm (ℝ × ℝ) i) (D (finBasis ℝ (ℝ × ℝ) i)) =
      axisProj 0 (D (1, 1)) + axisProj 1 (D (1, -1)) := fun D ↦ by
    have h : ∀ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : ℝ × ℝ),
        ∑ i, coordForm (ℝ × ℝ) i v • L (D (finBasis ℝ (ℝ × ℝ) i)) = L (D v) := fun L v ↦ by
      conv_rhs => rw [← (finBasis ℝ (ℝ × ℝ)).sum_repr v]
      simp only [map_sum, map_smul]
      rfl
    simp only [twoWaySymbol_apply, Finset.sum_add_distrib, h]
  rw [key]
  constructor
  · intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    simp [axisProj_apply, swapCoord] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [axisProj_apply, swapCoord, h0, h1]

/-- **The energy current of the pair is the sum of those of the two fields**: `E(a, b) = a² (1, 1) + b² (1, -1)`. -/
theorem twoWay_energyCurrent (p : ℝ × ℝ) (z w : EuclideanSpace ℝ (Fin 2)) :
    (twoWaySystem.energyCurrent p z w : ℝ × ℝ) = w 0 ^ 2 • ((1 : ℝ), (1 : ℝ)) + w 1 ^ 2 • ((1 : ℝ), (-1 : ℝ)) := by
  have key : ∀ σ : ℝ × ℝ →L[ℝ] ℝ, σ (w 0 ^ 2 • ((1 : ℝ), (1 : ℝ)) + w 1 ^ 2 • ((1 : ℝ), (-1 : ℝ))) = ⟪twoWaySymbol p z σ w, w⟫ := fun σ ↦ by
    rw [twoWaySymbol_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_axisProj, inner_axisProj, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  exact Eq.symm ((twoWaySystem.eq_energyCurrent_iff p z w _).2 key)

/-- **An instance of `prop:several`**: `W₁` and `W₂` are the two axes. The half-line of each field alone is on the boundary of the light cone; the light cone is their
convex hull, and it dominates the pair, at every solution. -/
theorem twoWay_dominates : (slopePair ℝ 1 1 one_pos le_rfl).causality.DominatesEquation twoWaySystem.equation := by
  intro u hu
  let W : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun i ↦ LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
  have hW : ∀ i w, w ∈ W i ↔ w i = 0 := fun i w ↦ Iff.rfl
  refine SymmetricSystem.dominates_of_isCompl (W₁ := W 1) (W₂ := W 0) lightCone_regular hu ?_ ?_ ?_ ?_ ?_ ?_
  · refine Submodule.isOrtho_iff_inner_eq.2 fun w hw w' hw' ↦ ?_
    rw [hW] at hw hw'
    simp [PiLp.inner_apply, hw, hw']
  · refine eq_top_iff.2 fun w _ ↦ Submodule.mem_sup.2 ⟨axisProj 0 w, ?_, axisProj 1 w, ?_, ?_⟩
    · rw [hW, axisProj_apply]; simp
    · rw [hW, axisProj_apply]; simp
    · ext i; fin_cases i <;> simp [axisProj_apply]
  · intro p z σ w hw
    rw [hW] at hw ⊢
    change (twoWaySymbol p z σ w) 1 = 0
    simp [twoWaySymbol_apply, axisProj_apply, hw]
  · intro p z σ w hw
    rw [hW] at hw ⊢
    change (twoWaySymbol p z σ w) 0 = 0
    simp [twoWaySymbol_apply, axisProj_apply, hw]
  · intro p w hw h0
    rw [hW] at hw
    have h1 : w 0 ≠ 0 := fun h ↦ h0 (by ext i; fin_cases i <;> simp [h, hw])
    have h2 : 0 < w 0 ^ 2 := by positivity
    have h3 := twoWay_energyCurrent p (u p) w
    rw [hw] at h3
    exact h3.symm ▸ mem_lightCone (F := ℝ) (by simpa using h2) (by simp)
  · intro p w hw h0
    rw [hW] at hw
    have h1 : w 1 ≠ 0 := fun h ↦ h0 (by ext i; fin_cases i <;> simp [h, hw])
    have h2 : 0 < w 1 ^ 2 := by positivity
    have h3 := twoWay_energyCurrent p (u p) w
    rw [hw] at h3
    exact h3.symm ▸ mem_lightCone (F := ℝ) (by simpa using h2) (by simp)

/-- The pair `(eᵗ, eᵗ)` is a solution. -/
theorem twoWay_isSolution_exp : twoWaySystem.equation.IsSolution fun p ↦ Real.exp p.1 • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) := by
  have h : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ ↦ Real.exp p.1 • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)))
      ((Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) p := fun p ↦
    (hasFDerivAt_fst.exp).smul_const _
  refine twoWay_isSolution_iff.2 ⟨(Real.contDiff_exp.comp contDiff_fst).smul contDiff_const, fun p ↦ ?_⟩
  rw [(h p).fderiv]
  simp

end SymmetricHyperbolic
