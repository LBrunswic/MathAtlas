import Causal.Cone.Order.Times
import Causal.Model.ConeFieldTime

/-!
# The order of Minkowski's cones from the smooth functions

Target `T-cone-order-from-times`, instances. No label of ETT is certified. On `ℝ × F`, `F` of finite dimension.

* `slope_one_le_iff_forall_cauchyTimeFunction`: `‖y.2 - x.2‖ ≤ y.1 - x.1` iff `T x ≤ T y` for every `C^∞` Cauchy time function `T` of Minkowski's cones.
* `emptyField_le_iff`: the field without vector on a line. It is hyperbolic, `≤` is equality, and the `C^∞` functions separate the points: the case of the empty cones.

## SCOPE (disclosed)

* The cones are given by a norm; no quadratic form enters.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u

/-- Minkowski's order from the `C^∞` Cauchy time functions. -/
theorem slope_one_le_iff_forall_cauchyTimeFunction {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {x y : ℝ × F} :
    ‖y.2 - x.2‖ ≤ y.1 - x.1 ↔ ∀ T : ℝ × F → ℝ, ContDiff ℝ ∞ T → (slopePair F 1 1 one_pos le_rfl).causality.IsCauchyTimeFunction T → T x ≤ T y := by
  have h1 := ((slopePair_isHyperbolic (F := F) one_pos).le_iff_forall_cauchyTimeFunction (n := ∞) (x := x) (y := y) (by exact_mod_cast le_top) le_rfl
    (fun x ↦ ⟨((1 : ℝ), (0 : F)), show ((1 : ℝ), (0 : F)) ∈ slopeClosed F 1 from ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), by simp⟩⟩)
    (D := (slopePair F 1 1 one_pos le_rfl).causality) (fun _ _ _ ↦ Iff.rfl) (ConePair.causality_causallyArcConnected _)).1
  have h2 : (slopePair F 1 1 one_pos le_rfl).causality.le ⊤ x y ↔ ‖y.2 - x.2‖ ≤ y.1 - x.1 := by
    have := slope_le_iff (F := F) one_pos (x := x) (y := y)
    rwa [one_mul] at this
  rw [← h2, h1]
  exact ⟨fun h T hT ↦ h T hT.contMDiff, fun h T hT ↦ h T hT.contDiff⟩

/-- The causal order of the field without vector is equality. -/
theorem emptyField_coneLe_iff {x y : ℝ} : ConeLe (ClosedConeField.empty ℝ ℝ).withZero univ x y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl trivial⟩
  exact (ClosedConeField.eq_or_coneLt_of_coneLe (Ω := .empty ℝ ℝ) (empty_subset _) h).resolve_right fun h ↦ by
    obtain ⟨_, ⟨γ, a, b, hγ, -, -⟩, -⟩ := Relation.TransGen.head'_iff.1 h
    exact (hγ.vel_mem a ⟨le_rfl, hγ.lt.le⟩).elim

theorem emptyField_isHyperbolic : (ClosedConeField.empty ℝ ℝ).IsHyperbolic := by
  refine ClosedConeField.isHyperbolic_iff.2 ⟨fun _ ↦ isRegularCone_empty, fun x y h _ ↦ emptyField_coneLe_iff.1 h, ?_, fun K hK ↦ ⟨K, hK, ?_⟩⟩
  · simp only [emptyField_coneLe_iff]
    exact isClosed_diagonal
  · rintro z ⟨⟨x, hx, h⟩, -⟩
    exact emptyField_coneLe_iff.1 h ▸ hx

/-- With empty cones: the relations of `coneLe_tfae` are equality. -/
theorem emptyField_le_iff {x y : ℝ} : (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → f x ≤ f y) ↔ x = y := by
  have h1 := (emptyField_isHyperbolic.coneLe_tfae (n := ∞) (ρ := fun _ ↦ 0) (by exact_mod_cast le_top) le_rfl contMDiff_const x y).out 0 3
  refine Iff.trans ⟨fun h f hf _ ↦ h f hf.contDiff, fun h f hf ↦ h f hf.contMDiff fun _ _ hv ↦ hv.elim⟩ (h1.symm.trans emptyField_coneLe_iff)

end Causal
