import Lorentz.BoundaryDifferentiable

namespace Lorentz

#print axioms abs_form_spaceRot_sub_lt
#print axioms IsFutureBoundaryChart.recenter
#print axioms exists_differentiableAt_rotation
#print axioms exists_abs_le_of_fderiv_eq_zero
#print axioms exists_isFutureBoundaryChart_differentiableAt
#print axioms exists_isPastBoundaryChart_differentiableAt
#print axioms WarpedProduct.half_instance_differentiableAt
#check @exists_isPastBoundaryChart_differentiableAt

/-- (4.5) of the proof of Theorem 1.6, from the output of the theorem: `|f(x₁, 0, …, 0)| < |x₁|/10` for small `x₁ ≠ 0` (for `x₁ = 0` both sides are `0`). -/
example {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : DifferentiableAt ℝ f 0) (h0 : f 0 = 0) {i : Fin d} (hi : fderiv ℝ f 0 (EuclideanSpace.single i 1) = 0) :
    ∃ μ > 0, ∀ s : ℝ, s ≠ 0 → |s| < μ → |f (EuclideanSpace.single i s)| < 1 / 10 * |s| := by
  obtain ⟨μ, hμ, h⟩ := exists_abs_le_of_fderiv_eq_zero hf h0 hi (by norm_num : (0 : ℝ) < 1 / 20)
  exact ⟨μ, hμ, fun s hs0 hs ↦ (h s hs).trans_lt (by have := abs_pos.2 hs0; linarith)⟩

end Lorentz
