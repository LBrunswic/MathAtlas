import Lorentz.InteriorDiameter

/-! Probe for T-loc-schw-interior-infinite-diameter: axioms, and the printed objects read off the definitions. -/

open Set Lorentz Lorentz.Schwarzschild
open scoped Manifold ContDiff Lorentz.WarpedProduct

#print axioms Lorentz.Schwarzschild.sbierski_theorem_4_11_step_2
#print axioms Lorentz.Schwarzschild.StepData.spacelikeDiam_region
#print axioms Lorentz.Schwarzschild.StepData.spacelikeDiam_eq_top_of_isCauchySurface
#print axioms Lorentz.Schwarzschild.StepData.IsProfile.pathEDist_eq
#print axioms Lorentz.Schwarzschild.StepData.IsProfile.isCauchyHypersurface_surface
#print axioms Lorentz.Schwarzschild.StepData.IsProfile.isCauchySurface_region
#print axioms Lorentz.Schwarzschild.StepData.IsProfile.isCauchySurface_graph
#print axioms Lorentz.Schwarzschild.StepData.exists_isProfile
#print axioms Lorentz.Schwarzschild.StepData.hasCauchyHypersurface_region
#print axioms Lorentz.Schwarzschild.StepData.globallyHyperbolic_region
#print axioms Lorentz.Schwarzschild.StepData.connectedSpace_region
#print axioms Lorentz.Schwarzschild.StepData.causallyConvexIn_region
#print axioms Lorentz.Schwarzschild.intMetric_graph
#print axioms Lorentz.Schwarzschild.intMetric_graph_pos_iff
#print axioms Lorentz.Schwarzschild.int_exists_block
#print axioms Lorentz.Schwarzschild.exists_stepData
#print axioms Lorentz.Schwarzschild.step_2_instance_four
#print axioms Lorentz.Schwarzschild.contDiffOn_radiusInt

variable {d : ℕ} {m : ℝ} [Fact (3 ≤ d)] [Fact (0 < m)] (R : StepData d m)

/-- `N`, as printed. -/
example (x : Interior d m) : x ∈ R.region ↔
    ((x.1.1.2 ≤ R.r₁ ∧ uStarInt d m x.1.1 < rStarInt d m R.r₁ - (R.t₀ - R.lam)) ∧ vStarInt d m x.1.1 < rStarInt d m R.r₁ + (R.t₀ + R.lam)) ∨
      (((R.r₁ < x.1.1.2 ∧ x.1.1.2 < R.r₀) ∧ rStarInt d m R.r₁ - (R.t₀ + R.lam) < uStarInt d m x.1.1) ∧ rStarInt d m R.r₁ + (R.t₀ - R.lam) < vStarInt d m x.1.1) := Iff.rfl

/-- `Σ = ]t₀ - λ, t₀ + λ[ × {r₁} × S^{d-1}`. -/
example : Subtype.val '' range R.isProfile_const.surface = {x : Interior d m | x.1.1.2 = R.r₁ ∧ |x.1.1.1 - R.t₀| < R.lam} := R.isProfile_const.image_range_surface
