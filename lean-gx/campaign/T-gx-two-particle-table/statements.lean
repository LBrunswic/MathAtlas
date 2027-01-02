import GX.BBS.GottBlackHole
import GX.Lorentz.HSTriangle

noncomputable section
open Real Set
open Causal.Flat (minkB)
namespace GX

/-- **The third angle** of a triangle of `HS²` with one future and two past vertices: the law of cosines. -/
theorem HSTri.HSTriangle.cos_angle_zero (T : HSTri.HSTriangle) :
    cos (T.angle 0) = -minkB (T.v 1) (T.v 2) * (sin (T.angle 1) * sin (T.angle 2)) - cos (T.angle 1) * cos (T.angle 2) := by
  sorry

/-- **Two particles make one**: the pairs of incoming particles, of angles `2β₁`, `2β₂` and relative rapidity `η > 0`, for which a triangle with a future
third vertex exists. -/
theorem HSTri.HSTriangle.exists_iff {β₁ β₂ η : ℝ} (h1 : β₁ ∈ Ioo 0 π) (h2 : β₂ ∈ Ioo 0 π) (hη : 0 < η) :
    (∃ T : HSTri.HSTriangle, T.angle 1 = β₁ ∧ T.angle 2 = β₂ ∧ minkB (T.v 1) (T.v 2) = -cosh η) ↔
      π < β₁ + β₂ ∧ cosh η * (sin β₁ * sin β₂) - cos β₁ * cos β₂ < 1 := by
  sorry

/-- The same law for a hyperbolic triangle. -/
theorem HypTriangle.cos_angle_zero (t : HypTriangle) :
    cos (t.α 0) = -minkB (t.v 1) (t.v 2) * (sin (t.α 1) * sin (t.α 2)) - cos (t.α 1) * cos (t.α 2) := by
  sorry

/-- **A third particle is needed**: the pairs for which the three particles are on one side (a Big Crunch, or a Big Bang). -/
theorem HypTriangle.exists_iff {β₁ β₂ η : ℝ} (h1 : β₁ ∈ Ioo 0 π) (h2 : β₂ ∈ Ioo 0 π) (hη : 0 < η) :
    (∃ t : HypTriangle, t.α 1 = β₁ ∧ t.α 2 = β₂ ∧ minkB (t.v 1) (t.v 2) = -cosh η) ↔
      β₁ + β₂ < π ∧ cosh η * (sin β₁ * sin β₂) - cos β₁ * cos β₂ < 1 := by
  sorry
end GX
