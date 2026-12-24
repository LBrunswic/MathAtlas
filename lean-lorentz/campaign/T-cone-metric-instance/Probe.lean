import Lorentz
import Lorentz.MetricCone

open Lorentz Lorentz.TimeOrientation

#print axioms conePair
#print axioms conePair_isRegularCone
#print axioms conePair_nonempty
#print axioms coneCausality_lt_iff
#print axioms leNested_coneCausality
#print axioms coneCausality_exists_closed
#print axioms coneCausality_isLocallyClosedLEBasis
#print axioms coneCausality_isLocallyClosedLE
#print axioms restrict_coneCausality
#print axioms coneCausality_le_of_cones
#print axioms coneCausality_nested
#print axioms coneCausality_pushUp
#print axioms coneCausality_causallyPlain
#print axioms coneCausality_K_eq_I
#print axioms mem_closure_Iplus_of_coneCausality_le
#print axioms causality_eq_coneCausality_iff
#print axioms Jplus_eq_of_isClosed
#print axioms Lorentz.TimeOrientation.causality_eq_coneCausality
#print axioms Lorentz.CausalBubble.causality_eq_coneCausality
#print axioms Lorentz.CausalBubble.causality_isLocallyClosedLEBasis
#print axioms Lorentz.Spiral.spiral_coneLe
#print axioms Lorentz.Spiral.spiral_not_le
#print axioms Lorentz.Spiral.spiral_causality_ne
#print axioms Lorentz.Spiral.spiral_not_closed
#print axioms Lorentz.Spiral.spiral_not_isLocallyClosedLE
#check @Lorentz.TimeOrientation.causality_eq_coneCausality
#check @causality_eq_coneCausality_iff
#check @coneCausality_lt_iff

/-- The results on the bubble hold for the locally Lipschitz causal curves too. -/
example {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {p : ℝ × ℝ} :
    ((CausalBubble.holderTime ha).coneCausality.Kplus ⊤ {p} = (CausalBubble.holderTime ha).coneCausality.Iplus ⊤ {p} ↔ 0 ≤ p.1) ∧
      ¬ (CausalBubble.holderTime ha).coneCausality.CausallyPlain := by
  rw [← CausalBubble.causality_eq_coneCausality ha ha1]
  exact ⟨CausalBubble.Kplus_eq_Iplus_iff ha ha1, fun h ↦ absurd ((CausalBubble.causallyPlain_iff ha).1 h) (not_le.2 ha1)⟩

/-- Minkowski space: one causality. -/
example : (minkowskiTime (EuclideanSpace ℝ (Fin 3))).causality = (minkowskiTime (EuclideanSpace ℝ (Fin 3))).coneCausality :=
  Lorentz.TimeOrientation.causality_eq_coneCausality (minkowski_isCkMetric _ 2) _
