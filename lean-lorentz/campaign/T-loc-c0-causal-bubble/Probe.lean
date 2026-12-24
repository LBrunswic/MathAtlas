import Lorentz
import Lorentz.CausalBubble

namespace Lorentz.CausalBubble

#print axioms holderField_det
#print axioms holderMetric_isLocallyHolder
#print axioms holderMetric_not_isLocallyHolder
#print axioms holderMetric_isLocallyLipschitz
#print axioms holderMetric_restrict_isCkMetric
#print axioms holderTime_isCausal
#print axioms isCausalIso_neg
#print axioms isCausalBubble
#print axioms isCausalBubble_past
#print axioms bubble_zero
#print axioms exists_isCausalBubble_iff
#print axioms causallyPlain_iff
#print axioms pushUp_iff
#print axioms pushUp_fails
#print axioms mem_Iplus_zero_iff
#print axioms mem_Jplus_zero_iff
#print axioms mem_Kplus_zero_iff
#print axioms Kplus_eq_Iplus_iff
#print axioms Kminus_eq_Iminus_iff
#print axioms causallyPlain_cannot_be_dropped
#print axioms bubble_at_origin
#print axioms not_bubbleKplusNeAsPrinted
#print axioms Lorentz.TimeOrientation.Iplus_subset_Kplus
#check @Kplus_eq_Iplus_iff
#check @causallyPlain_iff
#print Causal.Causality.IsCausalBubble

/-- Exponent `1/2`: the first bifurcating curve is `u = x²/4`; the point `(1/8, 1)` is in `J⁺(0)`, and neither in
`I⁺(0)` nor in `K⁺(0)`; the point `(1/2, 1)` is in `I⁺(0)`. -/
example (h : (0 : ℝ) < 1 / 2) :
    ((1 / 8, 1) : ℝ × ℝ) ∈ (holderTime h).causality.Jplus ⊤ {0} ∧
      ((1 / 8, 1) : ℝ × ℝ) ∉ (holderTime h).causality.Iplus ⊤ {0} ∧
      ((1 / 8, 1) : ℝ × ℝ) ∉ (holderTime h).causality.Kplus ⊤ {0} ∧
      ((1 / 2, 1) : ℝ × ℝ) ∈ (holderTime h).causality.Iplus ⊤ {0} := by
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  have e : ((1 - 1 / 2 : ℝ) * 1) ^ (1 / (1 - 1 / 2 : ℝ)) = 1 / 4 := by
    rw [show (1 / (1 - 1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  refine ⟨(mem_Jplus_zero_iff h h1 zero_le_one).2 (by norm_num), fun H ↦ ?_, fun H ↦ ?_,
    (mem_Iplus_zero_iff h h1 zero_le_one).2 ?_⟩
  · have := (mem_Iplus_zero_iff h h1 zero_le_one).1 H
    rw [e] at this; norm_num at this
  · have := (mem_Kplus_zero_iff h h1 zero_le_one).1 H
    rw [e] at this; norm_num at this
  · rw [e]; norm_num

end Lorentz.CausalBubble
