import Lorentz.BornInfeldGHDs
open Lorentz Lorentz.Quasilinear Lorentz.Quasilinear.BornInfeld Set MeasureTheory
#check @ers_theorem_3_45
#check @ers_remark_smooth
#check @ers_theorem_3_45_construction_zero
-- the hypotheses of the construction have an instance for a = 2
example : ∃ (p : ℝ × ℝ) (ρ₀ : ℝ), IsContact (gaussProfile 2) (bumpRadius 2) p ∧ p.1 ∈ Ioo 0 (bumpRadius 2) ∧ p.2 ∈ Ioo (-bumpRadius 2) 0 ∧
    2 * bumpRadius 2 < ρ₀ ∧ bumpRadius 2 + (∫ s, deriv (gaussProfile 2) s ^ 2) ≤ ρ₀ := by
  obtain ⟨p, h, h1, h2, -⟩ := (isBump_gaussProfile one_lt_two).exists_isContact
  exact ⟨p, max (2 * bumpRadius 2 + 1) _, h, h1, h2, (lt_add_one _).trans_le (le_max_left _ _), le_max_right _ _⟩
-- the printed (Φ₁')² (Φ₂')² = a² e^{-r²} (:450) is false at the origin for a = 2: 16 against 4
example : deriv (gaussProfile 2) 0 ^ 2 * deriv (gaussProfile 2) 0 ^ 2 = 16 ∧ (2 : ℝ) ^ 2 * Real.exp (-(0 ^ 2 + 0 ^ 2)) = 4 := by
  constructor
  · rw [(deriv_gaussProfile_mul 2 0 0).2]; norm_num
  · norm_num
#print axioms Lorentz.instance_past
#print axioms Lorentz.minkowskiTime_isTimelikeCauchyOn_of_past
#print axioms Lorentz.minkowskiTime_isCauchySurfaceOn_of_past
#print axioms IsGHDRegion.globallyHyperbolic
#print axioms IsGHDRegion.exists_two_developments
#print axioms IsBump.exists_crossing
#print axioms isBump_gaussProfile
#print axioms isGHD_facts
#print axioms ers_theorem_3_45
#print axioms ers_theorem_3_45_expanded
#print axioms ers_theorem_3_45_construction
#print axioms ers_theorem_3_45_construction_zero
#print axioms ers_remark_smooth
#print axioms ers_theorem_3_45_not_isConnected
#print axioms WaveData.ers_theorem_3_45_etale
#print axioms instance_ers_theorem_3_45_etale
