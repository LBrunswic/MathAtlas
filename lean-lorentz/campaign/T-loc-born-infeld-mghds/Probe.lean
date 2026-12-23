import Lorentz.BornInfeldMghds
open Lorentz Lorentz.Quasilinear Lorentz.Quasilinear.BornInfeld Set MeasureTheory TopologicalSpace
#print MaximalFacts
#check @ers_remark_mghds
-- an instance, no hypothesis left: a = 2, c = 1, data on {x⁰ = 0}
example : ∃ (D : WaveData (biForm 1) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)) (Φa Φb : ℝ × ℝ → ℝ), D.surface = {x | x.1 = 0} ∧
    D.IsGHD (fun _ _ ↦ 0) Ua Φa ∧ D.IsGHD (fun _ _ ↦ 0) Ub Φb ∧ (∃ x ∈ Ua ⊓ Ub, Φa x ≠ Φb x) ∧ MaximalFacts D Ua Φa Ub Φb ∧
    {W | ∃ w, D.IsMaximalGHD (fun _ _ ↦ 0) W w}.Infinite := by
  obtain ⟨p, hp, -⟩ := (isBump_gaussProfile one_lt_two).exists_isContact
  obtain ⟨T₀, h⟩ := ers_remark_mghds_zero one_lt_two (c := 1) one_pos hp le_rfl
  obtain ⟨D, Ua, Ub, h1, -, -, -, -, h2, h3, h4, h5⟩ := h (T₀ + 1) (lt_add_one _)
  exact ⟨D, Ua, Ub, _, _, h1, h2, h3, h4, h5, h5.infinite⟩
#print axioms WaveData.IsGHD.exists_isMaximalGHD
#print axioms IsBump.exists_sep_left
#print axioms IsBump.exists_sep_right
#print axioms IsBump.isGHDRegion_union
#print axioms IsBump.exists_larger_regionA
#print axioms IsBump.exists_larger_regionB
#print axioms IsBump.exists_crossing_lt
#print axioms IsBump.exists_family
#print axioms IsGHDRegion.exists_developments
#print axioms IsGHDRegion.exists_maximalFacts
#print axioms MaximalFacts.infinite
#print axioms ers_remark_mghds
#print axioms ers_remark_mghds_zero
