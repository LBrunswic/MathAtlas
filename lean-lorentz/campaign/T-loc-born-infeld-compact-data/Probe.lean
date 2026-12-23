import Lorentz.BornInfeldCompact
open Lorentz Lorentz.Quasilinear Lorentz.Quasilinear.BornInfeld Set MeasureTheory TopologicalSpace
#check @ers_remark_compact
-- an instance, no hypothesis left: a = 2, c = 1, data of compact support on {x⁰ = 0}
example : ∃ (D : WaveData (biForm 1) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)) (Φa Φb : ℝ × ℝ → ℝ), D.surface = {x | x.1 = 0} ∧ HasCompactSupport D.val ∧
    HasCompactSupport D.form ∧ D.val ≠ 0 ∧ IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
    D.IsGHD (fun _ _ ↦ 0) Ua Φa ∧ D.IsGHD (fun _ _ ↦ 0) Ub Φb ∧ ∃ x ∈ Ua ⊓ Ub, Φa x ≠ Φb x := by
  obtain ⟨p, hp, -⟩ := (isBump_gaussProfile one_lt_two).exists_isContact
  obtain ⟨T₀, h⟩ := ers_remark_compact_zero one_lt_two (c := 1) one_pos hp le_rfl
  obtain ⟨D, Ua, Ub, -, -, -, -, -, -, -, -, ⟨hn, -⟩, H⟩ := h (T₀ + 1) (lt_add_one _)
  obtain ⟨s, hs⟩ : ∃ s, D.val s ≠ 0 := by
    by_contra! h0
    exact hn (by rw [show D.val = 0 from funext h0]; exact HasCompactSupport.zero)
  obtain ⟨D', Ua', Ub', Φa, Φb, e, c1, c2, ag, k1, k2, g1, g2, x, hx, hne⟩ := H |s|
  refine ⟨D', Ua', Ub', Φa, Φb, ?_, c1, c2, fun h0 ↦ hs ?_, k1, k2, g1, g2, x, hx, hne⟩
  · ext y
    exact ⟨by rintro ⟨s, rfl⟩; rw [e]; rfl, fun hy ↦ ⟨y.2, by rw [e]; exact Prod.ext (Eq.symm hy) rfl⟩⟩
  · rw [← (ag s le_rfl).1, h0]; rfl
#print axioms exists_box
#print axioms exists_isCut
#print axioms IsCut.isBump
#print axioms exists_isCompactTwin
#print axioms exists_explicit_data
#print axioms exists_compact_data
#print axioms ers_remark_compact
#print axioms ers_remark_compact_zero
