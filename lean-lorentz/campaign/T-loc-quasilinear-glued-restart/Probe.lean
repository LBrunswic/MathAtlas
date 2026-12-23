import Lorentz.GluedRestart.Examples
open Lorentz Lorentz.Quasilinear
#print axioms Causal.Causality.exists_enlargement
#print axioms exists_timeOrientation_sup
#print axioms WaveData.IsGHD.sup
#print axioms WaveData.IsGHD.surface_nonempty
#print axioms WaveData.exists_extension
#print axioms PrintedBoundaryAt.oneSidedAt
#print axioms WaveData.isMaximalGHD_iff_not_extendible
#print axioms WaveData.ers_theorem_4_82_of_oneSidedBoundary
#print axioms WaveData.ers_theorem_4_82_printed
#print axioms WaveData.ers_theorem_4_82_of_propertyTimelike
#print axioms wideData_isGHD
#print axioms wideData_le_cone
#print axioms wideData_isMaximalGHD
#print axioms instance_ers_theorem_4_82_printed
#print axioms instance_exists_extension
#check @WaveData.ers_theorem_4_82_printed
#check @WaveData.ers_theorem_4_82_of_propertyTimelike
/-- The composition of the two applies to the instance. -/
example (d : ℕ) := WaveData.ers_theorem_4_82_of_propertyTimelike (contDiff_wideG (EuclideanSpace ℝ (Fin (d + 1))) _) contDiff_const
  (wideData_isMaximalGHD _) (fun q hq ↦ by rw [wideData_surface] at hq; exact hq.1) (wideG_propertyTimelike (d + 1) _)
