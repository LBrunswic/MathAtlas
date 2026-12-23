import Lorentz.Constraints
/-! Probe of T-lor-constraints: axioms, and the hypotheses of the main theorems met on the flat data. -/
open Lorentz Module
universe u
variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Theorem 2.8 applies to the flat data on a space of dimension `d ≥ 1`, Theorem 2.6 being the only cited hypothesis. -/
example (hd : 1 ≤ finrank ℝ F) (h : VacuumLocalTheory (ℝ × F) F) := h.exists_isMaximalGHD (D := flatData F) hd
  (by simp [finrank_prod, add_comm]) (flatData_satisfiesVacuumConstraints F)

/-- The conclusion of `VacuumDevelopmentExists` holds for the flat data. -/
example := minkowski_isGHD F

/-- The shear data exist in dimension 2: the second equation can fail alone. -/
example : ¬ (shearData (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.single 1 1)).SatisfiesVacuumConstraints :=
  shearData_not_satisfies (by simp [EuclideanSpace.inner_single_left]) (by simp) (by simp)

#print InitialData.SatisfiesVacuumConstraints
#print axioms InitialData.scalarCurvature_eq_chart
#print axioms InitialData.divergence_eq_chart
#print axioms InitialData.trace_eq_chart
#print axioms InitialData.normSq_eq_chart
#print axioms InitialData.dTrace_eq_chart
#print axioms InitialData.dTrace_apply
#print axioms InitialData.satisfiesVacuumConstraints_iff_chart
#print axioms InitialData.satisfiesVacuumConstraints_neg_iff
#print axioms IsNormalAlong.curvature_eq
#print axioms Metric.IsSpacelikeHypersurface.initialData_gauss
#print axioms Metric.IsSpacelikeHypersurface.initialData_codazzi
#print axioms Metric.IsSpacelikeHypersurface.satisfiesVacuumConstraints_initialData
#print axioms IsGHD.satisfiesVacuumConstraints
#print axioms vacuumLocalTheory_iff
#print axioms vacuum_constraints_exists_isMaximalGHD
#print axioms VacuumLocalTheory.exists_isMaximalGHD
#print axioms VacuumLocalTheory.exists_common_extension
#print axioms flatData_satisfiesVacuumConstraints
#print axioms hyperboloidData_satisfiesVacuumConstraints
#print axioms hyperboloid_scalarCurvature
#print axioms umbilicData_satisfies_iff
#print axioms umbilicData_not_isGHD
#print axioms shearData_hamiltonian
#print axioms shearData_not_satisfies
