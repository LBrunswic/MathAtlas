import Lorentz.ChartTwoEnds

namespace Lorentz

#print axioms IsNearChart.eq_or_sub_mem_conePlus_of_le
#print axioms IsNearChart.abs_lt_of_not_isTimelike
#print axioms IsPastBoundaryChart.le_iff
#print axioms IsPastBoundaryChart.exists_dataAt
#print axioms IsPastBoundaryChart.exists_twoEnds
#print axioms IsPastBoundaryChart.le_ambient_of_le
#print axioms IsPastBoundaryChart.TwoEnds.image_Jminus_inter_subset
#print axioms IsPastBoundaryChart.TwoEnds.iUnion_Iplus_not_subset
#print axioms IsPastBoundaryChart.TwoEnds.notMem_Jminus
#print axioms IsPastBoundaryChart.exists_slices
#print axioms lengthBound_eq
#print axioms IsPastBoundaryChart.TwoEnds.exists_short_curves
#print axioms IsPastBoundaryChart.TwoEnds.exists_short_curves_off
#print axioms exists_chartTwoEnds
#print axioms WarpedProduct.flrwTime_isCauchyTime
#print axioms WarpedProduct.flrwSphere_isCauchyTime
#print axioms WarpedProduct.flrwHyp_isCauchyTime
#print axioms WarpedProduct.half_instance_twoEnds
#check @IsPastBoundaryChart.exists_slices
#check @exists_chartTwoEnds

open Set
open scoped Manifold ContDiff

/-- (4.14) as printed: `|∂_j h_t| < √2`. -/
example {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)} (h : ∀ v ≠ 0, |fderiv ℝ u y v| < √2 * ‖v‖) (j : Fin d) : |fderiv ℝ u y (EuclideanSpace.single j 1)| < √2 := by
  simpa using h (EuclideanSpace.single j 1) (by simp)

end Lorentz
