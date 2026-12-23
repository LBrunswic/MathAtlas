import Lorentz.FlrwCausal

open Bundle Set Topology TopologicalSpace Module MeasureTheory
open scoped Manifold ContDiff Lorentz.WarpedProduct

namespace Lorentz.WarpedProduct

#print axioms flrwTime_norm_sub_le
#print axioms flrwTime_lt_of_flrwConformalTime
#print axioms flrwTime_globallyHyperbolic
#print axioms flrwTime_isCauchySurface
#print axioms flrwTime_isCauchyHypersurface
#print axioms flrwTime_hasCauchyHypersurface
#print axioms flrwTime_exists_mem_slice
#print axioms flrwTime_iUnion_future
#print axioms hasNoHorizon_iff
#print axioms joinedWithSpeed_sphere
#print axioms flrwSphere_globallyHyperbolic
#print axioms flrwSphere_isCauchySurface
#print axioms flrwSphere_isCauchyHypersurface
#print axioms flrwSphere_exists_slice_subset_past
#print axioms flrwSphere_prop_3_6
#print axioms flrwSphere_condA
#print axioms flrwSphere_condB
#print axioms not_slice_subset_past_of_horizons
#print axioms flrwSphere_instance
#print axioms flrwFlat_globallyHyperbolic
#check @flrwSphere_prop_3_6
#check @flrwSphere_condA
#check @flrwSphere_condB

end Lorentz.WarpedProduct
