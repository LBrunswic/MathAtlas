import Lorentz
import Lorentz.SmoothCauchyTime

open Lorentz Lorentz.TimeOrientation

#print axioms coneCausality_globallyHyperbolic_iff
#print axioms causality_eq_coneCausality_of_globallyHyperbolic
#print axioms globallyHyperbolic_iff_eq_of_coneCausality
#print axioms exists_past_gradient
#print axioms isSpacelikeHypersurface_smoothLevel
#print axioms isEmbeddedHypersurface_smoothLevel
#print axioms isCauchyHypersurface_of_isCauchySurface_cone
#print axioms IsSmoothCauchyTime.exists_hasGradient
#print axioms IsSmoothCauchyTime.level
#print axioms isSmoothCauchyTime_of_isSteep
#print axioms exists_isSmoothCauchyTime_cone
#print axioms exists_isSmoothCauchyTime
#print axioms exists_stable
#print axioms hasCauchyHypersurface_of_coneCausality
#print axioms geroch_mr_smooth
#print axioms Lorentz.Spiral.spiral_isSmoothCauchyTime
#print axioms Lorentz.Spiral.spiral_not_globallyHyperbolic
#print axioms Lorentz.Spiral.spiral_slice_not_isCauchySurface
#print axioms Lorentz.minkowski_isSmoothCauchyTime_exists
#print axioms Lorentz.flrwSphere_isSmoothCauchyTime_exists
#check @exists_isSmoothCauchyTime_cone
#check @exists_isSmoothCauchyTime
#print Lorentz.TimeOrientation.IsSmoothCauchyTime

/-- The spiral metric has a Cauchy hypersurface in the sense of Sbierski. -/
example : Lorentz.Spiral.spiralTime.HasCauchyHypersurface :=
  hasCauchyHypersurface_of_coneCausality _ (by simp [Module.finrank_prod]) Lorentz.Spiral.spiral_isSmoothCauchyTime.1
