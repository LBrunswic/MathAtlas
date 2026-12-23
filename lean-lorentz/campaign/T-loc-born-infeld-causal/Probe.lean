import Lorentz.BornInfeldCausal

/-! Axioms of the declarations of the target; output in `probe.log`. -/

open Lorentz Lorentz.Quasilinear Lorentz.Quasilinear.BornInfeld

#check @IsProfile.ers_lemma_3_29
#check @IsProfile.ers_lemma_3_31
#check @IsProfile.ers_lemma_3_39
#print axioms IsProfile.ers_lemma_3_29
#print axioms IsProfile.ers_lemma_3_31
#print axioms IsProfile.ers_lemma_3_39
#print axioms IsProfile.causal_properties_iff
#print axioms IsProfile.isTemporal_fst
#print axioms IsProfile.isTemporal_add
#print axioms IsProfile.exists_isStandard
#print axioms IsProfile.dRho_dSigma_null
#print axioms IsProfile.isConformalMap_hodographDiffeo
#print axioms Metric.IsConformalTo.causality_eq
#print axioms Metric.IsConformalTo.isInextendibleTimelike_iff
#print axioms Metric.IsConformalTo.isTimelikeCauchyOn_iff
#print axioms Metric.IsConformalMap.isCausalIso
#print axioms Metric.IsConformalMap.isInextendibleTimelike_comp_iff
#print axioms Metric.isStablyCausal_of_isTemporal
#print axioms Metric.IsStablyCausal.isCausal_of_cones
#print axioms minkowskiTime_isCauchySurface_level
#print axioms flat_globallyHyperbolic_iff
#print axioms flat_isCauchySurface_iff
#print axioms instance_ers_lemma_3_39
#print axioms instance_ers_lemma_3_29_sub
#print axioms instance_ers_lemma_3_29_lt
#print axioms instance_ers_lemma_3_29_gt
#print axioms instance_ers_lemma_3_31
#print axioms instance_not_globallyHyperbolic
#print axioms instance_ers_lemma_3_31_super
