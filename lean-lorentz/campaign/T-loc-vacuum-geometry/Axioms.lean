import LorentzScaffold.VacuumGeometry
/-! Axioms of the main declarations, and the hypotheses that `classGeometry` leaves (none beyond the four explicit ones). -/
open Lorentz
#print axioms classGeometry
#print axioms classDev_isMorphism_isOpenEmbedding
#print axioms classDev_exists_common_extension
#print axioms classDev_exists_isUniversal
#print axioms classDev_isUniversal_of_isGeodesicallyComplete
#print axioms flat_exists_common_extension
#print axioms flat_exists_isUniversal
#print axioms minkowskiOpen_isUniversal
#print axioms minkowskiHalfSpace_isUniversal
#print axioms TimeOrientation.SameFirstJet.exists_isMorOn_nhds
#print axioms classDataDev_surfaceRigid
#print axioms closedUnderExtension_jetClass
#print axioms dataLocalUniqueness_jetClass
#print axioms jetClass_eq_germClass
#print axioms jetClass_exists_common_extension
#print axioms jetClass_exists_isUniversalIn
#print axioms flat_jetClass_exists_isUniversalIn
#print axioms minkowskiSliceDev_two_notMem
#print axioms minkowskiSlice_exists_isUniversalIn
#print axioms jetClass_eq_jetClass_of_mem
#print axioms isUniversalIn_jetClass_of_isGeodesicallyComplete
#print axioms minkowskiSlice_halfSpace_not_surjective
#print axioms classDev_isUniversal_iff
#print axioms jetClass_isUniversalIn_iff
#check @classDev_exists_isUniversal
#check @jetClass_exists_isUniversalIn
