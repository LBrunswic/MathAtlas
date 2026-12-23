import Lorentz.NullGeodesic
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut tot := 0
  for idx in [0:env.header.moduleNames.size] do
    unless (`Lorentz.NullGeodesic).isPrefixOf env.header.moduleNames[idx]! do continue
    for n in env.header.moduleData[idx]!.constNames do
      if (env.find? n).isSome then
        tot := tot + 1
        let ax ← collectAxioms n
        if ax.any (fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)) then
          IO.println s!"BAD {n} {ax}"
  IO.println s!"{tot} declarations swept"
#print axioms Lorentz.TimeOrientation.lt_of_corner
#print axioms Lorentz.TimeOrientation.isNullPregeodesicOn_of_not_lt
#print axioms Lorentz.TimeOrientation.eqOn_or_isNullPregeodesicOn_of_not_lt
#print axioms Lorentz.TimeOrientation.lt_of_not_isNullPregeodesicOn
#print axioms Lorentz.TimeOrientation.exists_isNullGeodesicOn_of_le_of_not_lt
#print axioms Lorentz.TimeOrientation.exists_isNullGeodesicOn_of_achronal
#print axioms Lorentz.TimeOrientation.causalCurveIn_of_achronal
#print axioms Lorentz.TimeOrientation.causalCurveIn_of_mem_closure
#print axioms Lorentz.TimeOrientation.IsNullGeodesicOn.of_mem_closure
#print axioms Lorentz.lightCone_curve
#print axioms Lorentz.minkowski_corner
#print axioms Lorentz.stopping_null_curve
#print axioms Lorentz.boundary_instance
