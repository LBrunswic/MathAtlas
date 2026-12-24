import Lorentz

/-! Probe of T-loc-flrw-milne-extendible: axioms of every declaration of the modules, with the whole strict library imported. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  for (c, _) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    unless (`Lorentz.FlrwExtendible).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    n := n + 1
    for a in ← liftCoreM (collectAxioms c) do
      unless ok.contains a do logError m!"{c} uses {a}"
  logInfo m!"{n} declarations, axioms among propext, Classical.choice, Quot.sound"

#print axioms Lorentz.WarpedProduct.flrwHyp_isPastCkInextendible_iff
#print axioms Lorentz.WarpedProduct.flrwHyp_not_isPastCkInextendible
#print axioms Lorentz.WarpedProduct.wavyScale_milneLike
#print axioms Lorentz.WarpedProduct.quadratic_milneLike
#print axioms Lorentz.not_isPastCkInextendible_of_curve
#check @Lorentz.WarpedProduct.flrwHyp_isPastCkInextendible_iff
