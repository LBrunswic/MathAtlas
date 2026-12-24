import Lorentz
import Lorentz.FlrwHyperbolicModel

/-! Probe of T-loc-flrw-hyperbolic-model: axioms of every declaration of the modules, with the whole strict library imported (no name clash); types of the main statements. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  for (c, _) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    unless (`Lorentz.FlrwHyperbolicModel).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    n := n + 1
    let ax ← liftCoreM (collectAxioms c)
    for a in ax do
      unless ok.contains a do logError m!"{c} uses {a}"
  logInfo m!"{n} declarations, axioms among propext, Classical.choice, Quot.sound"

open Lorentz.WarpedProduct in
#print axioms sbierski_prop_3_1_hyperbolic
#print axioms Lorentz.WarpedProduct.flrwHyp_model
#print axioms Lorentz.WarpedProduct.milne_isIsometricMap
#print axioms Lorentz.WarpedProduct.milne_bump_homotopic_rest
#print axioms Lorentz.WarpedProduct.not_convex_range_coneMap_sq
#check @Lorentz.WarpedProduct.flrwHyp_model
#check @Lorentz.WarpedProduct.coneDiffeo
#check @Lorentz.WarpedProduct.coneDiffeo_isConformalMap
#check @Lorentz.WarpedProduct.flrw_hyp_lt_iff
#check @Lorentz.WarpedProduct.hypForm_hypPolarMap_at
