import Lorentz.QuasilinearFrontier
/-! Axioms of every declaration of the module. Run with `lake env lean`. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut all : NameSet := {}
  let mut n := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Lorentz.QuasilinearFrontier).isPrefixOf m then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do all := all.insert a
  logInfo m!"{n} constants, axioms: {all.toList}"
#print axioms Causal.Causality.frontierStaysIn_of_transfer
#print axioms Lorentz.TimeOrientation.frontierStaysIn
#print axioms Lorentz.Quasilinear.frontierStaysIn_of_isDevelopmentIn
#print axioms Lorentz.Quasilinear.frontierStaysIn_of_isCommonDevelopment
#print axioms Lorentz.Quasilinear.frontierStaysIn_of_isCommonDevelopment_of_isPreconnected
#print axioms Lorentz.Quasilinear.ers_theorem_4_64_of_restart
#print axioms Lorentz.Quasilinear.ers_remark_4_67_of_restart
#print axioms Lorentz.Quasilinear.ers_corollary_4_68_of_restart
#print axioms Lorentz.Quasilinear.ers_corollary_4_69_of_restart
#print axioms Lorentz.Quasilinear.ers_corollary_4_71_of_restart
#print axioms Lorentz.Quasilinear.ers_corollary_4_73_of_restart
#print axioms Lorentz.Quasilinear.ers_theorem_4_75_eqOn_of_restart
#print axioms Lorentz.Quasilinear.ers_theorem_4_64_of_restart_timelike
#print axioms Lorentz.Quasilinear.IsForwardCausalityOf.frontierStaysIn
#print axioms Lorentz.Quasilinear.instance_frontierStaysIn
#print axioms Lorentz.Quasilinear.instance_ers_theorem_4_64_of_restart
#print axioms Lorentz.Quasilinear.instance_ers_theorem_4_64_of_restart_timelike
#check @Lorentz.Quasilinear.ers_theorem_4_64_of_restart
