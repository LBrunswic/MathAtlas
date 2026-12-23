import Lorentz.AmbientReading
import Lorentz.QuasilinearInextensible
/-! Axioms of every declaration of the module, and the declarations by file. Run with `lake env lean`. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut all : NameSet := {}
  let mut n := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Lorentz.AmbientReading).isPrefixOf m || m == `Lorentz.QuasilinearInextensible then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do all := all.insert a
  logInfo m!"{n} constants, axioms: {all.toList}"
#print axioms Causal.Causality.isCauchyLocalDevelopment_iff_toSubtype
#print axioms Causal.LocalCausality.extend_ofOpens_isCauchyLocalDevelopment_iff
#print axioms Lorentz.Quasilinear.ambient_facts
#print axioms Lorentz.Quasilinear.ambient_facts_of_contDiffOn
#print axioms Lorentz.TimeOrientation.IsTimelikeCauchyOn.ambientCausality_compactSlabs
#print axioms Lorentz.Quasilinear.ers_theorem_4_64
#print axioms Lorentz.Quasilinear.ers_theorem_4_82
#print axioms Lorentz.schw_ambient_facts
#print axioms Lorentz.Quasilinear.instance_ers_theorem_4_64
#print axioms Lorentz.Quasilinear.instance_ers_theorem_4_79_4_80
