import LorentzScaffold.QuasilinearUniqueness.AbstractForm
/-! Axioms of every declaration of the two modules. Run from `lean-lorentz` with `lake env lean`. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut all : NameSet := {}
  let mut n := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m == `LorentzScaffold.QuasilinearFrontier.Component || m == `LorentzScaffold.QuasilinearUniqueness.AbstractForm then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do all := all.insert a
  logInfo m!"{n} constants, axioms: {all.toList}"
#print axioms Causal.Causality.frontierStaysIn_of_agree
#print axioms Causal.Causality.maxCommonDevelopment_eq_connectedComponentIn
#print axioms Causal.LocallyUnique.exists_component
#print axioms Causal.LocallyUnique.eqOn
#print axioms Causal.LocallyUnique.exists_iSup
#print axioms Causal.LocallyUnique.exists_isLargestDevelopment_iff
#print axioms Causal.LocallyUnique.exists_isLargestDevelopment_of_faster
#print axioms Causal.LocallyUnique.exists_isLargest_of_slower
#print axioms Lorentz.Quasilinear.WaveData.isCausalEquation
#print axioms Lorentz.Quasilinear.WaveData.locallyUnique
#print axioms Lorentz.Quasilinear.WaveData.exists_isMaximalMGHD
#print axioms Lorentz.Quasilinear.BornInfeld.not_exists_isLargestDevelopment
#print axioms Lorentz.Quasilinear.waveData_exists_isLargestDevelopment
#check @Causal.LocallyUnique.exists_component
#check @Causal.LocallyUnique.exists_isLargestDevelopment_iff
#check @Causal.LocallyUnique.exists_isLargestDevelopment_of_faster
#check @Causal.LocallyUnique.exists_isLargest_of_slower
