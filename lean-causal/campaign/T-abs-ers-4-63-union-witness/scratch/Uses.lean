import Causal.ErsWitnesses

/-! T-abs-ers-4-63-union-witness: which `Causal.Causality.*`, `Causal.ErsNoArcWitness.*` and
`Causal.ErsWitness.*` constants the three new theorems' proof terms name, directly (scratch,
imported by nothing). -/

open Lean Meta

#eval show MetaM Unit from do
  for n in [``Causal.timelikeLine_ers_prop_4_63_of_isCauchySurfaceOn_secondCountable,
      ``Causal.timelikeLine_ers_prop_4_63_of_isAcausalOn,
      ``Causal.ErsWitness.localDevelopmentUnion_clampAgree] do
    let some ci := (← getEnv).find? n | throwError "missing {n}"
    let some v := ci.value? (allowOpaque := true) | throwError "no value {n}"
    let cs := v.getUsedConstants.filter fun c =>
      (`Causal.Causality).isPrefixOf c || (`Causal.ErsNoArcWitness).isPrefixOf c ||
        (`Causal.ErsWitness).isPrefixOf c || c.toString.startsWith "Causal.timelikeLine"
    IO.println s!"{n}: {cs.toList}"
