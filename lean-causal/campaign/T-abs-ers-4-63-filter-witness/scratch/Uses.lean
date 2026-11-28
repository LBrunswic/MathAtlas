import Causal.ErsWitnesses

/-! T-abs-ers-4-63-filter-witness: which `Causal.Causality.*`, `Causal.ErsNoArcWitness.*`,
`Causal.ErsWitness.*` and `Causal.timelikeLine*` constants the five new theorems' proof terms
name, directly (scratch, imported by nothing). -/

open Lean Meta

#eval show MetaM Unit from do
  for n in [``Causal.ErsWitness.localUniqueness_clampAgree_top,
      ``Causal.ErsWitness.localDevelopmentUnion_clampAgree_top,
      ``Causal.timelikeLine_ers_prop_4_63_of_isCauchySurfaceOn_secondCountable_top,
      ``Causal.timelikeLine_ers_prop_4_63_of_isAcausalOn_top,
      ``Causal.ErsWitness.hstep_separation_4_64_clampAgree_top] do
    let some ci := (← getEnv).find? n | throwError "missing {n}"
    let some v := ci.value? (allowOpaque := true) | throwError "no value {n}"
    let cs := v.getUsedConstants.filter fun c =>
      (`Causal.Causality).isPrefixOf c || (`Causal.ErsNoArcWitness).isPrefixOf c ||
        (`Causal.ErsWitness).isPrefixOf c || c.toString.startsWith "Causal.timelikeLine"
    IO.println s!"{n}: {cs.toList}"
