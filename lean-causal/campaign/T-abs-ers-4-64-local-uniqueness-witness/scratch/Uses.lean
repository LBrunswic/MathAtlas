import Causal.ErsWitnesses

/-! T-abs-ers-4-64-local-uniqueness-witness: which `ers_theorem_4_64*` forms the two witnesses'
proof terms name, directly (scratch, imported by nothing). -/

open Lean Meta

#eval show MetaM Unit from do
  for n in [``Causal.timelikeLine_ers_theorem_4_64_of_localUniqueness,
      ``Causal.timelikeLine_ers_theorem_4_64_of_localUniqueness_of_isCauchySurfaceOn_secondCountable] do
    let some ci := (← getEnv).find? n | throwError "missing {n}"
    let some v := ci.value? (allowOpaque := true) | throwError "no value {n}"
    let cs := v.getUsedConstants.filter fun c =>
      (`Causal.Causality).isPrefixOf c || (`Causal.ErsNoArcWitness).isPrefixOf c ||
        c.toString.startsWith "Causal.timelikeLine"
    IO.println s!"{n}: {cs.toList}"
