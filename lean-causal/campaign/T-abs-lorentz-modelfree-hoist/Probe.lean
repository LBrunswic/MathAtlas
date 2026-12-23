import Causal
import CausalScaffold.Hoist.OpenSetDictionary
import CausalScaffold.Hoist.PastSeparation
import CausalScaffold.Hoist.A2Facts
import CausalScaffold.Hoist.StrongCausalityCriteria

/-! Probe of T-abs-lorentz-modelfree-hoist. The import of the whole strict library beside the four modules checks
that no name of theirs exists in it. Then: every declaration of the four modules, with its axioms; the modules
they reach. Not part of a library. -/

open Lean Elab Command

run_cmd liftTermElabM do
  let env ← getEnv
  for m in [`OpenSetDictionary, `PastSeparation, `A2Facts, `StrongCausalityCriteria] do
    let some i := env.getModuleIdx? (`CausalScaffold.Hoist ++ m) | throwError "{m}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      if c.isInternalDetail || isPrivateName c then continue
      if (← findDeclarationRanges? c).isNone then continue
      let ax ← collectAxioms c
      let bad := ax.filter (· ∉ [`propext, `Classical.choice, `Quot.sound])
      logInfo m!"{m} {c} {if bad.isEmpty then m!"ok" else m!"BAD {bad}"}"
