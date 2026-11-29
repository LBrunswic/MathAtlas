import GXScaffold.BBS.HSFutPast

/-! Axiom sweep of `GXScaffold.BBS.HSFutPast` (T-bbs-hs-futpast): every non-internal constant of
the module, through `Lean.collectAxioms`. -/

open Lean Elab Command in
elab "#sweep_futpast" : command => do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? `GXScaffold.BBS.HSFutPast | throwError "module not found"
  let mut n := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, _) in env.constants.toList do
    if env.getModuleIdxFor? c == some modIdx && !c.isInternal then
      n := n + 1
      let axs ← liftCoreM (collectAxioms c)
      let extra := axs.filter fun a => a ∉ [``propext, ``Classical.choice, ``Quot.sound]
      if !extra.isEmpty then bad := bad.push (c, extra)
  logInfo m!"{n} constants; beyond the three standard axioms: {bad}"

#sweep_futpast
