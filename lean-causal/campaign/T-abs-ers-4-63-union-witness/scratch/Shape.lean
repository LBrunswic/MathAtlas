import Causal.ErsWitnesses

/-! T-abs-ers-4-63-union-witness: each new instance's type is, syntactically (`Expr` equality),
its form's conclusion at the instance's data, and the form's hypotheses are exactly the
binders after the data (scratch, imported by nothing). -/

open Lean Meta Elab Term

def stripForalls : Nat → Expr → Array (Name × Expr) → Array (Name × Expr) × Expr
  | k + 1, .forallE n d b _, acc => stripForalls k b (acc.push (n, d))
  | _, t, acc => (acc, t)

#eval show TermElabM Unit from do
  for (form, inst) in [
      (← `(Causal.Causality.ers_prop_4_63 (C := Causal.timelikeLine) (S := ({0} : Set ℝ))
        (U₁ := ⊤) (U₂ := Causal.ersWitnessIoo) (agree := Causal.ErsNoArcWitness.clampAgree)),
        ``Causal.timelikeLine_ers_prop_4_63_of_isAcausalOn),
      (← `(Causal.Causality.ers_prop_4_63_of_isCauchySurfaceOn_secondCountable
        (C := Causal.timelikeLine) (S := ({0} : Set ℝ)) (U₁ := ⊤) (U₂ := Causal.ersWitnessIoo)
        (agree := Causal.ErsNoArcWitness.clampAgree)),
        ``Causal.timelikeLine_ers_prop_4_63_of_isCauchySurfaceOn_secondCountable)] do
    let e ← elabTerm form none
    synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars (← inferType (← instantiateMVars e))
    let (hyps, concl) := stripForalls 4 ty #[]
    let some ci := (← getEnv).find? inst | throwError "missing {inst}"
    IO.println s!"{inst}: binders {hyps.map (·.1)}; conclusion == instance type: {concl == ci.type}; loose bvars: {concl.hasLooseBVars}; mvars: {concl.hasMVar}"
    for (n, d) in hyps do
      IO.println s!"  {n} : {← ppExpr d}"
