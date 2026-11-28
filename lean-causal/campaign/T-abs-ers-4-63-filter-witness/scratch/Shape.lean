import Causal.ErsWitnesses

/-! T-abs-ers-4-63-filter-witness (scratch, imported by nothing). (1) Each `_top` instance's type
is, by `Expr` equality, its form's conclusion at `C = timelikeLine`, `S = {0}`, `U₁ = U₂ = ⊤`,
`agree = clampAgree`, after exactly the form's four hypothesis binders. (2) The separation's
eleven conjuncts are, by `Expr` equality and in order, the first nine hypothesis binders of
`ers_theorem_4_64_of_localUniqueness` at the same data, the negation of its conclusion, and the
negation of its tenth binder `hstep`. -/

open Lean Meta Elab Term

def stripForalls : Nat → Expr → Array (Name × Expr) → Array (Name × Expr) × Expr
  | k + 1, .forallE n d b _, acc => stripForalls k b (acc.push (n, d))
  | _, t, acc => (acc, t)

partial def conjuncts (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``And 2 then conjuncts e.appArg! (acc.push e.appFn!.appArg!) else acc.push e

#eval show TermElabM Unit from do
  for (form, inst) in [
      (← `(Causal.Causality.ers_prop_4_63 (C := Causal.timelikeLine) (S := ({0} : Set ℝ))
        (U₁ := ⊤) (U₂ := ⊤) (agree := Causal.ErsNoArcWitness.clampAgree)),
        ``Causal.timelikeLine_ers_prop_4_63_of_isAcausalOn_top),
      (← `(Causal.Causality.ers_prop_4_63_of_isCauchySurfaceOn_secondCountable
        (C := Causal.timelikeLine) (S := ({0} : Set ℝ)) (U₁ := ⊤) (U₂ := ⊤)
        (agree := Causal.ErsNoArcWitness.clampAgree)),
        ``Causal.timelikeLine_ers_prop_4_63_of_isCauchySurfaceOn_secondCountable_top)] do
    let e ← elabTerm form none
    synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars (← inferType (← instantiateMVars e))
    let (hyps, concl) := stripForalls 4 ty #[]
    let some ci := (← getEnv).find? inst | throwError "missing {inst}"
    IO.println s!"{inst}: binders {hyps.map (·.1)}; conclusion == instance type: {concl == ci.type}; loose bvars: {concl.hasLooseBVars}; mvars: {concl.hasMVar}; rest is a forall: {concl.isForall}"
    for (n, d) in hyps do
      IO.println s!"  {n} : {← ppExpr d}"
  -- the separation
  let e ← elabTerm (← `(Causal.Causality.ers_theorem_4_64_of_localUniqueness
      (C := Causal.timelikeLine) (S := ({0} : Set ℝ)) (U₁ := ⊤) (U₂ := ⊤)
      (agree := Causal.ErsNoArcWitness.clampAgree))) none
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars (← inferType (← instantiateMVars e))
  let (hyps, concl) := stripForalls 10 ty #[]
  let some ci := (← getEnv).find? ``Causal.ErsWitness.hstep_separation_4_64_clampAgree_top
    | throwError "missing separation"
  let cs := conjuncts ci.type
  IO.println s!"separation: form binders {hyps.map (·.1)} ({hyps.size}); conjuncts {cs.size}; form's rest is a forall: {concl.isForall}"
  for i in [0:9] do
    let (n, d) := hyps[i]!
    IO.println s!"  conjunct {i + 1} == binder {n}: {cs[i]! == d}; loose bvars: {d.hasLooseBVars}"
  let notConcl := mkApp (mkConst ``Not) concl
  IO.println s!"  conjunct 10 == ¬ conclusion ({← ppExpr concl}): {cs[9]! == notConcl}"
  let (n, d) := hyps[9]!
  IO.println s!"  conjunct 11 == ¬ binder {n}: {cs[10]! == mkApp (mkConst ``Not) d}; loose bvars: {d.hasLooseBVars}"
  IO.println s!"  hstep : {← ppExpr d}"
