import Lorentz.TimelikeLines
open Lean Elab Command
/-- Axioms of every declaration of the modules of the target. -/
elab "#module_axioms" : command => do
  let env ← getEnv
  for m in [`Append, `EndPoints, `Instance, `IntegralCurves, `Lemma470, `MaximalCurves] do
    let some i := env.getModuleIdx? (`Lorentz.TimelikeLines ++ m) | throwError "no module {m}"
    let mut all : Array Name := #[]
    let mut n : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      n := n + 1
      for a in ← liftCoreM (collectAxioms c) do
        unless all.contains a do all := all.push a
    logInfo m!"{m}: {n} constants, axioms: {all}"
#module_axioms
#print axioms Lorentz.fieldLinesPre_glues
#print axioms Lorentz.TimeOrientation.fieldLines_antisymm
#print axioms Lorentz.Quasilinear.IsTimelikeField.fieldLines_isCausal
#print axioms Lorentz.TimeOrientation.inextensibleNestedOn_fieldLines
#print axioms Lorentz.Quasilinear.inextensibleNestedOn_fieldLines_or_dual
#print axioms Lorentz.Quasilinear.ers_lemma_4_70
#print axioms Lorentz.Quasilinear.ers_lemma_4_70_timelike
#print axioms Lorentz.Quasilinear.ers_lemma_4_70_printed
#print axioms Lorentz.Quasilinear.instance_ers_lemma_4_70_printed
#print axioms Lorentz.Quasilinear.instance_ers_lemma_4_70
-- the instance on R^{1+3}, with the smooth reading (n = ∞) of the printed lemma
example := Lorentz.Quasilinear.instance_ers_lemma_4_70_printed (EuclideanSpace ℝ (Fin 3))
-- the paper's smoothness hypotheses give `IsHyperbolicOn`
example {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u : V → ℝ} {U : TopologicalSpace.Opens V}
    (hL : ∀ a p, Lorentz.IsLorentzForm (g a p)) (hg : Continuous fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)
    (hu : ContDiffOn ℝ 1 u U) : Lorentz.Quasilinear.IsHyperbolicOn g u U := .of_contDiffOn hL hg hu
