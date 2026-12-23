import Lorentz.QuasilinearNesting
open Lean Elab Command
/-- Axioms of every declaration of the module. -/
elab "#module_axioms" : command => do
  let env ← getEnv
  let some i := env.getModuleIdx? `Lorentz.QuasilinearNesting | throwError "no module"
  let mut all : Array Name := #[]
  let mut n : Nat := 0
  for c in env.header.moduleData[i.toNat]!.constNames do
    n := n + 1
    for a in ← liftCoreM (collectAxioms c) do
      unless all.contains a do all := all.push a
  logInfo m!"{n} constants, axioms: {all}"
#module_axioms
#print axioms Lorentz.Quasilinear.curveNestedOn_minkowski
#print axioms Lorentz.Quasilinear.curveNestedOn_minkowski_or_dual
#print axioms Lorentz.Quasilinear.isCausal_of_isPreconnected
#print axioms Lorentz.Quasilinear.exists_timeOrientation
#print axioms Lorentz.Quasilinear.PropertyTimelike.exists_curveNestedOn
#print axioms Lorentz.SlopeTimelike.curveNestedOn
#print axioms Lorentz.Quasilinear.ers_lemma_4_72
#print axioms Lorentz.Quasilinear.ers_lemma_4_86
#print axioms Lorentz.Quasilinear.instance_slab
#print axioms Lorentz.Quasilinear.exU_propertyTimelike_slab
#print axioms Lorentz.Quasilinear.exU_not_propertyTimelike_top
-- the general nesting, with the two conclusions of instance_slab on R^{1+3}
example := Lorentz.Quasilinear.instance_slab (EuclideanSpace ℝ (Fin 3))
