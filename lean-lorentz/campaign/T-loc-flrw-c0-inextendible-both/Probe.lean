import Lorentz.FlrwInextendibleBoth

/-! Probe of T-loc-flrw-c0-inextendible-both: axioms of every declaration of the modules; the types of the main theorems; the instances, unfolded to « no extension ». -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  for (c, _) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    unless (`Lorentz.FlrwInextendibleBoth).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    n := n + 1
    for a in ← liftCoreM (collectAxioms c) do
      unless ok.contains a do logError m!"{c} uses {a}"
  if n == 0 then logError "no declaration found"
  logInfo m!"{n} declarations, axioms among propext, Classical.choice, Quot.sound"

section
open Set Module Lorentz Lorentz.WarpedProduct
open scoped Manifold ContDiff
attribute [local instance] fact_finrank_succ
set_option maxSynthPendingDepth 3

-- the instances give the notion of the theorems on Minkowski space, for the spacetime itself
example : (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (3 + 1))) 3) (a := id) continuousOn_id fun _ ht ↦ ht).IsCkInextendible 0 :=
  (flrw_sphere_inextendible_instance.{0, 0}.2.2.2.2.2 _ _).2
example : (flrwHyp (EuclideanSpace ℝ (Fin 3)) (a := fun t ↦ t ^ 2) (by fun_prop) fun _ ht ↦ pow_pos (mem_Ioi.1 ht) 2).IsCkInextendible 0 :=
  (flrw_hyp_inextendible_instance.{0, 0}.2.2.2.2.2.2 _ _).2
-- the unfolded form of Definition 1.2
example {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N] {g : Metric E N} {τ : TimeOrientation g}
    (h : TimeOrientation.IsInextendibleOfClass.{0, 0, 0, 0} τ 2 0) {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (gM : Metric E M) (ι : N → M) :
    ¬ τ.IsExtensionOfClass gM 2 0 ι := h _ _ gM ι
end

#print axioms Lorentz.TimeOrientation.IsExtensionOfClass.boundary_nonempty
#print axioms Lorentz.WarpedProduct.flrw_sphere_inextendible
#print axioms Lorentz.WarpedProduct.flrw_hyp_inextendible
#check @Lorentz.WarpedProduct.flrw_sphere_inextendible
#check @Lorentz.WarpedProduct.flrw_hyp_inextendible
