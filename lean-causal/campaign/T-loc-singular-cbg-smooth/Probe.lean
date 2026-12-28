import Causal.Remarks.SingularCBGSmooth.Example

/-! Probe of T-loc-singular-cbg-smooth. -/

open Causal Set SingularCBG SingularSmooth

/-- The theorem applies to a spacetime with a massive line and BTZ lines. -/
example := exists_maximal_smooth.{0, 0, 0} TwoLines.Dbl.isMassSpacetime TwoLines.Dbl.globallyHyperbolic

#print axioms exists_maximal_smooth
#print axioms CauchyExtension.exists_diffeomorph_base
#print axioms CauchyExtension.exists_diffeomorph_base_carrier
#print axioms CauchyExtension.existsUnique_diffeomorph
#print axioms isLocalDiffeomorph_of_isAEMorphism
#print axioms not_mdifferentiableAt_cover
#print axioms exists_isAEMorphism_not_mdifferentiable
#print axioms SmoothSplit.exists_diffeomorph_of_transverse
#print axioms TwoLines.exists_diffeomorph_proper_open

open Lean Elab Command in
run_cmd do
  let mods := (← getEnv).header.moduleNames.filter fun n ↦ n.getRoot == `CausalScaffold
  logInfo m!"other scaffold modules: {mods}"
