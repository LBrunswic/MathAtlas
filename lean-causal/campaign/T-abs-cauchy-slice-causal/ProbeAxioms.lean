import CausalScaffold.CauchySliceCausal
open Lean
-- the module reaches no model
run_cmd do
  let models : List Name := [`Causal.Minkowski, `Causal.Static, `Causal.SingularFlat,
    `Causal.Flat, `Causal.Model, `Causal.Port]
  for m in (← getEnv).header.moduleNames do
    if models.any (·.isPrefixOf m) then throwError "imports the model module {m}"
#print axioms Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn
#print axioms Causal.Causality.IsCauchySurface.mem_Iplus_of_mem_Jplus_diff
#print axioms Causal.Causality.causallyConvexIn_sliceSup
#print axioms Causal.Causality.exists_sliceSup_future
#print axioms Causal.Causality.exists_cauchy_slice_future_of_stronglyTarentin
#print axioms Causal.Causality.exists_cauchy_slice_past_of_stronglyTarentin
#print axioms Causal.Causality.exists_cauchy_slice_future
#print axioms Causal.Causality.exists_cauchy_slice_past
