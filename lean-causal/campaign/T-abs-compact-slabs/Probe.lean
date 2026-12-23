import CausalScaffold.CompactSlabs.Examples
/-! Probe: the copies have the statements of the originals; axioms; the exact consumer form. -/
open Lean Elab Command Meta
def sameType (a b : Name) : CommandElabM Unit := do
  let e ← getEnv
  let some x := e.find? a | throwError "{a}"
  let some y := e.find? b | throwError "{b}"
  let ys := y.type.instantiateLevelParams y.levelParams (x.levelParams.map mkLevelParam)
  let ok := x.levelParams.length == y.levelParams.length && x.type == ys
  logInfo m!"{a} ≡ {b}: {ok}"
run_cmd sameType `Causal.Causality.SlabsHoist.isCompact_Jminus_inter_of_isCauchySurface `Causal.Causality.isCompact_Jminus_inter_of_isCauchySurface
run_cmd sameType `Causal.Causality.SlabsHoist.isCompact_Jplus_inter_of_isCauchySurface `Causal.Causality.isCompact_Jplus_inter_of_isCauchySurface
run_cmd sameType `Causal.Causality.SlabsHoist.GloballyHyperbolic.isCompact_Jminus_inter_of_isCauchySurface `Causal.Causality.GloballyHyperbolic.isCompact_Jminus_inter_of_isCauchySurface
run_cmd sameType `Causal.Causality.SlabsHoist.GloballyHyperbolic.isCompact_Jplus_inter_of_isCauchySurface `Causal.Causality.GloballyHyperbolic.isCompact_Jplus_inter_of_isCauchySurface
run_cmd sameType `Causal.Causality.SlabsHoist.isCompact_Jplus_inter_Jminus_of_isCompact `Causal.CBG.isCompact_Jplus_inter_Jminus_of_isCompact
run_cmd sameType `Causal.Causality.SlabsHoist.isCompact_Jminus_inter_Jplus_of_isCompact `Causal.CBG.isCompact_Jminus_inter_Jplus_of_isCompact
#print axioms Causal.Causality.isClosed_Jplus_of_isCauchySurface
#print axioms Causal.Causality.isClosed_Jminus_of_isCauchySurface
#print axioms Causal.Causality.isClosed_Jplus_and_Jminus_of_isCauchySurface
#print axioms Causal.Causality.compactSlabs_of_isCauchySurface_of_isClosed
#print axioms Causal.Causality.compactSlabs_of_isCauchySurface
#print axioms Causal.Causality.compactSlabs_of_isCauchySurfaceOn
#print axioms Causal.Causality.compactSlabs_of_isCauchySurfaceOn_of_ladder
#print axioms Causal.Causality.closure_Jplus_Jminus_inter_subset_of_isCauchySurfaceOn
#print axioms Causal.Causality.timelikeLine_compactSlabs_zero
#print axioms Causal.minkowski_compactSlabs_slice
#print axioms Causal.minkowski_compactSlabs_slab
#print axioms Causal.flat_compactSlabs
#print axioms Causal.flat_isCompact_Jplus_inter_Jminus_of_compactSlabs
#print axioms Causal.flat_isCompact_Jminus_inter_Jplus_of_compactSlabs

#check @Causal.Causality.compactSlabs_of_isCauchySurface
#check @Causal.Causality.compactSlabs_of_isCauchySurfaceOn
/-- The hypotheses as titled, tarentin included, give the consumer's proposition. -/
example {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {C : Causal.Causality M} {S : Set M} (hG : C.GloballyHyperbolic) (_ : C.Tarentin)
    (hC : C.CausallyArcConnected) (hP : C.PushUp) (hN : C.ChronalNeighbours)
    (hS : C.IsCauchySurface S) : C.CompactSlabs ⊤ S :=
  Causal.Causality.compactSlabs_of_isCauchySurface hG hC hP hN hS
