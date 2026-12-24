import CausalScaffold.GerochClosedOnly

/- Statements, axioms, and the exact form of the open `sorry` of `CausalScaffold.GerochEquiv`
(`geroch_iii_imp_i_of_locallyCausallyClosed`), its `LocallyCausallyClosed` unfolded. -/

open Causal TopologicalSpace MeasureTheory Causal.Causality

example {M : Type*} [TopologicalSpace M] [MetrizableSpace M] [LocallyCompactSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {C : Causality M}
    {μp μm : Measure M} (hT : C.Tarentin) (hC : C.CausallyArcConnected) (hSC : C.StronglyCausal)
    (_hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (_hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p})
    (_hμp : C.AdmissibleFuture μp) (_hμm : C.AdmissiblePast μm)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2})
    (h : ∃ S : Set M, C.IsCauchySurface S) : C.GloballyHyperbolic :=
  h.elim fun _ hS => hS.globallyHyperbolic_of_locallyClosedLe hT hC hSC
    (locallyClosedLe_of_forall_exists_closedOn hC hSC hL)

#check @geroch_of_locallyClosedLe
#check @IsCauchySurface.isClosed_Jplus_of_tarentin
#print axioms geroch_of_locallyClosedLe
#print axioms geroch_of_forall_exists_closedOn
#print axioms geroch_tfae_locallyClosedLe
#print axioms IsCauchySurface.globallyHyperbolic_of_locallyClosedLe
#print axioms IsCauchySurface.isClosed_Jplus_of_tarentin
#print axioms IsCauchySurface.isClosed_Jminus_of_tarentin
#print axioms IsCauchySurface.isClosed_of_tarentin
#print axioms Causal.GerochClosedOnly.exists_tendsto_of_chain_mem_Jplus
#print axioms Causal.timelikeLine_geroch_of_locallyClosedLe
