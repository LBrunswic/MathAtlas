import CausalScaffold.CauchyClosedOrder
import Causal.Splitting
import Causal.Flat.GerochFlat
import Causal.Remarks.SingularFlow
import Causal.Remarks.SingularLocallyClosed

open Causal Causal.Causality TopologicalSpace Set

/-- Minkowski space, every dimension: no hypothesis is taken from strong causality or global
hyperbolicity, except in the library's proof that the slice is a Cauchy surface. -/
theorem probe_minkowski (d : ℕ) : (minkowski d).IsCauchySurface (minkowskiSlice d 0) ∧
    (minkowski d).LocalLimitsLe ∧ (minkowski d).StronglyCausal ∧ (minkowski d).GloballyHyperbolic := by
  have hL : (minkowski d).LocalLimitsLe := by
    refine (locallyClosedLe_of_isClosed_le ?_).localLimitsLe
    simp only [minkowski_le_top_iff]
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hS := minkowski_isCauchySurface_slice (d := d) 0
  exact ⟨hS, hL,
    hS.stronglyCausal_of_localLimitsLe minkowski_tarentin minkowski_causallyArcConnected
      minkowski_isCausal hL,
    hS.globallyHyperbolic_of_localLimitsLe minkowski_tarentin minkowski_causallyArcConnected
      minkowski_isCausal hL⟩

/-- Every causal, Hausdorff, second countable `E_{≥0}`-manifold with a Cauchy surface is strongly causal
and globally hyperbolic: DEC-18's strong causality is not needed in `theo:geroch_sing`, (iii)⇒(i). -/
theorem probe_singular {M : Type*} [TopologicalSpace M]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M}
    [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hcaus : C.IsCausal) {S : Set M} (hS : C.IsCauchySurface S) :
    C.StronglyCausal ∧ C.GloballyHyperbolic := by
  have h := SFAManifolds.singularFlatAxioms C.absolutelyMinimal hC
  haveI := h.metrizable
  haveI := h.locallyCompact
  have hL : C.LocalLimitsLe := localLimitsLe_of_forall_exists_closedOn fun p =>
    let ⟨U, hp, _, hU⟩ := SingularLocallyClosed.exists_opens_closure_le hC p Filter.univ_mem
    ⟨U, hp, hU⟩
  exact ⟨hS.stronglyCausal_of_localLimitsLe h.tarentin h.causallyArcConnected hcaus hL,
    hS.globallyHyperbolic_of_localLimitsLe h.tarentin h.causallyArcConnected hcaus hL⟩

#print axioms probe_minkowski
#print axioms probe_singular
#print axioms IsCauchySurface.isClosed_le_of_isClosed
#print axioms IsCauchySurface.isClosed_le_of_tarentin
#print axioms IsCauchySurface.globallyHyperbolic_of_isClosed_of_isCausal
#print axioms IsCauchySurface.stronglyCausal_of_localLimitsLe
#print axioms IsCauchySurface.globallyHyperbolic_of_localLimitsLe
#print axioms IsCauchySurface.tfae_closed_near
#print axioms IsCauchyTimeFunction.isCausal_and_isCauchySurface
#print axioms geroch_of_isCausal
#print axioms Causal.timelikeLine_cauchyClosedOrder
