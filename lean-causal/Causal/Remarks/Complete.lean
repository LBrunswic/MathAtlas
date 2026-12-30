import Causal.Complete.Closed
import Causal.Port.SFAManifolds
import Causal.Remarks.SingularLocallyClosed

/-!
# Complete flat spacetimes with particles

Target `T-abs-complete` (DEC-376); layer 3. **No label is marked.** A flat spacetime with particles (an
`E_{≥0}`-manifold, massive and BTZ lines together) is complete if and only if it is globally hyperbolic, and each
side of time is enough, though the two sides are not alike on a BTZ line.

* `Causality.SingularFlatAxioms.complete_tfae`: from the axioms, with `≤` closed near each point.
* **`SingularComplete.complete_tfae`**: at every Hausdorff, second countable `E_{≥0}`-manifold; not asked connected.
  `SingularComplete.e0_instance`: `E₀`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

universe u

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-- **Complete is globally hyperbolic, for the axioms of the flat spacetimes with particles**, and each side of time
is enough. The points of `sing 0` have no chronological past. -/
theorem Causality.SingularFlatAxioms.complete_tfae {sing : ℝ → Set M} (h : C.SingularFlatAxioms sing)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ closure {z : M × M | C.le U z.1 z.2} ∩
      ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le ⊤ z.1 z.2}) :
    List.TFAE [C.Complete, C.PastComplete, C.FutureComplete, C.GloballyHyperbolic] := by
  haveI := h.t2; haveI := h.secondCountable; haveI := h.locallyCompact
  exact Causality.complete_tfae_sides (S := sing 0) h.causallyArcConnected h.tarentin h.pushUp h.mem_Zplus
    (fun p hp => (h.mem_Zminus_iff p).2 hp) h.Iminus_eq_empty (fun hc => h.K_calcul.2.2 hc) hL

namespace SingularComplete

variable [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

/-- **A flat spacetime with particles is complete if and only if it is globally hyperbolic**; the decreasing
sequences alone are enough, and so are the increasing ones. -/
theorem complete_tfae [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    List.TFAE [C.Complete, C.PastComplete, C.FutureComplete, C.GloballyHyperbolic] :=
  (SFAManifolds.singularFlatAxioms C.absolutelyMinimal hC).complete_tfae fun p => by
    obtain ⟨U, hp, -, hU⟩ := SingularLocallyClosed.exists_opens_closure_le hC p Filter.univ_mem
    exact ⟨U, hp, hU.trans fun _ hz => C.le_mono le_top hz⟩

section WitnessE0

attribute [local instance] E0GX.singularGX

/-- The hypotheses hold at `E₀`, whose BTZ line is not empty; it is complete, on both sides of time. -/
theorem e0_instance :
    IsoChartsCoverDEC25 (Flat.isom 2) E0.causality (minkowski 2) massAModelCausality ∧
      (SFALocal.sing E0 0).Nonempty ∧ E0.causality.Complete := by
  obtain ⟨-, hC, -, hne⟩ := SFALocal.nonvacuous_e0
  exact ⟨hC, hne, ((complete_tfae hC).out 0 3).2 E0.globallyHyperbolic⟩

end WitnessE0

end SingularComplete

end Causal
