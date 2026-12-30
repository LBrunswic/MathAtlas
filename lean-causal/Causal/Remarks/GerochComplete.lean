import Causal.GerochComplete.Attach
import Causal.Remarks.Complete

/-!
# Limits attach in a complete flat spacetime with particles

Target `T-abs-geroch-complete` (DEC-376); layer 3. **No label is marked.** An instance of `Causality.Complete.limitsAttach` with
points which have no chronological past: those of a BTZ line.

* **`Causality.SingularFlatAxioms.limitsAttach`**: from the axioms, for a complete `C` with `≤` closed. Local compactness serves
  only to make the space regular. `Causality.limitsAttach_of_locallyCompact` gives the same here by another way, from `≤` closed and
  the absence of time loops.
* `SingularComplete.e0_limitsAttach`: `E₀`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

universe u

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-- **The hypotheses of `Complete.limitsAttach` hold for the flat spacetimes with particles**: each point has a chronological
future, and a chronological past or, on a BTZ line, `K⁻(x) = J⁻(x) ∖ {x}`. -/
theorem Causality.SingularFlatAxioms.limitsAttach {sing : ℝ → Set M} (h : C.SingularFlatAxioms sing) (hc : C.Complete)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) : C.LimitsAttach := by
  haveI := h.t2; haveI := h.secondCountable; haveI := h.locallyCompact
  refine hc.limitsAttach h.causallyArcConnected h.pushUp hle
    (fun x => Or.inl (Causality.Iplus_nonempty_of_mem_Zplus (h.mem_Zplus x))) fun x => ?_
  by_cases hx : x ∈ sing 0
  · refine Or.inr fun z hz hne => Causality.Jplus_mem_nhds_of_mem_Kminus ?_
    rw [h.K_calcul.2.2 hc.1.isCausal x hx]
    exact ⟨Precausality.mem_Jminus_singleton.2 hz, hne⟩
  · exact Or.inl ((Causality.AbsolutelyMinimal.mem_Zminus_iff C.absolutelyMinimal).1 ((h.mem_Zminus_iff x).2 hx))

/-- Limits attach at `E₀`, whose BTZ line is not empty. -/
theorem SingularComplete.e0_limitsAttach : E0.causality.LimitsAttach :=
  E0.singularFlatAxioms.limitsAttach E0.globallyHyperbolic.complete
    (E0.globallyHyperbolic.isClosed_le_and_isClosed_J E0.singularFlatAxioms.tarentin).1

end Causal
