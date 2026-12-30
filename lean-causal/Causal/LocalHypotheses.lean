import Causal.ErsUniqueness
import Causal.LadderLocal

/-!
# Tarentin and « without end point » are local

Layer 1. No label is marked. Theorem « These hypotheses are local » of the lecture notes
(`lectures/ett/02-curves.tex`), with `LocallyCausallyArcConnected.causallyArcConnected`
(`Causal.ArcConnected`) for the arcs: to know that a spacetime made of pieces is tarentin, or without
end point, it suffices to look at the pieces.

* `tarentin_of_forall_tarentinOn`: if each point has an open neighbourhood `O` whose causality is
  tarentin (`TarentinOn`), `M` is tarentin.
* `noCausalEndpoint_of_forall_exists_ne`: if each point `x` has an open neighbourhood `O` with a point
  before `x` and a point after `x` for `≤_O`, both different from `x`, then `J^±(x) ≠ {x}` for every `x`.

Instance: the timelike line with the intervals `]x-2, x+2[` (`timelikeLine_tarentinOn`, and `x ± 1`); of use for a
space glued from pieces, such as the circle of `Causal.Transport.Circle`.

The converse of neither is claimed. No separation axiom, no countability.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology

universe u

namespace Causal.Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-- The interval `J_O(p,q)` is contained in `J_U(p,q)` if `O ⊆ U`, and so are the interiors. -/
theorem openDiamond_mono_opens {O U : Opens M} (h : O ≤ U) (p q : M) :
    C.openDiamond O p q ⊆ C.openDiamond U p q :=
  interior_mono (inter_subset_inter (C.Jminus_mono_opens h) (C.Jplus_mono_opens h))

/-- **Tarentin is local**: it suffices that each point has an open neighbourhood which is tarentin. -/
theorem tarentin_of_forall_tarentinOn (h : ∀ x : M, ∃ O : Opens M, x ∈ O ∧ C.TarentinOn O) :
    C.Tarentin := fun x N hN => by
  obtain ⟨O, hx, hO⟩ := h x
  obtain ⟨p, hp, q, hq, hpq⟩ := hO x hx N hN
  exact ⟨p, hp, q, hq, openDiamond_mono_opens le_top p q hpq⟩

/-- **« Without end point » is local**: it suffices that each point has, in some open neighbourhood, another
point before it and another point after it. -/
theorem noCausalEndpoint_of_forall_exists_ne
    (h : ∀ x : M, ∃ O : Opens M, (∃ y, y ≠ x ∧ C.le O y x) ∧ ∃ z, z ≠ x ∧ C.le O x z) :
    C.NoCausalEndpoint := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨O, ⟨y, hyx, hy⟩, -⟩ := h x
    exact hyx (hx.subset ⟨x, rfl, C.le_mono le_top hy⟩)
  · obtain ⟨O, -, z, hzx, hz⟩ := h x
    exact hzx (hx.subset ⟨x, rfl, C.le_mono le_top hz⟩)

end Causal.Causality
