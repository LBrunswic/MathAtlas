import Causal.CBG.SingularPast
import Causal.ChronalTarentin

/-!
# `Z⁺(M) = M` as a ladder node: its two edges and its introduction

Target `T-lad-strongly-tarentin-node` (DEC-311). **ETT layer**; no label is marked. Three theorems of
the library, restated with `Causality.StronglyTarentinFuture`, the definition of the ladder node
`strongly_tarentin_future`: `causal_ladder`'s rules match definitions, which are not reducible, so
the pointwise forms (`∀ p, p ∈ C.Zplus`) would never fire. This module is imported by
`Causal.Ladder.Dual` and `Causal.Ladder.Rules`: neither it nor a module below it may use
`causal_ladder` (kb/0221).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

universe u

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-- `chronal_neighbours ⇒ strongly_tarentin_future` (`ChronalNeighbours.mem_Zplus`). -/
theorem ChronalNeighbours.stronglyTarentinFuture (h : C.ChronalNeighbours) :
    C.StronglyTarentinFuture :=
  fun x => h.mem_Zplus x

/-- `strongly_tarentin_future ⇒ has_chronal_neighbour`
(`hasChronalNeighbourEverywhere_of_forall_mem_Zplus`). -/
theorem StronglyTarentinFuture.hasChronalNeighbourEverywhere (h : C.StronglyTarentinFuture) :
    C.HasChronalNeighbourEverywhere :=
  hasChronalNeighbourEverywhere_of_forall_mem_Zplus h

/-- **The two sides give tarentin** (`tarentin_of_Zplus_Zminus`): `Z⁺(M) = M` for `C` and for
`C.dual`, i.e. `Z⁻(M) = M`. The ladder's introduction of `tarentin` from the one-sided node. -/
theorem StronglyTarentinFuture.tarentin (hf : C.StronglyTarentinFuture)
    (hp : C.dual.StronglyTarentinFuture) : C.Tarentin :=
  tarentin_of_Zplus_Zminus (eq_univ_of_forall hf) (eq_univ_of_forall hp)

end Causality

end Causal
