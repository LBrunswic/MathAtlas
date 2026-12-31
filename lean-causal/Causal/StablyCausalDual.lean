import Causal.StablyCausal

/-!
# The closed hull and stable causality under time reversal

ETT layer; no label of `ETT.tex` is marked. The time-reversal lemma which the ladder's node `stably_causal` asks for.

* `Causality.hull_dual_iff`: `y` follows `x` in the closed hull of the reversed order iff `x` follows `y` in the closed hull.
* **`Causality.dual_stablyCausal`**: `M` is stably causal iff its time reversal is.
* `Causality.StablyCausal.of_closed_order`: to be stably causal it is enough that `≤` is contained in *some* closed order.

No hypothesis on the topological space `M`, nor on the causality.

## SCOPE (disclosed)

* No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Causality

open Set TopologicalSpace Topology

variable {M : Type*} [TopologicalSpace M] {C : Causality M}

private theorem hull_dual_of {x y : M} (h : C.hull x y) : C.dual.hull y x := fun r hc hr ht hle =>
  h (fun a b => r b a) (hc.preimage continuous_swap) hr (fun a b c hab hbc => ht c b a hbc hab) fun a b hab => hle b a hab

/-- The closed hull of the reversed order is the reversed closed hull. -/
theorem hull_dual_iff {x y : M} : C.dual.hull x y ↔ C.hull y x := ⟨fun h => hull_dual_of (C := C.dual) h, hull_dual_of⟩

/-- **Stable causality does not see the direction of time.** -/
theorem dual_stablyCausal : C.dual.StablyCausal ↔ C.StablyCausal :=
  ⟨fun h x y hxy hyx => h x y (hull_dual_iff.2 hyx) (hull_dual_iff.2 hxy),
    fun h x y hxy hyx => h x y (hull_dual_iff.1 hyx) (hull_dual_iff.1 hxy)⟩

/-- If `≤` is contained in a closed order `r` (reflexive, transitive, antisymmetric), `M` is stably causal. -/
theorem StablyCausal.of_closed_order {r : M → M → Prop} (hc : IsClosed {z : M × M | r z.1 z.2}) (hr : ∀ x, r x x)
    (ht : ∀ x y z, r x y → r y z → r x z) (ha : ∀ x y, r x y → r y x → x = y) (hle : ∀ x y, C.le ⊤ x y → r x y) :
    C.StablyCausal := fun x y hxy hyx => ha x y (hull_minimal hc hr ht hle hxy) (hull_minimal hc hr ht hle hyx)

end Causal.Causality
