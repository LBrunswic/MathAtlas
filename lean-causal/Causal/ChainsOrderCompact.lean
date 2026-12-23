import Causal.ChainsOrder
import Causal.NestedTransfer

/-!
# Causally compact and Hausdorff give causally complete, with neither tarentin nor causal

Programme target `T-abs-gluing-retype-chains`, audit 1, finding 1. Not marked:
`rem:causal_completeness_slightly_weaker` — `ETT.tex:356`, `def:causally_complete` — `ETT.tex:353`.

> Causal completeness is slightly weaker than causal compactness. (`ETT.tex:357`)

* **`Causality.CausallyCompact.causallyCompleteOrder`** — on a Hausdorff space, a causally compact
  causality is causally complete in DEC-21's reading (`CausallyCompleteOrder`: every maximal chain of
  `(M, ≤_M)` is Dedekind-complete). It strengthens
  `Causal.Causality.causallyCompleteOrder_of_causallyCompact` (DEC-22), which also asks tarentin and
  causal.
* **`Causality.CausallyCompact.hasChainSups`** — the step: every non-empty chain bounded above has a
  least upper bound. `Causal.Causality.hasChainSups_of_causallyCompact` also asks closed `J^±(x)`.
* `spacelikeLine_causallyCompleteOrder` — an instance which is not tarentin, so out of reach of the
  DEC-22 form.

**The proof.** Let `A` be a chain, `a₀ ∈ A`, `u` an upper bound. For `a ∈ A`, `A ∩ J⁺(a)` is non-empty
and lies in every `J(a, v)`, `v` an upper bound, which is compact, hence closed. So the closures of the
`A ∩ J⁺(a)` are non-empty and directed, and compact for `a` above `a₀`. A common point `z` satisfies
`a ≤ z ≤ v` for every `a ∈ A` and every upper bound `v`: it is the supremum.

## Hypothesis checklist

| hypothesis (DEC-22) | here |
|---|---|
| Hausdorff | ✓ carried |
| causally compact | ✓ carried |
| tarentin, causal | ⚠ weakened: not used |
| causally arc-connected, `J^±(p) ≠ {p}` | ⚠ weakened: not used (as in `Causal.ChainsOrder`) |

## SCOPE (disclosed)

* Whether the statement of the remark drops tarentin and causal is the author's; no label is marked.
* The reading is DEC-21's. In the reading by local chains (`Causal.Causality.CausallyComplete`) the
  implication fails for precausalities (the bowtie); the bowtie satisfies the present reading.
* The proof uses no model, no gluing and no chronology. The module imports `Causal.ChainsOrder`, where
  `CausallyCompleteOrder` is defined, and through it the Minkowski model: the theorem's place is there.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

universe u

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-- **Causally compact and Hausdorff: chains have suprema.** Every non-empty chain of `(M, ≤_M)`
bounded above has a least upper bound in `M`. -/
theorem CausallyCompact.hasChainSups [T2Space M] (hK : C.CausallyCompact) : C.HasChainSups := by
  intro A hA ⟨a₀, ha₀⟩ ⟨u, hu⟩
  have hlarger : ∀ a ∈ A, ∀ a' ∈ A, ∃ m ∈ A, C.le ⊤ a m ∧ C.le ⊤ a' m := by
    intro a ha a' ha'
    by_cases h : a = a'
    · exact ⟨a, ha, C.le_refl trivial, h ▸ C.le_refl trivial⟩
    · rcases hA ha ha' h with h' | h'
      · exact ⟨a', ha', h', C.le_refl trivial⟩
      · exact ⟨a, ha, C.le_refl trivial, h'⟩
  -- the tail of the chain above `a` lies in every diamond `J(a, v)`, `v` an upper bound
  have hsub : ∀ a : M, ∀ v, (∀ b ∈ A, C.le ⊤ b v) →
      closure {b | b ∈ A ∧ C.le ⊤ a b} ⊆ C.diamond ⊤ a v := fun a v hv =>
    closure_minimal (fun b hb => mem_diamond.2 ⟨hb.2, hv b hb.1⟩) (hK a v).isClosed
  haveI : Nonempty A := ⟨⟨a₀, ha₀⟩⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun a : A => closure {b | b ∈ A ∧ C.le ⊤ a.1 b})
    (fun a a' => by
      obtain ⟨m, hm, ham, ha'm⟩ := hlarger a.1 a.2 a'.1 a'.2
      exact ⟨⟨m, hm⟩, closure_mono fun b hb => ⟨hb.1, C.le_trans ham hb.2⟩,
        closure_mono fun b hb => ⟨hb.1, C.le_trans ha'm hb.2⟩⟩)
    (fun a => ⟨a.1, subset_closure ⟨a.2, C.le_refl trivial⟩⟩)
    (fun a => (hK a.1 u).of_isClosed_subset isClosed_closure (hsub a.1 u hu))
    (fun _ => isClosed_closure)
  have hmem : ∀ a ∈ A, ∀ v, (∀ b ∈ A, C.le ⊤ b v) → C.le ⊤ a z ∧ C.le ⊤ z v := fun a ha v hv =>
    mem_diamond.1 (hsub a v hv (mem_iInter.1 hz ⟨a, ha⟩))
  exact ⟨z, fun a ha => (hmem a ha u hu).1, fun v hv => (hmem a₀ ha₀ v hv).2⟩

/-- **Causally compact and Hausdorff give causally complete** (`rem:causal_completeness_slightly_weaker`,
first half, in DEC-21's reading), with neither tarentin nor causal. This strengthens
`causallyCompleteOrder_of_causallyCompact` (DEC-22), which asks both. -/
theorem CausallyCompact.causallyCompleteOrder [T2Space M] (hK : C.CausallyCompact) :
    C.CausallyCompleteOrder :=
  hK.hasChainSups.causallyCompleteOrder

end Causality

/-- **An instance which is not tarentin**: the spacelike line is Hausdorff and causally compact, so it
is causally complete; `causallyCompleteOrder_of_causallyCompact` does not apply to it. -/
theorem spacelikeLine_causallyCompleteOrder :
    ¬ spacelikeLine.Tarentin ∧ spacelikeLine.CausallyCompleteOrder :=
  ⟨spacelikeLine_not_tarentin,
    Causality.CausallyCompact.causallyCompleteOrder spacelikeLine_globallyHyperbolic.2⟩

end Causal
