import Causal.ArcConnected

/-!
# A precausality whose relations are realised by curves glues

No paper label is certified by this file. It is the tool by which a construction proves the sheaf
clause of `defi:causalite` (`ETT.tex:237`), read with gluing on every open set (DEC-167, DEC-308),
**before** any `Causality` exists: `docs/GLUING-DESIGN.md`, § 4, step 1. Cited:
`cor:causalement_connexe_minimal` — `ETT.tex:458`.

> If $M$ is causally arc-connected, then the causality of $M$ is absolutely minimal.

`Precausality.glues_of_curves` is that corollary for a precausality, on every open set. The step
along the Lebesgue number of the cover is `CurveOn.transGen_link`.

## Hypothesis checklist

| `cor:causalement_connexe_minimal` | here |
|---|---|
| `M` a topological spacetime with its causality | ⚠ weakened: a precausality; neither axiom (c) nor openness of `≪` |
| causally arc-connected, (i) ⇒ (ii): each relation is realised by a curve over `[0, 1]` | ✓ carried: `hle`, `hlt` |
| — (ii) ⇒ (i) | ⚠ weakened: not asked; it holds for every precausality (`CurveOn.rel_of_lt`) |
| `M` second countable, Hausdorff | ⚠ weakened: not used |

## SCOPE (disclosed)

* The form for a `Causality`, on one open set, is in `Causal.ArcConnected`
  (`Causality.CausallyArcConnectedOn.absolutelyMinimalOn`); it is not derived from this one.
* The conclusion is `P.Glues`, written out at one open set `W`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace

universe u

variable {M : Type u} [TopologicalSpace M]

/-- If in every open set each causal and each chronological relation of a precausality is realised
by a curve over `[0, 1]`, locally increasing for the same relations, then the precausality glues:
it is absolutely minimal on every open set. -/
theorem Precausality.glues_of_curves (P : Precausality M)
    (hle : ∀ U p q, P.le U p q → ∃ c : ℝ → M, CurveOn P.le U c 0 1 ∧ c 0 = p ∧ c 1 = q)
    (hlt : ∀ U p q, P.lt U p q → ∃ c : ℝ → M, CurveOn P.lt U c 0 1 ∧ c 0 = p ∧ c 1 = q)
    (W : Opens M) : P.AbsolutelyMinimalOn W := by
  intro S hS V hV x y
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · obtain ⟨c, hc, rfl, rfl⟩ := hle V x y hxy
    exact hc.transGen_link S (fun t ht => hS _ (hV (hc.mem t ht))) le_rfl zero_lt_one le_rfl
  · obtain ⟨c, hc, rfl, rfl⟩ := hlt V x y hxy
    exact hc.transGen_link S (fun t ht => hS _ (hV (hc.mem t ht))) le_rfl zero_lt_one le_rfl

end Causal
