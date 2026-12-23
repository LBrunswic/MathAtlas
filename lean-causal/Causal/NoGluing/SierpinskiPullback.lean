import Causal.GluingGeneric.Pullback
import Causal.NoGluing.Basic

/-!
# The pullback along a map which is not open, as a precausality that does not glue

Programme target `T-abs-gluing-witnesses` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§ 4, step 3). Not marked: `ex:open_subset` — `ETT.tex:259`. ETT-layer imports only, no model, no
metric notion. It restates `Causal.sierpinski_pullback_not_absolutelyMinimal`
(`Causal.GluingGeneric.Pullback`) for the precausality `Precausality.pullback`, under the same
name with `NoGluing` after `Causal`: `Causality.pullback` along a map which is not open does not
glue in general, so it is no causality once gluing is part of the definition.

> More generally, if $\phi:N\rightarrow M$ is a local homeomorphism onto a topological spacetime
> $M$, then $N$ carries a unique causality for which $\phi$ is a local isomorphism of topological
> spacetimes. (`ex:open_subset`, `ETT.tex:262`)

* `Precausality.OpenChronology.pullback`: the pullback along a continuous map keeps an open
  chronology.
* `NoGluing.sierpinski_pullback_not_absolutelyMinimal`: along the continuous bijection `Bool → Prop`
  from the discrete space onto Sierpiński space, which is not open, the pullback of
  `sierpinskiCausality`, which glues, has an open chronology and is not absolutely minimal.
* `NoGluing.sierpinski_pullback_not_glues`: so it does not glue.

## Hypothesis checklist

| `Precausality.pullback_glues` | here |
|---|---|
| the precausality on the target glues | ✓ carried |
| the map is open | ✗ dropped, continuity kept: refuted |

## SCOPE (disclosed)

* Sierpiński space is not Hausdorff. The example shows that openness is used in the lemma on the
  pullback, not that the lemma fails without it between spacetimes.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation

universe u v

/-- The pullback along a continuous map keeps an open chronology: the three clauses of
`Causality.pullback`. -/
theorem Precausality.OpenChronology.pullback {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] {Q : Precausality M} (hQ : Q.OpenChronology) {φ : N → M}
    (hφ : Continuous φ) : (Q.pullback φ).OpenChronology where
  le_of_lt h := Or.inr (TransGen.mono (fun _ _ ⟨W, hW, hi, ha, hb, U, hU, hr⟩ =>
    ⟨W, hW, hi, ha, hb, U, hU, hQ.le_of_lt hr⟩) h)
  isOpen_lt_right _ x := PullLink.isOpen_transGen_right hφ hQ.isOpen_lt_right x
  isOpen_lt_left _ x := PullLink.isOpen_transGen_left hφ hQ.isOpen_lt_left x

namespace NoGluing

/-- **Pullback along a continuous map which is not open**: `sierpinskiCausality`
(`Causal.ChronalNeighbourBridge`) glues; its pullback along the continuous `sierpinskiMap`, which
is not open, has an open chronology, relates `false` to `true` in `Bool` and is not absolutely
minimal (on the cover by points, every step is trivial). -/
theorem sierpinski_pullback_not_absolutelyMinimal :
    (sierpinskiCausality.toPrecausality.pullback sierpinskiMap).OpenChronology ∧
      ¬ IsOpenMap sierpinskiMap ∧ (∀ W : Opens Prop, sierpinskiCausality.AbsolutelyMinimalOn W) ∧
      ¬ (sierpinskiCausality.toPrecausality.pullback sierpinskiMap).AbsolutelyMinimal := by
  refine ⟨sierpinskiCausality.openChronology.pullback continuous_sierpinskiMap,
    not_isOpenMap_sierpinskiMap, fun W => Precausality.absolutelyMinimalOn_prop _ W, fun h => ?_⟩
  rw [Precausality.absolutelyMinimal_iff] at h
  let P := sierpinskiCausality.toPrecausality.pullback sierpinskiMap
  have hinj : Function.Injective sierpinskiMap := by
    intro a b hab
    revert hab
    cases a <;> cases b <;> simp [sierpinskiMap]
  have himg : ((⊤ : Opens Prop) : Set Prop) = sierpinskiMap '' ((⊤ : Opens Bool) : Set Bool) := by
    ext p
    simp only [Opens.coe_top, mem_univ, image_univ, mem_range, true_iff]
    by_cases hp : p
    · exact ⟨true, by simp [sierpinskiMap, hp]⟩
    · exact ⟨false, by simp [sierpinskiMap, hp]⟩
  have hle : P.le ⊤ false true := (Precausality.pullback_le_lt_iff_of_injective _ hinj himg _ _).1.2
    (Or.inr rfl)
  let S : Set (Opens Bool) := range fun b : Bool => (⟨{b}, isOpen_discrete _⟩ : Opens Bool)
  have hS : ∀ z ∈ (⊤ : Opens Bool), ∃ O ∈ S, z ∈ O := fun z _ => ⟨_, ⟨z, rfl⟩, rfl⟩
  have step : ∀ a b : Bool, (∃ O ∈ S, P.le (⊤ ⊓ O) a b) → a = b := by
    rintro a b ⟨_, ⟨c, rfl⟩, hl⟩
    have h1 : a = c := (P.le_mem_left hl).2
    have h2 : b = c := (P.le_mem_right hl).2
    exact h1.trans h2.symm
  have key : ∀ a b : Bool, TransGen (fun a b => ∃ O ∈ S, P.le (⊤ ⊓ O) a b) a b → a = b := by
    intro a b hab
    induction hab with
    | single hl => exact step _ _ hl
    | tail _ hl ih => exact ih.trans (step _ _ hl)
  exact Bool.false_ne_true (key _ _ ((h S hS ⊤ le_top false true).1 hle))

/-- The pullback of `sierpinskiCausality` along `sierpinskiMap` does not glue (DEC-167). -/
theorem sierpinski_pullback_not_glues :
    ¬ (sierpinskiCausality.toPrecausality.pullback sierpinskiMap).Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal sierpinski_pullback_not_absolutelyMinimal.2.2.2

end NoGluing

end Causal
