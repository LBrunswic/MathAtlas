import Causal.GluingGeneric.Basic
import Causal.Chains

/-!
# Gluing in its hereditary form, generic constructions (5): the causality of a linear order

**Moved** (T-abs-gluing-field; DEC-167, DEC-309). A causality glues, so the objects which do not
glue are precausalities, and what is proved of them is stated on precausalities. From this module,
under the same full names unless said: `linearCausality_absolutelyMinimalOn_all`,
`linearCausality_absolutelyMinimalOn_all_of_dense`, `linearCausality_int_not_absolutelyMinimal`, in
`Causal.NoGluing.ChainsLinearGluing`. Where the text below calls one of them a causality, read a
precausality with an open chronology.

No label of `ETT.tex` is marked by this file (target `T-abs-gluing-generic`, DEC-167 step 1a).
Cited, unmarked: `def:causal_chain` — `ETT.tex:329`.

> A causal chain is an embedding $c:(X,\leq) \rightarrow M$ where $(X,\leq)$ is linearly ordered and
> endowed with the order topology, and where $c$ is a causal morphism. (`ETT.tex:331`)

`linearCausality X` (`Causal.NoGluing.ChainsLinear`, `def:causal_chain` (1), reading (a)) is the precausality of a
linearly ordered space: `x ≤_W y` iff `x ≤ y` and `[x, y] ⊆ W`; no chronology. On `ℝ` it is the
lightlike line (`linearCausality_real`).

## What is proved (no `sorry` in this file)

* `linearCausality_absolutelyMinimalOn_all`: in the order topology, if every closed interval is
  preconnected, `linearCausality X` is absolutely minimal on every open set (hereditary form);
  `linearCausality_absolutelyMinimalOn_all_of_dense` for a densely ordered conditionally complete
  linear order (e.g. `ℝ`). The step is `GluingGeneric.reflTransGen_union` (a relation chaining the
  ordered pairs of two intervals sharing a point chains those of their union) with mathlib's
  `IsPreconnected.induction₂'`.
* **The hypothesis cannot be dropped**: `linearCausality ℤ` is not absolutely minimal
  (`linearCausality_int_not_absolutelyMinimal`; M-only form, so neither form), by the jump lemma.
  The library already has the same for `ℚ` (`Causal.rat_not_absolutelyMinimal`,
  `Causal.NoGluing.ChainsRational`).

## Hypothesis checklist

| the construction | here |
|---|---|
| `X` linearly ordered, with the order topology | ✓ carried (`OrderTopology X`) |
| — | ⚠ added for the positive half: every `Icc a b` preconnected (the counterexample `ℤ` shows it is needed) |

## SCOPE (disclosed)

* The other `Causal.Chains` constructions (`bowtie`, `fan`, `totalLine`, `Precausality.ofRelation`
  sites, and `diagonalCausality`) are treated in `Causal.GluingGeneric.OfRelation`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation Filter

universe v

namespace GluingGeneric

/-- A relation chaining every ordered pair of `I` and every ordered pair of `J`, two order-connected
sets sharing a point, chains every ordered pair of `I ∪ J`. -/
theorem reflTransGen_union {X : Type v} [LinearOrder X] {r : X → X → Prop} {I J : Set X}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) {b : X} (hbI : b ∈ I) (hbJ : b ∈ J)
    (h₁ : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → ReflTransGen r u v)
    (h₂ : ∀ u ∈ J, ∀ v ∈ J, u ≤ v → ReflTransGen r u v) :
    ∀ u ∈ I ∪ J, ∀ v ∈ I ∪ J, u ≤ v → ReflTransGen r u v := by
  intro u hu v hv huv
  rcases lt_or_ge b u with hbu | hub
  · rcases hv with hvI | hvJ
    · exact h₁ u (hI.out hbI hvI ⟨hbu.le, huv⟩) v hvI huv
    · exact h₂ u (hJ.out hbJ hvJ ⟨hbu.le, huv⟩) v hvJ huv
  · rcases lt_or_ge v b with hvb | hbv
    · rcases hu with huI | huJ
      · exact h₁ u huI v (hI.out huI hbI ⟨huv, hvb.le⟩) huv
      · exact h₂ u huJ v (hJ.out huJ hbJ ⟨huv, hvb.le⟩) huv
    · have h1 : ReflTransGen r u b := by
        rcases hu with huI | huJ
        · exact h₁ u huI b hbI hub
        · exact h₂ u huJ b hbJ hub
      have h2 : ReflTransGen r b v := by
        rcases hv with hvI | hvJ
        · exact h₁ b hbI v hvI hbv
        · exact h₂ b hbJ v hvJ hbv
      exact h1.trans h2

end GluingGeneric

variable {X : Type v} [LinearOrder X] [TopologicalSpace X]

end Causal
