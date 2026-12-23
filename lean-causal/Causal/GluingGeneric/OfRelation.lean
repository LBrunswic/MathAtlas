import Causal.GluingGeneric.Basic
import Causal.Chains
import Causal.SubExtension

/-!
# Gluing in its hereditary form, generic constructions (4): causalities from one global relation

**Moved** (T-abs-gluing-field; DEC-167, DEC-309). A causality glues, so the objects which do not
glue are precausalities, and what is proved of them is stated on precausalities. From this module,
under the same full names unless said: `Precausality.ofRelation_absolutelyMinimalOn_of_eq` (once
`Causality.ofRelation_absolutelyMinimalOn_of_eq`),
`Precausality.ofRelation_absolutelyMinimalOn_all_iff` (once
`Causality.ofRelation_absolutelyMinimalOn_all_iff`), `Precausality.ofRelation_absolutelyMinimal_iff`
(once `Causality.ofRelation_absolutelyMinimal_iff`), in `Causal.NoGluing.Basic`;
`totalLine_not_absolutelyMinimal`, `fan_not_absolutelyMinimal`, `bowtie_not_absolutelyMinimal`, in
`Causal.NoGluing.ChainsOfRelation`; `puncturedPlane_not_absolutelyMinimal`, in
`Causal.NoGluing.PuncturedPlane`. Where the text below calls one of them a causality, read a
precausality with an open chronology.

No label of `ETT.tex` is marked by this file (target `T-abs-gluing-generic`, DEC-167 step 1a).
Cited, unmarked: `defi:causalite` — `ETT.tex:237`.

> Equivalently, a causality is a pair $(\leq,\tll )=(\leq_{\U},\ll_\U)_{\U\subset M}$ of families
> of preorder relations on $M$ […] (`ETT.tex:245`)

`Precausality.ofRelation R S` (`Causal.NoGluing.Basic`) restricts one global preorder `R` and one
global transitive relation `S` to every open set. It is a precausality (kb/0014); the theorems that
say exactly when it glues are in the same module.

## What is proved (no `sorry` in this file)

* `Precausality.ofRelation_absolutelyMinimalOn_of_eq`: if `R` and `S` are contained in the diagonal,
  `ofRelation R S` is hereditarily minimal (no hypothesis on `M`).
* **Hereditary form** (`ofRelation_absolutelyMinimalOn_all_iff`, `M` Hausdorff): `ofRelation R S`
  is hereditarily minimal **iff** `R` and `S` are contained in the diagonal.
* **M-only form** (`ofRelation_absolutelyMinimal_iff`, `M` a `T₂.₅` space, e.g. metrizable): the
  same characterization. Both come from the jump lemma of `Causal.GluingTools`
  (`Precausality.AbsolutelyMinimalOn.mem_of_le_sup`).
* The library's `ofRelation` sites, as corollaries (they may duplicate the concrete inventory of
  `T-abs-gluing-models`): **not** absolutely minimal: `totalLine`
  (`totalLine_not_absolutelyMinimal`), `fan`, `bowtie`, `puncturedPlane`
  (`puncturedPlane_not_absolutelyMinimal`, the punctured null plane of `Causal.LinesReachable`).
  Of the same shape but built on their own precausalities, `diagonalCausality` and `pointSpace` are
  hereditarily minimal (`diagonalCausality_absolutelyMinimalOn_all`,
  `pointSpace_absolutelyMinimalOn_all`).

## Hypothesis checklist

| the construction | here |
|---|---|
| `ofRelation`: a global preorder `R`, a global transitive `S ⊆ R` with open sections | ✓ carried |
| separation | `T2Space M` for the hereditary characterization, `T25Space M` for the M-only one; neither for the sufficient condition |

## SCOPE (disclosed)

* On a non-Hausdorff space `ofRelation` may glue with a non-diagonal `R` (e.g. any precausality
  on Sierpiński space is hereditarily minimal, `Precausality.absolutelyMinimalOn_prop` of
  `Causal.GluingGeneric.Pullback`); the characterization is stated where the separation it
  uses holds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation

universe u

variable {M : Type u} [TopologicalSpace M]

/-! ### The library's `ofRelation` sites -/

theorem diagonalCausality_absolutelyMinimalOn_all (M : Type u) [TopologicalSpace M]
    [DiscreteTopology M] (W : Opens M) : (diagonalCausality M).AbsolutelyMinimalOn W :=
  diagonalPrecausality_glues M W

theorem pointSpace_absolutelyMinimalOn_all (W : Opens Unit) :
    pointSpace.AbsolutelyMinimalOn W :=
  pointSpacePre_glues W

end Causal
