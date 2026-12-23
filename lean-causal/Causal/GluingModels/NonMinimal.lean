import Causal.GluingModels.Tools
import Causal.CBG.CausalConvex
import Causal.ChronalNeighbourBridge
import Causal.DeuxPushup
import Causal.Morphism
import Causal.LinesReachable
import Causal.MeasureRemarks
import Causal.Chains
import Causal.CausalIsoInvariance
import Causal.LineDevelopment
import Causal.Galileo
import Causal.CBG.SubExtensionAbstract
import Causal.GHWithoutTarentin

/-!
# Gluing inventory (DEC-167), ETT layer: the concrete objects that do not glue

**Moved** (T-abs-gluing-field; DEC-167, DEC-309). A causality glues, so the objects which do not
glue are precausalities, and what is proved of them is stated on precausalities. From this module,
under the same full names unless said: `GluingModels.gateLine_not_minimal`,
`GluingModels.gateLine_not_hereditary`, in `Causal.NoGluing.GateLine`;
`GluingModels.jumpLine_not_hereditary`, in `Causal.NoGluing.JumpLine`;
`GluingModels.globalLine_not_hereditary`, in `Causal.NoGluing.GlobalLine`;
`GluingModels.deuxPushup_not_hereditary`, in `Causal.NoGluing.DeuxPushup`;
`GluingModels.timelikeLineTop_not_hereditary`, in `Causal.NoGluing.TimelikeLineTop`;
`GluingModels.densCausality_not_minimal`, `GluingModels.bigCausality_not_minimal`,
`GluingModels.wideCausality_not_minimal`, `GluingModels.far2Causality_not_minimal`, in
`Causal.NoGluing.Dens`; `GluingModels.pointedLine_not_minimal`,
`GluingModels.pointedLine_not_hereditary`, `GluingModels.pointedLineMR_not_minimal`,
`GluingModels.pointedLineMR_not_hereditary`, in `Causal.NoGluing.PointedLine`;
`GluingModels.puncturedPlane_not_minimal`, `GluingModels.puncturedPlane_not_hereditary`, in
`Causal.NoGluing.PuncturedPlane`; `GluingModels.totalLine_not_minimal`,
`GluingModels.totalLine_not_hereditary`, `GluingModels.bowtie_not_minimal`,
`GluingModels.bowtie_not_hereditary`, `GluingModels.fan_not_minimal`,
`GluingModels.fan_not_hereditary`, in `Causal.NoGluing.ChainsOfRelation`;
`GluingModels.orderLine_not_minimal`, `GluingModels.orderLine_not_hereditary`, in
`Causal.NoGluing.OrderLine`; `GluingModels.allRelated_not_minimal`,
`GluingModels.allRelated_circle_not_minimal`, `GluingModels.allRelated_real_not_hereditary`, in
`Causal.NoGluing.ChainsAllRelated`; `GluingModels.arcPrecausality_jumpArc_not_minimal` (once
`GluingModels.arcCausality_jumpArc_not_minimal`), in `Causal.NoGluing.Arcs`;
`GluingModels.linearCausality_nat_not_minimal`, in `Causal.NoGluing.ChainsLinearGluing`;
`GluingModels.doubledLine_not_minimal`, `GluingModels.doubledLine_not_hereditary`, in
`Causal.NoGluing.ChainsDoubledLine`; `GluingModels.galileoOn_not_minimal`,
`GluingModels.galileo_not_minimal`, `GluingModels.galileo_not_hereditary`,
`GluingModels.galileoOn_real_not_minimal`, in `Causal.NoGluing.Galileo`. Where the text below calls
one of them a causality, read a precausality with an open chronology.

No paper label is certified by this file. Under DEC-167 every ETT causality is absolutely minimal
(`def:topological_space_causality_absolutely`, `ETT.tex:397`); the objects below were causalities of
the library before the gluing field (kb/0014). They are **not absolutely minimal on `M`**, hence not in
the hereditary form either (`not_forall_of_not_absolutelyMinimal`). Since
`T-abs-gluing-field` they are precausalities (DEC-309).

* Already refuted in the library, restated in both forms: `gateLine`, `jumpLine`, `globalLine`,
  `deuxPushup`, `timelikeLineTop`, `DensWitness.densCausality`, `DensWitness.bigCausality`.
* **Refuted here**:
  - `galileoOn X` whenever `X` retracts continuously onto `ℝ` (`ℝ` itself, every `ℝⁿ`, `n ≥ 1`):
    **Galileo's spacetime of `ex:causalities_lines` item 4 (`ETT.tex:273`) is not absolutely
    minimal**, so it is no causality under DEC-167 (`galileo_not_minimal`). The witness is an open
    set with a cup-shaped wall: `p ≪_U q` through a detour below the wall, while the cover
    `{t > 1/4, t < 1/2}` traps every chain from `p` in the cup.
  - `pointedLine`, `pointedLineMR` (`rem:K_neq_I`): only `0` has a future, and the cover
    `{t < 1, t > 0}` has no member containing `[0, 2]`.
  - `doubledLine` (ETT time functions, `Causal.CausalIsoInvariance`): the cover by the two
    sheets.
  - the `Precausality.ofRelation` objects `puncturedPlane` (`rem:K_plongement_hypotheses`),
    `totalLine`, and `orderLine`, `allRelated` (same shape): a non-local relation is not glued
    (`Tools.not_absolutelyMinimal_of_le_of_ne`).
  - the discrete ones `bowtie`, `fan`, `linearCausality ℕ` (`def:causal_chain`): on a discrete
    space an absolutely minimal `≤` is the diagonal (`AbsolutelyMinimalOn.eq_of_discrete`).
  - `DensWitness.wideCausality`, `DensWitness.far2Causality`: they contain the density
    causality's relation `0 ≤_{gapSet} 1`.
  - `arcPrecausality γ` for a discontinuous arc (`arcPrecausality_jumpArc_not_minimal`): it takes any
    `γ` and glues for continuous arcs, which `arcCausality` asks (`arcPrecausality_glues`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| second countable, Hausdorff | ✓ every refuted object lives on such a space (the bowtie and `ℕ` are discrete) |
| Galileo: `ℝ^{n+1}`, `n` unrestricted | ⚠ `n ≥ 1` (a continuous retraction `X → ℝ`); for `n = 0` it glues (`GluingModels.galileo_zero_hereditary`, module `Minimal`) |

## SCOPE (disclosed)

* What is left in this module are the jumping arc and the cup-shaped wall, which the restated theorems
  use.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace GluingModels

open Set TopologicalSpace Topology Relation

/-! ### Non-local relations: `ofRelation` and its shape -/

/-- The jumping arc `t ↦ 0` for `t < 1/2`, `t ↦ 1` after. -/
noncomputable def jumpArc : Unit → ℝ → ℝ := fun _ t => if t < 1 / 2 then 0 else 1

/-! ### Galileo's spacetime -/

section Galileo

variable {X : Type*} [TopologicalSpace X]

/-- The cup-shaped wall of the witness: the lid `{t = 1, |f x| ≤ 1}` and the two walls
`{|f x| = 1, 0 ≤ t ≤ 1}`. -/
def galileoCup (f : X → ℝ) : Set (ℝ × X) :=
  {q | q.1 = 1 ∧ |f q.2| ≤ 1} ∪ {q | |f q.2| = 1 ∧ 0 ≤ q.1 ∧ q.1 ≤ 1}

theorem isClosed_galileoCup {f : X → ℝ} (hf : Continuous f) : IsClosed (galileoCup f) := by
  have hφ : Continuous fun q : ℝ × X => |f q.2| := (hf.comp continuous_snd).abs
  refine IsClosed.union ?_ ?_
  · exact (isClosed_eq continuous_fst continuous_const).inter (isClosed_le hφ continuous_const)
  · exact (isClosed_eq hφ continuous_const).inter
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))

/-- A preconnected set inside `F` through a point of the component of `p` in `F` lies in it. -/
theorem mem_connectedComponentIn_of_preconnected {F T : Set (ℝ × X)} {p a b : ℝ × X}
    (hT : IsPreconnected T) (hTF : T ⊆ F) (ha : a ∈ T) (hb : b ∈ T)
    (hpa : a ∈ connectedComponentIn F p) : b ∈ connectedComponentIn F p := by
  rw [connectedComponentIn_eq hpa]
  exact hT.subset_connectedComponentIn ha hTF hb

/-- The open set outside the wall. -/
def galileoCupOpens {f : X → ℝ} (hf : Continuous f) : Opens (ℝ × X) :=
  ⟨(galileoCup f)ᶜ, (isClosed_galileoCup hf).isOpen_compl⟩

variable [LocallyConnectedSpace (ℝ × X)]

end Galileo

end GluingModels

end Causal
