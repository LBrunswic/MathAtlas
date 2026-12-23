import Causal.GluingModels.Tools
import Causal.GluingModels.Pushout
import Causal.SingularFlat
import Causal.SingularGeroch
import Causal.Port.E0Axioms
import Causal.Port.ModelRowsE0
import Causal.Port.SFALocalE0
import Causal.Port.SFALocal
import Causal.Port.CupCapBTZCounterexample
import Causal.Remarks.MassiveManifold
import Causal.Remarks.MassADEC25
import Causal.Remarks.Tarentin
import Causal.MaximalAEAtlasIso
import Causal.CBG.Geometry
import Causal.CBG.FromModel
import Causal.LemmaKObstruction

/-!
# Gluing inventory (DEC-167), model layer: E₀, the singular flat spacetimes, the Remarks and Port

**Moved** (T-abs-gluing-field; DEC-167, DEC-309). A causality glues, so the objects which do not
glue are precausalities, and what is proved of them is stated on precausalities. From this module,
under the same full names unless said: `GluingModels.sourceLine_not_minimal`,
`GluingModels.sourceLine_not_hereditary`, `GluingModels.radialLine_not_minimal`,
`GluingModels.radialLine_not_hereditary`, in `Causal.NoGluing.TarentinLines`. Where the text below
calls one of them a causality, read a precausality with an open chronology.

No paper label is certified by this file. The model objects of the inventory of
`T-abs-gluing-models` beyond the static ones (`GluingModels.ModelStatic`):

* **glue hereditarily** (hence on `M`):
  - every `SingularFlatAxioms` causality (its field `causallyArcConnected`, `cor:massA_cac`), so
    every `SingularFlatSpacetime`;
  - the natural causality of `E₀ ∖ {w}` (`CupCapBTZCounterexample.natCausality`, the witness
    against `lem:cup_cap_BTZ` as printed), from `SFALocalE0.causallyArcConnected`;
  - `massiveOf κ` and every model of the family `massAModelCausality o` (`E₀` at `none`, `E_κ`
    at `some κ`);
  - the branching line (`CBG.branchingCausality`, non-Hausdorff), the gluing of two timelike
    lines (`CBG.branchingPrecausality_glues`);
  - `withoutChronology C` whenever `C` glues hereditarily.
* **do not glue** (not absolutely minimal on `M`): the `ofRelation` witnesses of
  `Causal.Remarks.Tarentin`, `sourceLine` and `radialLine` (their own docstrings say "not local").
* cited, not restated: `E0.absolutelyMinimalOn` (every open), `e0_absolutelyMinimal`,
  `AESupportCounterexample.absolutelyMinimalOn_segCausality`, `CBG.PreGeometry.absolutelyMinimalOn`
  (a field: every causality of a CBG geometry glues hereditarily),
  `CBG.chartedCausality_absolutelyMinimalOn`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| second countable, Hausdorff | ⚠ weakened: not used |

## SCOPE (disclosed)

* Since the gluing field (DEC-308) the theorems of this file on a causality are instances of
  `Causality.absolutelyMinimalOn`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace GluingModels

open Set TopologicalSpace Topology Relation

/-! ### Singular flat spacetimes -/

/-- **Every causality with the singular-flat axioms glues hereditarily** (its field
`causallyArcConnected`). -/
theorem singularFlatAxioms_hereditary {M : Type*} [TopologicalSpace M] {C : Causality M}
    {sing : ℝ → Set M} (h : C.SingularFlatAxioms sing) : ∀ W : Opens M, C.AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected h.causallyArcConnected

theorem singularFlatSpacetime_hereditary {M : Type*} [TopologicalSpace M] {C : Causality M}
    {sing : ℝ → Set M} (h : C.SingularFlatSpacetime sing) :
    ∀ W : Opens M, C.AbsolutelyMinimalOn W :=
  singularFlatAxioms_hereditary h.toSingularFlatAxioms

section Puncture

attribute [local instance] E0GX.singularGX

/-- **The natural causality of `E₀ ∖ {w}` glues hereditarily** (`SFALocalE0.causallyArcConnected`). -/
theorem natCausality_hereditary :
    ∀ W : Opens CupCapBTZCounterexample.puncture,
      CupCapBTZCounterexample.natCausality.AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected (SFALocalE0.causallyArcConnected
    CupCapBTZCounterexample.e0Covered CupCapBTZCounterexample.isE0Natural_natCausality)

theorem natCausality_minimal : CupCapBTZCounterexample.natCausality.AbsolutelyMinimal :=
  absolutelyMinimal_of_forall natCausality_hereditary

end Puncture

/-! ### `E≥0`-manifolds -/

section EManifold

variable {M : Type*} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {C : Causality M}

/-- **On an `E≥0`-manifold, the causality of a DEC-25 iso-charts cover glues hereditarily as soon as
it glues on `M`** (`SFALocal.causallyArcConnected`, `cor:massA_cac`): for these objects the two
forms of gluing coincide. -/
theorem eManifold_hereditary_of_minimal (hmin : C.AbsolutelyMinimal)
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    ∀ W : Opens M, C.AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected (SFALocal.causallyArcConnected hmin hC)

/-- The natural causality of an `E₀`-manifold glues hereditarily. -/
theorem e0Manifold_hereditary (hcov : SFALocalE0.E0Covered M) (hC : SFALocalE0.IsE0Natural C) :
    ∀ W : Opens M, C.AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected (SFALocalE0.causallyArcConnected hcov hC)

end EManifold

/-- `massiveOf κ` glues hereditarily. -/
theorem massiveOf_hereditary (κ : {κ : ℝ // 0 < κ}) :
    ∀ W : Opens (Massive κ.1), (massiveOf κ).AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected (@massive_causallyArcConnected κ.1 ⟨κ.2⟩)

/-- Every model of the `E≥0` family glues hereditarily (`massAModel_facts`). -/
theorem massAModelCausality_hereditary (o : Option {κ : ℝ // 0 < κ}) :
    ∀ W : Opens (MassAModel o), (massAModelCausality o).AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected (massAModel_facts o).1

/-! ### The branching line -/

/-- **The branching line glues hereditarily**: the gluing of two timelike lines along
`]-∞, 0[`, though it is not Hausdorff. -/
theorem branchingCausality_hereditary :
    ∀ W : Opens CBG.BranchingLine, CBG.branchingCausality.AbsolutelyMinimalOn W :=
  CBG.branchingPrecausality_glues

theorem branchingCausality_minimal : CBG.branchingCausality.AbsolutelyMinimal :=
  absolutelyMinimal_of_forall branchingCausality_hereditary

/-! ### Without chronology -/

/-- `C` without chronology glues on `W` when `C` does: the causal half is that of `C`, the
chronological half is empty. -/
theorem withoutChronology_absolutelyMinimalOn {M : Type*} [TopologicalSpace M] {C : Causality M}
    {W : Opens M} (h : C.AbsolutelyMinimalOn W) : C.withoutChronology.AbsolutelyMinimalOn W :=
  Precausality.withoutChronology_absolutelyMinimalOn h

theorem withoutChronology_hereditary {M : Type*} [TopologicalSpace M] {C : Causality M}
    (h : ∀ W : Opens M, C.AbsolutelyMinimalOn W) :
    ∀ W : Opens M, C.withoutChronology.AbsolutelyMinimalOn W := fun W =>
  withoutChronology_absolutelyMinimalOn (h W)

end GluingModels

end Causal
