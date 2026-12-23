import Causal.LoopFanEveryScale
import Causal.LscSeparations
import Causal.MeetsCauchyAntisymmetrySharp
import Causal.Port.SFALocalE0
import Causal.NoGluing.Arcs
import Causal.NoGluing.GalileoCurveForm
import Causal.NoGluing.PuncturedPlane
import Causal.NoGluing.TopEnlargeE0
import Causal.NoGluing.TopEnlargeMassADEC25

/-!
# The restated constructions are the old ones: the acceptance checks of step 2, part 3

Programme target `T-abs-gluing-retype-constructions` (DEC-167, DEC-309;
`lean-causal/docs/GLUING-DESIGN.md`, § 4, step 2, *Acceptance*). No label of `ETT.tex` is certified by
this file; it declares `example`s only.

> *Acceptance:* a table old name → new name covers every declaration about the 28 objects, and each
> restated theorem says no less than the old one. Until step 3 an `example` proves
> `oldObject.toPrecausality = NoGluing.object`. (`lean-causal/docs/GLUING-DESIGN.md`)

* **The objects** — `topEnlarge`, `topTotal`, `arcCausality` of any arcs, `galileoOn`, `galileo`,
  `puncturedPlane`, each by `rfl`; the four causalities of continuous arcs, and Galileo's spacetime
  over a point, are the kept causalities, by `rfl`.
* **The restated theorems say no less** — an `example` proves the **old** statement (`type_of%`) from
  the new one, for each restated theorem whose type is not the old one up to the `Iff.rfl` bridges
  (`campaign/T-abs-gluing-retype-constructions/check.lean` lists them, and checks the others by
  definitional equality).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| none | the file has no theorem |

## SCOPE (disclosed)

* **This module is deleted at step 3**, with the old objects: it is the one module of this part which
  names them. It imports the modules where they live, models included.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation

universe u v

variable {M : Type u} [TopologicalSpace M]

/-! ### The objects -/

example (C : Causality M) : C.topEnlarge.toPrecausality = C.toPrecausality.topEnlarge := rfl

example (C : Causality M) : (SFATransfer.topTotal C).toPrecausality =
    NoGluing.SFATransfer.topTotal C.toPrecausality := rfl

example {ι : Type v} (γ : ι → ℝ → M) :
    (Causal.arcCausality γ).toPrecausality = NoGluing.arcPrecausality γ := rfl

example {ι : Type v} (γ : ι → ℝ → M) (hγ : ∀ i, Continuous (γ i)) :
    Causal.arcCausality γ = NoGluing.arcCausality γ hγ := rfl

example : forkCausality = NoGluing.arcCausality forkγ continuous_forkγ := rfl
example : loopFan = NoGluing.arcCausality loopγ continuous_loopγ := rfl
example : scaledFan = NoGluing.arcCausality scaledFanγ continuous_scaledFanγ := rfl
example : rayCircle = NoGluing.arcCausality rayCircleγ continuous_rayCircleγ := rfl

example (X : Type*) [TopologicalSpace X] [LocallyConnectedSpace (ℝ × X)] :
    (Causal.galileoOn X).toPrecausality = NoGluing.galileoOn X := rfl

example (n : ℕ) : (Causal.galileo n).toPrecausality = NoGluing.galileo n := rfl

example (X : Type*) [TopologicalSpace X] [LocallyConnectedSpace (ℝ × X)] [Subsingleton X] :
    Causal.galileoOn X = NoGluing.galileoPoint X := rfl

example : Causal.puncturedPlane.toPrecausality = NoGluing.puncturedPlane := rfl

/-! ### Galileo's spacetime

The restated theorems ask no local connectedness of `ℝ × X`: that is the open chronology's. -/

example : type_of% @Causal.galileoOn_lt := by intros; exact NoGluing.galileoOn_lt
example : type_of% @Causal.galileoOn_le := by intros; exact NoGluing.galileoOn_le
example : type_of% @Causal.galileoOn_le_fst := by
  intro X _ _ U p q h; exact NoGluing.galileoOn_le_fst (U := U) h
example : type_of% @Causal.galileoOn_isCausal := by intro X _ _; exact NoGluing.galileoOn_isCausal (X := X)
example : type_of% @Causal.galileoOn_diamond_top := by
  intro X _ _ p q _ h; exact NoGluing.galileoOn_diamond_top h
example : type_of% @Causal.galileoOn_slab_subset := by
  intro X _ _ p q _ V hV hp hq h; exact NoGluing.galileoOn_slab_subset (V := V) hV hp hq h
example : type_of% @Causal.galileoOn_not_convex_basis := by
  intro X _ _ _ _ _ p; exact NoGluing.galileoOn_not_convex_basis p
example : type_of% @Causal.galileoOn_not_stronglyCausal := by
  intro X _ _ _ _ _; exact NoGluing.galileoOn_not_stronglyCausal (X := X)
example : type_of% @Causal.galileoOn_stronglyCausal_of_subsingleton := by
  intro X _ _ _; exact NoGluing.galileoOn_stronglyCausal_of_subsingleton (X := X)
example : type_of% @Causal.GluingModels.galileoOn_not_minimal := by
  intro X _ _ f hf g hg hfg; exact NoGluing.GluingModels.galileoOn_not_minimal f hf g hg fun s _ => hfg s
example : type_of% @Causal.GluingModels.galileoOn_point_hereditary := by
  intro X _ _ _; exact NoGluing.GluingModels.galileoOn_point_hereditary (X := X)
example : type_of% @Causal.galileoCurve_ne_galileo := by
  intro n hn h; exact NoGluing.galileoCurve_ne_galileo hn (congrArg Causality.toPrecausality h)

/-! ### Arcs -/

example : type_of% @Causal.ArcCoherent.mem_diamond_on := by
  intro M _ ι γ U p q z hc hz; exact NoGluing.ArcCoherent.mem_diamond_on hc hz

/-! ### The punctured null plane -/

example : type_of% @Causal.hypothesis_a_needed := NoGluing.hypothesis_a_needed.2

/-! ### Every pair related in `M` -/

example : type_of% @Causal.Causality.topEnlarge_agree := by
  intro M _ C U hU x y; exact C.toPrecausality.topEnlarge_agree hU x y
example : type_of% @Causal.GluingModels.topEnlarge_not_absolutelyMinimal := by
  intro M _ _ C x y hne hxy; exact NoGluing.GluingModels.topEnlarge_not_absolutelyMinimal hne hxy
example : type_of% @Causal.SFATransfer.topTotal_le_iff := by
  intro M _ D U x y hU; exact NoGluing.SFATransfer.topTotal_le_iff (P := D.toPrecausality) hU
example : type_of% @Causal.SFATransfer.topTotal_lt_iff := by
  intro M _ D U x y hU; exact NoGluing.SFATransfer.topTotal_lt_iff (P := D.toPrecausality) hU
example : type_of% @Causal.SFATransfer.chartIso_topTotal := by
  intro M _ D Y _ DY e h hs
  exact NoGluing.SFATransfer.chartIso_topTotal (P := D.toPrecausality) (Q := DY.toPrecausality) h hs
example : type_of% @Causal.SFATransfer.topTotal_mem_Zminus := by
  intro M _ D p; exact NoGluing.SFATransfer.topTotal_mem_Zminus D.toPrecausality p
example : type_of% @Causal.GluingModels.topTotal_not_absolutelyMinimal := by
  intro M _ _ D x y hne hxy; exact NoGluing.GluingModels.topTotal_not_absolutelyMinimal hne hxy

example : type_of% @Causal.SFALocalE0.e0_topTotal_separates :=
  let ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := NoGluing.SFALocalE0.e0_topTotal_separates.2
  ⟨h₁, h₂, h₃, h₄, h₅⟩

/-- Today a precausality with an open chronology is the precausality of a causality, so the restated
non-uniqueness gives the old one; at step 3 the old one is false. -/
example : type_of% @Causal.GX_maximal_not_unique :=
  let ⟨h₁, h₂, C, P, hP, hne, hmin, hmin', _, _, hiso⟩ := NoGluing.GX_maximal_not_unique
  ⟨h₁, h₂, C, ⟨P, hP.le_of_lt, hP.isOpen_lt_right, hP.isOpen_lt_left⟩,
    fun h => hne (congrArg Causality.toPrecausality h), hmin, hmin', hiso⟩

example : type_of% @Causal.twoLines_dec25_not_unique :=
  let ⟨h₁, C, P, hP, hne, hC, hmin', _, _, hiso, hiso'⟩ := NoGluing.twoLines_dec25_not_unique
  ⟨h₁, C, ⟨P, hP.le_of_lt, hP.isOpen_lt_right, hP.isOpen_lt_left⟩,
    fun h => hne (congrArg Causality.toPrecausality h), hC, hmin', hiso, hiso'⟩

/-! ### After step 3: the theorems on the kept causalities read the restated ones by `rfl` -/

example : forkCausality.CausallyArcConnected :=
  NoGluing.arcCausality_causallyArcConnected continuous_forkγ
example : forkCausality.GloballyHyperbolic :=
  NoGluing.ArcCoherent.globallyHyperbolic forkγ_coherent continuous_forkγ

end Causal
