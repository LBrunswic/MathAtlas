import Causal.CausalIsoInvariance
import Causal.ChainsOrder
import Causal.GluingModels.Minimal
import Causal.GluingModels.ModelSingular
import Causal.GluingModels.NonMinimal
import Causal.InextensibleNestedBasics
import Causal.Remarks.Tarentin
import Causal.SchwCausalLemmas
import Causal.NoGluing.ChainsRational
import Causal.NoGluing.ChainsOfRelation
import Causal.NoGluing.ChainsDoubledLine
import Causal.NoGluing.ChainsInextensibleNested
import Causal.NoGluing.TarentinLines

/-!
# The restated chains are the old ones: the acceptance checks of step 2, part 2

Programme target `T-abs-gluing-retype-chains` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§ 4, step 2, *Acceptance*). No label of `ETT.tex` is certified by this file.

> *Acceptance:* a table old name → new name covers every declaration about the 28 objects, and each
> restated theorem says no less than the old one. Until step 3 an `example` proves
> `oldObject.toPrecausality = NoGluing.object`. (`lean-causal/docs/GLUING-DESIGN.md:165–167`)

* **The objects** — one `example … := rfl` for each of the eight, and one for each causality kept where
  the object glues (`connectedLinearCausality`, `allRelatedCausality`).
* **The bridges of the predicates of `Causal.ChainsCurves` and `Causal.ChainsOrder`** copied in
  `NoGluing.ChainsRational`, which cannot state them: these two modules import the Minkowski model.
* **The restated theorems say no less** — for each restated theorem whose type is not the old type up
  to the `Iff.rfl` bridges (`campaign/T-abs-gluing-retype-chains/check.lean` lists them, and checks the
  others by definitional equality), an `example` proves the **old** statement (`type_of%`) from the
  new one.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| none | the only public theorems are the bridges |

## SCOPE (disclosed)

* **This module is deleted at step 3**, with the old objects: it is the one module of this target which
  names them. **Its six public bridges are not to be lost with it**: they go beside the originals, in
  `Causal.ChainsCurves` and `Causal.ChainsOrder`, which can then import `NoGluing.ChainsRational`'s
  successor.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

universe u

/-! ### The objects -/

example (X : Type u) [LinearOrder X] [TopologicalSpace X] :
    (Causal.linearCausality X).toPrecausality = NoGluing.linearCausality X := rfl
example : Causal.totalLine.toPrecausality = NoGluing.totalLine := rfl
example : Causal.bowtie.toPrecausality = NoGluing.bowtie := rfl
example : Causal.fan.toPrecausality = NoGluing.fan := rfl
example : Causal.doubledLine.toPrecausality = NoGluing.doubledLine := rfl
example (X : Type u) [TopologicalSpace X] :
    (Causal.LineDevelopment.allRelated X).toPrecausality =
      NoGluing.LineDevelopment.allRelated X := rfl
example : Causal.sourceLine.toPrecausality = NoGluing.sourceLine := rfl
example : Causal.radialLine.toPrecausality = NoGluing.radialLine := rfl

example (X : Type u) [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    (h : ∀ a b : X, IsPreconnected (Icc a b)) :
    Causal.linearCausality X = NoGluing.connectedLinearCausality X h := rfl
example (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X] :
    Causal.LineDevelopment.allRelated X = NoGluing.LineDevelopment.allRelatedCausality X := rfl

/-! ### The bridges of the completeness and connectedness by curves, and of DEC-21's completeness -/

section Bridges

variable {M : Type u} [TopologicalSpace M] (C : Causality M)

theorem Causality.causallyConnectedCurves_iff_toPrecausality :
    C.CausallyConnectedCurves ↔ C.toPrecausality.CausallyConnectedCurves :=
  forall₂_congr fun _ _ => imp_congr Iff.rfl <| exists₂_congr fun I c =>
    and_congr (C.inextensible_iff_toPrecausality ⊤ I c) Iff.rfl

theorem Causality.isLUBOn_iff_toPrecausality (S A : Set M) (s : M) :
    C.IsLUBOn S A s ↔ C.toPrecausality.IsLUBOn S A s := Iff.rfl

theorem Causality.supCompleteIn_iff_toPrecausality (S : Set M) :
    C.SupCompleteIn S ↔ C.toPrecausality.SupCompleteIn S := Iff.rfl

theorem Causality.ambientDedekindComplete_iff_toPrecausality (S : Set M) :
    C.AmbientDedekindComplete S ↔ C.toPrecausality.AmbientDedekindComplete S := Iff.rfl

theorem Causality.causallyCompleteCurves_iff_toPrecausality :
    C.CausallyCompleteCurves ↔ C.toPrecausality.CausallyCompleteCurves :=
  forall₂_congr fun I c => imp_congr (C.inextensible_iff_toPrecausality ⊤ I c) Iff.rfl

theorem Causality.causallyCompleteOrder_iff_toPrecausality :
    C.CausallyCompleteOrder ↔ C.toPrecausality.CausallyCompleteOrder := Iff.rfl

end Bridges

/-! ### The chain maps -/

private theorem isCausalChainMap_iff_new {M : Type*} [TopologicalSpace M] (C : Causality M)
    {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X] (c : X → M) :
    C.IsCausalChainMap c ↔ NoGluing.Causality.IsCausalChainMap C c :=
  ⟨fun h => ⟨h.isEmbedding, ((Causal.linearCausality X).weakMorphism_iff_toPrecausality C c).1
      h.weakMorphism⟩,
    fun h => ⟨h.isEmbedding, ((Causal.linearCausality X).weakMorphism_iff_toPrecausality C c).2
      h.weakMorphism⟩⟩

example : type_of% @linearCausality_real := NoGluing.connectedLinearCausality_real

example : type_of% @WeakMorphism.le_of_Icc_subset := by
  intro M _ C X _ _ _ _ c hc V y z hyz hV
  exact NoGluing.WeakMorphism.le_of_Icc_subset
    (((Causal.linearCausality X).weakMorphism_iff_toPrecausality C c).1 hc) hyz hV

example : type_of% @Causality.IsCausalChainMap.isEmbedding := by
  intro M _ C X _ _ _ c h
  exact ((isCausalChainMap_iff_new C c).1 h).isEmbedding

example : type_of% @Causality.IsCausalChainMap.weakMorphism := by
  intro M _ C X _ _ _ c h
  exact ((Causal.linearCausality X).weakMorphism_iff_toPrecausality C c).2
    ((isCausalChainMap_iff_new C c).1 h).weakMorphism

example : type_of% @Causality.IsCausalChainMap.mk := by
  intro M _ C X _ _ _ c h₁ h₂
  exact (isCausalChainMap_iff_new C c).2
    ⟨h₁, ((Causal.linearCausality X).weakMorphism_iff_toPrecausality C c).1 h₂⟩

example : type_of% @Causality.IsCausalChainMap.isCausalChain_range := by
  intro M _ C X _ _ _ _ c h
  exact ((isCausalChainMap_iff_new C c).1 h).isCausalChain_range

example : type_of% @Causality.isCausalChainMap_of_isCausalChain := by
  intro M _ C X _ _ _ e he hS hrefl
  exact (isCausalChainMap_iff_new C e).2
    (NoGluing.Causality.isCausalChainMap_of_isCausalChain he hS hrefl)

example : type_of% @Causality.isCausalChainMap_real_iff := by
  intro M _ C c
  exact (isCausalChainMap_iff_new C c).trans NoGluing.Causality.isCausalChainMap_real_iff

example : type_of% @timelikeLine_isCausalChainMap_id :=
  (isCausalChainMap_iff_new timelikeLine id).2 NoGluing.timelikeLine_isCausalChainMap_id

example : type_of% @spacelikeLine_not_isCausalChainMap_id := fun h =>
  NoGluing.spacelikeLine_not_isCausalChainMap_id ((isCausalChainMap_iff_new spacelikeLine id).1 h)

/-- `Causal.ChainsCurves` proves this with the old chain maps; its statement does not name them, and
the new ones prove it. -/
example : type_of% @Causality.CausalCurveIn.isCausalChain_range := by
  intro M _ C c hc he
  exact (NoGluing.Causality.isCausalChainMap_real_iff.2
    ⟨he, fun a b => hc.curve a trivial b trivial⟩).isCausalChain_range

/-! ### The rationals -/

example : type_of% @rat_not_causallyConnectedCurves := fun h =>
  NoGluing.rat_not_causallyConnectedCurves
    ((Causal.linearCausality ℚ).causallyConnectedCurves_iff_toPrecausality.1 h)

example : type_of% @rat_causallyCompleteCurves :=
  (Causal.linearCausality ℚ).causallyCompleteCurves_iff_toPrecausality.2
    NoGluing.rat_causallyCompleteCurves

/-! ### The bare forms: a causality has an open chronology

At this level a `Causality` is a precausality with `OpenChronology`, so a statement refuted over the
second kind is refuted over the first. -/

example : type_of% @not_causallyCompact_imp_causallyComplete := fun h =>
  NoGluing.not_causallyCompact_imp_causallyComplete fun N _ _ _ P hP =>
    h N ⟨P, hP.le_of_lt, hP.isOpen_lt_right, hP.isOpen_lt_left⟩

example : type_of% @not_causallyComplete_imp_causallyCompact := fun h =>
  NoGluing.not_causallyComplete_imp_causallyCompact fun N _ _ _ P hP =>
    h N ⟨P, hP.le_of_lt, hP.isOpen_lt_right, hP.isOpen_lt_left⟩

example : type_of% @no_past_not_enough :=
  let ⟨P, hP, h⟩ := NoGluing.no_past_not_enough
  ⟨⟨P, hP.le_of_lt, hP.isOpen_lt_right, hP.isOpen_lt_left⟩, h⟩

example : type_of% @sourceLine_no_past := NoGluing.sourceLine_no_past.2

/-! ### The doubled line -/

example : type_of% @doubledLine_isTimeFunction_fst :=
  (Causal.doubledLine.isTimeFunction_iff_toPrecausality Prod.fst).2
    NoGluing.doubledLine_isTimeFunction_fst

example : type_of% @exists_isTimeFunction_not_isCausal :=
  let ⟨hP, _, hT, hC⟩ := NoGluing.doubledLine_separates_isTimeFunction
  ⟨⟨NoGluing.doubledLine, hP.le_of_lt, hP.isOpen_lt_right, hP.isOpen_lt_left⟩, Prod.fst,
    (Causality.isTimeFunction_iff_toPrecausality _ Prod.fst).2 hT, hC⟩

/-! ### The relation of any two points -/

example : type_of% @LineDevelopment.circle_line := fun P hP =>
  let ⟨_, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := @NoGluing.LineDevelopment.circle_line P hP
  ⟨h₁, h₂, h₃, ((Causal.LineDevelopment.allRelated _).inextensible_iff_toPrecausality _ _ _).2 h₄,
    h₅, h₆, h₇⟩

example : type_of% @timelikeLine_inextensibleNestedOn_allRelated :=
  (timelikeLine.inextensibleNestedOn_iff_toPrecausality _ ⊤).2
    NoGluing.timelikeLine_inextensibleNestedOn_allRelated

example : type_of% @timelikeLine_inextensibleNested_basics :=
  let ⟨h₁, h₂, h₃⟩ := NoGluing.timelikeLine_inextensibleNested_basics
  ⟨h₁, (timelikeLine.inextensibleNestedOn_iff_toPrecausality _ ⊤).2 h₂,
    (timelikeLine.dual.inextensibleNestedOn_iff_toPrecausality
      (Causal.LineDevelopment.allRelated ℝ).dual ⊤).2 h₃⟩

example : type_of% @allRelated_chronallySeparated_not_iff :=
  NoGluing.allRelated_chronallySeparated_not_iff.2

end Causal
