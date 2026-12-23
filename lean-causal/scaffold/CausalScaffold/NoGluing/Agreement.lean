import Causal.CausalIsoInvariance
import Causal.ChronalNeighbourConjoined
import Causal.FutureOneConnectedVacuous
import Causal.GateLineLocal
import Causal.GluingCausality
import Causal.GluingGeneric.OfRelation
import Causal.GluingModels.NonMinimal
import Causal.PushUpNotOpen
import Causal.StrongCausalityLiftsCurves
import Causal.NoGluing.DeuxPushup
import Causal.NoGluing.GateLine
import Causal.NoGluing.GlobalLine
import Causal.NoGluing.JumpLine
import Causal.NoGluing.OrderLine
import Causal.NoGluing.PointedLine
import Causal.NoGluing.TimelikeLineTop
import Causal.NoGluing.TransparentLine

/-!
# The restated lines are the old ones: the acceptance checks of step 2, part 1

Programme target `T-abs-gluing-retype` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§ 4, step 2, *Acceptance*). No label of `ETT.tex` is certified by this file; it declares two
private lemmas and `example`s only.

> *Acceptance:* a table old name → new name covers every declaration about the 28 objects, and each
> restated theorem says no less than the old one. Until step 3 an `example` proves
> `oldObject.toPrecausality = NoGluing.object`. (`lean-causal/docs/GLUING-DESIGN.md:165–167`)

* **The objects** — one `example … := rfl` for each of the nine, and one for `ofRelation`.
* **The restated theorems say no less** — for each restated theorem whose type is not the old type up
  to the `Iff.rfl` bridges (`campaign/T-abs-gluing-retype/check.lean` lists them, and checks the
  others by definitional equality), an `example` proves the **old** statement (`type_of%`) from the
  new one, through the bridges of the structures.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| none | the file has no public theorem |

## SCOPE (disclosed)

* **This module is deleted at step 3**, with the old objects: it is the one module of `NoGluing`
  which names them. Until then it imports the modules where they live.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

/-! ### The objects -/

example : Causal.gateLine.toPrecausality = NoGluing.gateLine := rfl
example : Causal.jumpLine.toPrecausality = NoGluing.jumpLine := rfl
example : Causal.globalLine.toPrecausality = NoGluing.globalLine := rfl
example : Causal.pointedLine.toPrecausality = NoGluing.pointedLine := rfl
example : Causal.pointedLineMR.toPrecausality = NoGluing.pointedLineMR := rfl
example : Causal.transparentLine.toPrecausality = NoGluing.transparentLine := rfl
example : Causal.orderLine.toPrecausality = NoGluing.orderLine := rfl
example : Causal.timelikeLineTop.toPrecausality = NoGluing.timelikeLineTop := rfl
example : Causal.deuxPushup.toPrecausality = NoGluing.deuxPushup := rfl

example {M : Type*} [TopologicalSpace M] (R S : M → M → Prop) (h₁ : ∀ x, R x x)
    (h₂ : ∀ x y z, R x y → R y z → R x z) (h₃ : ∀ x y z, S x y → S y z → S x z)
    (h₄ : ∀ x y, S x y → R x y) (h₅ : ∀ x, IsOpen {y | S x y}) (h₆ : ∀ y, IsOpen {x | S x y}) :
    (Causality.ofRelation R S h₁ h₂ h₃ h₄ h₅ h₆).toPrecausality =
      Precausality.ofRelation R S h₁ h₂ h₃ := rfl

/-- Today a precausality with an open chronology is the precausality of a causality; at step 3 the
right-hand side also asks that it glue. -/
example {M : Type*} [TopologicalSpace M] (P : Precausality M) :
    P.OpenChronology ↔ ∃ C : Causality M, C.toPrecausality = P :=
  ⟨fun h => ⟨⟨P, h.le_of_lt, h.isOpen_lt_right, h.isOpen_lt_left⟩, rfl⟩,
    fun ⟨C, hC⟩ => hC ▸ C.openChronology⟩

/-! ### Time functions read by the order -/

private theorem isTimeFunctionOrder_iff_new {M : Type*} [TopologicalSpace M] (C : Causality M)
    (T : M → ℝ) : C.IsTimeFunctionOrder T ↔ NoGluing.Causality.IsTimeFunctionOrder C T :=
  C.strongMorphism_iff_toPrecausality Causal.orderLine T

example : type_of% @Causality.isTimeFunctionOrder_iff := fun {_ _ C T} =>
  (isTimeFunctionOrder_iff_new C T).trans NoGluing.Causality.isTimeFunctionOrder_iff

example : type_of% @Causality.IsTimeFunction.isTimeFunctionOrder := fun {_ _ C T} h =>
  (isTimeFunctionOrder_iff_new C T).2 (NoGluing.Causality.IsTimeFunction.isTimeFunctionOrder h)

example : type_of% @Causality.isTimeFunction_iff_order := fun {_ _ C T} h =>
  (NoGluing.Causality.isTimeFunction_iff_order h).trans (isTimeFunctionOrder_iff_new C T).symm

example : type_of% @IsCausalIso.isTimeFunctionOrder_comp_iff := by
  intro M N _ _ C D e h T
  exact (isTimeFunctionOrder_iff_new C _).trans
    ((NoGluing.IsCausalIso.isTimeFunctionOrder_comp_iff h).trans
      (isTimeFunctionOrder_iff_new D T).symm)

example : type_of% @orderLine_id_not_isTimeFunction :=
  ⟨(isTimeFunctionOrder_iff_new Causal.orderLine id).2 NoGluing.orderLine_id_not_isTimeFunction.1,
    fun h => NoGluing.orderLine_id_not_isTimeFunction.2
      ((Causal.orderLine.isTimeFunction_iff_toPrecausality id).1 h)⟩

/-! ### The gated line -/

example : type_of% @gateLine_curvesExtend :=
  Causal.gateLine.curvesExtend_iff_toPrecausality.2 NoGluing.gateLine_curvesExtend

example : type_of% @gateLine_curve_cases := fun {W I c} h =>
  NoGluing.gateLine_curve_cases ((Causal.gateLine.causalCurveIn_iff_toPrecausality W I c).1 h)

example : type_of% @gateLine_isEMorphism_inl_comp := fun {g} h₁ h₂ h₃ =>
  (timelikeLine.isEMorphism_iff_toPrecausality Causal.gateLine (Sum.inl ∘ g)).2
    (NoGluing.gateLine_isEMorphism_inl_comp h₁ h₂ h₃)

example : type_of% @gateLine_isCauchySurfaceOn_lineOpens := fun {_} h₁ h₂ h₃ {_} hs =>
  (Causal.gateLine.isCauchySurfaceOn_iff_toPrecausality _ _).2
    (NoGluing.gateLine_isCauchySurfaceOn_lineOpens h₁ h₂ h₃ hs)

example : type_of% @gateLine_isCauchySurfaceOn_of_line := fun {_ _} hL {_} h =>
  (Causal.gateLine.isCauchySurfaceOn_iff_toPrecausality _ _).2
    (NoGluing.gateLine_isCauchySurfaceOn_of_line hL
      ((Causal.gateLine.isCauchySurfaceOn_iff_toPrecausality _ _).1 h))

example : type_of% @gateLine_cauchyInclusion_not_causallyConvex :=
  let ⟨_, h₁, h₂, h₃, h₄, h₅, h₆⟩ := NoGluing.gateLine_cauchyInclusion_not_causallyConvex
  ⟨h₁, Causal.gateLine.curvesExtend_iff_toPrecausality.2 h₂,
    (Causal.gateLine.isCauchyInclusion_iff_toPrecausality _ _).2 h₃, h₄, h₅, h₆⟩

example : type_of% @gateLine_separates_causallyOpen :=
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := NoGluing.gateLine_separates_causallyOpen.2
  ⟨h₁, h₂, h₃, h₄, h₅, h₆, Causal.gateLine.curvesExtend_iff_toPrecausality.2 h₇, h₈, h₉, h₁₀⟩

example : type_of% @gateLine_separates_pushUp :=
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := NoGluing.gateLine_separates_pushUp.2
  ⟨h₁, h₂, h₃, h₄, h₅, Causal.gateLine.curvesExtend_iff_toPrecausality.2 h₆, h₇, h₈, h₉, h₁₀⟩

/-! ### The jump line -/

example : type_of% @jumpLine_separates_futureOneConnected :=
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ :=
    NoGluing.jumpLine_separates_futureOneConnected.2
  ⟨Causal.jumpLine.futureOneConnected_iff_toPrecausality.2 h₁,
    fun W => (Causal.jumpLine.futureOneConnectedOn_iff_toPrecausality W).2 (h₂ W), h₃, h₄, h₅, h₆,
    h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, Causal.jumpLine.curvesExtend_iff_toPrecausality.2 h₁₃, h₁₄⟩

/-! ### The bare forms: a causality has an open chronology

At this level a `Causality` is a precausality with `OpenChronology`, so a statement refuted over the
second kind is refuted over the first. -/

private theorem forall_precausality {M : Type*} [TopologicalSpace M] {p : Precausality M → Prop}
    (h : ∀ C : Causality M, p C.toPrecausality) (P : Precausality M) (hP : P.OpenChronology) :
    p P := h ⟨P, hP.le_of_lt, hP.isOpen_lt_right, hP.isOpen_lt_left⟩

example : type_of% @not_causallyOpenFuture_of_pushUp_of_locallyCausallyOpen_bare := fun h =>
  NoGluing.not_causallyOpenFuture_of_pushUp_of_locallyCausallyOpen_bare fun P hP =>
    forall_precausality (p := fun P => P.PushUp → P.LocallyCausallyOpen → P.CausallyOpenFuture)
      h P hP

example : type_of% @not_causallyOpenFuture_of_locallyCausallyOpenFuture_bare := fun h =>
  NoGluing.not_causallyOpenFuture_of_locallyCausallyOpenFuture_bare fun P hP =>
    forall_precausality (p := fun P => P.LocallyCausallyOpenFuture → P.CausallyOpenFuture) h P hP

example : type_of% @not_causallyOpen_of_locallyCausallyOpen_bare := fun h =>
  NoGluing.not_causallyOpen_of_locallyCausallyOpen_bare fun P hP =>
    forall_precausality (p := fun P => P.LocallyCausallyOpen → P.CausallyOpen) h P hP

example : type_of% @not_chronalNeighbours_of_t1_bare := fun h =>
  NoGluing.not_chronalNeighbours_of_t1_bare fun X _ _ P hP =>
    forall_precausality (p := fun P => P.NonemptyChronalCones → P.ChronalNeighbours) (h X) P hP

example : type_of% @not_absolutelyMinimal_of_hasChronalNeighbourEverywhere_bare := fun h =>
  NoGluing.not_absolutelyMinimal_of_hasChronalNeighbourEverywhere_bare fun X _ _ _ P hP =>
    forall_precausality (p := fun P => P.HasChronalNeighbourEverywhere → P.Tarentin → P.PushUp →
      P.CausallyOpen → P.IsCausal → P.AbsolutelyMinimal) (h X) P hP

example : type_of% @not_leNested_of_curveNested_bare := fun h =>
  NoGluing.not_leNested_of_curveNested_bare fun P C' hP =>
    forall_precausality (p := fun P => P.CurveNestedOn C'.toPrecausality ⊤ →
      P.LeNested C'.toPrecausality) (fun C => h C C') P hP

example : type_of% @not_leNested_of_curveNested_wider_bare := fun h =>
  NoGluing.not_leNested_of_curveNested_wider_bare fun P C' hP =>
    forall_precausality (p := fun P => C'.CausallyArcConnected →
      P.CurveNestedOn C'.toPrecausality ⊤ → P.LeNested C'.toPrecausality) (fun C => h C C') P hP

example : type_of% @deux_pushup_neither :=
  ⟨NoGluing.not_causallyPlain_of_pushUp_bare, fun h =>
    NoGluing.deux_pushup_neither.2 fun P hP =>
      forall_precausality (p := fun P => P.CausallyPlain → P.PushUp) h P hP⟩

example : type_of% @not_alexandrovTopology_eq_lift_of_weakMorphism := fun h =>
  NoGluing.not_alexandrovTopology_eq_lift_of_weakMorphism
    fun N M X τc _ _ _ P CM CX p D hτ hP hp hD =>
      h N M X τc ⟨P, hP.le_of_lt, hP.isOpen_lt_right, hP.isOpen_lt_left⟩ CM CX p D hτ
        ((Causality.weakMorphism_iff_toPrecausality _ CM p).2 hp)
        ((Causality.weakMorphism_iff_toPrecausality _ CX D).2 hD)

/-! ### The pointed lines -/

example : type_of% @pointedLine_curveNestedOn := fun C' W =>
  NoGluing.pointedLine_curveNestedOn C'.toPrecausality W

example : type_of% @pointedLineMR_not_admissible := fun μ h =>
  NoGluing.pointedLineMR_not_admissible μ
    ⟨(Causal.pointedLineMR.admissiblePast_iff_toPrecausality μ).1 h.1,
      (Causal.pointedLineMR.admissibleFuture_iff_toPrecausality μ).1 h.2⟩

/-! ### The timelike line related at will in `ℝ` -/

example : type_of% @localIsomorphism_not_unique :=
  ⟨NoGluing.timelikeLine_localIsomorphism_id, NoGluing.localIsomorphism_not_unique.2.1,
    fun h => NoGluing.localIsomorphism_not_unique.2.2 (congrArg Causality.toPrecausality h)⟩

example : type_of% @GX_not_unique_without_minimality :=
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := NoGluing.GX_not_unique_without_minimality.2
  ⟨h₁, h₂, h₃, fun e he => ⟨h₄ e he, h₅ e he⟩,
    fun h => h₆ (congrArg Causality.toPrecausality h), h₇⟩

example : type_of% @weakMorphism_timelikeLineTop_id :=
  (Causal.timelikeLineTop.weakMorphism_iff_toPrecausality timelikeLine id).2
    NoGluing.weakMorphism_timelikeLineTop_id

example : type_of% @timelikeLineTop_separates_lift :=
  let ⟨h₁, h₂⟩ := NoGluing.timelikeLineTop_separates_lift.2
  ⟨(Causal.timelikeLineTop.weakMorphism_iff_toPrecausality timelikeLine id).2 h₁, h₂⟩

/-! ### Plainness without push-up, the transparent point, and `ofRelation` -/

example : type_of% @deux_pushup :=
  ⟨NoGluing.deux_pushup_lightlikeLine.2, NoGluing.deux_pushup.2.1, NoGluing.deux_pushup.2.2.1,
    NoGluing.deux_pushup.2.2.2.1⟩

example : type_of% @not_exists_gluedCausality_transparentLine := fun ⟨C, hC⟩ =>
  NoGluing.not_exists_gluedCausality_transparentLine
    ⟨C, congrArg Causality.toPrecausality hC⟩

example : type_of% @Causality.ofRelation_causallyPlain := by
  intro M _ R S h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact Precausality.ofRelation_causallyPlain h₁ h₂ h₃ h₇ h₈

example : type_of% @GluingModels.ofRelation_not_absolutelyMinimal := by
  intro M _ _ R S h₁ h₂ h₃ h₄ h₅ h₆ x y hne hR
  exact NoGluing.GluingModels.ofRelation_not_absolutelyMinimal (hrefl := h₁) (htrans := h₂)
    (hStrans := h₃) hne hR

example : type_of% @Causality.ofRelation_absolutelyMinimalOn_of_eq := by
  intro M _ R S h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact Precausality.ofRelation_absolutelyMinimalOn_of_eq h₁ h₂ h₃ h₇ h₈

example : type_of% @Causality.ofRelation_absolutelyMinimalOn_all_iff := by
  intro M _ R S h₁ h₂ h₃ h₄ h₅ h₆ _
  exact Precausality.ofRelation_absolutelyMinimalOn_all_iff h₁ h₂ h₃

example : type_of% @Causality.ofRelation_absolutelyMinimal_iff := by
  intro M _ R S h₁ h₂ h₃ h₄ h₅ h₆ _
  exact Precausality.ofRelation_absolutelyMinimal_iff h₁ h₂ h₃

/-! ### The separations which only gained `OpenChronology` as first conjunct -/

example : type_of% @globalLine_separates := NoGluing.globalLine_separates.2
example : type_of% @globalLine_separates_Z := NoGluing.globalLine_separates_Z.2
example : type_of% @globalLine_separates_tarentin := NoGluing.globalLine_separates_tarentin.2
example : type_of% @globalLine_separates_hasChronalNeighbour := NoGluing.globalLine_separates_hasChronalNeighbour.2
example : type_of% @jumpLine_separates_causallyOpenFuture := NoGluing.jumpLine_separates_causallyOpenFuture.2
example : type_of% @pointedLine_separates_curveNested := NoGluing.pointedLine_separates_curveNested.2
example : type_of% @orderLine_strongCausalityLift_of_le_realised := NoGluing.orderLine_strongCausalityLift_of_le_realised.2
example : type_of% @point_transparent := NoGluing.point_transparent.2

end Causal
