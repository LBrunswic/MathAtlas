import Causal.Model.UnionTimelikeLineTop
import Causal.NoGluing.ChronalNeighboursOn
import Causal.NoGluing.SierpinskiPullback
import Causal.PuncturedChronologyClaims
import Causal.PuncturedPlaneCurve

/-! Checks of T-abs-gluing-witnesses; not part of the library. Run with `lake env lean` from `lean-causal`. -/

open Lean Causal TopologicalSpace

/-! The restated objects are the old ones, and the restated theorems say no less. -/
example : Causal.timelikeLineTop.toPrecausality = NoGluing.timelikeLineTop := rfl
example : (sierpinskiCausality.pullback continuous_sierpinskiMap).toPrecausality =
    sierpinskiCausality.toPrecausality.pullback sierpinskiMap := rfl
example : type_of% @Causal.timelikeLineTop_le_iff := @NoGluing.timelikeLineTop_le_iff
example : type_of% @Causal.sierpinski_pullback_not_absolutelyMinimal :=
  NoGluing.sierpinski_pullback_not_absolutelyMinimal.2.2
example : type_of% @Causal.timelikeLineTop_union_counterexample := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8⟩ := NoGluing.timelikeLineTop_union_counterexample
  exact ⟨h1, h2, h3, h4, fun b => (Causality.isCauchySurfaceOn_iff_toPrecausality _ _ _).2 (h5 b),
    fun b b' => (Causality.isCauchySurfaceOn_iff_toPrecausality _ _ _).2 (h6 b b'), h7, h8⟩

/-! The new witnesses have the conjuncts of the old statements. -/
/-- `Causal.hypothesis_a_needed`, for any causality on the punctured plane. -/
def AClaim (C : Causality PuncturedPlane) : Prop :=
  C.IsCausal ∧ (∀ x, C.Jplus ⊤ {x} ⊆ closure (C.Kplus ⊤ {x})) ∧
    (∀ x, C.Jminus ⊤ {x} ⊆ closure (C.Kminus ⊤ {x})) ∧
    PuncturedPlane.xm ∈ closure (C.Jminus ⊤ {PuncturedPlane.xp}) ∧
    PuncturedPlane.xm ∉ C.Jminus ⊤ {PuncturedPlane.xp} ∧ ¬ IsClosed (C.Jminus ⊤ {PuncturedPlane.xp}) ∧
    C.Kminus ⊤ {PuncturedPlane.xm} ⊆ C.Kminus ⊤ {PuncturedPlane.xp} ∧
    C.Kplus ⊤ {PuncturedPlane.xp} ⊆ C.Kplus ⊤ {PuncturedPlane.xm} ∧
    ¬ C.le ⊤ PuncturedPlane.xm PuncturedPlane.xp
example : AClaim Causal.puncturedPlane := Causal.hypothesis_a_needed
example : puncturedPlaneCurve.Glues ∧ AClaim puncturedPlaneCurve :=
  puncturedPlaneCurve_hypothesis_a_needed
example : T2Space PuncturedPlane := inferInstance
example : SecondCountableTopology PuncturedPlane := inferInstance

/-! Axioms. -/
#print axioms CurveOn.curveOn_joined
#print axioms Precausality.byCurves_glues
#print axioms Precausality.byCurves_causallyArcConnected
#print axioms curveOn_restrict_iff
#print axioms puncturedPlaneCurvePre_glues
#print axioms puncturedPlaneCurve
#print axioms puncturedPlaneCurve_glues
#print axioms puncturedPlaneCurve_causallyArcConnected
#print axioms puncturedPlaneCurve_le_iff
#print axioms puncturedPlaneCurve_lt_iff
#print axioms puncturedPlaneCurve_le_top_iff
#print axioms puncturedPlaneCurve_lt_top_iff
#print axioms puncturedPlaneCurve_hypothesis_a_needed
#print axioms puncturedChronology_chronallySeparated_not_iff
#print axioms not_Iplus_Iminus_of_chronallySeparated_glues
#print axioms puncturedChronology_strongCausalityLift_of_le_realised
#print axioms Causality.chronalNeighboursOn_iff_toPrecausality
#print axioms Precausality.isCauchySurfaceOn_of_agree
#print axioms Precausality.OpenChronology.pullback
#print axioms NoGluing.timelikeLineTop_le_iff
#print axioms NoGluing.timelikeLineTop_union_counterexample
#print axioms NoGluing.sierpinski_pullback_not_absolutelyMinimal
#print axioms NoGluing.sierpinski_pullback_not_glues

/-! No constant of the new modules depends on an object or theorem that step 3 deletes; and after
`NoGluing` is dropped, the new names meet only the old names they replace. -/
run_cmd do
  let env ← getEnv
  let new := env.header.moduleNames.zipIdx.filter fun (m, _) =>
    [`Causal.Model.UnionTimelikeLineTop, `Causal.NoGluing.ChronalNeighboursOn, `Causal.NoGluing.SierpinskiPullback,
      `Causal.PuncturedChronologyClaims, `Causal.PuncturedPlaneCurve].contains m
  let mine := new.toList.flatMap fun (_, i) => (env.header.moduleData[i]!).constNames.toList
  let old : List Name := [``Causal.timelikeLineTop, ``Causal.puncturedPlane, ``Causal.orderLine,
    ``Causal.LineDevelopment.allRelated, ``Causal.hypothesis_a_needed, ``Causal.timelikeLineTop_le_iff,
    ``Causal.timelikeLineTop_union_counterexample, ``Causal.sierpinski_pullback_not_absolutelyMinimal,
    ``Causal.Causality.ofRelation, ``Causal.Causality.pullback]
  let mut seen : NameSet := {}
  let mut stack := mine
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    unless seen.contains n do
      seen := seen.insert n
      if (`Causal).isPrefixOf n || n.isInternal then
        if let some ci := env.find? n then
          stack := ci.getUsedConstantsAsSet.toList ++ stack
  logInfo m!"{mine.length} constants, {seen.size} reached; old objects reached: {old.filter seen.contains}"
  let drop (n : Name) := n.replacePrefix `Causal.NoGluing `Causal
  logInfo m!"names met after the drop: {mine.filter fun n => drop n != n && env.contains (drop n)}"
