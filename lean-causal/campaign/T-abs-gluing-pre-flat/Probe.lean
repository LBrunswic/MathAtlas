import Causal.Flat.CBG
import Causal.GluingModels.ModelSingular
import Causal.KBorelien
import Causal.MaximalAEAtlasIso
import Causal.Model.FlatSpaceCylinder
import Causal.Model.FlatTimeCylinder
import Causal.Port.CupCapBTZCounterexample
import Causal.Remarks.MassADEC25

/-!
# Compile test of T-abs-gluing-pre-flat: the nine sites on a structure with the field `glues`

`Probe.Causality` is the structure of step 3 of `docs/GLUING-DESIGN.md`: the present one with one more
field. The five sites with a lemma of their own are rebuilt on it: `isomTransport`, `segCausality`,
`E0.causality`, `massiveOf`, `massAModelCausality`.

The four others (`flatCausality`, `timeCylinder`, `spaceCylinder`, `natCausality`) are obtained by choice.
What step 3 needs for them is that the causality built in their existence proof carries the field.
`Probe.generated` and `Probe.chartTransport` are the two constructors used there, with the field from the
lemmas of group 1; `flat` and `nat` are the causalities those proofs build, and forgetting the field gives
the chosen ones. The last part reads the environment: the lemmas stand before their sites, and the
existence proofs use no constructor of a causality but these two.
-/

open Set TopologicalSpace Topology Relation

universe u v

namespace Probe

/-- `Causal.Causality` with the field of step 3. -/
structure Causality (M : Type u) [TopologicalSpace M] extends Causal.Precausality M where
  le_of_lt : ∀ {U : Opens M} {x y : M}, lt U x y → le U x y
  isOpen_lt_right : ∀ (U : Opens M) (x : M), IsOpen {y | lt U x y}
  isOpen_lt_left : ∀ (U : Opens M) (x : M), IsOpen {y | lt U y x}
  glues : toPrecausality.Glues

/-- The present causality, without the field. -/
def Causality.old {M : Type u} [TopologicalSpace M] (C : Causality M) : Causal.Causality M where
  toPrecausality := C.toPrecausality
  le_of_lt := C.le_of_lt
  isOpen_lt_right := C.isOpen_lt_right
  isOpen_lt_left := C.isOpen_lt_left

/-! ### The sites with a lemma -/

/-- Minkowski space, from group 5. -/
noncomputable def minkowski (n : ℕ) : Causality (Causal.Minkowski n) where
  toPrecausality := Causal.minkowskiPre n
  le_of_lt := (Causal.minkowski n).le_of_lt
  isOpen_lt_right := (Causal.minkowski n).isOpen_lt_right
  isOpen_lt_left := (Causal.minkowski n).isOpen_lt_left
  glues := Causal.minkowskiPre_glues n

/-- `Causality.chartTransport`, from group 1. -/
def chartTransport {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X] (D : Causality X)
    (e : OpenPartialHomeomorph M X) : Causality M where
  toPrecausality := D.toPrecausality.chartTransport e
  le_of_lt := (D.old.chartTransport e).le_of_lt
  isOpen_lt_right := (D.old.chartTransport e).isOpen_lt_right
  isOpen_lt_left := (D.old.chartTransport e).isOpen_lt_left
  glues := Causal.Precausality.chartTransport_glues D.glues e

/-- 1. `isomTransport`, `Causal.Flat.IsomCausal`: the field by the transport. -/
noncomputable def isomTransport {d : ℕ} (g : Causal.Flat.isom d) : Causality (Causal.Minkowski d) :=
  chartTransport (minkowski d) (Causal.Flat.isomChart g)

example {d : ℕ} (g : Causal.Flat.isom d) : (isomTransport g).old = Causal.Flat.isomTransport g := rfl
example {d : ℕ} (g : Causal.Flat.isom d) :
    (isomTransport g).toPrecausality = Causal.Flat.isomTransportPre g := rfl

/-- 2. `segCausality`, `Causal.MaximalAEAtlasIso`. -/
def segCausality (F : Set ℂ) : Causality ℂ where
  toPrecausality := Causal.AESupportCounterexample.segPrecausality F
  le_of_lt := (Causal.AESupportCounterexample.segCausality F).le_of_lt
  isOpen_lt_right := (Causal.AESupportCounterexample.segCausality F).isOpen_lt_right
  isOpen_lt_left := (Causal.AESupportCounterexample.segCausality F).isOpen_lt_left
  glues := Causal.AESupportCounterexample.segPrecausality_glues F

example (F : Set ℂ) : (segCausality F).old = Causal.AESupportCounterexample.segCausality F := rfl

/-- 3. `E0.causality`, `Causal.Port.E0Causality`. -/
noncomputable def e0 : Causality Causal.E0 where
  toPrecausality := Causal.E0.precausality
  le_of_lt := (Causal.E0.causality).le_of_lt
  isOpen_lt_right := (Causal.E0.causality).isOpen_lt_right
  isOpen_lt_left := (Causal.E0.causality).isOpen_lt_left
  glues := Causal.E0.precausality_glues

example : e0.old = Causal.E0.causality := rfl

/-- `massive`, from group 5. -/
noncomputable def massive (α : ℝ) [Fact (0 < α)] : Causality (Causal.Massive α) where
  toPrecausality := Causal.massivePre α
  le_of_lt := (Causal.massive α).le_of_lt
  isOpen_lt_right := (Causal.massive α).isOpen_lt_right
  isOpen_lt_left := (Causal.massive α).isOpen_lt_left
  glues := Causal.massivePre_glues α

/-- 4. `massiveOf`, `Causal.Remarks.MassiveManifold`. -/
noncomputable def massiveOf (κ : {κ : ℝ // 0 < κ}) : Causality (Causal.Massive κ.1) :=
  @massive κ.1 ⟨κ.2⟩

example (κ : {κ : ℝ // 0 < κ}) : (massiveOf κ).old = Causal.massiveOf κ := rfl
example (κ : {κ : ℝ // 0 < κ}) : (massiveOf κ).toPrecausality = Causal.massiveOfPre κ := rfl

/-- 5. `massAModelCausality`, `Causal.Remarks.MassADEC25`. -/
noncomputable def massAModelCausality : ∀ o, Causality (Causal.MassAModel o)
  | none => e0
  | some κ => massiveOf κ

example : ∀ o, (massAModelCausality o).old = Causal.massAModelCausality o
  | none => rfl
  | some _ => rfl
example : ∀ o, (massAModelCausality o).toPrecausality = Causal.massAModelPrecausality o
  | none => rfl
  | some _ => rfl

/-! ### The sites obtained by choice -/

/-- `Causality.generated`, from group 1: the pieces bring the field. -/
def generated {M : Type u} [TopologicalSpace M] {ι : Type v} (U : ι → Opens M)
    (hU : ∀ x : M, ∃ i, x ∈ U i) (C : ι → Causality M) : Causality M where
  toPrecausality := Causal.Precausality.generated U hU fun i => (C i).toPrecausality
  le_of_lt := (Causal.Causality.generated U hU fun i => (C i).old).le_of_lt
  isOpen_lt_right := (Causal.Causality.generated U hU fun i => (C i).old).isOpen_lt_right
  isOpen_lt_left := (Causal.Causality.generated U hU fun i => (C i).old).isOpen_lt_left
  glues := Causal.Precausality.generated_glues hU fun i W _ => (C i).glues W

/-- An absolutely minimal causality is generated by the pieces it agrees with. -/
theorem eq_generated {M : Type u} [TopologicalSpace M] {ι : Type v} {U : ι → Opens M}
    (hU : ∀ x : M, ∃ i, x ∈ U i) {C : Causal.Causality M} (hmin : C.AbsolutelyMinimal)
    (D : ι → Causality M) (hD : ∀ i, Causal.AgreeOn (D i).old C (U i)) :
    (generated U hU D).old = C := by
  have hmin' := Causal.Precausality.absolutelyMinimal_iff.1 hmin
  refine Causal.Causality.ext_toPrecausality ?_
  ext V x y
  · constructor
    · exact Causal.Precausality.generated_le_imp (hU := hU) C.toPrecausality
        fun i V hV x y h => ((hD i V hV x y).1).1 h
    · intro hxy
      refine TransGen.mono ?_ (hmin'.linkLe_of_family U (fun x _ => hU x) le_top hxy)
      rintro a b ⟨i, hab⟩
      exact ⟨i, ((hD i _ inf_le_right a b).1).2 hab⟩
  · constructor
    · exact Causal.Precausality.generated_lt_imp (hU := hU) C.toPrecausality
        fun i V hV x y h => ((hD i V hV x y).2).1 h
    · intro hxy
      refine TransGen.mono ?_ (hmin'.linkLt_of_family U (fun x _ => hU x) le_top hxy)
      rintro a b ⟨i, hab⟩
      exact ⟨i, ((hD i _ inf_le_right a b).2).2 hab⟩

section Flat

variable (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Causal.Minkowski d) M]

/-- The causality built in the proof of `existsUnique_causality_GX`, for Minkowski space. -/
noncomputable def flat : Causality M :=
  generated (fun e : atlas (Causal.Minkowski d) M => Causal.chartSource e.1)
    (fun x => ⟨⟨chartAt _ x, chart_mem_atlas _ x⟩, mem_chart_source _ x⟩)
    fun e => chartTransport (minkowski d) e.1

/-- 6. `flatCausality`, `Causal.Flat.IsomCausal`. -/
theorem flat_old [HasGroupoid M (Causal.gxGroupoid (Causal.Flat.isom d) (Causal.Minkowski d))] :
    (flat d M).old = Causal.Flat.flatCausality d M :=
  eq_generated _ Causal.Flat.flatCausality_absolutelyMinimal _ fun e _ hV x y =>
    ((Causal.minkowski d).chartTransport_chartIso e.1).agree
      (Causal.Flat.flatCausality_chartIso (StructureGroupoid.subset_maximalAtlas _ e.2)) hV x y

end Flat

/-- 7. `timeCylinder`, `Causal.Model.FlatTimeCylinder`. -/
example (d : ℕ) : (flat d (Causal.Flat.TimeCylinder d)).old = Causal.Flat.timeCylinder d := flat_old _ _

/-- 8. `spaceCylinder`, `Causal.Model.FlatSpaceCylinder`. -/
example : (flat 1 Causal.Flat.SpaceCylinder).old = Causal.Flat.spaceCylinder := flat_old _ _

section Nat

open Causal Causal.CupCapBTZCounterexample

attribute [local instance] E0GX.singularGX

/-- The charts of the existence proof of `natCausality`. -/
abbrev NatIndex : Type :=
  {e : OpenPartialHomeomorph puncture (Minkowski 2) // e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) puncture} ⊕
    {e : OpenPartialHomeomorph puncture E0 // IsAEChart (Flat.isom 2) (Minkowski 2) e}

/-- Their sources. -/
noncomputable def natU : NatIndex → Opens puncture := Sum.elim (fun e => chartSource e.1) fun e => chartSource e.1

theorem natU_cover (x : puncture) : ∃ i, x ∈ natU i := by
  by_cases hx : x ∈ Reg (Flat.isom 2) (Minkowski 2) puncture
  · obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    exact ⟨Sum.inl ⟨e, he⟩, hxe⟩
  · obtain ⟨e, he, hxe⟩ := e0Covered x hx
    exact ⟨Sum.inr ⟨e, he⟩, hxe⟩

/-- The causality built in the proof of `existsUnique_causality_singularGX_dec25`, at `E₀ ∖ {w}`. -/
noncomputable def nat : Probe.Causality puncture :=
  Probe.generated natU natU_cover (Sum.elim (fun e => Probe.chartTransport (Probe.minkowski 2) e.1)
    fun e => Probe.chartTransport e0 e.1)

/-- 9. `natCausality`, `Causal.Port.CupCapBTZCounterexample`. -/
theorem nat_old : nat.old = natCausality := by
  refine eq_generated _ isE0Natural_natCausality.2.2 _ ?_
  rintro (e | e) V hV x y
  · exact ((Causal.minkowski 2).chartTransport_chartIso e.1).agree
      (isE0Natural_natCausality.1 e.1 e.2) hV x y
  · exact (Causal.E0.causality.chartTransport_chartIso e.1).agree
      (isE0Natural_natCausality.2.1 e.1 e.2) hV x y

end Nat

/-! ### Review of 63a012e7: the weakened hypothesis of `spokesPrecausality_glues` -/

/-- A ball centred at `0`, which is no cone, satisfies it, as the docstring says. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) :
    (Causal.spokesPrecausality (Metric.ball (0 : E) r)).Glues :=
  Causal.spokesPrecausality_glues fun z hz c h0 h1 => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) h1).trans_lt hz

end Probe

/-! ### Each lemma stands before its site, in the site's module -/

open Lean Elab Command in
/-- The constants a constant depends on, transitively. -/
partial def deps (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then deps env rest seen else
    match env.find? n with
    | none => deps env rest (seen.insert n)
    | some ci =>
      let used := ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
      deps env (used.toList.filter (!seen.contains ·) ++ rest) (seen.insert n)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let sites : List (Name × Name × Name) := [
    (``Causal.Flat.isomTransport, ``Causal.Flat.isomTransportPre, ``Causal.Flat.isomTransportPre_glues),
    (``Causal.AESupportCounterexample.segCausality, ``Causal.AESupportCounterexample.segPrecausality, ``Causal.AESupportCounterexample.segPrecausality_glues),
    (``Causal.E0.causality, ``Causal.E0.precausality, ``Causal.E0.precausality_glues),
    (``Causal.massiveOf, ``Causal.massiveOfPre, ``Causal.massiveOfPre_glues),
    (``Causal.massAModelCausality, ``Causal.massAModelPrecausality, ``Causal.massAModelPrecausality_glues)]
  for (site, pre, lem) in sites do
    let some i := env.getModuleIdxFor? site | throwError "no module for {site}"
    let some j := env.getModuleIdxFor? lem | throwError "no module for {lem}"
    unless i == j do throwError "{lem} is not in the module of {site}"
    let some r ← findDeclarationRanges? site | throwError "no range for {site}"
    let some s ← findDeclarationRanges? lem | throwError "no range for {lem}"
    unless s.range.endPos.line < r.range.pos.line do throwError "{lem} stands below {site}"
    let D := deps env [lem] {}
    if D.contains site then throwError "{lem} depends on its site"
    if D.contains ``Causal.Causality then throwError "{lem} depends on Causality"
    let axs ← liftCoreM <| collectAxioms lem
    unless axs.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "{lem}: axioms {axs}"
    logInfo m!"{env.header.moduleNames[i.toNat]!}: {pre} :{s.range.pos.line} {lem} before :{r.range.pos.line} {site}; axioms {axs}"

/-! ### What the existence proofs build -/

-- Every definition with values in a causality that the existence proofs of the sites obtained by choice
-- depend on, and the theorems among their dependencies that apply `Causality.mk`.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for thm in [``Causal.existsUnique_causality_GX_maximal, ``Causal.existsUnique_causality_singularGX_dec25,
      ``Causal.Flat.flat_existsUnique_causality, ``Causal.SFALocalE0.existsUnique_isE0Natural] do
    let D := deps env [thm] {}
    let mut defs : Array Name := #[]
    let mut mks : Array Name := #[]
    for n in D.toList do
      let some ci := env.find? n | continue
      let isSite ← liftTermElabM <| Meta.forallTelescopeReducing ci.type fun _ b =>
        return b.getAppFn.constName? == some ``Causal.Causality
      if isSite && ci matches .defnInfo _ then defs := defs.push n
      if ci matches .thmInfo _ then
        if (ci.value? (allowOpaque := true)).any (·.getUsedConstants.contains ``Causal.Causality.mk) then
          mks := mks.push n
    logInfo m!"{thm}: definitions {defs.qsort Name.lt}; theorems using Causality.mk {mks.qsort Name.lt}"
