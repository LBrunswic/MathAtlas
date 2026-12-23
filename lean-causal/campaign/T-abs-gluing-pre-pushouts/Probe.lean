import Causal.PushoutCausal
import Causal.CBG.FamilyGluing
import Causal.CBG.Geometry
import Causal.CBG.LocalModel
import Causal.LemmaKObstruction
import Causal.ErsEtaleMghd
import Causal.TransparentLine

/-!
# Compile test of T-abs-gluing-pre-pushouts: the eleven sites on a structure with the field `glues`

`Probe.Causality` and `Probe.LocalCausality` are the two structures of step 3 of
`docs/GLUING-DESIGN.md`: the present ones with one more field. Each of the eleven constructors of the
group is rebuilt on them, under a signature with no added hypothesis. The precausality is the one of
the library, the three clauses on `≪` are those of the present constructor, and the field `glues` is
the lemma of the constructor's own module.

`Causal.CBG.LocalModel` has a field of type `Causality`, so its site is tested on `Probe.LocalModel`,
the part of the structure the constructor reads, with the new causality.

The last part checks, by the environment, that each lemma stands before its site, in the site's module.
-/

open Set TopologicalSpace Topology Function

universe u v w

namespace Probe

variable {M : Type u} [TopologicalSpace M]

/-- `Causal.Causality` with the field of step 3. -/
structure Causality (M : Type u) [TopologicalSpace M] extends Causal.Precausality M where
  le_of_lt : ∀ {U : Opens M} {x y : M}, lt U x y → le U x y
  isOpen_lt_right : ∀ (U : Opens M) (x : M), IsOpen {y | lt U x y}
  isOpen_lt_left : ∀ (U : Opens M) (x : M), IsOpen {y | lt U y x}
  glues : toPrecausality.Glues

/-- `Causal.LocalCausality` with the field of step 3. -/
structure LocalCausality (W : Opens M) extends Causal.LocalPrecausality W where
  le_of_lt : ∀ {U : Opens M} {x y : M}, U ≤ W → lt U x y → le U x y
  isOpen_lt_right : ∀ (U : Opens M) (x : M), U ≤ W → IsOpen {y | lt U x y}
  isOpen_lt_left : ∀ (U : Opens M) (x : M), U ≤ W → IsOpen {y | lt U y x}
  glues : toLocalPrecausality.Glues

/-- The present causality, without the field: it serves the three clauses on `≪` only. -/
def Causality.old (C : Causality M) : Causal.Causality M where
  toPrecausality := C.toPrecausality
  le_of_lt := C.le_of_lt
  isOpen_lt_right := C.isOpen_lt_right
  isOpen_lt_left := C.isOpen_lt_left

def LocalCausality.old {W : Opens M} (L : LocalCausality W) : Causal.LocalCausality W where
  toLocalPrecausality := L.toLocalPrecausality
  le_of_lt := L.le_of_lt
  isOpen_lt_right := L.isOpen_lt_right
  isOpen_lt_left := L.isOpen_lt_left

/-- A present causality with a gluing proof of its precausality. -/
def Causality.mk' (C : Causal.Causality M) (h : C.toPrecausality.Glues) : Causality M where
  toPrecausality := C.toPrecausality
  le_of_lt := C.le_of_lt
  isOpen_lt_right := C.isOpen_lt_right
  isOpen_lt_left := C.isOpen_lt_left
  glues := h

/-! ### `Causal.PushoutCausal` -/

section Pushout

variable {X : Type u} {Y : Type v} {W : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W] {j₁ : W → X} {j₂ : W → Y}

/-- 1. `Causality.pushLocal`. -/
def Causality.pushLocal {Z : Type v} [TopologicalSpace Z] {e : X → Z} (C : Causality X)
    (he : IsOpenEmbedding e) : LocalCausality (⟨range e, he.isOpen_range⟩ : Opens Z) where
  toLocalPrecausality := C.toPrecausality.pushLocal he
  le_of_lt := (C.old.pushLocal he).le_of_lt
  isOpen_lt_right := (C.old.pushLocal he).isOpen_lt_right
  isOpen_lt_left := (C.old.pushLocal he).isOpen_lt_left
  glues := Causal.Precausality.pushLocal_glues C.glues he

example {Z : Type v} [TopologicalSpace Z] {e : X → Z} (C : Causality X) (he : IsOpenEmbedding e) :
    (C.pushLocal he).old = C.old.pushLocal he := rfl

variable (hj₁ : IsOpenEmbedding j₁) (hj₂ : IsOpenEmbedding j₂)

/-- 2. `Gluing.pieces`. -/
def pieces (C₁ : Causality X) (C₂ : Causality Y) (b : Bool) : Causality (Causal.Gluing j₁ j₂) where
  toPrecausality := Causal.Gluing.prePieces hj₁ hj₂ C₁.toPrecausality C₂.toPrecausality b
  le_of_lt := (Causal.Gluing.pieces hj₁ hj₂ C₁.old C₂.old b).le_of_lt
  isOpen_lt_right := (Causal.Gluing.pieces hj₁ hj₂ C₁.old C₂.old b).isOpen_lt_right
  isOpen_lt_left := (Causal.Gluing.pieces hj₁ hj₂ C₁.old C₂.old b).isOpen_lt_left
  glues := Causal.Gluing.prePieces_glues hj₁ hj₂ C₁.glues C₂.glues b

example (C₁ : Causality X) (C₂ : Causality Y) (b : Bool) :
    (pieces hj₁ hj₂ C₁ C₂ b).old = Causal.Gluing.pieces hj₁ hj₂ C₁.old C₂.old b := rfl

/-- 3. `Gluing.causality`. -/
def causality (C₁ : Causality X) (C₂ : Causality Y) : Causality (Causal.Gluing j₁ j₂) where
  toPrecausality := Causal.Gluing.precausality hj₁ hj₂ C₁.toPrecausality C₂.toPrecausality
  le_of_lt := (Causal.Gluing.causality hj₁ hj₂ C₁.old C₂.old).le_of_lt
  isOpen_lt_right := (Causal.Gluing.causality hj₁ hj₂ C₁.old C₂.old).isOpen_lt_right
  isOpen_lt_left := (Causal.Gluing.causality hj₁ hj₂ C₁.old C₂.old).isOpen_lt_left
  glues := Causal.Gluing.precausality_glues hj₁ hj₂ C₁.glues C₂.glues

example (C₁ : Causality X) (C₂ : Causality Y) :
    (causality hj₁ hj₂ C₁ C₂).old = Causal.Gluing.causality hj₁ hj₂ C₁.old C₂.old := rfl

end Pushout

/-! ### `Causal.CBG.FamilyGluing` -/

section Family

variable {I : Type v} {Mi : I → Type u} [∀ i, TopologicalSpace (Mi i)]
  (D : Causal.CBG.FamilyGlueData I Mi)

/-- 4. `FamilyGlueData.pieces`. -/
def familyPieces (C : ∀ i, Causality (Mi i)) (i : I) : Causality D.Glued where
  toPrecausality := D.prePieces (fun i => (C i).toPrecausality) i
  le_of_lt := (D.pieces (fun i => (C i).old) i).le_of_lt
  isOpen_lt_right := (D.pieces (fun i => (C i).old) i).isOpen_lt_right
  isOpen_lt_left := (D.pieces (fun i => (C i).old) i).isOpen_lt_left
  glues := D.prePieces_glues (fun i => (C i).glues) i

example (C : ∀ i, Causality (Mi i)) (i : I) :
    (familyPieces D C i).old = D.pieces (fun i => (C i).old) i := rfl

/-- 5. `FamilyGlueData.causality`. -/
def familyCausality (C : ∀ i, Causality (Mi i)) : Causality D.Glued where
  toPrecausality := D.precausality fun i => (C i).toPrecausality
  le_of_lt := (D.causality fun i => (C i).old).le_of_lt
  isOpen_lt_right := (D.causality fun i => (C i).old).isOpen_lt_right
  isOpen_lt_left := (D.causality fun i => (C i).old).isOpen_lt_left
  glues := D.precausality_glues fun i => (C i).glues

example (C : ∀ i, Causality (Mi i)) :
    (familyCausality D C).old = D.causality fun i => (C i).old := rfl

open Causal.CBG.FamilyGlueData in
/-- 6. `FamilyGlueData.ofOpensCausality`: the inclusion is open, so nothing is asked. -/
def ofOpensCausality {X : Type u} [TopologicalSpace X] (C : Causality X) (V : I → Opens X) (i : I) :
    Causality (V i) where
  toPrecausality := ofOpensPrecausality C.toPrecausality V i
  le_of_lt := (Causal.CBG.FamilyGlueData.ofOpensCausality C.old V i).le_of_lt
  isOpen_lt_right := (Causal.CBG.FamilyGlueData.ofOpensCausality C.old V i).isOpen_lt_right
  isOpen_lt_left := (Causal.CBG.FamilyGlueData.ofOpensCausality C.old V i).isOpen_lt_left
  glues := ofOpensPrecausality_glues C.glues V i

example {X : Type u} [TopologicalSpace X] (C : Causality X) (V : I → Opens X) (i : I) :
    (ofOpensCausality C V i).old = Causal.CBG.FamilyGlueData.ofOpensCausality C.old V i := rfl

end Family

/-! ### `Causal.CBG.LocalModel` -/

section Charted

variable {Y : Type u} [TopologicalSpace Y]

/-- 7. `chartedCausality`: no hypothesis is added, the field of the model is enough. -/
noncomputable def chartedCausality (C : Causality Y) (M : Type u) [TopologicalSpace M]
    [ChartedSpace Y M] : Causality M where
  toPrecausality := Causal.CBG.chartedPrecausality C.toPrecausality M
  le_of_lt := (Causal.CBG.chartedCausality C.old M).le_of_lt
  isOpen_lt_right := (Causal.CBG.chartedCausality C.old M).isOpen_lt_right
  isOpen_lt_left := (Causal.CBG.chartedCausality C.old M).isOpen_lt_left
  glues := Causal.CBG.chartedPrecausality_glues C.glues M

example (C : Causality Y) (M : Type u) [TopologicalSpace M] [ChartedSpace Y M] :
    (chartedCausality C M).old = Causal.CBG.chartedCausality C.old M := rfl

/-- What `LocalModel.causality` reads of `Causal.CBG.LocalModel`, with the new causality. -/
structure LocalModel where
  Y : Type u
  [topY : TopologicalSpace Y]
  G : StructureGroupoid Y
  causalityY : Causality Y

attribute [instance] LocalModel.topY

/-- 8. `LocalModel.causality`. The field `absolutelyMinimalOn_Y` is `causalityY.glues`. -/
noncomputable def LocalModel.causality (𝔐 : LocalModel.{u}) {M : Type u} [TopologicalSpace M]
    (s : Σ' cs : ChartedSpace 𝔐.Y M, @HasGroupoid 𝔐.Y _ M _ cs 𝔐.G) : Causality M :=
  letI := s.1; chartedCausality 𝔐.causalityY M

/-- On the present structure: the causality of a Level-B structure, with its field. -/
noncomputable def ofStr {𝔐 : Causal.CBG.LocalModel.{u}} {M : Type u} [TopologicalSpace M]
    (s : 𝔐.Str M) : Causality M where
  toPrecausality := Causal.CBG.LocalModel.precausality s
  le_of_lt := (Causal.CBG.LocalModel.causality s).le_of_lt
  isOpen_lt_right := (Causal.CBG.LocalModel.causality s).isOpen_lt_right
  isOpen_lt_left := (Causal.CBG.LocalModel.causality s).isOpen_lt_left
  glues := Causal.CBG.LocalModel.precausality_glues s

example {𝔐 : Causal.CBG.LocalModel.{u}} {M : Type u} [TopologicalSpace M] (s : 𝔐.Str M) :
    (ofStr s).old = Causal.CBG.LocalModel.causality s := rfl

end Charted

/-! ### `Causal.CBG.Geometry` -/

/-- 9. `branchingCausality`. -/
noncomputable def branchingCausality : Causality Causal.CBG.BranchingLine where
  toPrecausality := Causal.CBG.branchingPrecausality
  le_of_lt := Causal.CBG.branchingCausality.le_of_lt
  isOpen_lt_right := Causal.CBG.branchingCausality.isOpen_lt_right
  isOpen_lt_left := Causal.CBG.branchingCausality.isOpen_lt_left
  glues := Causal.CBG.branchingPrecausality_glues

example : branchingCausality.old = Causal.CBG.branchingCausality := rfl

/-- The timelike line, with the field. -/
noncomputable def timelikeLine : Causality ℝ :=
  .mk' Causal.timelikeLine Causal.timelikeLine_absolutelyMinimalOn

/-- It is the gluing of site 3 at the timelike line. -/
example : branchingCausality = causality Causal.CBG.isOpenEmbedding_branchInc
    Causal.CBG.isOpenEmbedding_branchInc timelikeLine timelikeLine := rfl

/-! ### `Causal.LemmaKObstruction` -/

/-- 10. `Causality.withoutChronology`. -/
def Causality.withoutChronology (C : Causality M) : Causality M where
  toPrecausality := C.toPrecausality.withoutChronology
  le_of_lt := C.old.withoutChronology.le_of_lt
  isOpen_lt_right := C.old.withoutChronology.isOpen_lt_right
  isOpen_lt_left := C.old.withoutChronology.isOpen_lt_left
  glues := Causal.Precausality.withoutChronology_glues C.glues

example (C : Causality M) : C.withoutChronology.old = C.old.withoutChronology := rfl

/-! ### `Causal.ErsEtaleMghd` -/

section Etale

variable {U₁ U₂ A : Opens M} (h₁ : (A : Set M) ⊆ U₁) (h₂ : (A : Set M) ⊆ U₂)

/-- 11. `EtaleGluing.gluedCausality`. -/
def gluedCausality (C₁ C₂ : Causality M) : Causality (Causal.EtaleGluing h₁ h₂) where
  toPrecausality := Causal.EtaleGluing.gluedPrecausality h₁ h₂ C₁.toPrecausality C₂.toPrecausality
  le_of_lt := (Causal.EtaleGluing.gluedCausality h₁ h₂ C₁.old C₂.old).le_of_lt
  isOpen_lt_right := (Causal.EtaleGluing.gluedCausality h₁ h₂ C₁.old C₂.old).isOpen_lt_right
  isOpen_lt_left := (Causal.EtaleGluing.gluedCausality h₁ h₂ C₁.old C₂.old).isOpen_lt_left
  glues := Causal.EtaleGluing.gluedPrecausality_glues h₁ h₂ C₁.glues C₂.glues

example (C₁ C₂ : Causality M) : (gluedCausality h₁ h₂ C₁ C₂).old =
    Causal.EtaleGluing.gluedCausality h₁ h₂ C₁.old C₂.old := rfl

end Etale

/-! ### Instances: the hypotheses are met, and gluing excludes something -/

/-- The étale gluing of two timelike lines along `]-1, 1[`, by the new constructors only. -/
noncomputable def sample :
    Causality (Causal.EtaleGluing Causal.EtaleGluing.lineA_subset₁ Causal.EtaleGluing.lineA_subset₂) :=
  gluedCausality _ _ timelikeLine timelikeLine

/-- The hypothesis of the charted site holds over the timelike line. -/
example : (Causal.CBG.chartedPrecausality Causal.timelikeLine.toPrecausality ℝ).Glues :=
  Causal.CBG.chartedPrecausality_glues Causal.timelikeLine_absolutelyMinimalOn ℝ

/-- It cannot be dropped: `ℝ` with its own atlas carries back a model that does not glue, the line
with a transparent point. -/
example : ¬ (Causal.CBG.chartedPrecausality Causal.transparentLine.toPrecausality ℝ).Glues := by
  intro h
  have himg : ∀ V : Opens ℝ, Causal.chartImage (OpenPartialHomeomorph.refl ℝ) V = V := fun V =>
    SetLike.coe_injective (by
      ext x
      simp [Causal.chartImage])
  have hc := Causal.Precausality.chartTransport_chartIso Causal.transparentLine.toPrecausality
    (OpenPartialHomeomorph.refl ℝ)
  refine Causal.transparentLine_not_absolutelyMinimalOn
    ((Causal.Precausality.absolutelyMinimalOn_congr ?_).1 (h Causal.realMinusZero))
  intro V _ x y
  have hV : V ≤ Causal.chartSource (OpenPartialHomeomorph.refl ℝ) := fun _ _ => trivial
  have hB : Causal.Precausality.Compatible
      (fun z : ℝ => Causal.chartSource (chartAt ℝ z)) (fun z : ℝ =>
        Causal.transparentLine.toPrecausality.chartTransport (chartAt ℝ z)) :=
    fun _ _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩
  have hle := Causal.Precausality.generated_le_iff
    (hU := fun z : ℝ => ⟨z, mem_chart_source ℝ z⟩) hB (i := (0 : ℝ)) hV (x := x) (y := y)
  have hlt := Causal.Precausality.generated_lt_iff
    (hU := fun z : ℝ => ⟨z, mem_chart_source ℝ z⟩) hB (i := (0 : ℝ)) hV (x := x) (y := y)
  refine ⟨hle.trans ⟨fun k => ?_, fun k => ?_⟩, hlt.trans ⟨fun k => ?_, fun k => ?_⟩⟩
  · have := ((hc V hV x (Causal.Precausality.le_mem_left _ k) y
      (Causal.Precausality.le_mem_right _ k)).1).1 k
    rwa [himg] at this
  · refine ((hc V hV x (Causal.transparentLine.le_mem_left k) y
      (Causal.transparentLine.le_mem_right k)).1).2 ?_
    rwa [himg]
  · have := ((hc V hV x (Causal.Precausality.lt_mem_left _ k) y
      (Causal.Precausality.lt_mem_right _ k)).2).1 k
    rwa [himg] at this
  · refine ((hc V hV x (Causal.transparentLine.lt_mem_left k) y
      (Causal.transparentLine.lt_mem_right k)).2).2 ?_
    rwa [himg]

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
  -- site, precausality, lemma, and whether the lemma may mention `Causality`
  let sites : List (Name × Name × Name × Bool) := [
    (``Causal.Causality.pushLocal, ``Causal.Precausality.pushLocal, ``Causal.Precausality.pushLocal_glues, false),
    (``Causal.Gluing.pieces, ``Causal.Gluing.prePieces, ``Causal.Gluing.prePieces_glues, false),
    (``Causal.Gluing.causality, ``Causal.Gluing.precausality, ``Causal.Gluing.precausality_glues, false),
    (``Causal.CBG.FamilyGlueData.pieces, ``Causal.CBG.FamilyGlueData.prePieces, ``Causal.CBG.FamilyGlueData.prePieces_glues, false),
    (``Causal.CBG.FamilyGlueData.causality, ``Causal.CBG.FamilyGlueData.precausality, ``Causal.CBG.FamilyGlueData.precausality_glues, false),
    (``Causal.CBG.FamilyGlueData.ofOpensCausality, ``Causal.CBG.FamilyGlueData.ofOpensPrecausality, ``Causal.CBG.FamilyGlueData.ofOpensPrecausality_glues, false),
    (``Causal.CBG.chartedCausality, ``Causal.CBG.chartedPrecausality, ``Causal.CBG.chartedPrecausality_glues, false),
    (``Causal.CBG.LocalModel.causality, ``Causal.CBG.LocalModel.precausality, ``Causal.CBG.LocalModel.precausality_glues, true),
    (``Causal.CBG.branchingCausality, ``Causal.CBG.branchingPrecausality, ``Causal.CBG.branchingPrecausality_glues, true),
    (``Causal.Causality.withoutChronology, ``Causal.Precausality.withoutChronology, ``Causal.Precausality.withoutChronology_glues, false),
    (``Causal.EtaleGluing.gluedCausality, ``Causal.EtaleGluing.gluedPrecausality, ``Causal.EtaleGluing.gluedPrecausality_glues, false)]
  for (site, pre, lem, may) in sites do
    let some i := env.getModuleIdxFor? site | throwError "no module for {site}"
    let some j := env.getModuleIdxFor? lem | throwError "no module for {lem}"
    unless i == j do throwError "{lem} is not in the module of {site}"
    let some r ← findDeclarationRanges? site | throwError "no range for {site}"
    let some s ← findDeclarationRanges? lem | throwError "no range for {lem}"
    unless s.range.endPos.line < r.range.pos.line do throwError "{lem} stands below {site}"
    let D := deps env [lem] {}
    if D.contains site then throwError "{lem} depends on its site"
    unless (D.contains ``Causal.Causality || D.contains ``Causal.LocalCausality) == may do
      throwError "{lem}: dependence on Causality is not the declared one"
    let axs ← liftCoreM <| collectAxioms lem
    unless axs.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "{lem}: axioms {axs}"
    logInfo m!"{env.header.moduleNames[i.toNat]!}: {pre} :{s.range.pos.line} {lem} before :{r.range.pos.line} {site}; axioms {axs}"
