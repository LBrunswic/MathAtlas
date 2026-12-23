import Causal.Chains
import Causal.ChronalNeighbourBridge
import Causal.Dec8MinimalWitness
import Causal.InextensibleNestedBasics
import Causal.Lines
import Causal.LinesReachable
import Causal.LocateExtension
import Causal.NestedCausalities
import Causal.NestedConverse
import Causal.PushUpOfMinimalLocal
import Causal.StrongCausalityLifts
import Causal.SubExtension
import Causal.TransparentLine

/-!
# Compile test of T-abs-gluing-pre-lines: the fifteen sites on a structure with the field `glues`

`Probe.Causality` is the structure of step 3 of `docs/GLUING-DESIGN.md`: the present one with one more
field. Each of the fifteen lines and small spaces of the group is rebuilt on it under its present
signature: the precausality is the one of the library, the three clauses on `≪` are those of the present
site, and the field `glues` is the lemma of the site's own module. Forgetting the field gives the
present site back, by `rfl`.

The last part checks, by the environment, that each lemma stands before its site, in the site's module,
and depends neither on it nor on any causality.
-/

open Set TopologicalSpace Topology

universe u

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

/-- The field excludes something: the line with a transparent point is not a new causality. -/
example : ¬ ∃ C : Causality ℝ, C.old = Causal.transparentLine := by
  rintro ⟨C, hC⟩
  have h : C.toPrecausality = Causal.transparentLine.toPrecausality :=
    congrArg Causal.Causality.toPrecausality hC
  exact Causal.transparentLine_not_absolutelyMinimalOn (h ▸ C.glues _)

/-- 1. `timelikeLine`, `Causal.Lines`. -/
def timelikeLine : Causality ℝ where
  toPrecausality := Causal.timelikeLinePre
  le_of_lt := Causal.timelikeLine.le_of_lt
  isOpen_lt_right := Causal.timelikeLine.isOpen_lt_right
  isOpen_lt_left := Causal.timelikeLine.isOpen_lt_left
  glues := Causal.timelikeLinePre_glues

example : (timelikeLine).old = Causal.timelikeLine := rfl

/-- 2. `lightlikeLine`, `Causal.Lines`. -/
def lightlikeLine : Causality ℝ where
  toPrecausality := Causal.lightlikeLinePre
  le_of_lt := Causal.lightlikeLine.le_of_lt
  isOpen_lt_right := Causal.lightlikeLine.isOpen_lt_right
  isOpen_lt_left := Causal.lightlikeLine.isOpen_lt_left
  glues := Causal.lightlikeLinePre_glues

example : (lightlikeLine).old = Causal.lightlikeLine := rfl

/-- 3. `spacelikeLine`, `Causal.Lines`. -/
def spacelikeLine : Causality ℝ where
  toPrecausality := Causal.spacelikeLinePre
  le_of_lt := Causal.spacelikeLine.le_of_lt
  isOpen_lt_right := Causal.spacelikeLine.isOpen_lt_right
  isOpen_lt_left := Causal.spacelikeLine.isOpen_lt_left
  glues := Causal.spacelikeLinePre_glues

example : (spacelikeLine).old = Causal.spacelikeLine := rfl

/-- 4. `halfChronoLine`, `Causal.LinesReachable`. -/
def halfChronoLine : Causality ℝ where
  toPrecausality := Causal.halfChronoLinePre
  le_of_lt := Causal.halfChronoLine.le_of_lt
  isOpen_lt_right := Causal.halfChronoLine.isOpen_lt_right
  isOpen_lt_left := Causal.halfChronoLine.isOpen_lt_left
  glues := Causal.halfChronoLinePre_glues

example : (halfChronoLine).old = Causal.halfChronoLine := rfl

/-- 5. `halfLightLine`, `Causal.Dec8MinimalWitness`. -/
def halfLightLine : Causality ℝ where
  toPrecausality := Causal.halfLightLinePre
  le_of_lt := Causal.halfLightLine.le_of_lt
  isOpen_lt_right := Causal.halfLightLine.isOpen_lt_right
  isOpen_lt_left := Causal.halfLightLine.isOpen_lt_left
  glues := Causal.halfLightLinePre_glues

example : (halfLightLine).old = Causal.halfLightLine := rfl

/-- 6. `isolatedLine`, `Causal.LocateExtension`. -/
def isolatedLine : Causality ℝ where
  toPrecausality := Causal.isolatedLinePre
  le_of_lt := Causal.isolatedLine.le_of_lt
  isOpen_lt_right := Causal.isolatedLine.isOpen_lt_right
  isOpen_lt_left := Causal.isolatedLine.isOpen_lt_left
  glues := Causal.isolatedLinePre_glues

example : (isolatedLine).old = Causal.isolatedLine := rfl

/-- 7. `closedHalfLine`, `Causal.LocateExtension`. -/
def closedHalfLine : Causality Causal.ClosedHalfLine where
  toPrecausality := Causal.closedHalfLinePre
  le_of_lt := Causal.closedHalfLine.le_of_lt
  isOpen_lt_right := Causal.closedHalfLine.isOpen_lt_right
  isOpen_lt_left := Causal.closedHalfLine.isOpen_lt_left
  glues := Causal.closedHalfLinePre_glues

example : (closedHalfLine).old = Causal.closedHalfLine := rfl

/-- 8. `cutLine`, `Causal.NestedCausalities`. -/
def cutLine (a : ℝ) : Causality ℝ where
  toPrecausality := Causal.cutLinePre a
  le_of_lt := (Causal.cutLine a).le_of_lt
  isOpen_lt_right := (Causal.cutLine a).isOpen_lt_right
  isOpen_lt_left := (Causal.cutLine a).isOpen_lt_left
  glues := Causal.cutLinePre_glues a

example (a : ℝ) : (cutLine a).old = Causal.cutLine a := rfl

/-- 9. `rationalLine`, `Causal.NestedConverse`. -/
def rationalLine : Causality ℝ where
  toPrecausality := Causal.rationalLinePre
  le_of_lt := Causal.rationalLine.le_of_lt
  isOpen_lt_right := Causal.rationalLine.isOpen_lt_right
  isOpen_lt_left := Causal.rationalLine.isOpen_lt_left
  glues := Causal.rationalLinePre_glues

example : (rationalLine).old = Causal.rationalLine := rfl

/-- 10. `symmRationalLine`, `Causal.StrongCausalityLifts`. -/
def symmRationalLine : Causality ℝ where
  toPrecausality := Causal.symmRationalLinePre
  le_of_lt := Causal.symmRationalLine.le_of_lt
  isOpen_lt_right := Causal.symmRationalLine.isOpen_lt_right
  isOpen_lt_left := Causal.symmRationalLine.isOpen_lt_left
  glues := Causal.symmRationalLinePre_glues

example : (symmRationalLine).old = Causal.symmRationalLine := rfl

/-- 11. `veeCausality`, `Causal.PushUpOfMinimalLocal`. -/
def veeCausality : Causality Causal.Vee where
  toPrecausality := Causal.veePrecausality
  le_of_lt := Causal.veeCausality.le_of_lt
  isOpen_lt_right := Causal.veeCausality.isOpen_lt_right
  isOpen_lt_left := Causal.veeCausality.isOpen_lt_left
  glues := Causal.veePrecausality_glues

example : (veeCausality).old = Causal.veeCausality := rfl

/-- 12. `sierpinskiCausality`, `Causal.ChronalNeighbourBridge`. -/
def sierpinskiCausality : Causality Prop where
  toPrecausality := Causal.sierpinskiPrecausality
  le_of_lt := Causal.sierpinskiCausality.le_of_lt
  isOpen_lt_right := Causal.sierpinskiCausality.isOpen_lt_right
  isOpen_lt_left := Causal.sierpinskiCausality.isOpen_lt_left
  glues := Causal.sierpinskiPrecausality_glues

example : (sierpinskiCausality).old = Causal.sierpinskiCausality := rfl

/-- 13. `diagonalCausality`, `Causal.Chains`. -/
def diagonalCausality (M : Type u) [TopologicalSpace M] [DiscreteTopology M] : Causality M where
  toPrecausality := Causal.diagonalPrecausality M
  le_of_lt := (Causal.diagonalCausality M).le_of_lt
  isOpen_lt_right := (Causal.diagonalCausality M).isOpen_lt_right
  isOpen_lt_left := (Causal.diagonalCausality M).isOpen_lt_left
  glues := Causal.diagonalPrecausality_glues M

example (M : Type u) [TopologicalSpace M] [DiscreteTopology M] : (diagonalCausality M).old = Causal.diagonalCausality M := rfl

/-- 14. `pointSpace`, `Causal.SubExtension`. -/
def pointSpace : Causality Unit where
  toPrecausality := Causal.pointSpacePre
  le_of_lt := Causal.pointSpace.le_of_lt
  isOpen_lt_right := Causal.pointSpace.isOpen_lt_right
  isOpen_lt_left := Causal.pointSpace.isOpen_lt_left
  glues := Causal.pointSpacePre_glues

example : (pointSpace).old = Causal.pointSpace := rfl

/-- 15. `CoarsePoint.diag`, `Causal.InextensibleNestedBasics`. -/
def CoarsePoint.diag : Causality Causal.CoarsePoint where
  toPrecausality := Causal.CoarsePoint.diagPre
  le_of_lt := Causal.CoarsePoint.diag.le_of_lt
  isOpen_lt_right := Causal.CoarsePoint.diag.isOpen_lt_right
  isOpen_lt_left := Causal.CoarsePoint.diag.isOpen_lt_left
  glues := Causal.CoarsePoint.diagPre_glues

example : (CoarsePoint.diag).old = Causal.CoarsePoint.diag := rfl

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
    (``Causal.timelikeLine, ``Causal.timelikeLinePre, ``Causal.timelikeLinePre_glues),
    (``Causal.lightlikeLine, ``Causal.lightlikeLinePre, ``Causal.lightlikeLinePre_glues),
    (``Causal.spacelikeLine, ``Causal.spacelikeLinePre, ``Causal.spacelikeLinePre_glues),
    (``Causal.halfChronoLine, ``Causal.halfChronoLinePre, ``Causal.halfChronoLinePre_glues),
    (``Causal.halfLightLine, ``Causal.halfLightLinePre, ``Causal.halfLightLinePre_glues),
    (``Causal.isolatedLine, ``Causal.isolatedLinePre, ``Causal.isolatedLinePre_glues),
    (``Causal.closedHalfLine, ``Causal.closedHalfLinePre, ``Causal.closedHalfLinePre_glues),
    (``Causal.cutLine, ``Causal.cutLinePre, ``Causal.cutLinePre_glues),
    (``Causal.rationalLine, ``Causal.rationalLinePre, ``Causal.rationalLinePre_glues),
    (``Causal.symmRationalLine, ``Causal.symmRationalLinePre, ``Causal.symmRationalLinePre_glues),
    (``Causal.veeCausality, ``Causal.veePrecausality, ``Causal.veePrecausality_glues),
    (``Causal.sierpinskiCausality, ``Causal.sierpinskiPrecausality, ``Causal.sierpinskiPrecausality_glues),
    (``Causal.diagonalCausality, ``Causal.diagonalPrecausality, ``Causal.diagonalPrecausality_glues),
    (``Causal.pointSpace, ``Causal.pointSpacePre, ``Causal.pointSpacePre_glues),
    (``Causal.CoarsePoint.diag, ``Causal.CoarsePoint.diagPre, ``Causal.CoarsePoint.diagPre_glues)]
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
