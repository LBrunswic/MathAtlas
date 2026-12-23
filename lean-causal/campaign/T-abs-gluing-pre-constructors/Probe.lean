import Causal.Generated
import Causal.Local
import Causal.Morphism
import Causal.GXStructure
import Causal.CausalIsoInvariance
import Causal.CurveComponents
import Causal.LocalOfOpens

/-!
# Compile test of T-abs-gluing-pre-constructors: the eleven sites on a structure with the field `glues`

`Probe.Causality` and `Probe.LocalCausality` are the two structures of step 3 of
`docs/GLUING-DESIGN.md`: the present ones with one more field. Each of the eleven constructors of the
group is rebuilt on them. The precausality is the one of the library, the three clauses on `≪` are
those of the present constructor, and the field `glues` is the lemma of the constructor's own module.
The only constructor that asks a hypothesis its present form does not have is `pullback` (`φ` open).

The last part checks, by the environment, that each lemma stands before its site and does not depend
on `Causal.Causality`, so that step 3 can use it where the constructor is.
-/

open Set TopologicalSpace Topology

universe u v w

namespace Probe

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]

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

/-- The field of `LocalCausality` is the one written in the design note. -/
example {W : Opens M} (L : Causal.LocalPrecausality W) :
    L.Glues ↔ ∀ W' : Opens M, W' ≤ W → L.extend.AbsolutelyMinimalOn W' := Iff.rfl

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

/-! ### `Causal.Generated` -/

/-- 1. `Causality.generated`. The pieces are causalities, so the field supplies the hypothesis. -/
def Causality.generated {ι : Type w} (U : ι → Opens M) (hU : ∀ x : M, ∃ i, x ∈ U i)
    (C : ι → Causality M) : Causality M where
  toPrecausality := Causal.Precausality.generated U hU fun i => (C i).toPrecausality
  le_of_lt := (Causal.Causality.generated U hU fun i => (C i).old).le_of_lt
  isOpen_lt_right := (Causal.Causality.generated U hU fun i => (C i).old).isOpen_lt_right
  isOpen_lt_left := (Causal.Causality.generated U hU fun i => (C i).old).isOpen_lt_left
  glues := Causal.Precausality.generated_glues hU fun i W _ => (C i).glues W

/-! ### `Causal.Local` -/

/-- 2. `LocalCausality.extend`. -/
def LocalCausality.extend {W : Opens M} (L : LocalCausality W) : Causality M where
  toPrecausality := L.toLocalPrecausality.extend
  le_of_lt := L.old.extend.le_of_lt
  isOpen_lt_right := L.old.extend.isOpen_lt_right
  isOpen_lt_left := L.old.extend.isOpen_lt_left
  glues := L.toLocalPrecausality.extend_glues L.glues

/-- 3. `Causality.restrict`. -/
def Causality.restrict (C : Causality M) (W : Opens M) : LocalCausality W where
  toLocalPrecausality := C.toPrecausality.restrict W
  le_of_lt := (C.old.restrict W).le_of_lt
  isOpen_lt_right := (C.old.restrict W).isOpen_lt_right
  isOpen_lt_left := (C.old.restrict W).isOpen_lt_left
  glues := Causal.Precausality.restrict_glues C.glues W

/-! ### `Causal.Morphism` -/

/-- 4. `LocalCausality.diagonal`. -/
def LocalCausality.diagonal (W : Opens M) : LocalCausality W where
  toLocalPrecausality := Causal.LocalPrecausality.diagonal W
  le_of_lt := (Causal.LocalCausality.diagonal W).le_of_lt
  isOpen_lt_right := (Causal.LocalCausality.diagonal W).isOpen_lt_right
  isOpen_lt_left := (Causal.LocalCausality.diagonal W).isOpen_lt_left
  glues := Causal.LocalPrecausality.diagonal_glues W

/-- 5. `LocalCausality.toSubtype`. -/
def LocalCausality.toSubtype {W : Opens M} (L : LocalCausality W) : Causality W where
  toPrecausality := L.toLocalPrecausality.toSubtype
  le_of_lt := L.old.toSubtype.le_of_lt
  isOpen_lt_right := L.old.toSubtype.isOpen_lt_right
  isOpen_lt_left := L.old.toSubtype.isOpen_lt_left
  glues := L.toLocalPrecausality.toSubtype_glues L.glues

/-- 6. `Causality.pullback`, **conditional**: `φ` is open. -/
def Causality.pullback (D : Causality M) {φ : N → M} (hφ : Continuous φ) (ho : IsOpenMap φ) :
    Causality N where
  toPrecausality := D.toPrecausality.pullback φ
  le_of_lt := (D.old.pullback hφ).le_of_lt
  isOpen_lt_right := (D.old.pullback hφ).isOpen_lt_right
  isOpen_lt_left := (D.old.pullback hφ).isOpen_lt_left
  glues := Causal.Precausality.pullback_glues ho D.glues

/-- The hypothesis holds where the paper uses the constructor: along a local homeomorphism. -/
def Causality.pullbackOfLocalHomeomorph (D : Causality M) {φ : N → M} (hφ : IsLocalHomeomorph φ) :
    Causality N :=
  D.pullback hφ.continuous hφ.isOpenMap

/-! ### `Causal.CausalIsoInvariance` -/

/-- 7. `Causality.transport`. -/
def Causality.transport (C : Causality M) (e : M ≃ₜ N) : Causality N where
  toPrecausality := C.toPrecausality.transport e
  le_of_lt := (C.old.transport e).le_of_lt
  isOpen_lt_right := (C.old.transport e).isOpen_lt_right
  isOpen_lt_left := (C.old.transport e).isOpen_lt_left
  glues := Causal.Precausality.transport_glues C.glues e

/-! ### `Causal.GXStructure` -/

/-- 8. `chartLocal`. -/
def chartLocal (D : Causality N) (e : OpenPartialHomeomorph M N) :
    LocalCausality (Causal.chartSource e) where
  toLocalPrecausality := D.toPrecausality.chartLocal e
  le_of_lt := (Causal.chartLocal D.old e).le_of_lt
  isOpen_lt_right := (Causal.chartLocal D.old e).isOpen_lt_right
  isOpen_lt_left := (Causal.chartLocal D.old e).isOpen_lt_left
  glues := Causal.Precausality.chartLocal_glues D.glues e

/-- 9. `Causality.chartTransport`: as in the library, the extension of `chartLocal`. Its field is
also given by its own lemma. -/
def Causality.chartTransport (D : Causality N) (e : OpenPartialHomeomorph M N) : Causality M :=
  (chartLocal D e).extend

example (D : Causality N) (e : OpenPartialHomeomorph M N) :
    (D.chartTransport e).toPrecausality.Glues :=
  Causal.Precausality.chartTransport_glues D.glues e

/-! ### `Causal.CurveComponents` -/

/-- 10. `Causality.relativeTo`: as in the library, the extension of the restriction. Its field is also
given by its own lemma. -/
def Causality.relativeTo (C : Causality M) (U : Opens M) : Causality M := (C.restrict U).extend

example (C : Causality M) (U : Opens M) : (C.relativeTo U).toPrecausality.Glues :=
  Causal.Precausality.relativeTo_glues C.glues U

/-! ### `Causal.LocalOfOpens` -/

/-- 11. `LocalCausality.ofOpens`. -/
def LocalCausality.ofOpens {W : Opens M} (C : Causality W) : LocalCausality W where
  toLocalPrecausality := Causal.LocalPrecausality.ofOpens C.toPrecausality
  le_of_lt := (Causal.LocalCausality.ofOpens C.old).le_of_lt
  isOpen_lt_right := (Causal.LocalCausality.ofOpens C.old).isOpen_lt_right
  isOpen_lt_left := (Causal.LocalCausality.ofOpens C.old).isOpen_lt_left
  glues := Causal.LocalPrecausality.ofOpens_glues C.glues

/-! ### The new constructors are the present ones -/

section Same

variable (C : Causality M) (D : Causality N) (W : Opens M)

example {ι : Type w} (U : ι → Opens M) (hU) (C : ι → Causality M) :
    (Causality.generated U hU C).old = Causal.Causality.generated U hU fun i => (C i).old := rfl
example (L : LocalCausality W) : L.extend.old = L.old.extend := rfl
example : (C.restrict W).old = C.old.restrict W := rfl
example : (LocalCausality.diagonal W).old = Causal.LocalCausality.diagonal W := rfl
example (L : LocalCausality W) : L.toSubtype.old = L.old.toSubtype := rfl
example {φ : N → M} (hφ : Continuous φ) (ho : IsOpenMap φ) :
    (C.pullback hφ ho).old = C.old.pullback hφ := rfl
example (e : M ≃ₜ N) : (C.transport e).old = C.old.transport e := rfl
example (e : OpenPartialHomeomorph M N) : (chartLocal D e).old = Causal.chartLocal D.old e := rfl
example (e : OpenPartialHomeomorph M N) :
    (D.chartTransport e).old = D.old.chartTransport e := rfl
example : (C.relativeTo W).old = C.old.relativeTo W := rfl
example (C : Causality W) :
    (LocalCausality.ofOpens C).old = Causal.LocalCausality.ofOpens C.old := rfl

end Same

/-! ### An instance: the hypotheses are met and the conclusion is not empty -/

/-- The diagonal causality of `ℝ`, as a causality with the field, moved by a translation, restricted
to an open set and extended back: a term of the new structure, by the new constructors only. -/
noncomputable def sample : Causality ℝ :=
  (((LocalCausality.diagonal (⊤ : Opens ℝ)).extend).transport (Homeomorph.addRight 1)).relativeTo
    ⟨Ioo 0 1, isOpen_Ioo⟩

/-- The covers do cut: a precausality that relates two components does not glue, so the field excludes
something and `restrict_glues` says something. -/
example (P : Causal.Precausality ℝ) (h : P.Glues) (A B : Opens ℝ) (hAB : Disjoint (A : Set ℝ) B)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ B) : ¬ P.le (A ⊔ B) x y := fun hxy =>
  Set.disjoint_left.1 hAB (((h (A ⊔ B)).mem_of_le_sup_of_disjoint hAB hx).1 hxy) hy

end Probe

/-! ### Each lemma stands before its site, and below `Causal.Causality` -/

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
    (``Causal.Causality.generated, ``Causal.Precausality.generated, ``Causal.Precausality.generated_glues),
    (``Causal.LocalCausality.extend, ``Causal.LocalPrecausality.extend, ``Causal.LocalPrecausality.extend_glues),
    (``Causal.Causality.restrict, ``Causal.Precausality.restrict, ``Causal.Precausality.restrict_glues),
    (``Causal.LocalCausality.diagonal, ``Causal.LocalPrecausality.diagonal, ``Causal.LocalPrecausality.diagonal_glues),
    (``Causal.LocalCausality.toSubtype, ``Causal.LocalPrecausality.toSubtype, ``Causal.LocalPrecausality.toSubtype_glues),
    (``Causal.Causality.pullback, ``Causal.Precausality.pullback, ``Causal.Precausality.pullback_glues),
    (``Causal.Causality.transport, ``Causal.Precausality.transport, ``Causal.Precausality.transport_glues),
    (``Causal.chartLocal, ``Causal.Precausality.chartLocal, ``Causal.Precausality.chartLocal_glues),
    (``Causal.Causality.chartTransport, ``Causal.Precausality.chartTransport, ``Causal.Precausality.chartTransport_glues),
    (``Causal.Causality.relativeTo, ``Causal.Precausality.relativeTo, ``Causal.Precausality.relativeTo_glues),
    (``Causal.LocalCausality.ofOpens, ``Causal.LocalPrecausality.ofOpens, ``Causal.LocalPrecausality.ofOpens_glues)]
  for (site, pre, lem) in sites do
    let some i := env.getModuleIdxFor? site | throwError "no module for {site}"
    let some j := env.getModuleIdxFor? lem | throwError "no module for {lem}"
    unless i == j do throwError "{lem} is not in the module of {site}"
    let some r ← findDeclarationRanges? site | throwError "no range for {site}"
    let some s ← findDeclarationRanges? lem | throwError "no range for {lem}"
    unless s.range.endPos.line < r.range.pos.line do throwError "{lem} stands below {site}"
    let D := deps env [lem] {}
    if D.contains ``Causal.Causality || D.contains ``Causal.LocalCausality then
      throwError "{lem} depends on Causality"
    let axs ← liftCoreM <| collectAxioms lem
    unless axs.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "{lem}: axioms {axs}"
    logInfo m!"{env.header.moduleNames[i.toNat]!}: {pre} :{s.range.pos.line} {lem} before :{r.range.pos.line} {site}"
