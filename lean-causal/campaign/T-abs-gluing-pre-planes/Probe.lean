import Causal.DiamondConfinement
import Causal.Ers482RestartSeparation
import Causal.Ers482Solution
import Causal.GHWithoutTarentin
import Causal.GalileoCurveForm
import Causal.GluingModels.NonMinimal
import Causal.Lines
import Causal.LoopFanEveryScale
import Causal.MeetsCauchyAntisymmetrySharp
import Causal.NoGluing.Arcs
import Causal.NotchedPlane
import Causal.OneWayMembrane
import Causal.OneWayMembraneChronal
import Causal.RationalJumpPlane

/-!
# Compile test of T-abs-gluing-pre-planes: the thirteen sites on a structure with the field `glues`

`Probe.Causality` is the structure of step 3 of `docs/GLUING-DESIGN.md`: the present one with one more
field. The twelve planes, arcs and fans of the group, and the new witness `Causal.twoWayLine`, are
rebuilt on it. `arcCausality` takes the continuity of the arcs; the four causalities of arcs pass it;
`cau82` and `cauSep` are built on the rebuilt lines, whose field they inherit. Forgetting the field gives
the present site back.

Then: the field refuses the arc causality of a jumping arc, so the hypothesis of `arcCausality` is needed;
the causality once built inside `exists_confining_not_locallyStronglyCausal` does not glue; the theorem
holds on the new structure. The last part checks, by the environment, that each lemma stands before its
site, in the site's module, and depends neither on it nor on any causality.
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

/-! ### The arcs: the hypothesis enters the signature -/

/-- 1. `arcCausality`, `Causal.GHWithoutTarentin`, with the continuity of the arcs. -/
def arcCausality {M : Type u} [TopologicalSpace M] {ι : Type v} (γ : ι → ℝ → M)
    (hγ : ∀ i, Continuous (γ i)) : Causality M where
  toPrecausality := Causal.arcPre γ
  le_of_lt := (Causal.arcCausality γ).le_of_lt
  isOpen_lt_right := (Causal.arcCausality γ).isOpen_lt_right
  isOpen_lt_left := (Causal.arcCausality γ).isOpen_lt_left
  glues := Causal.arcPre_glues hγ

example {M : Type u} [TopologicalSpace M] {ι : Type v} (γ : ι → ℝ → M) (hγ : ∀ i, Continuous (γ i)) :
    (arcCausality γ hγ).old = Causal.arcCausality γ := rfl

/-- The hypothesis is needed: no new causality has the relations of the jumping arc. -/
example : ¬ ∃ C : Causality ℝ, C.old = Causal.arcCausality Causal.GluingModels.jumpArc := by
  rintro ⟨C, hC⟩
  have h : C.toPrecausality = (Causal.arcCausality Causal.GluingModels.jumpArc).toPrecausality :=
    congrArg Causal.Causality.toPrecausality hC
  exact Causal.GluingModels.arcCausality_jumpArc_not_minimal
    (Causal.Precausality.absolutelyMinimal_iff.2 (h ▸ C.glues ⊤))

/-- The precausality of step 2 is the same. -/
example {M : Type u} [TopologicalSpace M] {ι : Type v} (γ : ι → ℝ → M) :
    Causal.arcPre γ = Causal.NoGluing.arcPrecausality γ := rfl

/-- 2. `forkCausality`, `Causal.GHWithoutTarentin`. -/
noncomputable def forkCausality : Causality Causal.forkSet := arcCausality Causal.forkγ Causal.continuous_forkγ

example : forkCausality.old = Causal.forkCausality := rfl
example : forkCausality.toPrecausality = Causal.forkPrecausality := rfl

/-- 3. `loopFan`, `Causal.GHWithoutTarentin`. -/
noncomputable def loopFan : Causality Causal.loopSet := arcCausality Causal.loopγ Causal.continuous_loopγ

example : loopFan.old = Causal.loopFan := rfl
example : loopFan.toPrecausality = Causal.loopFanPre := rfl

/-- 4. `scaledFan`, `Causal.LoopFanEveryScale`. -/
noncomputable def scaledFan : Causality Causal.scaledFanSet := arcCausality Causal.scaledFanγ Causal.continuous_scaledFanγ

example : scaledFan.old = Causal.scaledFan := rfl
example : scaledFan.toPrecausality = Causal.scaledFanPre := rfl

/-- 5. `rayCircle`, `Causal.MeetsCauchyAntisymmetrySharp`. -/
noncomputable def rayCircle : Causality Causal.rayCircleSet := arcCausality Causal.rayCircleγ Causal.continuous_rayCircleγ

example : rayCircle.old = Causal.rayCircle := rfl
example : rayCircle.toPrecausality = Causal.rayCirclePre := rfl

/-! ### The planes, Galileo's curve form, the two-way line -/

/-- 6. `rationalJumpPlane`, `Causal.RationalJumpPlane`. -/
def rationalJumpPlane : Causality (ℝ × ℝ) where
  toPrecausality := Causal.rationalJumpPlanePre
  le_of_lt := Causal.rationalJumpPlane.le_of_lt
  isOpen_lt_right := Causal.rationalJumpPlane.isOpen_lt_right
  isOpen_lt_left := Causal.rationalJumpPlane.isOpen_lt_left
  glues := Causal.rationalJumpPlanePre_glues

example : rationalJumpPlane.old = Causal.rationalJumpPlane := rfl

/-- 7. `notchedCausality`, `Causal.NotchedPlane`. -/
def notchedCausality : Causality Causal.notchedPlane where
  toPrecausality := Causal.notchedPrecausality
  le_of_lt := Causal.notchedCausality.le_of_lt
  isOpen_lt_right := Causal.notchedCausality.isOpen_lt_right
  isOpen_lt_left := Causal.notchedCausality.isOpen_lt_left
  glues := Causal.notchedPrecausality_glues

example : notchedCausality.old = Causal.notchedCausality := rfl

/-- 8. `oneWayMembrane`, `Causal.OneWayMembrane`. -/
def oneWayMembrane : Causality (ℝ × ℝ) where
  toPrecausality := Causal.oneWayMembranePre
  le_of_lt := Causal.oneWayMembrane.le_of_lt
  isOpen_lt_right := Causal.oneWayMembrane.isOpen_lt_right
  isOpen_lt_left := Causal.oneWayMembrane.isOpen_lt_left
  glues := Causal.oneWayMembranePre_glues

example : oneWayMembrane.old = Causal.oneWayMembrane := rfl

/-- 9. `chronalMembrane`, `Causal.OneWayMembraneChronal`. -/
def chronalMembrane : Causality (ℝ × ℝ) where
  toPrecausality := Causal.chronalMembranePre
  le_of_lt := Causal.chronalMembrane.le_of_lt
  isOpen_lt_right := Causal.chronalMembrane.isOpen_lt_right
  isOpen_lt_left := Causal.chronalMembrane.isOpen_lt_left
  glues := Causal.chronalMembranePre_glues

example : chronalMembrane.old = Causal.chronalMembrane := rfl

/-- 10. `galileoCurve`, `Causal.GalileoCurveForm`. -/
def galileoCurve (n : ℕ) : Causality (ℝ × (Fin n → ℝ)) where
  toPrecausality := Causal.galileoCurvePre n
  le_of_lt := (Causal.galileoCurve n).le_of_lt
  isOpen_lt_right := (Causal.galileoCurve n).isOpen_lt_right
  isOpen_lt_left := (Causal.galileoCurve n).isOpen_lt_left
  glues := Causal.galileoCurvePre_glues n

example (n : ℕ) : (galileoCurve n).old = Causal.galileoCurve n := rfl

/-- 11. `twoWayLine`, `Causal.DiamondConfinement`. -/
def twoWayLine : Causality ℝ where
  toPrecausality := Causal.twoWayLinePre
  le_of_lt := Causal.twoWayLine.le_of_lt
  isOpen_lt_right := Causal.twoWayLine.isOpen_lt_right
  isOpen_lt_left := Causal.twoWayLine.isOpen_lt_left
  glues := Causal.twoWayLinePre_glues

example : twoWayLine.old = Causal.twoWayLine := rfl

/-! ### The two causalities that follow a solution: they inherit the field of the lines -/

def timelikeLine : Causality ℝ where
  toPrecausality := Causal.timelikeLinePre
  le_of_lt := Causal.timelikeLine.le_of_lt
  isOpen_lt_right := Causal.timelikeLine.isOpen_lt_right
  isOpen_lt_left := Causal.timelikeLine.isOpen_lt_left
  glues := Causal.timelikeLinePre_glues

def spacelikeLine : Causality ℝ where
  toPrecausality := Causal.spacelikeLinePre
  le_of_lt := Causal.spacelikeLine.le_of_lt
  isOpen_lt_right := Causal.spacelikeLine.isOpen_lt_right
  isOpen_lt_left := Causal.spacelikeLine.isOpen_lt_left
  glues := Causal.spacelikeLinePre_glues

/-- 12. `cau82`, `Causal.Ers482Solution`. -/
def cau82 : (ℝ → ℝ) → Causality ℝ := fun _ => timelikeLine

example (u : ℝ → ℝ) : (cau82 u).old = Causal.Ers482Witness.cau82 u := rfl
example (u : ℝ → ℝ) : (cau82 u).toPrecausality = Causal.Ers482Witness.cau82Pre u := rfl

open Classical in
/-- 13. `cauSep`, `Causal.Ers482RestartSeparation`. -/
noncomputable def cauSep : (ℝ → ℝ) → Causality ℝ := fun u =>
  if u = id ∨ ∃ a ∈ Ioc (0 : ℝ) 1, u = Causal.Ers482Separation.mark a then timelikeLine
  else spacelikeLine

example (u : ℝ → ℝ) : (cauSep u).old = Causal.Ers482Separation.cauSep u := by
  unfold cauSep Causal.Ers482Separation.cauSep
  split_ifs <;> rfl

/-- The field, from the lemma of the module. -/
example (u : ℝ → ℝ) : (Causal.Ers482Separation.cauSep u).toPrecausality.Glues :=
  Causal.Ers482Separation.cauSep_toPrecausality u ▸ Causal.Ers482Separation.cauSepPre_glues u

/-! ### The witness of `Causal.DiamondConfinement` -/

/-- The precausality once built inside `exists_confining_not_locallyStronglyCausal`: any two points of
`U` are related. -/
def oldWitness : Causal.Precausality ℝ where
  le U x y := x ∈ U ∧ y ∈ U
  lt _ _ _ := False
  le_mem_left h := h.1
  le_mem_right h := h.2
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := ⟨hx, hx⟩
  le_trans h₁ h₂ := ⟨h₁.1, h₂.2⟩
  lt_trans h _ := h
  le_mono h _ _ h' := ⟨h h'.1, h h'.2⟩
  lt_mono _ _ _ h' := h'

/-- **It does not glue**: on `]0, 1[ ∪ ]2, 3[`, covered by the two intervals, no chain from `1/2` leaves
`]0, 1[`. -/
theorem oldWitness_not_glues : ¬ oldWitness.Glues := by
  intro h
  let A : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
  let B : Opens ℝ := ⟨Ioo 2 3, isOpen_Ioo⟩
  have hc := (h (A ⊔ B) {A, B} (fun x hx => by
    rcases hx with hx | hx
    · exact ⟨A, Or.inl rfl, hx⟩
    · exact ⟨B, Or.inr rfl, hx⟩) (A ⊔ B) le_rfl (1 / 2) (5 / 2)).1
    ⟨Or.inl ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩⟩
  have key : ∀ z, TransGen (fun a b => ∃ O ∈ ({A, B} : Set (Opens ℝ)),
      oldWitness.le ((A ⊔ B) ⊓ O) a b) (1 / 2) z → z < 1 := by
    intro z hz
    induction hz with
    | single hs =>
      obtain ⟨O, hO | hO, hs⟩ := hs <;> subst hO
      · exact hs.2.2.2
      · exact absurd (show (2 : ℝ) < 1 / 2 from hs.1.2.1) (by norm_num)
    | tail _ hs ih =>
      obtain ⟨O, hO | hO, hs⟩ := hs <;> subst hO
      · exact hs.2.2.2
      · exact absurd (show (2 : ℝ) < _ from hs.1.2.1) (by linarith)
  exact absurd (key _ hc) (by norm_num)

/-- The statement of `exists_confining_not_locallyStronglyCausal` holds on the new structure. -/
example : ∃ D : Causality ℝ, (∀ p : ℝ, ∀ N ∈ 𝓝 p, ∃ Ũ : Opens ℝ, p ∈ Ũ ∧ (Ũ : Set ℝ) ⊆ N ∧
      ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V,
        IsCompact (closure (D.old.Iplus Ũ {x} ∩ D.old.Iminus Ũ {y})) ∧
        closure (D.old.Iplus Ũ {x} ∩ D.old.Iminus Ũ {y}) ⊆ Ũ) ∧ ¬ D.old.LocallyStronglyCausal := by
  have hI : ∀ (U : Opens ℝ) (x y : ℝ),
      twoWayLine.old.Iplus U {x} ∩ twoWayLine.old.Iminus U {y} = ∅ := by
    intro U x y
    ext z
    simp only [mem_inter_iff, Causal.Precausality.mem_Iplus_singleton, mem_empty_iff_false, iff_false]
    exact fun h => h.1
  refine ⟨twoWayLine, fun p N hN => ⟨⟨interior N, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hN,
    interior_subset, univ, Filter.univ_mem, fun x _ y _ => ?_⟩, ?_⟩
  · rw [hI, closure_empty]
    exact ⟨isCompact_empty, empty_subset _⟩
  · exact Causal.twoWayLine_not_locallyStronglyCausal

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
    (``Causal.arcCausality, ``Causal.arcPre, ``Causal.arcPre_glues),
    (``Causal.forkCausality, ``Causal.forkPrecausality, ``Causal.forkPrecausality_glues),
    (``Causal.loopFan, ``Causal.loopFanPre, ``Causal.loopFanPre_glues),
    (``Causal.scaledFan, ``Causal.scaledFanPre, ``Causal.scaledFanPre_glues),
    (``Causal.rayCircle, ``Causal.rayCirclePre, ``Causal.rayCirclePre_glues),
    (``Causal.rationalJumpPlane, ``Causal.rationalJumpPlanePre, ``Causal.rationalJumpPlanePre_glues),
    (``Causal.notchedCausality, ``Causal.notchedPrecausality, ``Causal.notchedPrecausality_glues),
    (``Causal.oneWayMembrane, ``Causal.oneWayMembranePre, ``Causal.oneWayMembranePre_glues),
    (``Causal.chronalMembrane, ``Causal.chronalMembranePre, ``Causal.chronalMembranePre_glues),
    (``Causal.Ers482Witness.cau82, ``Causal.Ers482Witness.cau82Pre, ``Causal.Ers482Witness.cau82Pre_glues),
    (``Causal.Ers482Separation.cauSep, ``Causal.Ers482Separation.cauSepPre, ``Causal.Ers482Separation.cauSepPre_glues),
    (``Causal.galileoCurve, ``Causal.galileoCurvePre, ``Causal.galileoCurvePre_glues),
    (``Causal.twoWayLine, ``Causal.twoWayLinePre, ``Causal.twoWayLinePre_glues)]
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
