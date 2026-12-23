import CausalScaffold.GerochCauchy
import CausalScaffold.GluingModels.ModelScaffold
import Causal.GluingModels.ModelStatic
import Causal.PlainnessModels.Lorentzian

/-!
# Compile test of T-abs-gluing-pre-static: the nine sites on a structure with the field `glues`

`Probe.Causality` is the structure of step 3 of `docs/GLUING-DESIGN.md`: the present one with one more
field. The seven strict sites of the group and the two of the scaffold are rebuilt on it.
`spokesCausality` takes the hypothesis that `A` is a cone; `minkowski`, `massive`, `cosmicString`,
`slopeCone` and `chronoMinkowski` inherit the field from their constructor. Forgetting the field gives the
present site back.

Then: the field refuses the spokes along a single point, so the hypothesis of `spokesCausality` cannot be
dropped; and the reflexive chronological precausality of one that does not glue need not glue. The last part checks, by
the environment, that each lemma stands before its site, in the site's module, and depends neither on it
nor on any causality.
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

/-! ### Static spacetimes -/

/-- 1. `staticCausality`, `Causal.Static`. -/
def staticCausality (X : Type u) [MetricSpace X] [Causal.GeodesicSpace X] : Causality (ℝ × X) where
  toPrecausality := Causal.staticPre X
  le_of_lt := (Causal.staticCausality X).le_of_lt
  isOpen_lt_right := (Causal.staticCausality X).isOpen_lt_right
  isOpen_lt_left := (Causal.staticCausality X).isOpen_lt_left
  glues := Causal.staticPre_glues

example (X : Type u) [MetricSpace X] [Causal.GeodesicSpace X] :
    (staticCausality X).old = Causal.staticCausality X := rfl

/-- 2. `minkowski`, `Causal.Minkowski`. -/
noncomputable abbrev minkowski (n : ℕ) : Causality (Causal.Minkowski n) :=
  staticCausality (EuclideanSpace ℝ (Fin n))

example (n : ℕ) : (minkowski n).old = Causal.minkowski n := rfl
example (n : ℕ) : (minkowski n).toPrecausality = Causal.minkowskiPre n := rfl

/-- 3. `massive`, `Causal.Model.Massive`. -/
noncomputable abbrev massive (α : ℝ) [Fact (0 < α)] : Causality (Causal.Massive α) :=
  staticCausality (Causal.Cone α)

example (α : ℝ) [Fact (0 < α)] : (massive α).old = Causal.massive α := rfl
example (α : ℝ) [Fact (0 < α)] : (massive α).toPrecausality = Causal.massivePre α := rfl

/-- 4. `cosmicString`, `Causal.Model.EAlphaCauchy`. -/
noncomputable abbrev cosmicString (α : ℝ) [Fact (0 < α)] : Causality (Causal.CosmicString α) :=
  staticCausality (Causal.StringSpace α)

example (α : ℝ) [Fact (0 < α)] : (cosmicString α).old = Causal.cosmicString α := rfl
example (α : ℝ) [Fact (0 < α)] : (cosmicString α).toPrecausality = Causal.cosmicStringPre α := rfl

/-- The transport of group 1. -/
def transport {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] (C : Causality M)
    (e : M ≃ₜ N) : Causality N where
  toPrecausality := C.toPrecausality.transport e
  le_of_lt := (C.old.transport e).le_of_lt
  isOpen_lt_right := (C.old.transport e).isOpen_lt_right
  isOpen_lt_left := (C.old.transport e).isOpen_lt_left
  glues := Causal.Precausality.transport_glues C.glues e

/-- 5. `slopeCone`, `Causal.Model.QuasilinearOneSided`: the field by the transport. -/
noncomputable def slopeCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ)
    (hδ : 0 < δ) : Causality (ℝ × E) :=
  transport (staticCausality E) (Causal.slopeScale E δ hδ)

example (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ) (hδ : 0 < δ) :
    (slopeCone E δ hδ).old = Causal.slopeCone E δ hδ := rfl
example (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ) (hδ : 0 < δ) :
    (slopeCone E δ hδ).toPrecausality = Causal.slopeConePre E δ hδ := rfl

/-! ### Lipschitz metrics -/

/-- 6. `LipschitzMetric.causality`, `Causal.PlainnessModels.LipschitzModel`. -/
def lipschitz {n : ℕ} (L : Causal.LipschitzMetric n) : Causality (Causal.Minkowski n) where
  toPrecausality := L.precausality
  le_of_lt := (L.causality).le_of_lt
  isOpen_lt_right := (L.causality).isOpen_lt_right
  isOpen_lt_left := (L.causality).isOpen_lt_left
  glues := L.precausality_glues

example {n : ℕ} (L : Causal.LipschitzMetric n) : (lipschitz L).old = L.causality := rfl

/-! ### The spokes: the hypothesis enters the signature -/

/-- 7. `spokesCausality`, `Causal.KBorelien`, along a cone. -/
noncomputable def spokesCausality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E)
    (hA : ∀ z ∈ A, ∀ c : ℝ, 0 < c → c • z ∈ A) : Causality (ℝ × E) where
  toPrecausality := Causal.spokesPrecausality A
  le_of_lt := (Causal.spokesCausality A).le_of_lt
  isOpen_lt_right := (Causal.spokesCausality A).isOpen_lt_right
  isOpen_lt_left := (Causal.spokesCausality A).isOpen_lt_left
  glues := Causal.spokesPrecausality_glues fun z hz c hc _ => hA z hz c hc

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E)
    (hA : ∀ z ∈ A, ∀ c : ℝ, 0 < c → c • z ∈ A) :
    (spokesCausality A hA).old = Causal.spokesCausality A := rfl

/-- The witness of `rem:K_borelien` satisfies the hypothesis. -/
example (T : Set ℝ) : (spokesCausality (Causal.coneOver T)
    fun _ hz _ hc => Causal.coneOver_smul hz hc).old = Causal.spokesCausality (Causal.coneOver T) := rfl

/-- **Spokes along the single point `1` of `ℝ` do not glue**: covered by `{x > 1/3}` and `{x < 1/2}`, no
chain leads from `(0, 1)` to `(0, 0)`, since only `(0, 1)` starts a spoke. -/
theorem spokes_singleton_not_glues : ¬ (Causal.spokesPrecausality ({1} : Set ℝ)).Glues := by
  intro h
  let A : Opens (ℝ × ℝ) := ⟨{p | 1 / 3 < p.2}, isOpen_lt continuous_const continuous_snd⟩
  let B : Opens (ℝ × ℝ) := ⟨{p | p.2 < 1 / 2}, isOpen_lt continuous_snd continuous_const⟩
  have hc := (h ⊤ {A, B} (fun p _ => by
    rcases lt_or_ge (1 / 3 : ℝ) p.2 with hp | hp
    · exact ⟨A, Or.inl rfl, hp⟩
    · exact ⟨B, Or.inr rfl, show p.2 < 1 / 2 by linarith⟩) ⊤ le_rfl (0, 1) (0, 0)).1
    (Or.inr ⟨(0, 1), (0, 0), Or.inl ⟨rfl, trivial⟩,
      ⟨rfl, rfl, rfl, 0, ⟨le_rfl, zero_le_one⟩, by simp, fun _ _ => trivial⟩,
      Or.inl ⟨rfl, trivial⟩⟩)
  have step : ∀ a b : ℝ × ℝ, (∃ O ∈ ({A, B} : Set (Opens (ℝ × ℝ))),
      (Causal.spokesPrecausality ({1} : Set ℝ)).le (⊤ ⊓ O) a b) →
      (0 ≤ a.1 ∧ (a.1 = 0 → 1 / 3 < a.2)) → (0 ≤ b.1 ∧ (b.1 = 0 → 1 / 3 < b.2)) := by
    rintro a b ⟨O, hO, hab⟩ ⟨ha0, ha⟩
    have hle : a.1 ≤ b.1 := Causal.Spokes.le.fst_le hab
    refine ⟨ha0.trans hle, fun hb => ?_⟩
    have ha1 : a.1 = 0 := le_antisymm (hle.trans hb.le) ha0
    rcases hab with hab | ⟨x, y, hax, hxy, hyb⟩
    · rw [← hab.eq_of_fst_eq (ha1.trans hb.symm)]; exact ha ha1
    · rw [← hyb.eq_of_fst_eq (hxy.2.1.trans hb.symm)]
      obtain ⟨-, hy, hx1, c, hc, hyx, hseg⟩ := hxy
      have hx1 : x.2 = 1 := hx1
      rcases hO with rfl | rfl
      · have : (1 / 3 : ℝ) < c • x.2 := (hseg c ⟨le_rfl, hc.2⟩).2
        rwa [hyx]
      · have : (1 : ℝ) • x.2 < 1 / 2 := (hseg 1 ⟨hc.2, le_rfl⟩).2
        rw [hx1] at this
        norm_num at this
  have key : ∀ z, TransGen (fun a b => ∃ O ∈ ({A, B} : Set (Opens (ℝ × ℝ))),
      (Causal.spokesPrecausality ({1} : Set ℝ)).le (⊤ ⊓ O) a b) (0, 1) z →
      (0 ≤ z.1 ∧ (z.1 = 0 → 1 / 3 < z.2)) := by
    intro z hz
    induction hz with
    | single hs => exact step _ _ hs ⟨le_rfl, fun _ => by norm_num⟩
    | tail _ hs ih => exact step _ _ hs ih
  have := (key _ hc).2 rfl
  norm_num at this

/-- The hypothesis cannot be dropped: no new causality has the relations of these spokes. -/
example : ¬ ∃ C : Causality (ℝ × ℝ), C.old = Causal.spokesCausality ({1} : Set ℝ) := by
  rintro ⟨C, hC⟩
  have h : C.toPrecausality = Causal.spokesPrecausality ({1} : Set ℝ) :=
    congrArg Causal.Causality.toPrecausality hC
  exact spokes_singleton_not_glues (h ▸ C.glues)

/-! ### The scaffold -/

/-- 8. `Causality.reflChrono`, `CausalScaffold.GerochCauchy`: the field from that of the source. -/
def reflChrono {M : Type u} [TopologicalSpace M] (C : Causality M) : Causality M where
  toPrecausality := C.toPrecausality.reflChrono
  le_of_lt := (C.old.reflChrono).le_of_lt
  isOpen_lt_right := (C.old.reflChrono).isOpen_lt_right
  isOpen_lt_left := (C.old.reflChrono).isOpen_lt_left
  glues := Causal.Precausality.reflChrono_glues C.glues

example {M : Type u} [TopologicalSpace M] (C : Causality M) :
    (reflChrono C).old = C.old.reflChrono := rfl

/-- 9. `chronoMinkowski`, `CausalScaffold.GerochCauchy`. -/
noncomputable abbrev chronoMinkowski (n : ℕ) : Causality (Causal.Minkowski n) := reflChrono (minkowski n)

example (n : ℕ) : (chronoMinkowski n).old = Causal.chronoMinkowski n := rfl
example (n : ℕ) : (chronoMinkowski n).toPrecausality = Causal.chronoMinkowskiPre n := rfl

/-- Any two points of `U` related, for both relations: a source that does not glue. -/
def related : Causal.Precausality ℝ where
  le U x y := x ∈ U ∧ y ∈ U
  lt U x y := x ∈ U ∧ y ∈ U
  le_mem_left h := h.1
  le_mem_right h := h.2
  lt_mem_left h := h.1
  lt_mem_right h := h.2
  le_refl hx := ⟨hx, hx⟩
  le_trans h₁ h₂ := ⟨h₁.1, h₂.2⟩
  lt_trans h₁ h₂ := ⟨h₁.1, h₂.2⟩
  le_mono h _ _ h' := ⟨h h'.1, h h'.2⟩
  lt_mono h _ _ h' := ⟨h h'.1, h h'.2⟩

/-- The hypothesis of `reflChrono_glues` cannot be dropped. -/
theorem reflChrono_related_not_glues : ¬ related.reflChrono.Glues := by
  intro h
  let A : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
  let B : Opens ℝ := ⟨Ioo 2 3, isOpen_Ioo⟩
  have hc := (h (A ⊔ B) {A, B} (fun x hx => by
    rcases hx with hx | hx
    · exact ⟨A, Or.inl rfl, hx⟩
    · exact ⟨B, Or.inr rfl, hx⟩) (A ⊔ B) le_rfl (1 / 2) (5 / 2)).2
    ⟨Or.inl ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩⟩
  have key : ∀ z, TransGen (fun a b => ∃ O ∈ ({A, B} : Set (Opens ℝ)),
      related.lt ((A ⊔ B) ⊓ O) a b) (1 / 2) z → z < 1 := by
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

/-! ### A corollary: Lipschitz metrics on every open set -/

/-- `LipschitzMetric.absolutelyMinimal` was gluing on `M` only. -/
example {n : ℕ} (L : Causal.LipschitzMetric n) (W : Opens (Causal.Minkowski n)) :
    L.causality.AbsolutelyMinimalOn W := L.precausality_glues W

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
    (``Causal.staticCausality, ``Causal.staticPre, ``Causal.staticPre_glues),
    (``Causal.minkowski, ``Causal.minkowskiPre, ``Causal.minkowskiPre_glues),
    (``Causal.massive, ``Causal.massivePre, ``Causal.massivePre_glues),
    (``Causal.cosmicString, ``Causal.cosmicStringPre, ``Causal.cosmicStringPre_glues),
    (``Causal.slopeCone, ``Causal.slopeConePre, ``Causal.slopeConePre_glues),
    (``Causal.LipschitzMetric.causality, ``Causal.LipschitzMetric.precausality, ``Causal.LipschitzMetric.precausality_glues),
    (``Causal.spokesCausality, ``Causal.spokesPrecausality, ``Causal.spokesPrecausality_glues),
    (``Causal.Causality.reflChrono, ``Causal.Precausality.reflChrono, ``Causal.Precausality.reflChrono_glues),
    (``Causal.chronoMinkowski, ``Causal.chronoMinkowskiPre, ``Causal.chronoMinkowskiPre_glues)]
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
