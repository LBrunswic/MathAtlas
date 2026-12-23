import Causal.GluingModels.Tools
import Causal.LineDevelopment
import Causal.SchwCausalLemmas
import Causal.NoGluing.Curves

/-!
# The relation of any two points of an open set: a precausality, and where it glues

Programme target `T-abs-gluing-retype-chains` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). No label is certified by this file. It serves `lem:past_BTZ` — `ETT.tex:1515` (the line
development on a circle) and Sbierski's 1507.00601 Def 2.14 and Step 1 of Thm 3.1
(`Causal.SchwCausalLemmas`).

> The objects that do not glue are restated as statements about precausalities. Their findings are
> kept as history and none is retired. (DEC-309, `lean-causal/docs/GLUING-DESIGN.md:14`)

* **`NoGluing.LineDevelopment.allRelated X`** — `x ≤_U y` and `x ≪_U y` iff `x, y ∈ U`. Its open
  chronology is `allRelated_openChronology`; its causal and chronal curves are the continuous maps
  (`allRelated_causalCurveOn_iff`, `allRelated_chronalCurveOn_iff`).
* **It glues iff `X` is preirreducible** (any two non-empty open sets meet),
  `allRelated_glues_iff`; so it does not glue on a Hausdorff space with two points
  (`allRelated_not_glues`), `ℝ` and the circle included.
* **`NoGluing.LineDevelopment.allRelatedCausality X`** — the causality, kept on a preirreducible `X`.
  The three-point space `ForkPoint` is one, so `forkPoint_leaving_futureExtensible` stays a statement
  about a causality, which glues.
* The restated theorems: `circle_line`, `allRelated_chronallySeparated_not_iff`, both with the open
  chronology as first conjunct, and `curveNestedOn_allRelated`. The other half of the old theorems on
  `allRelated`, the coarse space's, is `NoGluing.ChainsInextensibleNested`.
* **Copied predicates**: `ChronallySeparatedOn`, `ChronallySeparated` (of `Causal.SchwCausalLemmas`),
  with their bridges. `Precausality.inextensible_of_not_tendsto` is
  `Causal.LineDevelopment.inextensible_of_not_tendsto` for a precausality, with a direct proof.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `X` a topological space | no separation axiom, except in the refutations |
| the circle `ℝ/Pℤ` | ✓ `0 < P`, as in `Causal.LineDevelopment` |

## SCOPE (disclosed)

* `circle_line` and `allRelated_chronallySeparated_not_iff` are about precausalities. The circle has
  a version on a causality, `NoGluing.LineDevelopment.pathRelated_circle_line`
  (`NoGluing.ChainsPathRelated`). For the second, `puncturedChronology_chronallySeparated_not_iff`
  (`Causal.PuncturedChronologyClaims`) shows that the reformulation of Def 2.14 needs causal
  arc-connectedness of a causality that glues, too.
* When the field `glues` exists, `allRelatedCausality` takes `allRelated_glues` for it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Filter Topology TopologicalSpace Function Relation

universe u

variable {M : Type u} [TopologicalSpace M]

/-! ### Two general facts on precausalities -/

namespace Precausality

variable {P : Precausality M} {W : Opens M} {c : ℝ → M}

/-- **A causal curve over `ℝ` with no limit at `±∞` is inextensible**, for a precausality. A strict
extension `c' ∘ φ = c` has a new parameter `t'` beyond an end of the interval `φ(ℝ)`; `c'` is
continuous at that end, so `c` has a limit there. -/
theorem inextensible_of_not_tendsto (hc : P.CausalCurveIn W univ c)
    (htop : ∀ x ∈ W, ¬ Tendsto c atTop (𝓝 x)) (hbot : ∀ x ∈ W, ¬ Tendsto c atBot (𝓝 x)) :
    P.Inextensible W univ c := by
  refine ⟨hc, ?_⟩
  rintro ⟨I', c', hs⟩
  obtain ⟨φ, hφ, hmaps, hoc, heq⟩ := hs.reparam
  obtain ⟨t', ht', hnew⟩ := hs.grows
  have hmono : Monotone φ := fun a b hab => hφ.monotoneOn trivial trivial hab
  have hnot : t' ∉ φ '' univ := by
    rintro ⟨t, -, rfl⟩
    exact hnew t trivial (heq t trivial)
  have hmem : ∀ t, φ t ∈ I' := fun t => hmaps trivial
  rcases lt_or_ge t' (φ 0) with h0 | h0
  · have hbelow : ∀ t, t' < φ t := fun t => by
      by_contra h
      exact hnot (hoc.out (mem_image_of_mem φ trivial) (mem_image_of_mem φ trivial)
        ⟨not_lt.1 h, h0.le⟩)
    have hbdd : BddBelow (range φ) := ⟨t', by rintro _ ⟨t, rfl⟩; exact (hbelow t).le⟩
    have hle : ∀ t, ⨅ i, φ i ≤ φ t := fun t => ciInf_le hbdd t
    have hinf : (⨅ i, φ i) ∈ I' :=
      hs.curve.ordConnected.out ht' (hmem 0) ⟨le_ciInf fun t => (hbelow t).le, hle 0⟩
    have hlim : Tendsto φ atBot (𝓝[Icc (⨅ i, φ i) (φ 0)] (⨅ i, φ i)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_atBot_ciInf hmono hbdd,
        (eventually_le_atBot 0).mono fun t ht => ⟨hle t, hmono ht⟩⟩
    refine hbot _ (hs.curve.mem hinf) (Tendsto.congr (fun t => heq t trivial)
      (Tendsto.comp ((hs.curve.continuousOn_Icc hinf (hmem 0)) _ ⟨le_rfl, hle 0⟩) hlim))
  · have habove : ∀ t, φ t < t' := fun t => by
      by_contra h
      exact hnot (hoc.out (mem_image_of_mem φ trivial) (mem_image_of_mem φ trivial)
        ⟨h0, not_lt.1 h⟩)
    have hbdd : BddAbove (range φ) := ⟨t', by rintro _ ⟨t, rfl⟩; exact (habove t).le⟩
    have hle : ∀ t, φ t ≤ ⨆ i, φ i := fun t => le_ciSup hbdd t
    have hsup : (⨆ i, φ i) ∈ I' :=
      hs.curve.ordConnected.out (hmem 0) ht' ⟨hle 0, ciSup_le fun t => (habove t).le⟩
    have hlim : Tendsto φ atTop (𝓝[Icc (φ 0) (⨆ i, φ i)] (⨆ i, φ i)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_atTop_ciSup hmono hbdd,
        (eventually_ge_atTop 0).mono fun t ht => ⟨hmono ht, hle t⟩⟩
    refine htop _ (hs.curve.mem hsup) (Tendsto.congr (fun t => heq t trivial)
      (Tendsto.comp ((hs.curve.continuousOn_Icc (hmem 0) hsup) _ ⟨hle 0, le_rfl⟩) hlim))

section Separated

variable (P : Precausality M)

/-- Sbierski 1507.00601 Def 2.14 in ETT: `A` and `B` are *timelike separated by `K`* in the
spacetime `W` if every chronal curve of `W` over `[0, 1]`, future or past (a chronal curve of `P`
or of `P.dual`), from `A` to `B` meets `K`. -/
def ChronallySeparatedOn (W : Opens M) (K A B : Set M) : Prop :=
  ∀ σ : ℝ → M, (P.ChronalCurveOn W σ 0 1 ∨ P.dual.ChronalCurveOn W σ 0 1) → σ 0 ∈ A → σ 1 ∈ B →
    ∃ s ∈ Icc (0 : ℝ) 1, σ s ∈ K

/-- Def 2.14 for the spacetime `M` itself. -/
def ChronallySeparated (K A B : Set M) : Prop := P.ChronallySeparatedOn ⊤ K A B

end Separated

end Precausality

namespace Causality

variable (C : Causality M)

theorem chronallySeparatedOn_iff_toPrecausality (W : Opens M) (K A B : Set M) :
    C.ChronallySeparatedOn W K A B ↔ C.toPrecausality.ChronallySeparatedOn W K A B := Iff.rfl

theorem chronallySeparated_iff_toPrecausality (K A B : Set M) :
    C.ChronallySeparated K A B ↔ C.toPrecausality.ChronallySeparated K A B := Iff.rfl

end Causality

namespace NoGluing

namespace LineDevelopment

/-! ### The precausality -/

/-- **The precausality relating every two points** of an open set: not causal as soon as
two points differ; every continuous map is a causal curve of it. It has an open chronology
(`allRelated_openChronology`), and glues iff `X` is preirreducible (`allRelated_glues_iff`). -/
def allRelated (X : Type*) [TopologicalSpace X] : Precausality X where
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

theorem allRelated_openChronology (X : Type*) [TopologicalSpace X] :
    (allRelated X).OpenChronology where
  le_of_lt h := h
  isOpen_lt_right U x := by
    show IsOpen {y | x ∈ U ∧ y ∈ U}
    by_cases hx : x ∈ U
    · simpa [hx] using U.isOpen
    · simp [hx]
  isOpen_lt_left U x := by
    show IsOpen {y | y ∈ U ∧ x ∈ U}
    by_cases hx : x ∈ U
    · simpa [hx] using U.isOpen
    · simp [hx]

/-! ### Where it glues -/

/-- On a preirreducible space two members of a cover meet inside any non-empty open set, so two links
join any two of its points. -/
theorem allRelated_glues (X : Type*) [TopologicalSpace X] [PreirreducibleSpace X] :
    (allRelated X).Glues := by
  intro W S hS V hVW x y
  have key : x ∈ V ∧ y ∈ V → TransGen (fun a b => ∃ O ∈ S, a ∈ V ⊓ O ∧ b ∈ V ⊓ O) x y := by
    rintro ⟨hx, hy⟩
    obtain ⟨O₁, hO₁, hx₁⟩ := hS x (hVW hx)
    obtain ⟨O₂, hO₂, hy₂⟩ := hS y (hVW hy)
    obtain ⟨z, hz₁, hz₂⟩ := nonempty_preirreducible_inter (V ⊓ O₁).isOpen (V ⊓ O₂).isOpen
      ⟨x, hx, hx₁⟩ ⟨y, hy, hy₂⟩
    exact (TransGen.single ⟨O₁, hO₁, ⟨hx, hx₁⟩, hz₁⟩).tail ⟨O₂, hO₂, hz₂, ⟨hy, hy₂⟩⟩
  exact ⟨key, key⟩

/-- **`allRelated X` glues iff `X` is preirreducible**: two disjoint open sets cover their union, and
a chain with links inside one of them stays in it. -/
theorem allRelated_glues_iff (X : Type*) [TopologicalSpace X] :
    (allRelated X).Glues ↔ PreirreducibleSpace X := by
  refine ⟨fun h => ⟨fun u v hu hv hxu hyv => ?_⟩, fun _ => allRelated_glues X⟩
  obtain ⟨x, -, hx⟩ := hxu
  obtain ⟨y, -, hy⟩ := hyv
  by_contra hne
  let A : Opens X := ⟨u, hu⟩
  let B : Opens X := ⟨v, hv⟩
  have hS : ∀ z ∈ A ⊔ B, ∃ O ∈ ({A, B} : Set (Opens X)), z ∈ O := by
    intro z hz
    rcases Opens.mem_sup.1 hz with hz | hz
    · exact ⟨A, by simp, hz⟩
    · exact ⟨B, by simp, hz⟩
  have hc := (h (A ⊔ B) _ hS (A ⊔ B) le_rfl x y).1
    ⟨Opens.mem_sup.2 (Or.inl hx), Opens.mem_sup.2 (Or.inr hy)⟩
  have key : ∀ q, TransGen (fun a b => ∃ O ∈ ({A, B} : Set (Opens X)),
      (allRelated X).le ((A ⊔ B) ⊓ O) a b) x q → q ∈ A := by
    have link : ∀ p q, p ∈ A → (∃ O ∈ ({A, B} : Set (Opens X)),
        (allRelated X).le ((A ⊔ B) ⊓ O) p q) → q ∈ A := by
      rintro p q hp ⟨O, hO, hpO, hqO⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hO
      rcases hO with rfl | rfl
      · exact hqO.2
      · exact absurd ⟨p, trivial, hp, hpO.2⟩ hne
    intro q hq
    induction hq with
    | single h' => exact link _ _ hx h'
    | tail _ h' ih => exact link _ _ ih h'
  exact hne ⟨y, trivial, key y hc, hy⟩

/-- On a Hausdorff space with two points `allRelated` does not glue. -/
theorem allRelated_not_glues {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X} (hne : x ≠ y) :
    ¬ (allRelated X).Glues := by
  intro h
  have := (allRelated_glues_iff X).1 h
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hne
  obtain ⟨z, hzu, hzv⟩ := nonempty_preirreducible_inter hu hv ⟨x, hxu⟩ ⟨y, hyv⟩
  exact Set.disjoint_left.1 huv hzu hzv

/-- **The causality relating every two points** of an open set, on a preirreducible space, where it
glues (`allRelated_glues`). -/
def allRelatedCausality (X : Type*) [TopologicalSpace X] [PreirreducibleSpace X] : Causality X where
  toPrecausality := allRelated X
  le_of_lt := (allRelated_openChronology X).le_of_lt
  isOpen_lt_right := (allRelated_openChronology X).isOpen_lt_right
  isOpen_lt_left := (allRelated_openChronology X).isOpen_lt_left

@[simp] theorem allRelatedCausality_toPrecausality (X : Type*) [TopologicalSpace X]
    [PreirreducibleSpace X] : (allRelatedCausality X).toPrecausality = allRelated X := rfl

/-! ### Its curves -/

theorem allRelated_curveOn_of_continuousOn {X : Type*} [TopologicalSpace X] {W : Opens X} {c : ℝ → X}
    {a b : ℝ} (hc : ContinuousOn c (Icc a b)) (hW : MapsTo c (Icc a b) W) :
    CurveOn (allRelated X).lt W c a b where
  mem t ht := hW ht
  rel t ht N _ htN := by
    obtain ⟨O, hO, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hc t ht (N.isOpen.mem_nhds htN))
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hO
    exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 =>
      ⟨hsub ⟨hlu ⟨h1, h2.trans h3⟩, hs⟩, hsub ⟨hlu ⟨h1.trans h2, h3⟩, hs'⟩⟩⟩

/-- **The chronal curves of `allRelated`** are the continuous maps. -/
theorem allRelated_chronalCurveOn_iff {X : Type*} [TopologicalSpace X] {W : Opens X} {c : ℝ → X}
    {a b : ℝ} : (allRelated X).ChronalCurveOn W c a b ↔
      ContinuousOn c (Icc a b) ∧ MapsTo c (Icc a b) W :=
  ⟨fun h => ⟨CurveOn.continuousOn (allRelated X).isRelFamily_lt h, h.mem⟩,
    fun h => allRelated_curveOn_of_continuousOn h.1 h.2⟩

/-- **The causal curves of `allRelated`** are the continuous maps. -/
theorem allRelated_causalCurveOn_iff {X : Type*} [TopologicalSpace X] {W : Opens X} {c : ℝ → X}
    {a b : ℝ} : (allRelated X).CausalCurveOn W c a b ↔
      ContinuousOn c (Icc a b) ∧ MapsTo c (Icc a b) W :=
  allRelated_chronalCurveOn_iff

/-- Every continuous map is a chronal curve of `allRelated`. -/
theorem allRelated_chronalCurveOn {X : Type*} [TopologicalSpace X] {c : ℝ → X}
    (hc : Continuous c) (a b : ℝ) : (allRelated X).ChronalCurveOn ⊤ c a b :=
  allRelated_chronalCurveOn_iff.2 ⟨hc.continuousOn, fun _ _ => trivial⟩

end LineDevelopment

/-! ### Every causal curve is one of `allRelated` -/

/-- Every causal curve of `W` is a causal curve of `allRelated`: curve nesting into it. -/
theorem _root_.Causal.Precausality.curveNestedOn_allRelated (P : Precausality M) (W : Opens M) :
    P.CurveNestedOn (LineDevelopment.allRelated M) W := fun _ _ _ hc =>
  LineDevelopment.allRelated_causalCurveOn_iff.2 ⟨CurveOn.continuousOn P.isRelFamily_le hc, hc.mem⟩

/-- `Precausality.curveNestedOn_allRelated`, for a causality. -/
theorem Causality.curveNestedOn_allRelated (C : Causality M) (W : Opens M) :
    C.toPrecausality.CurveNestedOn (LineDevelopment.allRelated M) W :=
  C.toPrecausality.curveNestedOn_allRelated W

/-! ### It is not absolutely minimal on a `T₂.₅` space with two points -/

/-- The precausality relating every two points (`NoGluing.LineDevelopment.allRelated`) is not
absolutely minimal on a `T2.5` space with two points. -/
theorem GluingModels.allRelated_not_minimal {X : Type*} [TopologicalSpace X] [T25Space X] {x y : X}
    (hne : x ≠ y) : ¬ (LineDevelopment.allRelated X).AbsolutelyMinimal :=
  Causal.GluingModels.not_absolutelyMinimal_of_le_of_ne hne fun _ hx hy => ⟨hx, hy⟩

/-- The precausality relating every two points of the circle `ℝ/Pℤ` (`LineDevelopment.circle_line`)
is not absolutely minimal. -/
theorem GluingModels.allRelated_circle_not_minimal (P : ℝ) [Fact (0 < P)] :
    ¬ (LineDevelopment.allRelated (AddCircle P)).AbsolutelyMinimal :=
  GluingModels.allRelated_not_minimal (Causal.LineDevelopment.circle_half_ne_zero P)

theorem LineDevelopment.allRelated_circle_not_glues (P : ℝ) [Fact (0 < P)] :
    ¬ (LineDevelopment.allRelated (AddCircle P)).Glues :=
  LineDevelopment.allRelated_not_glues (Causal.LineDevelopment.circle_half_ne_zero P)

theorem LineDevelopment.allRelated_real_not_glues : ¬ (LineDevelopment.allRelated ℝ).Glues :=
  LineDevelopment.allRelated_not_glues zero_ne_one

theorem GluingModels.allRelated_real_not_hereditary :
    ¬ ∀ W, (LineDevelopment.allRelated ℝ).AbsolutelyMinimalOn W :=
  LineDevelopment.allRelated_real_not_glues

/-! ### The circle -/

/-- **A circle in a non-causal precausality with an open chronology**: with `allRelated`, the periodic
`γ = (↑)` satisfies the conclusion of `exists_line` (and of `BTZAxioms.line` with `S₀` the circle), the
closed embedding vacuously, the precausality not being causal; and it is not a closed embedding.
`allRelated` does not glue there (`allRelated_circle_not_glues`); for a causality see
`pathRelated_circle_line`. -/
theorem LineDevelopment.circle_line (P : ℝ) [Fact (0 < P)] :
    (LineDevelopment.allRelated (AddCircle P)).OpenChronology ∧
      ¬ (LineDevelopment.allRelated (AddCircle P)).IsCausal ∧
      (fun t : ℝ => (t : AddCircle P)) 0 = 0 ∧
      ((LineDevelopment.allRelated (AddCircle P)).IsCausal →
        IsClosedEmbedding (fun t : ℝ => (t : AddCircle P))) ∧
      (LineDevelopment.allRelated (AddCircle P)).Inextensible ⊤ univ
        (fun t : ℝ => (t : AddCircle P)) ∧
      (∀ a b, (LineDevelopment.allRelated (AddCircle P)).ChronalCurveOn ⊤
        (fun t : ℝ => (t : AddCircle P)) a b) ∧
      range (fun t : ℝ => (t : AddCircle P)) = connectedComponentIn univ 0 ∧
      ¬ IsClosedEmbedding (fun t : ℝ => (t : AddCircle P)) := by
  have hnc : ¬ (LineDevelopment.allRelated (AddCircle P)).IsCausal := fun h =>
    Causal.LineDevelopment.circle_half_ne_zero P
      (@h ((P / 2 : ℝ) : AddCircle P) 0 ⟨trivial, trivial⟩ ⟨trivial, trivial⟩)
  have hdev := Causal.LineDevelopment.circle_isLineDevelopment P
  have hchron : ∀ a b, (LineDevelopment.allRelated (AddCircle P)).ChronalCurveOn ⊤
      (fun t : ℝ => (t : AddCircle P)) a b :=
    LineDevelopment.allRelated_chronalCurveOn hdev.continuous
  have hcin : (LineDevelopment.allRelated (AddCircle P)).CausalCurveIn ⊤ univ
      (fun t : ℝ => (t : AddCircle P)) :=
    ⟨univ_nonempty, ordConnected_univ, fun a _ b _ => hchron a b⟩
  exact ⟨LineDevelopment.allRelated_openChronology _, hnc, AddCircle.coe_zero P,
    fun h => absurd h hnc,
    Precausality.inextensible_of_not_tendsto hcin (fun x _ => hdev.not_tendsto_atTop x)
      (fun x _ => hdev.not_tendsto_atBot x), hchron, hdev.range_eq,
    Causal.LineDevelopment.not_isClosedEmbedding_circle P _⟩

/-! ### Sbierski's Def 2.14 without arc-connectedness -/

/-- **The `⇒` of the reformulation of Def 2.14 needs arc-connectedness, on precausalities**: for
`allRelated ℝ` (every two points of an open set related), `{-1}` and `{1}` are timelike separated by the
closed `{0}` (every chronal curve is continuous), yet `1 ∈ I⁺(-1, ℝ ∖ {0})`. -/
theorem allRelated_chronallySeparated_not_iff :
    (LineDevelopment.allRelated ℝ).OpenChronology ∧
      (LineDevelopment.allRelated ℝ).ChronallySeparated {0} {-1} {1} ∧
      ¬ ((LineDevelopment.allRelated ℝ).Iplus ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩ {-1} ∩ {1}
        = ∅) := by
  refine ⟨LineDevelopment.allRelated_openChronology ℝ, ?_, ?_⟩
  · intro σ hσ h0 h1
    have hcont : ContinuousOn σ (Icc 0 1) := by
      rcases hσ with hσ | hσ
      · exact CurveOn.continuousOn (LineDevelopment.allRelated ℝ).isRelFamily_lt hσ
      · exact CurveOn.continuousOn (LineDevelopment.allRelated ℝ).dual.isRelFamily_lt hσ
    rw [mem_singleton_iff] at h0 h1
    have hmem : (0 : ℝ) ∈ Icc (σ 0) (σ 1) := by rw [h0, h1]; norm_num
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one hcont hmem
    exact ⟨s, hs, hs0⟩
  · intro h
    have hm : (1 : ℝ) ∈ (LineDevelopment.allRelated ℝ).Iplus
        ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩ {-1} ∩ {1} :=
      ⟨⟨-1, rfl, show (-1 : ℝ) ∈ ({0}ᶜ : Set ℝ) by norm_num,
        show (1 : ℝ) ∈ ({0}ᶜ : Set ℝ) by norm_num⟩, rfl⟩
    rw [h] at hm
    exact hm

/-! ### The fork: a causality, since it glues there -/

/-- Every non-empty open set of `ForkPoint` contains its generic point `x`. -/
theorem forkPoint_x_mem {U : Set ForkPoint} (hU : IsOpen U) (hne : U.Nonempty) : ForkPoint.x ∈ U := by
  induction hU with
  | basic s hs => rcases hs with rfl | rfl | rfl <;> simp
  | univ => trivial
  | inter s t _ _ hs ht => exact ⟨hs hne.left, ht hne.right⟩
  | sUnion F _ hF =>
    obtain ⟨z, s, hs, hz⟩ := hne
    exact ⟨s, hs, hF s hs ⟨z, hz⟩⟩

instance forkPoint_preirreducibleSpace : PreirreducibleSpace ForkPoint :=
  ⟨fun _ _ hu hv ⟨a, _, ha⟩ ⟨b, _, hb⟩ =>
    ⟨ForkPoint.x, trivial, forkPoint_x_mem hu ⟨a, ha⟩, forkPoint_x_mem hv ⟨b, hb⟩⟩⟩

open ForkPoint in
/-- **The Hausdorff hypothesis of `futureInextensible_of_leaving` cannot be dropped**: on the
non-Hausdorff `ForkPoint` with `allRelatedCausality`, which glues, `toQ` is a chronal curve of the space over `[0, 1]`,
lies in the open `xp = {x, p}` on `[0, 1)` and leaves it at `1` (`toQ 1 = q`), yet over `[0, 1)` it
is future-extensible in `{x, p}`: `toP` over `[0, 1]` extends it by `p`, the other limit. -/
theorem forkPoint_leaving_futureExtensible :
    (LineDevelopment.allRelatedCausality ForkPoint).ChronalCurveOn ⊤ toQ 0 1 ∧
      (∀ t ∈ Ico (0 : ℝ) 1, toQ t ∈ ForkPoint.xp) ∧ toQ 1 ∉ ForkPoint.xp ∧
      (LineDevelopment.allRelatedCausality ForkPoint).FutureExtensible ForkPoint.xp (Ico 0 1) toQ := by
  have hQ : ∀ t ∈ Ico (0 : ℝ) 1, toQ t = ForkPoint.x := fun t ht => by simp [toQ, ht.2]
  refine ⟨LineDevelopment.allRelated_chronalCurveOn continuous_toQ 0 1,
    fun t ht => by rw [hQ t ht]; simp [ForkPoint.xp], by simp [toQ, ForkPoint.xp], ?_⟩
  have hPW : ∀ t ∈ Icc (0 : ℝ) 1, toP t ∈ ForkPoint.xp := fun t _ => by
    by_cases h : t < 1 <;> simp [toP, h, ForkPoint.xp]
  refine ⟨Icc 0 1, toP, ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, ordConnected_Icc, fun a ha b hb => ?_⟩,
    ⟨id, strictMonoOn_id, fun t ht => ⟨ht.1, ht.2.le⟩, by rw [image_id]; exact ordConnected_Ico,
      fun t ht => ?_, fun t ht t' ht' htt' => ⟨t', ⟨ht'.1, htt'.trans_lt ht.2⟩, rfl⟩⟩,
    ⟨1, right_mem_Icc.2 zero_le_one, fun t ht => ?_⟩⟩
  · rcases le_or_gt a b with hab | hab
    · have hc : (LineDevelopment.allRelatedCausality ForkPoint).ChronalCurveOn ForkPoint.xp toP a b :=
        CurveOn.restrict (LineDevelopment.allRelated_chronalCurveOn continuous_toP 0 1)
          ha.1 hb.2 le_top fun t ht => hPW t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      exact hc.causalCurveOn
    · exact CurveOn.of_lt hab
  · simp [toP, hQ t ht, ht.2]
  · rw [hQ t ht]; simp [toP]

open ForkPoint in
/-- So `ForkPoint` is not Hausdorff (from `futureInextensible_of_leaving` itself). -/
theorem forkPoint_not_t2Space : ¬ T2Space ForkPoint := by
  intro hT
  obtain ⟨hγ, hmem, h1, hext⟩ := forkPoint_leaving_futureExtensible
  exact (Causal.Causality.ChronalCurveOn.futureInextensible_of_leaving hγ zero_lt_one le_top hmem h1).2 hext

end NoGluing

end Causal
