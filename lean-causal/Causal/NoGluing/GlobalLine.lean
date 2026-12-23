import Causal.ChronalNeighbourConjoined
import Causal.NoGluing.Basic

/-!
# The globally chronological line, as a precausality that does not glue

Programme target `T-abs-gluing-retype` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§ 4, step 2). No label of `ETT.tex` is certified by this file. ETT-layer imports only, no model, no
metric notion. It restates, for the precausality `NoGluing.globalLine`, every theorem of
`Causal.ChronalNeighbourBridge`, `Causal.ChronalTarentin`, `Causal.ChronalNeighbourConjoined` and
`Causal.GluingModels.NonMinimal` on the causality `Causal.globalLine`, under the same name with
`NoGluing` after `Causal`.

* **The object** — `globalLine` (`≪` only in `ℝ` itself), `globalLine_openChronology`,
  `globalLine_not_glues`: a cover without `ℝ` generates no chronology.
* **The history it carries** (DEC-309) — `globalLine_separates`: non-empty chronological cones do not
  give chronal neighbours in every open set without absolute minimality; `globalLine_separates_Z`:
  every point strongly tarentin on both sides, without chronal neighbours;
  `globalLine_separates_tarentin`: tarentin, push-up, causally open and causal, not glued.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the global line as a causality | ⚠ restated: a precausality with `OpenChronology`, without `Glues` |
| the bare forms: `∀ D : Causality X` | ⚠ restated: `∀ D : Precausality X, D.OpenChronology → …` |

## SCOPE (disclosed)

* The separations have `OpenChronology` as first conjunct; for the other theorems it is
  `globalLine_openChronology`, and the failure of gluing is `globalLine_not_glues`.
* **These are no longer statements about causalities.** Under DEC-167 every causality is absolutely
  minimal, and on a `T1` space non-empty chronological cones give chronal neighbours
  (`Causality.AbsolutelyMinimal.chronalNeighbours_iff`).
* `globalLine_not_absolutelyMinimal` is proved from a cover; the original goes through that theorem.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NoGluing

open Set TopologicalSpace Topology Filter

/-! ### The object -/

/-- **The globally chronological line**, a precausality: on `ℝ`, `x ≪_U y` iff `U = ℝ` and `x < y`; `x ≤_U y` iff
`x = y ∈ U`, or `U = ℝ` and `x < y`. Every point has a chronological future and past in `ℝ`, and
none in a proper open set: the generated precausality of the cover by proper opens is the diagonal.
It has an open chronology (`globalLine_openChronology`) and does not glue (`globalLine_not_glues`). -/
def globalLine : Precausality ℝ where
  le U x y := (x = y ∧ x ∈ U) ∨ (U = ⊤ ∧ x < y)
  lt U x y := U = ⊤ ∧ x < y
  le_mem_left h := by
    rcases h with ⟨-, h⟩ | ⟨rfl, -⟩
    · exact h
    · trivial
  le_mem_right h := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, -⟩
    · exact h
    · trivial
  lt_mem_left h := h.1 ▸ trivial
  lt_mem_right h := h.1 ▸ trivial
  le_refl hx := Or.inl ⟨rfl, hx⟩
  le_trans h₁ h₂ := by
    rcases h₁ with ⟨rfl, -⟩ | ⟨hU, h1⟩
    · exact h₂
    rcases h₂ with ⟨rfl, -⟩ | ⟨-, h2⟩
    · exact Or.inr ⟨hU, h1⟩
    · exact Or.inr ⟨hU, h1.trans h2⟩
  lt_trans h₁ h₂ := ⟨h₁.1, h₁.2.trans h₂.2⟩
  le_mono h _ _ h' := by
    rcases h' with ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · exact Or.inl ⟨h1, h h2⟩
    · exact Or.inr ⟨top_le_iff.1 h, h2⟩
  lt_mono h _ _ h' := by
    obtain ⟨rfl, h2⟩ := h'
    exact ⟨top_le_iff.1 h, h2⟩

/-- The globally chronological line has an open chronology: it is a causality but for gluing. -/
theorem globalLine_openChronology : globalLine.OpenChronology where
  le_of_lt h := Or.inr h
  isOpen_lt_right U x := by
    by_cases hU : U = ⊤
    · simp only [globalLine, hU, true_and]
      exact isOpen_Ioi
    · simp only [globalLine, hU, false_and, setOf_false]
      exact isOpen_empty
  isOpen_lt_left U y := by
    by_cases hU : U = ⊤
    · simp only [globalLine, hU, true_and]
      exact isOpen_Iio
    · simp only [globalLine, hU, false_and, setOf_false]
      exact isOpen_empty

/-! ### Its chronology -/

theorem globalLine_nonemptyChronalCones : globalLine.NonemptyChronalCones := fun x =>
  ⟨⟨x + 1, Precausality.mem_Iplus_singleton.2 ⟨rfl, lt_add_one x⟩⟩,
    ⟨x - 1, Precausality.mem_Iminus_singleton.2 ⟨rfl, sub_one_lt x⟩⟩⟩

/-- `0` has no chronological past in the open `(-1, ∞)`. -/
theorem globalLine_not_chronalPastNeighbours : ¬ globalLine.ChronalPastNeighbours := fun h => by
  let V : Opens ℝ := ⟨Ioi (-1), isOpen_Ioi⟩
  obtain ⟨p, -, hp⟩ := h V 0 (show (0 : ℝ) ∈ Ioi (-1) by norm_num)
  have hV : V = ⊤ := hp.1
  have h2 : (-2 : ℝ) ∈ (V : Set ℝ) := by rw [hV]; trivial
  exact absurd (mem_Ioi.1 h2) (by norm_num)

theorem globalLine_not_chronalNeighbours : ¬ globalLine.ChronalNeighbours := fun h =>
  globalLine_not_chronalPastNeighbours h.1

/-- **The global line has a chronal neighbour at every point**: its chronological cones are
non-empty (`globalLine_nonemptyChronalCones`). -/
theorem globalLine_hasChronalNeighbourEverywhere : globalLine.HasChronalNeighbourEverywhere :=
  globalLine_nonemptyChronalCones.hasChronalNeighbourEverywhere

/-! ### It does not glue -/

/-- The globally chronological line is not absolutely minimal: in the cover by `ℝ ∖ {0}` and
`ℝ ∖ {1}` no member is `ℝ`, so every localised chronological relation is empty, and `0 ≪ 1`. -/
theorem globalLine_not_absolutelyMinimal : ¬ globalLine.AbsolutelyMinimal := by
  intro h
  have hS : ∀ x ∈ (⊤ : Opens ℝ), ∃ O ∈ ({⟨{0}ᶜ, isOpen_compl_singleton⟩,
      ⟨{1}ᶜ, isOpen_compl_singleton⟩} : Set (Opens ℝ)), x ∈ O := by
    intro x _
    by_cases hx : x = 0
    · refine ⟨_, Or.inr rfl, ?_⟩
      show x ∈ ({1}ᶜ : Set ℝ)
      rw [hx]
      exact zero_ne_one
    · exact ⟨_, Or.inl rfl, hx⟩
  obtain ⟨b, ⟨O, hO, hb⟩, -⟩ := Relation.TransGen.head'_iff.1
    (((Precausality.absolutelyMinimal_iff.1 h) _ hS ⊤ le_rfl 0 1).2 ⟨rfl, zero_lt_one⟩)
  have hOtop : (⊤ ⊓ O : Opens ℝ) = ⊤ := hb.1
  rw [top_inf_eq] at hOtop
  have hall : ∀ x : ℝ, x ∈ O := fun x => hOtop ▸ (trivial : x ∈ (⊤ : Opens ℝ))
  rcases hO with rfl | rfl
  · exact (hall 0 : (0 : ℝ) ∈ ({0}ᶜ : Set ℝ)) rfl
  · exact (hall 1 : (1 : ℝ) ∈ ({1}ᶜ : Set ℝ)) rfl

/-- **The globally chronological line does not glue** (DEC-167). -/
theorem globalLine_not_glues : ¬ globalLine.Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal globalLine_not_absolutelyMinimal

theorem GluingModels.globalLine_not_hereditary : ¬ ∀ W, globalLine.AbsolutelyMinimalOn W :=
  globalLine_not_glues

/-! ### What else it has -/

/-- The globally chronological line has push-up: both relations are those of `<` in `ℝ` itself. -/
theorem globalLine_pushUp : globalLine.PushUp := by
  rw [Precausality.pushUp_iff]
  intro U x y z
  refine ⟨fun hxy hyz => ?_, fun hxy hyz => ?_⟩
  · rcases hyz with ⟨rfl, -⟩ | ⟨-, hyz⟩
    · exact hxy
    · exact ⟨hxy.1, hxy.2.trans hyz⟩
  · rcases hxy with ⟨rfl, -⟩ | ⟨-, hxy⟩
    · exact hyz
    · exact ⟨hyz.1, hxy.trans hyz.2⟩

/-- The globally chronological line is causal: `≤_ℝ` is the order of `ℝ`. -/
theorem globalLine_isCausal : globalLine.IsCausal := by
  intro x y hxy hyx
  rcases hxy with ⟨rfl, -⟩ | ⟨-, hxy⟩
  · rfl
  rcases hyx with ⟨rfl, -⟩ | ⟨-, hyx⟩
  · rfl
  · exact absurd (hxy.trans hyx) (lt_irrefl _)

/-- The globally chronological line is causally open: `J^±_U(V)` is `V` when `U ≠ ℝ`, and
`V ∪ I^±(V)` when `U = ℝ`. -/
theorem globalLine_causallyOpen : globalLine.CausallyOpen := by
  refine ⟨fun U V hVU => ?_, fun U V hVU => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, hxy⟩
    rcases hxy with ⟨rfl, -⟩ | ⟨hU, hxy⟩
    · exact Filter.mem_of_superset (V.isOpen.mem_nhds hx)
        fun z hz => ⟨z, hz, Or.inl ⟨rfl, hVU hz⟩⟩
    · exact Filter.mem_of_superset (isOpen_Ioi.mem_nhds hxy)
        fun z hz => ⟨x, hx, Or.inr ⟨hU, hz⟩⟩
  · rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, hyx⟩
    rcases hyx with ⟨rfl, -⟩ | ⟨hU, hyx⟩
    · exact Filter.mem_of_superset (V.isOpen.mem_nhds hx)
        fun z hz => ⟨z, hz, Or.inl ⟨rfl, hVU hz⟩⟩
    · exact Filter.mem_of_superset (isOpen_Iio.mem_nhds hyx)
        fun z hz => ⟨x, hx, Or.inr ⟨hU, hz⟩⟩

/-- Every point of the globally chronological line is strongly tarentin in the future. -/
theorem globalLine_Zplus : globalLine.Zplus = univ := by
  refine eq_univ_of_forall fun x N hN => ?_
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
  refine ⟨(x + u) / 2, Precausality.mem_Iplus_singleton.2 ⟨rfl, by linarith⟩, hsub ?_⟩
  constructor <;> linarith

/-- Every point of the globally chronological line is strongly tarentin in the past. -/
theorem globalLine_Zminus : globalLine.Zminus = univ := by
  refine eq_univ_of_forall fun x N hN => ?_
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
  refine ⟨(l + x) / 2, Precausality.mem_Iminus_singleton.2 ⟨rfl, by linarith⟩, hsub ?_⟩
  constructor <;> linarith

/-- The globally chronological line is tarentin (`tarentin_of_Zplus_Zminus`). -/
theorem globalLine_tarentin : globalLine.Tarentin :=
  globalLine_openChronology.tarentin_of_Zplus_Zminus globalLine_Zplus globalLine_Zminus

/-! ### The separations -/

/-- **Absolute minimality cannot be dropped** from `AbsolutelyMinimal.chronalNeighbours_iff`, nor
from `AbsolutelyMinimal.chronalPastNeighbours_iff`: on `ℝ` (Hausdorff, second countable), a causal,
causally open precausality with push-up and non-empty chronological cones, without chronal (past)
neighbours, hence not absolutely minimal. -/
theorem globalLine_separates :
    globalLine.OpenChronology ∧
      globalLine.NonemptyChronalCones ∧ globalLine.PushUp ∧ globalLine.CausallyOpen ∧
      globalLine.IsCausal ∧ ¬ globalLine.ChronalPastNeighbours ∧
      ¬ globalLine.ChronalNeighbours ∧ ¬ globalLine.AbsolutelyMinimal :=
  ⟨globalLine_openChronology, globalLine_nonemptyChronalCones, globalLine_pushUp, globalLine_causallyOpen,
    globalLine_isCausal, globalLine_not_chronalPastNeighbours, globalLine_not_chronalNeighbours,
    globalLine_not_absolutelyMinimal⟩

/-- The bare form: on a `T1` space, non-empty chronological cones do not give chronal neighbours. -/
theorem not_chronalNeighbours_of_t1_bare :
    ¬ ∀ (X : Type) [TopologicalSpace X] [T1Space X] (D : Precausality X),
      D.OpenChronology → D.NonemptyChronalCones → D.ChronalNeighbours := fun h =>
  globalLine_not_chronalNeighbours (h ℝ globalLine globalLine_openChronology
    globalLine_nonemptyChronalCones)

/-- **`Z⁺ = Z⁻ = M` is strictly weaker than chronal neighbours**: on `ℝ` (Hausdorff, second
countable), the globally chronological line has every point strongly tarentin in the future and in
the past, is therefore tarentin, and has no chronal neighbours. Not absolutely minimal
(`globalLine_not_absolutelyMinimal`): the two hypotheses agree under absolute minimality on a `T1`
space (`AbsolutelyMinimal.chronalNeighbours_iff_Z`). -/
theorem globalLine_separates_Z :
    globalLine.OpenChronology ∧
      globalLine.Zplus = univ ∧ globalLine.Zminus = univ ∧ globalLine.Tarentin ∧
      ¬ globalLine.ChronalNeighbours :=
  ⟨globalLine_openChronology, globalLine_Zplus, globalLine_Zminus, globalLine_tarentin, globalLine_not_chronalNeighbours⟩

/-- **A tarentin precausality which is not absolutely minimal**: on `ℝ`, the globally chronological
line is tarentin, has push-up, is causally open and causal, and is not absolutely minimal (in the
reading of `defi:causalite` without gluing: kb/0014). -/
theorem globalLine_separates_tarentin :
    globalLine.OpenChronology ∧
      globalLine.Tarentin ∧ globalLine.PushUp ∧ globalLine.CausallyOpen ∧ globalLine.IsCausal ∧
      ¬ globalLine.ChronalNeighbours ∧ ¬ globalLine.AbsolutelyMinimal :=
  ⟨globalLine_openChronology, globalLine_tarentin, globalLine_pushUp, globalLine_causallyOpen, globalLine_isCausal,
    globalLine_not_chronalNeighbours, globalLine_not_absolutelyMinimal⟩

/-- **The global line, conjoined with `has_chronal_neighbour` for the ladder**: a chronal neighbour
at every point, tarentin (`globalLine_tarentin`), and every conjunct of `globalLine_separates`:
non-empty chronological cones, push-up, causally open, causal; no chronal past neighbours, no
chronal neighbours, **not absolutely minimal**. So it also carries every conjunct of
`globalLine_separates_tarentin`. A witness in the reading of `defi:causalite` without gluing only:
under DEC-167 every causality is absolutely minimal, and `globalLine` is none. -/
theorem globalLine_separates_hasChronalNeighbour :
    globalLine.OpenChronology ∧
      globalLine.HasChronalNeighbourEverywhere ∧ globalLine.Tarentin ∧
      globalLine.NonemptyChronalCones ∧ globalLine.PushUp ∧ globalLine.CausallyOpen ∧
      globalLine.IsCausal ∧ ¬ globalLine.ChronalPastNeighbours ∧
      ¬ globalLine.ChronalNeighbours ∧ ¬ globalLine.AbsolutelyMinimal :=
  let ⟨hOC, hNCC, hPU, hCO, hIC, hNCPN, hNCN, hNAM⟩ := globalLine_separates
  ⟨hOC, globalLine_hasChronalNeighbourEverywhere, globalLine_tarentin, hNCC, hPU, hCO, hIC, hNCPN, hNCN,
    hNAM⟩

/-- **A chronal neighbour at every point does not give absolute minimality**, among Hausdorff,
second countable spacetimes that are tarentin, push-up, causally open and causal: the global
line. In the reading of `defi:causalite` without gluing only (under DEC-167 every causality is
absolutely minimal, and the global line is none). -/
theorem not_absolutelyMinimal_of_hasChronalNeighbourEverywhere_bare :
    ¬ ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      (P : Precausality M), P.OpenChronology → P.HasChronalNeighbourEverywhere → P.Tarentin → P.PushUp →
        P.CausallyOpen → P.IsCausal → P.AbsolutelyMinimal :=
  fun h => globalLine_not_absolutelyMinimal
    (h ℝ globalLine globalLine_openChronology globalLine_hasChronalNeighbourEverywhere globalLine_tarentin globalLine_pushUp
      globalLine_causallyOpen globalLine_isCausal)

end NoGluing

end Causal
