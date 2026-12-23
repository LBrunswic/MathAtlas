import Causal.PushUpNotOpen
import Causal.FutureOneConnectedVacuous
import Causal.NoGluing.Curves

/-!
# The jump line, as a precausality that does not glue

Programme target `T-abs-gluing-retype` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§ 4, step 2). No label of `ETT.tex` is certified by this file. ETT-layer imports only, no model, no
metric notion. It restates, for the precausality `NoGluing.jumpLine`, every theorem of
`Causal.PushUpNotOpen`, `Causal.FutureOneConnectedVacuous` and `Causal.GluingModels.NonMinimal` on
the causality `Causal.jumpLine`, under the same name with `NoGluing` after `Causal`.

* **The object** — `jumpLine`, `jumpLine_openChronology`, `jumpLine_not_glues`: over the cover
  `{ℝ ∖ {1}, ℝ ∖ {0}}` every localised relation is an equality, so `0 ≤ 1` is not generated.
* **The history it carries** (DEC-309) — `jumpLine_separates_causallyOpenFuture`: push-up and
  two-sided local causal openness, without gluing, do not give causal openness in the future;
  `not_causallyOpenFuture_of_locallyCausallyOpenFuture_bare`,
  `not_causallyOpen_of_locallyCausallyOpen_bare`:
  `prop:topological_spacetime_absolutely_minimal` (`ETT.tex:698`) without absolute minimality is
  false, as printed and in the reading of DEC-8, for precausalities with an open chronology.

> If $M$ is absolutely minimal and if for every $p\in M$ there exists a neighbourhood $\U$ of
> $p$ whose causality is open, then the causality of $M$ is open.
> (`prop:topological_spacetime_absolutely_minimal`, `ETT.tex:698`)

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the jump line as a causality | ⚠ restated: a precausality with `OpenChronology`, without `Glues` |
| the bare forms: `∀ C : Causality ℝ` | ⚠ restated: `∀ P : Precausality ℝ, P.OpenChronology → …` |

## SCOPE (disclosed)

* The separations have `OpenChronology` as first conjunct; for the other theorems it is
  `jumpLine_openChronology`, and the failure of gluing is `jumpLine_not_glues`.
* **These are no longer statements about causalities.** Under DEC-167 every causality is absolutely
  minimal, and local causal openness gives causal openness: the bare forms are false statements
  about precausalities only.
* `jumpLine_not_absolutelyMinimal` is proved here from the cover; the original also derives it from
  the ladder.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NoGluing

open Set TopologicalSpace Topology

/-! ### The object -/

/-- **The jump line**, a precausality: on `ℝ`, `x ≤_U y` iff `x = y ∈ U`, or `x = 0`, `y = 1` and `0, 1 ∈ U`;
no chronology. Push-up holds vacuously; an open set missing `0` or `1` carries the diagonal
order, so the line is locally causally open; `J⁺((−1, 1)) = (−1, 1]` is not open.
It has an open chronology (`jumpLine_openChronology`) and does not glue (`jumpLine_not_glues`). -/
def jumpLine : Precausality ℝ where
  le U x y := (x = y ∧ x ∈ U) ∨ (x = 0 ∧ y = 1 ∧ (0 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U)
  lt _ _ _ := False
  le_mem_left h := h.elim (fun h => h.2) fun h => h.1 ▸ h.2.2.1
  le_mem_right h := h.elim (fun h => h.1 ▸ h.2) fun h => h.2.1 ▸ h.2.2.2
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := Or.inl ⟨rfl, hx⟩
  le_trans h₁ h₂ := by
    rcases h₁ with ⟨rfl, -⟩ | ⟨rfl, rfl, h0, h1⟩
    · exact h₂
    rcases h₂ with ⟨rfl, -⟩ | ⟨h, -, -, -⟩
    · exact Or.inr ⟨rfl, rfl, h0, h1⟩
    · exact absurd h one_ne_zero
  lt_trans h _ := h
  le_mono h _ _ h' := h'.elim (fun h' => Or.inl ⟨h'.1, h h'.2⟩)
    fun h' => Or.inr ⟨h'.1, h'.2.1, h h'.2.2.1, h h'.2.2.2⟩
  lt_mono _ _ _ h' := h'

/-- The jump line has an open chronology: it is a causality but for gluing. -/
theorem jumpLine_openChronology : jumpLine.OpenChronology where
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := by simp [jumpLine]
  isOpen_lt_left _ _ := by simp [jumpLine]

theorem jumpLine_le {U : Opens ℝ} {x y : ℝ} :
    jumpLine.le U x y ↔ (x = y ∧ x ∈ U) ∨ (x = 0 ∧ y = 1 ∧ (0 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U) :=
  Iff.rfl

/-- In an open set missing `0` or `1` the jump line's order is the diagonal. -/
theorem jumpLine_le_of_not {U : Opens ℝ} (hU : ¬ ((0 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U)) {x y : ℝ} :
    jumpLine.le U x y ↔ x = y ∧ x ∈ U := by
  rw [jumpLine_le]
  exact ⟨fun h => h.resolve_right fun h' => hU ⟨h'.2.2.1, h'.2.2.2⟩, Or.inl⟩

theorem jumpLine_Jplus_of_not {U V : Opens ℝ} (hU : ¬ ((0 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U))
    (hVU : V ≤ U) : jumpLine.Jplus U V = V := by
  ext y
  rw [Precausality.mem_Jplus]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact (jumpLine_le_of_not hU).1 hxy |>.1 ▸ hx
  · exact fun hy => ⟨y, hy, (jumpLine_le_of_not hU).2 ⟨rfl, hVU hy⟩⟩

theorem jumpLine_Jminus_of_not {U V : Opens ℝ} (hU : ¬ ((0 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U))
    (hVU : V ≤ U) : jumpLine.Jminus U V = V := by
  ext y
  rw [Precausality.mem_Jminus]
  constructor
  · rintro ⟨x, hx, hyx⟩
    exact ((jumpLine_le_of_not hU).1 hyx).1 ▸ hx
  · exact fun hy => ⟨y, hy, (jumpLine_le_of_not hU).2 ⟨rfl, hVU hy⟩⟩

/-! ### It does not glue -/

/-- **The jump line is not absolutely minimal, directly**: in the cover of `ℝ` by `{1}ᶜ` and
`{0}ᶜ` every localised relation is an equality, so `0 ≤_ℝ 1` is no chain of them. -/
theorem jumpLine_not_absolutelyMinimalOn_top :
    ¬ jumpLine.AbsolutelyMinimalOn ⊤ := by
  intro h
  let O₁ : Opens ℝ := ⟨{1}ᶜ, isOpen_compl_singleton⟩
  let O₀ : Opens ℝ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let S : Set (Opens ℝ) := {O₁, O₀}
  have hS : ∀ x ∈ (⊤ : Opens ℝ), ∃ O ∈ S, x ∈ O := by
    intro x _
    by_cases hx : x = 1
    · refine ⟨O₀, Or.inr rfl, ?_⟩
      show x ∈ ({0}ᶜ : Set ℝ)
      rw [hx]
      exact one_ne_zero
    · exact ⟨O₁, Or.inl rfl, hx⟩
  -- each member of the cover misses `0` or `1`, so each localised relation is an equality
  have hmiss : ∀ O ∈ S, ¬ ((0 : ℝ) ∈ (⊤ ⊓ O : Opens ℝ) ∧ (1 : ℝ) ∈ (⊤ ⊓ O : Opens ℝ)) := by
    rintro O (rfl | rfl) ⟨h0, h1⟩
    · exact (h1.2 : (1 : ℝ) ∈ ({1}ᶜ : Set ℝ)) rfl
    · exact (h0.2 : (0 : ℝ) ∈ ({0}ᶜ : Set ℝ)) rfl
  have hstep : ∀ a b : ℝ, (∃ O ∈ S, jumpLine.le (⊤ ⊓ O) a b) → a = b := by
    rintro a b ⟨O, hO, hab⟩
    exact ((jumpLine_le_of_not (hmiss O hO)).1 hab).1
  have hchain : ∀ {a b : ℝ},
      Relation.TransGen (fun a b => ∃ O ∈ S, jumpLine.le (⊤ ⊓ O) a b) a b → a = b := by
    intro a b hab
    induction hab with
    | single hl => exact hstep _ _ hl
    | tail _ hl ih => exact ih.trans (hstep _ _ hl)
  have h01 : jumpLine.le ⊤ 0 1 := Or.inr ⟨rfl, rfl, trivial, trivial⟩
  exact zero_ne_one (hchain ((h S hS ⊤ le_rfl 0 1).1 h01))

/-- **The jump line does not glue** (DEC-167). -/
theorem jumpLine_not_glues : ¬ jumpLine.Glues :=
  Precausality.not_glues_of_not_absolutelyMinimalOn jumpLine_not_absolutelyMinimalOn_top

/-- The jump line is not absolutely minimal. -/
theorem jumpLine_not_absolutelyMinimal : ¬ jumpLine.AbsolutelyMinimal := fun h =>
  jumpLine_not_absolutelyMinimalOn_top (Precausality.absolutelyMinimal_iff.1 h)

theorem GluingModels.jumpLine_not_hereditary : ¬ ∀ W, jumpLine.AbsolutelyMinimalOn W :=
  jumpLine_not_glues

/-! ### Push-up and local causal openness -/

/-- **The jump line has push-up**, vacuously: `≪` is empty. -/
theorem jumpLine_pushUp : jumpLine.PushUp := by
  rw [Precausality.pushUp_iff]
  intro U x y z
  exact ⟨fun h _ => h.elim, fun _ h => h.elim⟩

/-- An open set missing `0` or `1` is causally open in both time directions, as a spacetime. -/
theorem jumpLine_causallyOpenFutureOn_of_not {W : Opens ℝ}
    (hW : ¬ ((0 : ℝ) ∈ W ∧ (1 : ℝ) ∈ W)) :
    jumpLine.CausallyOpenFutureOn W ∧ jumpLine.dual.CausallyOpenFutureOn W := by
  have hU : ∀ U : Opens ℝ, U ≤ W → ¬ ((0 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U) :=
    fun U hUW h => hW ⟨hUW h.1, hUW h.2⟩
  refine ⟨fun U V hUW hVU => ?_, fun U V hUW hVU => ?_⟩
  · rw [jumpLine_Jplus_of_not (hU U hUW) hVU]
    exact V.isOpen
  · have h : jumpLine.dual.Jplus U V = jumpLine.Jminus U V := rfl
    rw [h, jumpLine_Jminus_of_not (hU U hUW) hVU]
    exact V.isOpen

/-- **The jump line is locally causally open, in both time directions**: `{1}ᶜ` is an open
neighbourhood of every point but `1`, `{0}ᶜ` one of `1`, and neither contains both `0` and `1`. -/
theorem jumpLine_locallyCausallyOpen : jumpLine.LocallyCausallyOpen := by
  rw [Precausality.locallyCausallyOpen_iff]
  intro x
  by_cases hx : x = 1
  · refine ⟨⟨{0}ᶜ, isOpen_compl_singleton⟩, ?_, jumpLine_causallyOpenFutureOn_of_not ?_⟩
    · show x ∈ ({0}ᶜ : Set ℝ)
      rw [hx]
      exact one_ne_zero
    · exact fun h => (h.1 : (0 : ℝ) ∈ ({0}ᶜ : Set ℝ)) rfl
  · refine ⟨⟨{1}ᶜ, isOpen_compl_singleton⟩, hx, jumpLine_causallyOpenFutureOn_of_not ?_⟩
    exact fun h => (h.2 : (1 : ℝ) ∈ ({1}ᶜ : Set ℝ)) rfl

/-! ### Not causally open -/

/-- **`J⁺((−1, 1)) = (−1, 1]`** in `ℝ`: `1` is reached from `0`. -/
theorem jumpLine_Jplus_Ioo : jumpLine.Jplus ⊤ (Ioo (-1) 1) = Ioc (-1) 1 := by
  ext y
  rw [Precausality.mem_Jplus]
  constructor
  · rintro ⟨x, hx, ⟨rfl, -⟩ | ⟨-, rfl, -, -⟩⟩
    · exact ⟨hx.1, hx.2.le⟩
    · exact ⟨by norm_num, le_rfl⟩
  · rintro ⟨hy1, hy2⟩
    rcases hy2.lt_or_eq with hy | rfl
    · exact ⟨y, ⟨hy1, hy⟩, Or.inl ⟨rfl, trivial⟩⟩
    · exact ⟨0, ⟨by norm_num, by norm_num⟩, Or.inr ⟨rfl, rfl, trivial, trivial⟩⟩

theorem jumpLine_not_isOpen_Jplus_Ioo : ¬ IsOpen (jumpLine.Jplus ⊤ (Ioo (-1) 1)) := by
  rw [jumpLine_Jplus_Ioo]
  intro h
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ :=
    mem_nhds_iff_exists_Ioo_subset.1 (h.mem_nhds (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Ioc (-1) 1))
  have hm : (1 + u) / 2 ∈ Ioc (-1 : ℝ) 1 := hlu ⟨by linarith, by linarith⟩
  linarith [hm.2]

/-- **The jump line is not causally open in the future** (`def:causally_open_spacetime_open` as
printed): `J⁺_ℝ((−1, 1))` is not open. -/
theorem jumpLine_not_causallyOpenFuture : ¬ jumpLine.CausallyOpenFuture := fun h =>
  jumpLine_not_isOpen_Jplus_Ioo (h ⊤ ⟨Ioo (-1) 1, isOpen_Ioo⟩ le_top)

/-- **The jump line is not causally open** (DEC-8, two-sided). -/
theorem jumpLine_not_causallyOpen : ¬ jumpLine.CausallyOpen := fun h =>
  jumpLine_not_causallyOpenFuture h.future

/-! ### What else the jump line has and lacks -/

/-- **The jump line is causal**: `1 ≤ 0` holds in no open set. -/
theorem jumpLine_isCausal : jumpLine.IsCausal := by
  intro x y hxy hyx
  rcases hxy with ⟨h, -⟩ | ⟨rfl, rfl, -, -⟩
  · exact h
  · rcases hyx with ⟨h, -⟩ | ⟨h, -, -, -⟩
    · exact h.symm
    · exact absurd h one_ne_zero

/-- Every diamond of the jump line lies in its two vertices. -/
theorem jumpLine_diamond_subset (U : Opens ℝ) (p q : ℝ) :
    jumpLine.diamond U p q ⊆ {p, q} := by
  intro x hx
  obtain ⟨hpx, hxq⟩ := Precausality.mem_diamond.1 hx
  rcases hpx with ⟨rfl, -⟩ | ⟨rfl, rfl, -, -⟩
  · exact Or.inl rfl
  · rcases hxq with ⟨rfl, -⟩ | ⟨h, -, -, -⟩
    · exact Or.inr rfl
    · exact absurd h one_ne_zero

/-- **The jump line is globally hyperbolic**: causal, with finite diamonds. -/
theorem jumpLine_globallyHyperbolic : jumpLine.GloballyHyperbolic :=
  ⟨jumpLine_isCausal, fun p q =>
    ((Set.toFinite ({p, q} : Set ℝ)).subset (jumpLine_diamond_subset ⊤ p q)).isCompact⟩

/-- Every subset of `ℝ` is causally convex in `ℝ` for the jump line. -/
theorem jumpLine_causallyConvexIn (V : Set ℝ) : jumpLine.CausallyConvexIn V ⊤ := by
  refine ⟨fun _ _ => trivial, fun p hp q hq x hx => ?_⟩
  rcases jumpLine_diamond_subset ⊤ p q hx with rfl | rfl
  · exact hp
  · exact hq

/-- **The jump line is strongly causal, with open causally convex neighbourhoods.** -/
theorem jumpLine_stronglyCausalOpen : jumpLine.StronglyCausalOpen := fun _ U hU =>
  ⟨⟨interior U, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hU, interior_subset,
    jumpLine_causallyConvexIn _⟩

/-- **The jump line has a time function** (the ladder node `time_function`): the identity. -/
theorem jumpLine_hasTimeFunction : jumpLine.HasTimeFunction := by
  refine ⟨id, continuous_id, fun x y hxy hne => ?_⟩
  rcases hxy with ⟨h, -⟩ | ⟨rfl, rfl, -, -⟩
  · exact absurd h hne
  · exact zero_lt_one

/-- The jump line has no chronal neighbours: its chronological relation is empty. -/
theorem jumpLine_not_chronalNeighbours : ¬ jumpLine.ChronalNeighbours := fun h =>
  let ⟨_, _, hp⟩ := h.1 ⊤ 0 trivial
  hp

/-- **The jump line is not tarentin**: its diamonds are finite, with empty interior. -/
theorem jumpLine_not_tarentin : ¬ jumpLine.Tarentin := by
  intro h
  obtain ⟨p, -, q, -, hx⟩ := h 0 univ Filter.univ_mem
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ :=
    mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
  exact (Set.Ioo_infinite (hl.trans hu)) ((Set.toFinite ({p, q} : Set ℝ)).subset
    (hlu.trans (jumpLine_diamond_subset ⊤ p q)))

/-- **The jump line is not causally plain**: `Int J⁺(ℝ) = ℝ` while `I⁺(ℝ) = ∅`. -/
theorem jumpLine_not_causallyPlain : ¬ jumpLine.CausallyPlain := by
  intro h
  have hJ : jumpLine.Jplus ⊤ univ = univ :=
    eq_univ_of_forall fun y => ⟨y, trivial, jumpLine.le_refl trivial⟩
  have hI : jumpLine.Iplus ⊤ univ = ∅ := eq_empty_of_forall_notMem fun _ ⟨_, _, h⟩ => h
  have h0 := (h ⊤ univ).1 (show (0 : ℝ) ∈ interior (jumpLine.Jplus ⊤ univ) by
    rw [hJ, interior_univ]; trivial)
  rw [hI, closure_empty] at h0
  exact h0

/-- The jump line is not causally arc-connected: it is not absolutely minimal
(`cor:causalement_connexe_minimal`). -/
theorem jumpLine_not_causallyArcConnected : ¬ jumpLine.CausallyArcConnected := fun h =>
  jumpLine_not_absolutelyMinimal (Precausality.CausallyArcConnected.absolutelyMinimal h)

/-! ### The separations -/

/-- **Push-up and local causal openness do not give causal openness in the future**: the jump
line has push-up, is two-sided locally causally open, globally hyperbolic, strongly causal with
open convex neighbourhoods and has a time function, and it is neither causally open in the
future, nor causally open, nor absolutely minimal, nor causally arc-connected; it has no chronal
neighbours and is neither tarentin nor causally plain. The conjoined witness for the ladder. -/
theorem jumpLine_separates_causallyOpenFuture :
    jumpLine.OpenChronology ∧
      jumpLine.PushUp ∧ jumpLine.LocallyCausallyOpen ∧ jumpLine.GloballyHyperbolic ∧
      jumpLine.StronglyCausalOpen ∧ jumpLine.HasTimeFunction ∧
      ¬ jumpLine.CausallyOpenFuture ∧ ¬ jumpLine.CausallyOpen ∧
      ¬ jumpLine.AbsolutelyMinimal ∧ ¬ jumpLine.CausallyArcConnected ∧
      ¬ jumpLine.ChronalNeighbours ∧ ¬ jumpLine.Tarentin ∧ ¬ jumpLine.CausallyPlain :=
  ⟨jumpLine_openChronology, jumpLine_pushUp, jumpLine_locallyCausallyOpen, jumpLine_globallyHyperbolic,
    jumpLine_stronglyCausalOpen, jumpLine_hasTimeFunction, jumpLine_not_causallyOpenFuture,
    jumpLine_not_causallyOpen, jumpLine_not_absolutelyMinimal, jumpLine_not_causallyArcConnected,
    jumpLine_not_chronalNeighbours, jumpLine_not_tarentin, jumpLine_not_causallyPlain⟩

/-- **Push-up and two-sided local causal openness together do not give causal openness in the
future**, on `ℝ`. -/
theorem not_causallyOpenFuture_of_pushUp_of_locallyCausallyOpen_bare :
    ¬ ∀ P : Precausality ℝ, P.OpenChronology → P.PushUp → P.LocallyCausallyOpen → P.CausallyOpenFuture := fun h =>
  jumpLine_not_causallyOpenFuture (h _ jumpLine_openChronology jumpLine_pushUp jumpLine_locallyCausallyOpen)

/-- **`prop:topological_spacetime_absolutely_minimal` without absolute minimality, as printed,
is false** for precausalities with an open chronology: local causal openness in the future does not give causal openness in the future. -/
theorem not_causallyOpenFuture_of_locallyCausallyOpenFuture_bare :
    ¬ ∀ P : Precausality ℝ, P.OpenChronology → P.LocallyCausallyOpenFuture → P.CausallyOpenFuture := fun h =>
  jumpLine_not_causallyOpenFuture (h _ jumpLine_openChronology jumpLine_locallyCausallyOpen.future)

/-- **`prop:topological_spacetime_absolutely_minimal` without absolute minimality, DEC-8
reading, is false** for precausalities with an open chronology: two-sided local causal openness does not give causal openness. -/
theorem not_causallyOpen_of_locallyCausallyOpen_bare :
    ¬ ∀ P : Precausality ℝ, P.OpenChronology → P.LocallyCausallyOpen → P.CausallyOpen := fun h =>
  jumpLine_not_causallyOpen (h _ jumpLine_openChronology jumpLine_locallyCausallyOpen)

/-- **The jump line's full form, with the node** (a precausality: it does not glue). It is future
one-connected, vacuously, on every open set. It is push-up (also locally), two-sided locally
causally open, globally hyperbolic, causally compact, causal, strongly causal in both forms, with a
time function, and curves extend. It is not absolutely minimal, not causally open in the future or
two-sided, not causally arc-connected, without chronal neighbours, not tarentin, not causally
plain, and has no chronal neighbour at some point. -/
theorem jumpLine_separates_futureOneConnected :
    jumpLine.OpenChronology ∧
      jumpLine.FutureOneConnected ∧ (∀ W : Opens ℝ, jumpLine.FutureOneConnectedOn W) ∧
      jumpLine.PushUp ∧ jumpLine.LocallyPushUp ∧ jumpLine.LocallyCausallyOpen ∧
      jumpLine.LocallyCausallyOpenFuture ∧ jumpLine.GloballyHyperbolic ∧
      jumpLine.CausallyCompact ∧ jumpLine.IsCausal ∧ jumpLine.StronglyCausal ∧
      jumpLine.StronglyCausalOpen ∧ jumpLine.HasTimeFunction ∧ jumpLine.CurvesExtend ∧
      ¬ jumpLine.AbsolutelyMinimal ∧ ¬ jumpLine.CausallyOpenFuture ∧ ¬ jumpLine.CausallyOpen ∧
      ¬ jumpLine.CausallyArcConnected ∧ ¬ jumpLine.ChronalNeighbours ∧ ¬ jumpLine.Tarentin ∧
      ¬ jumpLine.CausallyPlain ∧ ¬ jumpLine.HasChronalNeighbourEverywhere := by
  obtain ⟨hOC, hPU, hLCO, hGH, hSCO, hTF, hNCOF, hNCO, hNAM, hNAC, hNCN, hNT, hNCP⟩ :=
    jumpLine_separates_causallyOpenFuture
  exact ⟨hOC, Precausality.futureOneConnectedOn_of_forall_not_lt fun _ _ h => h,
    fun _ => Precausality.futureOneConnectedOn_of_forall_not_lt fun _ _ h => h, hPU,
    hPU.locallyPushUp, hLCO, hLCO.future, hGH, hGH.2, hGH.1, hSCO.stronglyCausal, hSCO, hTF,
    hTF.curvesExtend, hNAM, hNCOF, hNCO, hNAC, hNCN, hNT, hNCP,
    Precausality.not_hasChronalNeighbourEverywhere_of_forall_not_lt fun _ _ h => h⟩

end NoGluing

end Causal
