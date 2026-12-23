import Causal.NestedCausalities
import Causal.LineDevelopment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The nesting of inextensible curves: reflexive, transitive, invariant under time reversal, and not monotone in the open set

**Moved** (T-abs-gluing-field; DEC-167, DEC-309). A causality glues, so the objects which do not
glue are precausalities, and what is proved of them is stated on precausalities. From this module,
under the same full names unless said: `Causality.curveNestedOn_allRelated`, in
`Causal.NoGluing.ChainsAllRelated`; `timelikeLine_inextensibleNestedOn_allRelated`,
`timelikeLine_inextensibleNested_basics`, `CoarsePoint.causalCurveIn_step`,
`CoarsePoint.inextensible_step`, `CoarsePoint.not_allRelated_inextensibleNestedOn_nearOpens`,
`CoarsePoint.causalCurveIn_of_nearOpenOn`, `CoarsePoint.nearOpenOn_of_causalCurveIn`,
`CoarsePoint.extensible_of_lt_two`, `CoarsePoint.allRelated_extensible`,
`CoarsePoint.allRelated_inextensibleNestedOn_top`,
`CoarsePoint.separates_inextensibleNestedOn_mono`, `not_inextensibleNestedOn_mono`, in
`Causal.NoGluing.ChainsInextensibleNested`. There `allRelated` is a precausality, read so
below on `ℝ`; on the coarse space, which is preirreducible, it glues, and the statements on
`CoarsePoint` and `not_inextensibleNestedOn_mono` are about the causality
`LineDevelopment.allRelatedCausality`: they are unchanged.

No label of `ETT.tex` is certified here: the file is the programme target
`T-abs-inextensible-nested-basics` (layer 1, `programme/roadmap.toml`), the keeper's proposal of
T-lad-nested-inextensible (journal 2026-11-22 23:10: "InextensibleNestedOn.refl/trans/dual"). It
gives the ladder's pair node `inextensible_nested` (`Causal.Causality.InextensibleNestedOn C C' W`,
`Causal.NestedCausalities`) its basic lemmas, and settles the question its entry left open:

> C is inextensibly nested in C' on an open W: every inextensible causal curve of W for C is an
> inextensible causal curve of W for C' (W = M unless an entry names W; not known to pass to a
> smaller open) (the `[[property]]` `inextensible_nested`'s `what`, the ladder at `a4ce20a2`)

* `Causality.InextensibleNestedOn.refl`, `Causality.InextensibleNestedOn.trans` — **with no
  hypothesis**. The definition asks of a `C`-inextensible curve that it be `C'`-inextensible, which
  includes being a `C'`-causal curve (`Inextensible` is `CausalCurveIn ∧ ¬ Extensible`), so the
  composite needs nothing of the middle causality.
* `Causality.InextensibleNestedOn.dual`, `Causality.dual_inextensibleNestedOn_iff` — time reversal,
  through `Causality.Inextensible.of_dual_reverse` and `Causality.dual_inextensible_iff` (a curve is
  inextensible iff, run backwards, it is inextensible for the reversed causality; one direction is
  the library's `Inextensible.dual_reverse`).
* **Not monotone in the open set**: `Causal.not_inextensibleNestedOn_mono` refutes "nested on `W`,
  `V ≤ W` ⇒ nested on `V`". Witness on the coarse space `Causal.CoarsePoint` (two near points
  forming an open set, a far point for each set of reals, the open sets `∅`, the near points and
  everything): `allRelated` is inextensibly nested in `diag` (a point related only to itself) on
  the whole space (`CoarsePoint.allRelated_inextensibleNestedOn_top`), vacuously, since no causal
  curve of `allRelated` is inextensible there (`CoarsePoint.allRelated_extensible`: its image
  misses a far point, by Cantor, which it reaches after its parameters are squeezed below `π / 2`
  by `arctan`); and not on the near points
  (`CoarsePoint.not_allRelated_inextensibleNestedOn_nearOpens`): the step from one near point to
  the other is inextensible there for `allRelated` (its image is all of them) and is no causal
  curve of `diag`. Bundled: `CoarsePoint.separates_inextensibleNestedOn_mono`, with both
  causalities absolutely minimal on every open set (`CoarsePoint.absolutelyMinimalOn`: every open
  cover of a nonempty open `W` has a member containing `W`), so that it stands in either form of DEC-167's
  gluing, and `diag` causal (`CoarsePoint.diag_isCausal`).
* What does pass: `Causality.InextensibleNestedOn.mono_of_inextensible` (nesting on `W` gives it on
  `V ≤ W` when every `C`-inextensible curve of `V` is `C`-inextensible in `W`), through
  `Causality.Inextensible.restrict` (an inextensible curve of `W` with image in `V` is one of `V`).
* Witnesses (kb/0011): `Causality.curveNestedOn_allRelated` (every causal curve is one of
  `allRelated`), `Causal.timelikeLine_inextensibleNestedOn_allRelated` (the timelike line is
  inextensibly nested in `allRelated` at `M`, through
  `GloballyHyperbolic.inextensibleNestedOn_top`),
  `Causal.timelikeLine_inextensibleNested_basics` (refl, trans and dual on the timelike line).

## Hypothesis checklist

| target's assertion | here |
|---|---|
| `.refl` | ✓ no hypothesis |
| `.trans` | ✓ no hypothesis: the definition asks the middle causality's curves to be its causal curves (`Inextensible` is `CausalCurveIn ∧ ¬ Extensible`) |
| `.dual` (time reversal) | ✓ no hypothesis; an iff |
| monotonicity in the open set "if it holds" | refuted in Lean on a space that is not T1 (see SCOPE); a sufficient condition, `hV` |
| instance arguments | none, for every lemma |

## SCOPE (disclosed)

* **The counterexample's space is not T1** (nor T0: two far points have the same neighbourhoods),
  so it is not one of ETT's topological spacetimes; it is second countable (three open sets: not
  proved in Lean), and `allRelated` is not causal (`diag` is). It is vacuous on `M`: there is no
  inextensible causal curve of `allRelated` at all, so the conclusion of the curves-extend theorem
  fails there (its T1 hypothesis does; kb/0142).
* **On a Hausdorff, second countable space the bare monotonicity is argued false, not in Lean**:
  on the circle `ℝ/3ℤ`, `C'` clockwise motion and `C` clockwise motion that never passes a point
  `p` (`x ≤ y` iff the clockwise arc `(x, y]` misses `p`, and `x ≪ y` asks moreover `x ≠ p`, so
  that `I⁻` stays open; not `cutLine`'s convention carried to the circle, under which `C` is not
  causal; `C` is causal, `C'` is not; the relations are not in Lean), `V` the circle minus a
  point `q ≠ p`. A `C`-curve never passes `p`, so its lift moves less than a turn and has a limit
  at both ends; it extends at an end unless the end is the start at `p` or the approach to `p`, so
  a `C`-inextensible curve of the circle starts at `p` and comes back to it: its image is the
  circle, and it is `C'`-inextensible. In `V`, the arc from `p` clockwise to `q` is
  `C`-inextensible and `C'` extends it at `p` from the other side. With both causalities causal
  the question is open.
* Why it fails: an inextensible curve of `V` need not be one of `W` (it may extend out of `V`),
  and nothing ties the `C'`-extensions inside `V` to the `C`-inextensible curves of `W`.
* `arctan` and `π` enter one proof only (`CoarsePoint.allRelated_extensible`), to reparametrise a
  curve's real parameter into a bounded interval; no metric of a spacetime is used.
* `CoarsePoint.diag` is built on `CoarsePoint.diagPre`, which glues (`CoarsePoint.diagPre_glues`;
  `docs/GLUING-DESIGN.md`, § 4, step 1).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Function

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C C' C'' : Causality M} {V W : Opens M} {I : Set ℝ} {c : ℝ → M}

/-! ## 1. Reflexivity and transitivity -/

/-- **Reflexivity**: every causality is inextensibly nested in itself, on every open set. -/
theorem InextensibleNestedOn.refl (C : Causality M) (W : Opens M) : InextensibleNestedOn C C W :=
  fun _ _ h => h

/-- **Transitivity**, with no hypothesis on the middle causality: its inextensible curves are
its causal curves. -/
theorem InextensibleNestedOn.trans (h : InextensibleNestedOn C C' W)
    (h' : InextensibleNestedOn C' C'' W) : InextensibleNestedOn C C'' W :=
  fun _ _ hc => h' (h hc)

/-! ## 2. Time reversal -/

/-- An inextensible curve of the reversed causality, run backwards, is inextensible. -/
theorem Inextensible.of_dual_reverse (h : C.dual.Inextensible W (-I) (fun t => c (-t))) :
    C.Inextensible W I c := by
  have h' := h.dual_reverse
  simp only [neg_neg] at h'
  exact h'

/-- **Inextensibility under time reversal**: a curve is inextensible iff, run backwards, it is
inextensible for the reversed causality. -/
theorem dual_inextensible_iff :
    C.dual.Inextensible W (-I) (fun t => c (-t)) ↔ C.Inextensible W I c :=
  ⟨Inextensible.of_dual_reverse, Inextensible.dual_reverse⟩

/-- **Time reversal**: the nesting passes to the reversed causalities. -/
theorem InextensibleNestedOn.dual (h : InextensibleNestedOn C C' W) :
    InextensibleNestedOn C.dual C'.dual W := fun _ _ hc =>
  Inextensible.of_dual_reverse (C := C'.dual) (h hc.dual_reverse)

/-- The nesting of the reversed causalities is the nesting. -/
theorem dual_inextensibleNestedOn_iff :
    InextensibleNestedOn C.dual C'.dual W ↔ InextensibleNestedOn C C' W :=
  ⟨fun h => h.dual, fun h => h.dual⟩

/-! ## 3. Change of open set -/

/-- An inextensible curve of `W` with image in an open `V ≤ W` is an inextensible curve of `V`:
an extension in `V` is one in `W`. -/
theorem Inextensible.restrict (h : C.Inextensible W I c) (hVW : V ≤ W) (hV : ∀ t ∈ I, c t ∈ V) :
    C.Inextensible V I c := by
  refine ⟨⟨h.1.nonempty, h.1.ordConnected, fun a ha b hb => CurveOn.restrict (h.1.curve a ha b hb)
    le_rfl le_rfl hVW fun t ht => hV t (h.1.ordConnected.out ha hb ht)⟩, ?_⟩
  rintro ⟨I', c', hs⟩
  exact h.2 ⟨I', c', hs.curve.mono_opens hVW, hs.reparam, hs.grows⟩

/-- **The nesting passes to a smaller open `V`** when every inextensible curve of `V` for the
narrower causality is inextensible in `W`. It does not in general:
`Causal.not_inextensibleNestedOn_mono`. -/
theorem InextensibleNestedOn.mono_of_inextensible (h : InextensibleNestedOn C C' W) (hVW : V ≤ W)
    (hV : ∀ ⦃I : Set ℝ⦄ ⦃c : ℝ → M⦄, C.Inextensible V I c → C.Inextensible W I c) :
    InextensibleNestedOn C C' V := fun _ _ hc =>
  (h (hV hc)).restrict hVW fun _ ht => hc.1.mem ht

end Causality

/-! ## 5. Not monotone in the open set -/

/-- The points of the counterexample: two near points and one far point for every set of reals. -/
inductive CoarsePoint
  | near (b : Bool)
  | far (S : Set ℝ)

namespace CoarsePoint

variable {I J : Set ℝ} {c d : ℝ → CoarsePoint}

/-- The near points. -/
def nearSet : Set CoarsePoint := range near

/-- The set of reals a point carries (`∅` for a near point): what Cantor's theorem is applied to. -/
def toSet : CoarsePoint → Set ℝ
  | near _ => ∅
  | far S => S

/-- The coarse topology: the open sets are `∅`, the two near points, and everything. -/
instance : TopologicalSpace CoarsePoint where
  IsOpen s := ((∃ S, far S ∈ s) → s = univ) ∧ (near false ∈ s ↔ near true ∈ s)
  isOpen_univ := ⟨fun _ => rfl, Iff.rfl⟩
  isOpen_inter s t hs ht := by
    refine ⟨fun ⟨S, hS⟩ => ?_, and_congr hs.2 ht.2⟩
    rw [hs.1 ⟨S, hS.1⟩, ht.1 ⟨S, hS.2⟩, univ_inter]
  isOpen_sUnion F hF := by
    refine ⟨fun ⟨S, hS⟩ => ?_, ?_⟩
    · obtain ⟨s, hsF, hSs⟩ := mem_sUnion.1 hS
      exact eq_univ_of_univ_subset ((hF s hsF).1 ⟨S, hSs⟩ ▸ subset_sUnion_of_mem hsF)
    · simp only [mem_sUnion]
      exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, (hF s hs).2.1 h⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, (hF s hs).2.2 h⟩⟩

theorem isOpen_iff {s : Set CoarsePoint} :
    IsOpen s ↔ ((∃ S, far S ∈ s) → s = univ) ∧ (near false ∈ s ↔ near true ∈ s) :=
  Iff.rfl

theorem isOpen_nearSet : IsOpen nearSet :=
  isOpen_iff.2 ⟨(fun ⟨S, b, hb⟩ => by cases hb), ⟨fun _ => ⟨true, rfl⟩, fun _ => ⟨false, rfl⟩⟩⟩

/-- The two near points, as an open set. -/
def nearOpens : Opens CoarsePoint := ⟨nearSet, isOpen_nearSet⟩

/-- An open set containing a far point is everything. -/
theorem eq_univ_of_far_mem (U : Opens CoarsePoint) {S : Set ℝ} (h : far S ∈ U) :
    (U : Set CoarsePoint) = univ :=
  (isOpen_iff.1 U.isOpen).1 ⟨S, h⟩

/-- An open set containing a near point contains both. -/
theorem nearSet_subset (U : Opens CoarsePoint) {b : Bool} (h : near b ∈ U) :
    nearSet ⊆ U := by
  have hU := (isOpen_iff.1 U.isOpen).2
  rintro _ ⟨b', rfl⟩
  cases b <;> cases b'
  · exact h
  · exact hU.1 h
  · exact hU.2 h
  · exact h

/-! ### Gluing: every precausality of the coarse space is absolutely minimal on every open set -/

/-- Every open cover of a nonempty open `W` has a member containing `W`, so **every precausality of the
coarse space is absolutely minimal on every open set** (DEC-167, either form). -/
theorem absolutelyMinimalOn (Q : Precausality CoarsePoint) (W : Opens CoarsePoint) :
    Q.AbsolutelyMinimalOn W := by
  intro S hS V hVW x y
  have hcover : (∃ z, z ∈ V) → ∃ O ∈ S, V ≤ O := by
    rintro ⟨z, hz⟩
    by_cases hfar : ∃ S', far S' ∈ V
    · obtain ⟨S', hS'⟩ := hfar
      obtain ⟨O, hO, hzO⟩ := hS _ (hVW hS')
      refine ⟨O, hO, fun w _ => ?_⟩
      have := eq_univ_of_far_mem O hzO
      show w ∈ (O : Set CoarsePoint)
      rw [this]
      trivial
    · obtain ⟨O, hO, hzO⟩ := hS z (hVW hz)
      refine ⟨O, hO, fun w hw => ?_⟩
      cases w with
      | far S' => exact absurd ⟨S', hw⟩ hfar
      | near b' =>
        cases z with
        | far S' => exact absurd ⟨S', hz⟩ hfar
        | near b => exact nearSet_subset O hzO ⟨b', rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨O, hO, hVO⟩ := hcover ⟨x, Q.le_mem_left h⟩
    exact Relation.TransGen.single ⟨O, hO, by rwa [inf_eq_left.2 hVO]⟩
  · obtain ⟨O, hO, hVO⟩ := hcover ⟨x, Q.lt_mem_left h⟩
    exact Relation.TransGen.single ⟨O, hO, by rwa [inf_eq_left.2 hVO]⟩

/-- The precausality of `diag`. -/
def diagPre : Precausality CoarsePoint where
  le U x y := x ∈ U ∧ x = y
  lt _ _ _ := False
  le_mem_left h := h.1
  le_mem_right h := h.2 ▸ h.1
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := ⟨hx, rfl⟩
  le_trans h₁ h₂ := ⟨h₁.1, h₁.2.trans h₂.2⟩
  lt_trans h₁ _ := h₁.elim
  le_mono h _ _ h' := ⟨h h'.1, h'.2⟩
  lt_mono _ _ _ h' := h'.elim

/-- `diagPre` glues, as every precausality of the coarse space does (`absolutelyMinimalOn`). -/
theorem diagPre_glues : diagPre.Glues := absolutelyMinimalOn diagPre

/-- The causality in which a point is related only to itself: its causal curves are constant. -/
def diag : Causality CoarsePoint where
  toPrecausality := diagPre
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues := diagPre_glues

theorem diag_toPrecausality : diag.toPrecausality = diagPre := rfl

/-! ### The near side: a step from one near point to the other -/

/-- The step: the first near point up to time `0`, the second after. -/
noncomputable def step (t : ℝ) : CoarsePoint := if t ≤ 0 then near false else near true

theorem step_mem (t : ℝ) : step t ∈ nearSet := by
  unfold step
  split_ifs
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- **The step is not a causal curve of `diag`**: it jumps at `0`. -/
theorem not_diag_causalCurveIn_step : ¬ diag.CausalCurveIn nearOpens univ step := by
  intro h
  obtain ⟨l, u, hl, hu, hrel⟩ := (h.curve (-1) trivial 1 trivial).rel 0
    ⟨by norm_num, by norm_num⟩ nearOpens le_rfl (step_mem 0)
  have hu' : 0 < min (u / 2) 1 := lt_min (by linarith) one_pos
  have h1 := (hrel 0 ⟨by norm_num, by norm_num⟩ (min (u / 2) 1)
    ⟨by linarith, min_le_right _ _⟩ hl hu' ((min_le_left _ _).trans_lt (by linarith))).2
  have h0 : step 0 = near false := by simp [step]
  have h2 : step (min (u / 2) 1) = near true := by simp [step, not_le.2 hu']
  rw [h0, h2] at h1
  cases h1

/-! ### The whole space: no causal curve of `allRelated` is inextensible -/

/-- The causal curves of `allRelated` over `J`, read on the topology: a near point of the curve has
a window of parameters of `J` in which the curve stays near. -/
def NearOpenOn (c : ℝ → CoarsePoint) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, c t ∈ nearSet → ∃ l < t, ∃ u, t < u ∧ ∀ s ∈ J, l < s → s < u → c s ∈ nearSet

/-! ### The witness, bundled -/

/-- `diag` is causal. -/
theorem diag_isCausal : diag.IsCausal := fun _ _ h _ => h.2

end CoarsePoint

end Causal
