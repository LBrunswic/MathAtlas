import Causal.GHWithoutTarentin
import Causal.GluingModels.NonMinimal
import Causal.NoGluing.Basic
import Causal.NoGluing.Curves

/-!
# The arcs: a precausality for arcs of any kind, a causality for continuous ones

Programme target `T-abs-gluing-retype-constructions` (DEC-167, DEC-309;
`lean-causal/docs/GLUING-DESIGN.md`, §§ 3–4, step 2). No label of `ETT.tex` is certified by this file.
ETT-layer imports only, no model, no metric notion. It restates every theorem of
`Causal.GHWithoutTarentin`, `Causal.LscSeparations` and `Causal.GluingModels.NonMinimal` on the
constructor `Causal.arcCausality`, which takes any family of arcs.

> `arcCausality` takes `∀ i, Continuous (γ i)`; its precausality form takes any arc.
> (`lean-causal/docs/GLUING-DESIGN.md`, § 3)

* **`arcPrecausality γ`**, for any family of maps `γ i : ℝ → M` — `x ≤_U y` iff `x = y ∈ U` or a chain
  of steps along the arcs inside `U` runs from `x` to `y`; `≪` empty. It has an open chronology
  (`arcPrecausality_openChronology`). For continuous arcs it is causally arc-connected, hence glues
  (`arcPrecausality_glues`); for the jumping arc it does not (`arcPrecausality_jumpArc_not_glues`).
* **`arcCausality γ hγ`**, for continuous arcs — the causality, kept through its gluing proof
  (`arcCausality_glues`), with the theorems of `Causal.arcCausality` under their names.
* **Coherent arcs** (`Causal.ArcCoherent`) — the theorems `ArcCoherent.*`, on the precausality: they
  hold for any arcs, and read on `arcCausality γ hγ` by definitional equality.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `Causal.arcCausality γ`, any `γ`, a causality | ⚠ restated: a precausality with `OpenChronology`; a causality under `∀ i, Continuous (γ i)` |
| the facts whose proof uses the arcs' continuity | ✓ carried: `∀ i, Continuous (γ i)` |

## SCOPE (disclosed)

* The four causalities of the library built on arcs, `forkCausality`, `loopFan`, `scaledFan` and
  `rayCircle`, have continuous arcs: they glue and stay causalities, instances of
  `arcCausality γ hγ` (checked by `rfl` in `NoGluing.AgreementConstructions`). Their theorems are not
  restated.
* Continuity is sufficient, not necessary: only the values on `[0, 1]` are read. What refutes gluing
  is a relation between two distinct points in every open set holding both
  (`Causal.GluingModels.not_absolutelyMinimal_of_le_of_ne`), as for the jumping arc.
* `arcStep`, `ArcCoherent`, `ArcCoherent.arcStep_trans`, `ArcCoherent.transGen_iff` and `jumpArc` name
  no causality and are used from the library.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation Filter

universe u v

/-- `Causal.Causality.causallyArcConnectedOn_iff`, for a precausality: of
`def:causal_arc_connectedness` only the existence of the curves is to be checked. -/
theorem Precausality.causallyArcConnectedOn_iff {M : Type u} [TopologicalSpace M]
    {P : Precausality M} {W : Opens M} : P.CausallyArcConnectedOn W ↔
    ∀ U : Opens M, U ≤ W → ∀ p q : M,
      (P.le U p q → ∃ c : ℝ → M, P.CausalCurveOn U c 0 1 ∧ c 0 = p ∧ c 1 = q) ∧
      (P.lt U p q → ∃ c : ℝ → M, P.ChronalCurveOn U c 0 1 ∧ c 0 = p ∧ c 1 = q) := by
  constructor
  · intro h U hU p q
    exact ⟨(h U hU p q).1.1, (h U hU p q).2.1⟩
  · intro h U hU p q
    refine ⟨⟨(h U hU p q).1, ?_⟩, ⟨(h U hU p q).2, ?_⟩⟩
    · rintro ⟨c, hc, rfl, rfl⟩
      exact hc.le_of_le le_rfl zero_le_one le_rfl
    · rintro ⟨c, hc, rfl, rfl⟩
      exact hc.lt_of_lt le_rfl zero_lt_one le_rfl

namespace NoGluing

section Arcs

variable {M : Type u} [TopologicalSpace M] {ι : Type v}

/-! ### Arcs of any kind -/

/-- **The precausality carried by the arcs `γ`**, of any kind: `x ≤_U y` iff `x = y ∈ U` or a chain of
steps along the arcs inside `U` runs from `x` to `y`; `≪` empty. Reflexivity, transitivity and
monotonicity are free (`TransGen`); the reflexive clause serves the points on no arc. -/
def arcPrecausality (γ : ι → ℝ → M) : Precausality M where
  le U x y := (x ∈ U ∧ x = y) ∨ TransGen (arcStep γ U) x y
  lt _ _ _ := False
  le_mem_left h := by
    rcases h with ⟨hx, -⟩ | h
    · exact hx
    · obtain ⟨_, h, -⟩ := TransGen.head'_iff.1 h
      exact h.mem_left
  le_mem_right h := by
    rcases h with ⟨hx, rfl⟩ | h
    · exact hx
    · obtain ⟨_, -, h⟩ := TransGen.tail'_iff.1 h
      exact h.mem_right
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := Or.inl ⟨hx, rfl⟩
  le_trans h₁ h₂ := by
    rcases h₁ with ⟨-, rfl⟩ | h₁
    · exact h₂
    · rcases h₂ with ⟨-, rfl⟩ | h₂
      · exact Or.inr h₁
      · exact Or.inr (h₁.trans h₂)
  lt_trans h _ := h
  le_mono h _ _ h' := by
    rcases h' with ⟨hx, rfl⟩ | h'
    · exact Or.inl ⟨h hx, rfl⟩
    · exact Or.inr (h'.mono fun _ _ hab => hab.mono h)
  lt_mono _ _ _ h' := h'

/-- The arcs have an open chronology, the empty one: a causality but for gluing. -/
theorem arcPrecausality_openChronology (γ : ι → ℝ → M) : (arcPrecausality γ).OpenChronology where
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty

variable {γ : ι → ℝ → M} {U : Opens M} {x y z p q : M}

theorem arcPrecausality_le :
    (arcPrecausality γ).le U x y ↔ (x ∈ U ∧ x = y) ∨ TransGen (arcStep γ U) x y := Iff.rfl

theorem arcPrecausality_not_lt : ¬ (arcPrecausality γ).lt U x y := id

theorem arcStep.le (h : arcStep γ U x y) : (arcPrecausality γ).le U x y :=
  Or.inr (TransGen.single h)

/-- Along an arc, the later point follows the earlier one in `M`. -/
theorem arcPrecausality_le_arc (i : ι) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (arcPrecausality γ).le ⊤ (γ i s) (γ i t) :=
  arcStep.le ⟨i, s, t, hs, hst, ht, rfl, rfl, fun _ _ => trivial⟩

/-- A step is realised by its arc, reparametrised over `[0, 1]`: a causal curve of `U`. -/
theorem arcStep.exists_causalCurveOn (hγ : ∀ i, Continuous (γ i)) (h : arcStep γ U x y) :
    ∃ c : ℝ → M, (arcPrecausality γ).CausalCurveOn U c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  obtain ⟨i, s, t, h0, hst, h1, rfl, rfl, hU⟩ := h
  rcases hst.lt_or_eq with hlt | heq
  · have hc : (arcPrecausality γ).CausalCurveOn U (γ i) s t := by
      refine ⟨hU, fun r _ N _ hrN => ?_⟩
      obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1
        ((hγ i).continuousAt.preimage_mem_nhds (N.isOpen.mem_nhds hrN))
      refine ⟨l, u, hl, hu, fun σ hσ σ' hσ' h1' h2 h3 =>
        arcStep.le ⟨i, σ, σ', by linarith [hσ.1], h2.le, by linarith [hσ'.2], rfl, rfl,
          fun ρ hρ => hlu ⟨by linarith [hρ.1], by linarith [hρ.2]⟩⟩⟩
    have hc' : CurveOn (arcPrecausality γ).le U (γ i) ((t - s) * 0 + s) ((t - s) * 1 + s) := by
      rw [mul_zero, zero_add, mul_one, sub_add_cancel]; exact hc
    exact ⟨_, CurveOn.comp_affine (sub_pos.2 hlt) hc', by simp, by simp⟩
  · subst heq
    exact ⟨fun _ => γ i s, Precausality.causalCurveOn_const (hU s ⟨le_rfl, le_rfl⟩), rfl, rfl⟩

/-- **The arc precausality is causally arc-connected** (`def:causal_arc_connectedness`): a chain of
steps is realised by the concatenation of their arcs (`CurveOn.exists_concat`); `≪` is empty. -/
theorem arcPrecausality_causallyArcConnected (hγ : ∀ i, Continuous (γ i)) :
    (arcPrecausality γ).CausallyArcConnected := by
  refine Precausality.causallyArcConnectedOn_iff.2 ?_
  intro U _ p q
  refine ⟨fun hpq => ?_, fun h => False.elim h⟩
  rcases hpq with ⟨hp, rfl⟩ | hpq
  · exact ⟨fun _ => p, Precausality.causalCurveOn_const hp, rfl, rfl⟩
  · induction hpq with
    | single h => exact arcStep.exists_causalCurveOn hγ h
    | tail _ h ih =>
      obtain ⟨c₁, hc₁, h0, h1⟩ := ih
      obtain ⟨c₂, hc₂, h2, h3⟩ := arcStep.exists_causalCurveOn hγ h
      obtain ⟨c, hc, hc0, hc1⟩ := CurveOn.exists_concat (arcPrecausality γ).isRelFamily_le hc₁
        hc₂ (h1.trans h2.symm)
      exact ⟨c, hc, hc0.trans h0, hc1.trans h3⟩

theorem arcPrecausality_causallyArcConnectedOn (hγ : ∀ i, Continuous (γ i)) (W : Opens M) :
    (arcPrecausality γ).CausallyArcConnectedOn W :=
  fun U _ => arcPrecausality_causallyArcConnected hγ U le_top

/-- **The arc precausality is absolutely minimal** (`cor:causalement_connexe_minimal`). -/
theorem arcPrecausality_absolutelyMinimal (hγ : ∀ i, Continuous (γ i)) :
    (arcPrecausality γ).AbsolutelyMinimal :=
  (arcPrecausality_causallyArcConnected hγ).absolutelyMinimal

/-- Absolutely minimal on every open set, for every cover of it (the gluing reading of
`defi:causalite`, OQ-18). -/
theorem arcPrecausality_absolutelyMinimalOn (hγ : ∀ i, Continuous (γ i)) (W : Opens M) :
    (arcPrecausality γ).AbsolutelyMinimalOn W :=
  (arcPrecausality_causallyArcConnectedOn hγ W).absolutelyMinimalOn

/-- **The precausality of continuous arcs glues** (DEC-167). -/
theorem arcPrecausality_glues (hγ : ∀ i, Continuous (γ i)) : (arcPrecausality γ).Glues :=
  arcPrecausality_absolutelyMinimalOn hγ

/-- Push-up holds vacuously: `≪` is empty. -/
theorem arcPrecausality_pushUp : (arcPrecausality γ).PushUp := by
  rw [Precausality.pushUp_iff]
  intro U x y z
  exact ⟨fun h _ => h.elim, fun _ h => h.elim⟩

/-- No chronal neighbours: `≪` is empty. -/
theorem arcPrecausality_not_chronalNeighbours [Nonempty M] :
    ¬ (arcPrecausality γ).ChronalNeighbours := fun h =>
  let ⟨_, _, hp⟩ := h.1 ⊤ (Classical.arbitrary M) trivial
  hp

/-- The jumping arc relates `0` to `1` in every open set holding both, a non-local relation: its
precausality is not absolutely minimal. The arc is not continuous. -/
theorem GluingModels.arcPrecausality_jumpArc_not_minimal :
    ¬ (arcPrecausality Causal.GluingModels.jumpArc).AbsolutelyMinimal :=
  Causal.GluingModels.not_absolutelyMinimal_of_le_of_ne zero_ne_one fun V h0 h1 => Or.inr
    (TransGen.single ⟨(), 0, 1, le_rfl, zero_le_one, le_rfl, by simp [Causal.GluingModels.jumpArc],
      by norm_num [Causal.GluingModels.jumpArc],
      fun r _ => by unfold Causal.GluingModels.jumpArc; split_ifs <;> assumption⟩)

/-- **The precausality of the jumping arc does not glue** (DEC-167). -/
theorem arcPrecausality_jumpArc_not_glues :
    ¬ (arcPrecausality Causal.GluingModels.jumpArc).Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal GluingModels.arcPrecausality_jumpArc_not_minimal

/-! ### Continuous arcs: the causality -/

/-- **The causality carried by the continuous arcs `γ`**: `arcPrecausality γ`, which has an open
chronology and glues (`arcCausality_glues`, the value of the gluing field of DEC-167). -/
def arcCausality (γ : ι → ℝ → M) (_hγ : ∀ i, Continuous (γ i)) : Causality M where
  toPrecausality := arcPrecausality γ
  le_of_lt := (arcPrecausality_openChronology γ).le_of_lt
  isOpen_lt_right := (arcPrecausality_openChronology γ).isOpen_lt_right
  isOpen_lt_left := (arcPrecausality_openChronology γ).isOpen_lt_left

@[simp] theorem arcCausality_toPrecausality (hγ : ∀ i, Continuous (γ i)) :
    (arcCausality γ hγ).toPrecausality = arcPrecausality γ := rfl

/-- The causality of continuous arcs glues. -/
theorem arcCausality_glues (hγ : ∀ i, Continuous (γ i)) :
    (arcCausality γ hγ).toPrecausality.Glues := arcPrecausality_glues hγ

theorem arcCausality_le (hγ : ∀ i, Continuous (γ i)) :
    (arcCausality γ hγ).le U x y ↔ (x ∈ U ∧ x = y) ∨ TransGen (arcStep γ U) x y := Iff.rfl

theorem arcCausality_not_lt (hγ : ∀ i, Continuous (γ i)) : ¬ (arcCausality γ hγ).lt U x y := id

/-- Along an arc, the later point follows the earlier one in `M`. -/
theorem arcCausality_le_arc (hγ : ∀ i, Continuous (γ i)) (i : ι) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) : (arcCausality γ hγ).le ⊤ (γ i s) (γ i t) := arcPrecausality_le_arc i hs hst ht

/-- **The arc causality is causally arc-connected** (`def:causal_arc_connectedness`). -/
theorem arcCausality_causallyArcConnected (hγ : ∀ i, Continuous (γ i)) :
    (arcCausality γ hγ).CausallyArcConnected := arcPrecausality_causallyArcConnected hγ

theorem arcCausality_causallyArcConnectedOn (hγ : ∀ i, Continuous (γ i)) (W : Opens M) :
    (arcCausality γ hγ).CausallyArcConnectedOn W := arcPrecausality_causallyArcConnectedOn hγ W

/-- **The arc causality is absolutely minimal** (`cor:causalement_connexe_minimal`). -/
theorem arcCausality_absolutelyMinimal (hγ : ∀ i, Continuous (γ i)) :
    (arcCausality γ hγ).AbsolutelyMinimal := arcPrecausality_absolutelyMinimal hγ

theorem arcCausality_absolutelyMinimalOn (hγ : ∀ i, Continuous (γ i)) (W : Opens M) :
    (arcCausality γ hγ).AbsolutelyMinimalOn W := arcPrecausality_absolutelyMinimalOn hγ W

/-- Push-up holds vacuously: `≪` is empty. -/
theorem arcCausality_pushUp (hγ : ∀ i, Continuous (γ i)) : (arcCausality γ hγ).PushUp :=
  arcPrecausality_pushUp (γ := γ)

/-- No chronal neighbours: `≪` is empty. -/
theorem arcCausality_not_chronalNeighbours [Nonempty M] (hγ : ∀ i, Continuous (γ i)) :
    ¬ (arcCausality γ hγ).ChronalNeighbours := arcPrecausality_not_chronalNeighbours (γ := γ)

/-! ### Coherent arcs -/

/-- **For coherent arcs `≤_U` is the planner's**: `x = y ∈ U`, or `y` follows `x` along one arc
whose piece between them lies in `U`. -/
theorem ArcCoherent.le_iff (hc : ArcCoherent γ) :
    (arcPrecausality γ).le U x y ↔ (x ∈ U ∧ x = y) ∨ arcStep γ U x y := by
  rw [arcPrecausality_le, hc.transGen_iff]

/-- `≤_M` for coherent arcs: equal, or along one arc in the order of the parameters. -/
theorem ArcCoherent.le_top_iff (hc : ArcCoherent γ) :
    (arcPrecausality γ).le ⊤ x y ↔
      x = y ∨ ∃ i s t, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ γ i s = x ∧ γ i t = y := by
  rw [ArcCoherent.le_iff hc]
  constructor
  · rintro (⟨-, h⟩ | ⟨i, s, t, h0, hst, h1, hx, hy, -⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, s, t, h0, hst, h1, hx, hy⟩
  · rintro (h | ⟨i, s, t, h0, hst, h1, hx, hy⟩)
    · exact Or.inl ⟨trivial, h⟩
    · exact Or.inr ⟨i, s, t, h0, hst, h1, hx, hy, fun _ _ => trivial⟩

/-- **Coherent arcs give a causal spacetime** (`def:causal_spacetime`): `x ≤ y ≤ x` along arcs
reaches both points at the same parameters. -/
theorem ArcCoherent.isCausal (hc : ArcCoherent γ) : (arcPrecausality γ).IsCausal := by
  intro x y hxy hyx
  rcases (ArcCoherent.le_top_iff hc).1 hxy with h | ⟨i, s, t, hs, hst, ht, rfl, rfl⟩
  · exact h
  rcases (ArcCoherent.le_top_iff hc).1 hyx with h | ⟨j, s', t', hs', hst', ht', hy, hx⟩
  · exact h.symm
  have e1 := (hc i j t s' ⟨hs.trans hst, ht⟩ ⟨hs', hst'.trans ht'⟩ hy.symm).1
  have e2 := (hc i j s t' ⟨hs, hst.trans ht⟩ ⟨hs'.trans hst', ht'⟩ hx.symm).1
  have : s = t := by linarith
  rw [this]

theorem ArcCoherent.mem_diamond (hc : ArcCoherent γ) {p q : M}
    (hz : z ∈ (arcPrecausality γ).diamond ⊤ p q) :
    z = p ∨ ∃ i s r t, 0 ≤ s ∧ s ≤ r ∧ r ≤ t ∧ t ≤ 1 ∧ γ i s = p ∧ γ i r = z ∧ γ i t = q := by
  obtain ⟨hpz, hzq⟩ := Precausality.mem_diamond.1 hz
  rcases (ArcCoherent.le_top_iff hc).1 hpz with h | ⟨i, s, r, hs, hsr, hr, rfl, rfl⟩
  · exact Or.inl h.symm
  rcases (ArcCoherent.le_top_iff hc).1 hzq with h | ⟨j, s', t, hs', hs't, ht, hz', rfl⟩
  · exact Or.inr ⟨i, s, r, r, hs, hsr, le_rfl, hr, rfl, rfl, h⟩
  · obtain ⟨e, hagree⟩ := hc i j r s' ⟨hs.trans hsr, hr⟩ ⟨hs', hs't.trans ht⟩ hz'.symm
    exact Or.inr ⟨j, s, r, t, hs, hsr, by linarith, ht, (hagree s ⟨hs, hsr⟩).symm,
      (hagree r ⟨hs.trans hsr, le_rfl⟩).symm, rfl⟩

/-- **The diamond between two points of an arc is the piece of the arc between them.** -/
theorem ArcCoherent.diamond_eq_image (hc : ArcCoherent γ) (i : ι) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1) :
    (arcPrecausality γ).diamond ⊤ (γ i s) (γ i t) = γ i '' Icc s t := by
  ext z
  constructor
  · intro hz
    rcases ArcCoherent.mem_diamond hc hz with rfl | ⟨j, s₁, r, t₁, hs₁, hs₁r, hrt₁, ht₁, hp, rfl, hq⟩
    · exact ⟨s, ⟨le_rfl, hst⟩, rfl⟩
    · obtain ⟨e₁, -⟩ := hc i j s s₁ ⟨hs, hst.trans ht⟩ ⟨hs₁, hs₁r.trans (hrt₁.trans ht₁)⟩ hp.symm
      obtain ⟨e₂, hagree⟩ := hc i j t t₁ ⟨hs.trans hst, ht⟩ ⟨hs₁.trans (hs₁r.trans hrt₁), ht₁⟩
        hq.symm
      exact ⟨r, ⟨by linarith, by linarith⟩, hagree r ⟨hs₁.trans hs₁r, by linarith⟩⟩
  · rintro ⟨r, hr, rfl⟩
    exact Precausality.mem_diamond.2 ⟨arcPrecausality_le_arc i hs hr.1 (hr.2.trans ht),
      arcPrecausality_le_arc i (hs.trans hr.1) hr.2 ht⟩

/-- **Coherent continuous arcs give a causally compact spacetime** (`def:causally_compact`): a
diamond is empty, a point, or a compact piece of an arc. -/
theorem ArcCoherent.causallyCompact (hc : ArcCoherent γ) (hγ : ∀ i, Continuous (γ i)) :
    (arcPrecausality γ).CausallyCompact := by
  intro p q
  by_cases hpq : (arcPrecausality γ).le ⊤ p q
  · rcases (ArcCoherent.le_top_iff hc).1 hpq with rfl | ⟨i, s, t, hs, hst, ht, rfl, rfl⟩
    · have hsub : (arcPrecausality γ).diamond ⊤ p p ⊆ {p} := fun z hz => by
        obtain ⟨h1, h2⟩ := Precausality.mem_diamond.1 hz
        exact ArcCoherent.isCausal hc h2 h1
      exact ((Set.finite_singleton p).subset hsub).isCompact
    · rw [ArcCoherent.diamond_eq_image hc i hs hst ht]
      exact isCompact_Icc.image (hγ i)
  · have : (arcPrecausality γ).diamond ⊤ p q = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨h1, h2⟩ := Precausality.mem_diamond.1 hz
      exact hpq ((arcPrecausality γ).le_trans h1 h2)
    rw [this]
    exact isCompact_empty

/-- **Coherent continuous arcs give a globally hyperbolic spacetime** (`def:globally_hyperbolic`). -/
theorem ArcCoherent.globallyHyperbolic (hc : ArcCoherent γ) (hγ : ∀ i, Continuous (γ i)) :
    (arcPrecausality γ).GloballyHyperbolic :=
  ⟨ArcCoherent.isCausal hc, ArcCoherent.causallyCompact hc hγ⟩

/-- A continuous function strictly increasing along each arc is a time function (the ladder's
`time_function`). -/
theorem ArcCoherent.hasTimeFunction (hc : ArcCoherent γ) {T : M → ℝ} (hT : Continuous T)
    (hmono : ∀ i, StrictMonoOn (fun r => T (γ i r)) (Icc 0 1)) :
    (arcPrecausality γ).HasTimeFunction := by
  refine ⟨T, hT, fun x y hxy hne => ?_⟩
  rcases (ArcCoherent.le_top_iff hc).1 hxy with h | ⟨i, s, t, hs, hst, ht, rfl, rfl⟩
  · exact absurd h hne
  rcases hst.lt_or_eq with hlt | heq
  · exact hmono i ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hlt
  · exact absurd (by rw [heq]) hne

/-- A set convex along each arc is causally convex in `M` (`defi:convexite_causale`). -/
theorem ArcCoherent.causallyConvexIn (hc : ArcCoherent γ) {V : Set M}
    (hV : ∀ i s r t, 0 ≤ s → s ≤ r → r ≤ t → t ≤ 1 → γ i s ∈ V → γ i t ∈ V → γ i r ∈ V) :
    (arcPrecausality γ).CausallyConvexIn V ⊤ := by
  refine ⟨fun _ _ => trivial, fun p hp q hq z hz => ?_⟩
  rcases ArcCoherent.mem_diamond hc hz with rfl | ⟨i, s, r, t, hs, hsr, hrt, ht, rfl, rfl, rfl⟩
  · exact hp
  · exact hV i s r t hs hsr hrt ht hp hq

/-! ### Coherent arcs in an open set (`Causal.LscSeparations`) -/

/-- **The diamond of an open `U` for coherent arcs** (the `U`-form of `ArcCoherent.mem_diamond`):
the first point, or a point of the piece of one arc between the two ends, the piece inside `U`. -/
theorem ArcCoherent.mem_diamond_on (hc : ArcCoherent γ)
    (hz : z ∈ (arcPrecausality γ).diamond U p q) :
    z = p ∨ ∃ i s r t, 0 ≤ s ∧ s ≤ r ∧ r ≤ t ∧ t ≤ 1 ∧ γ i s = p ∧ γ i r = z ∧ γ i t = q ∧
      ∀ ρ ∈ Icc s t, γ i ρ ∈ U := by
  obtain ⟨hpz, hzq⟩ := Precausality.mem_diamond.1 hz
  rcases (ArcCoherent.le_iff hc).1 hpz with ⟨-, h⟩ | ⟨i, s, r, hs, hsr, hr, rfl, rfl, hU₁⟩
  · exact Or.inl h.symm
  rcases (ArcCoherent.le_iff hc).1 hzq with ⟨-, h⟩ | ⟨j, s', t, hs', hs't, ht, hz', rfl, hU₂⟩
  · exact Or.inr ⟨i, s, r, r, hs, hsr, le_rfl, hr, rfl, rfl, h, hU₁⟩
  · obtain ⟨e, hagree⟩ := hc i j r s' ⟨hs.trans hsr, hr⟩ ⟨hs', hs't.trans ht⟩ hz'.symm
    subst e
    refine Or.inr ⟨j, s, r, t, hs, hsr, hs't, ht, (hagree s ⟨hs, hsr⟩).symm,
      (hagree r ⟨hs.trans hsr, le_rfl⟩).symm, rfl, fun ρ hρ => ?_⟩
    rcases le_total ρ r with hρr | hρr
    · rw [← hagree ρ ⟨hs.trans hρ.1, hρr⟩]; exact hU₁ ρ ⟨hρ.1, hρr⟩
    · exact hU₂ ρ ⟨hρr, hρ.2⟩

/-- **A subset of `U` convex along every piece of arc inside `U` is causally convex in `U`**
(`defi:convexite_causale`; the `U`-form of `ArcCoherent.causallyConvexIn`). -/
theorem ArcCoherent.causallyConvexIn_on (hc : ArcCoherent γ) {V : Set M} (hVU : V ⊆ U)
    (hV : ∀ i s r t, 0 ≤ s → s ≤ r → r ≤ t → t ≤ 1 → (∀ ρ ∈ Icc s t, γ i ρ ∈ U) →
      γ i s ∈ V → γ i t ∈ V → γ i r ∈ V) :
    (arcPrecausality γ).CausallyConvexIn V U := by
  refine ⟨hVU, fun p hp q hq z hz => ?_⟩
  rcases ArcCoherent.mem_diamond_on hc hz with rfl | ⟨i, s, r, t, hs, hsr, hrt, ht, rfl, rfl, rfl, hU⟩
  · exact hp
  · exact hV i s r t hs hsr hrt ht hU hp hq

end Arcs

end NoGluing

end Causal
