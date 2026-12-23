import Causal.NestedConverse
import Causal.NoGluing.Curves
import Causal.NoGluing.Measures

/-!
# The pointed line, as a precausality that does not glue

Programme target `T-abs-gluing-retype` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§ 4, step 2). Not marked: `rem:K_neq_I` — `ETT.tex:871`, `rem:mesure_unilaterale_ptr` —
`ETT.tex:1045`. ETT-layer imports only, no model, no metric notion. It restates, for the
precausalities `NoGluing.pointedLine` and `NoGluing.pointedLineMR` (one object under two names,
`pointedLineMR_eq_pointedLine`), every theorem of `Causal.LinesReachable`, `Causal.MeasureRemarks`,
`Causal.NestedConverse` and `Causal.GluingModels.NonMinimal` on the causalities of those names, under
the same name with `NoGluing` after `Causal`.

* **The object** — `pointedLine` (only `0` has a future, `0 ≤_U y` for `[0, y] ⊂ U`; no chronology),
  `pointedLine_openChronology`, `pointedLine_not_glues`: over the cover `{t < 1, t > 0}` a chain from
  `0` stays below `1`.
* **The history it carries** (DEC-309) — `bubble_need_not_meet_Kplus`: the mechanism of `rem:K_neq_I`
  (every causal bubble of `J^+(p)` meets `K^+(p)`) fails without gluing;
  `pointedLine_separates_curveNested`: curve nesting does not give ≤-nesting;
  `pointedLineMR_not_admissible`: the obstruction of `rem:mesure_unilaterale_ptr` is not vacuous for
  precausalities.

> If $B$ is a causal bubble of $J^+(p)$ […] then $B$ meets $K^+(p)$ while $B\cap I^+(p)=\emptyset$, so
> $K^+(p)\neq I^+(p)$. (`rem:K_neq_I`, `ETT.tex:871`)

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the pointed line as a causality | ⚠ restated: a precausality with `OpenChronology`, without `Glues` |
| the bare forms of curve nesting: `∀ C C' : Causality ℝ` | ⚠ restated: the narrower a precausality with `OpenChronology`, the wider a `Causality` |

## SCOPE (disclosed)

* The separations have `OpenChronology` as first conjunct; for the other theorems it is
  `pointedLine_openChronology`, and the failure of gluing is `pointedLine_not_glues` (and the same for `pointedLineMR`).
* **These are no longer statements about causalities.** For gluing causalities the mechanism of
  `rem:K_neq_I` is refuted elsewhere, under the hypotheses of the paper
  (`Causal.not_bubbleKminusAsPrinted`), curve nesting by the rational line
  (`Causal.rationalLine_not_leNested_spacelikeLine`), and the obstruction has its witness at `E₀`.
* `pointedLine_not_causallyArcConnected` is proved from the constancy of the curves directly.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NoGluing

open Set TopologicalSpace Topology Filter Relation MeasureTheory

/-! ### The object -/

/-- The **pointed line**, a precausality: only `0` has a future, `0 ≤_U y` for `y ≥ 0` with `[0,y] ⊂ U`; no
chronology. It has an open chronology (`pointedLine_openChronology`) and does not glue
(`pointedLine_not_glues`). -/
def pointedLine : Precausality ℝ where
  le U x y := (x = y ∧ x ∈ U) ∨ (x = 0 ∧ 0 < y ∧ Icc 0 y ⊆ (U : Set ℝ))
  lt _ _ _ := False
  le_mem_left h := h.elim (fun h => h.2) fun h => by
    rw [h.1]; exact h.2.2 (left_mem_Icc.2 h.2.1.le)
  le_mem_right h := h.elim (fun h => h.1 ▸ h.2) fun h => h.2.2 (right_mem_Icc.2 h.2.1.le)
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := Or.inl ⟨rfl, hx⟩
  le_trans h₁ h₂ := by
    rcases h₁ with ⟨rfl, -⟩ | h₁
    · exact h₂
    · rcases h₂ with ⟨rfl, -⟩ | ⟨rfl, h, -⟩
      · exact Or.inr h₁
      · exact absurd h₁.2.1 (lt_irrefl 0)
  lt_trans h _ := h
  le_mono h _ _ h' := h'.elim (fun h' => Or.inl ⟨h'.1, h h'.2⟩)
    fun h' => Or.inr ⟨h'.1, h'.2.1, fun _ hz => h (h'.2.2 hz)⟩
  lt_mono _ _ _ h' := h'

/-- The pointed line has an open chronology: it is a causality but for gluing. -/
theorem pointedLine_openChronology : pointedLine.OpenChronology where
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := by simp [pointedLine]
  isOpen_lt_left _ _ := by simp [pointedLine]

/-- The **pointed line** of `rem:mesure_unilaterale_ptr`: the relations of `pointedLine`
(`pointedLineMR_eq_pointedLine`), under the name the measure remarks use. -/
def pointedLineMR : Precausality ℝ where
  le U x y := (x = y ∧ x ∈ U) ∨ (x = 0 ∧ 0 < y ∧ Icc 0 y ⊆ (U : Set ℝ))
  lt _ _ _ := False
  le_mem_left h := h.elim (fun h => h.2) fun h => by
    rw [h.1]; exact h.2.2 (left_mem_Icc.2 h.2.1.le)
  le_mem_right h := h.elim (fun h => h.1 ▸ h.2) fun h => h.2.2 (right_mem_Icc.2 h.2.1.le)
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := Or.inl ⟨rfl, hx⟩
  le_trans h₁ h₂ := by
    rcases h₁ with ⟨rfl, -⟩ | h₁
    · exact h₂
    · rcases h₂ with ⟨rfl, -⟩ | ⟨rfl, h, -⟩
      · exact Or.inr h₁
      · exact absurd h₁.2.1 (lt_irrefl 0)
  lt_trans h _ := h
  le_mono h _ _ h' := h'.elim (fun h' => Or.inl ⟨h'.1, h h'.2⟩)
    fun h' => Or.inr ⟨h'.1, h'.2.1, fun _ hz => h (h'.2.2 hz)⟩
  lt_mono _ _ _ h' := h'

/-- The two names denote one precausality. -/
theorem pointedLineMR_eq_pointedLine : pointedLineMR = pointedLine := rfl

/-- The pointed line of the measure remarks has an open chronology. -/
theorem pointedLineMR_openChronology : pointedLineMR.OpenChronology := pointedLine_openChronology

theorem pointedLine_le {U : Opens ℝ} {x y : ℝ} :
    pointedLine.le U x y ↔ (x = y ∧ x ∈ U) ∨ (x = 0 ∧ 0 < y ∧ Icc 0 y ⊆ (U : Set ℝ)) :=
  Iff.rfl

/-! ### It does not glue -/

/-- The cover `{t < 1, t > 0}` of `ℝ`. -/
theorem GluingModels.pointedCover : ∀ z ∈ (⊤ : Opens ℝ),
    ∃ O ∈ ({⟨Iio 1, isOpen_Iio⟩, ⟨Ioi 0, isOpen_Ioi⟩} : Set (Opens ℝ)), z ∈ O := by
  intro z _
  by_cases hz : z < 1
  · exact ⟨_, Or.inl rfl, hz⟩
  · exact ⟨_, Or.inr rfl, show (0 : ℝ) < z by linarith [not_lt.1 hz]⟩

/-- A relation family with the shape of the pointed line's: only `0` has a non-trivial future,
along a segment `[0, y]` of the open set. Over the cover `{t < 1, t > 0}` a chain from `0`
stays below `1`. -/
theorem GluingModels.pointed_chain_lt_one {r : Opens ℝ → ℝ → ℝ → Prop}
    (hr : ∀ {N : Opens ℝ} {a b : ℝ}, r N a b → (a = b ∧ a ∈ N) ∨ (a = 0 ∧ 0 < b ∧ Icc 0 b ⊆ N))
    {b : ℝ} (h : TransGen (fun a b => ∃ O ∈ ({⟨Iio 1, isOpen_Iio⟩, ⟨Ioi 0, isOpen_Ioi⟩} :
      Set (Opens ℝ)), r (⊤ ⊓ O) a b) 0 b) : b < 1 := by
  have step : ∀ a b, a < 1 → (∃ O ∈ ({⟨Iio 1, isOpen_Iio⟩, ⟨Ioi 0, isOpen_Ioi⟩} :
      Set (Opens ℝ)), r (⊤ ⊓ O) a b) → b < 1 := by
    rintro a b ha ⟨O, hO, hab⟩
    rcases hr hab with ⟨rfl, -⟩ | ⟨rfl, hb, hsub⟩
    · exact ha
    · rcases hO with rfl | hO
      · exact (hsub (right_mem_Icc.2 hb.le)).2
      · rw [mem_singleton_iff] at hO
        subst hO
        exact (lt_irrefl (0 : ℝ) (hsub (left_mem_Icc.2 hb.le)).2).elim
  induction h with
  | single hab => exact step 0 _ (by norm_num) hab
  | tail _ hbc ih => exact step _ _ ih hbc

/-- **The pointed line is not absolutely minimal** (`rem:K_neq_I`): `0 ≤ 2` in `ℝ`, and no
member of the cover `{t < 1, t > 0}` contains `[0, 2]`. -/
theorem GluingModels.pointedLine_not_minimal : ¬ pointedLine.AbsolutelyMinimal := by
  intro h
  have hc := ((Precausality.absolutelyMinimal_iff.1 h) _ GluingModels.pointedCover ⊤ le_rfl 0 2).1
    (Or.inr ⟨rfl, two_pos, fun _ _ => trivial⟩)
  have := GluingModels.pointed_chain_lt_one (r := pointedLine.le) (fun hab => hab) hc
  norm_num at this

theorem GluingModels.pointedLine_not_hereditary : ¬ ∀ W, pointedLine.AbsolutelyMinimalOn W :=
  Precausality.not_glues_of_not_absolutelyMinimal GluingModels.pointedLine_not_minimal

/-- **The pointed line does not glue** (DEC-167). -/
theorem pointedLine_not_glues : ¬ pointedLine.Glues := GluingModels.pointedLine_not_hereditary

/-- The pointed line of the measure remarks is not absolutely minimal. -/
theorem GluingModels.pointedLineMR_not_minimal : ¬ pointedLineMR.AbsolutelyMinimal :=
  GluingModels.pointedLine_not_minimal

theorem GluingModels.pointedLineMR_not_hereditary : ¬ ∀ W, pointedLineMR.AbsolutelyMinimalOn W :=
  GluingModels.pointedLine_not_hereditary

/-- **The pointed line of the measure remarks does not glue** (DEC-167). -/
theorem pointedLineMR_not_glues : ¬ pointedLineMR.Glues := pointedLine_not_glues

/-! ### `rem:K_neq_I`: a bubble need not meet `K^+` -/

theorem pointedLine_Kplus_zero : pointedLine.Kplus ⊤ {0} = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  set u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hu
  have hut : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := Precausality.mem_Kplus_singleton.1 hy u hut
  have hmem := interiorWithin_subset hN
  simp only [mem_inter_iff, mem_iInter] at hmem
  have hpos : ∀ n, u n ≠ 0 := fun n => by simp only [hu]; positivity
  have key : ∀ n ≥ N, u n = y := fun n hn => by
    have := hmem.2 n hn
    simp only [Precausality.mem_Jplus_singleton] at this
    rcases this with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (hpos n)
  have h1 := key N le_rfl
  have h2 := key (N + 1) (Nat.le_succ N)
  have : u N = u (N + 1) := h1.trans h2.symm
  simp only [hu, Nat.cast_add, Nat.cast_one] at this
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [div_eq_div_iff hN0.ne' (by positivity)] at this
  linarith

/-- `rem:K_neq_I`: the remark's mechanism fails in general. On the pointed line `]0,+∞[` is a
causal bubble of `J^+(0)` — non-empty, open, contained in `J^+(0)`, disjoint from `I^+(0)` —
and it does not meet `K^+(0)`. The pointed line is not tarentin and `0 ∉ Z^+`, so this says
nothing under the hypotheses of `prop:tarentin_fort_K`; there, causal plainness dropped, the mechanism
is refuted by an absolutely minimal causality (`Causal.not_bubbleKminusAsPrinted`). -/
theorem bubble_need_not_meet_Kplus :
    let B : Set ℝ := Ioi 0
    B.Nonempty ∧ IsOpen B ∧ B ⊆ pointedLine.Jplus ⊤ {0} ∧ B ∩ pointedLine.Iplus ⊤ {0} = ∅ ∧
      B ∩ pointedLine.Kplus ⊤ {0} = ∅ := by
  refine ⟨nonempty_Ioi, isOpen_Ioi, fun y hy => ?_, ?_, ?_⟩
  · simp only [Precausality.mem_Jplus_singleton]
    exact Or.inr ⟨rfl, hy, fun _ _ => trivial⟩
  · ext z; simp [pointedLine, Precausality.mem_Iplus]
  · rw [pointedLine_Kplus_zero, inter_empty]

/-! ### Its causal curves are constant: curve nesting does not give nesting -/

/-- **A causal curve of the pointed line is constant** on its segment. -/
theorem pointedLine_causalCurveOn_eq {W : Opens ℝ} {c : ℝ → ℝ} {a b : ℝ}
    (hc : pointedLine.CausalCurveOn W c a b) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    c s = c t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  have hcont : ContinuousOn c (Icc s t) :=
    (CurveOn.continuousOn pointedLine.isRelFamily_le hc).mono (Icc_subset_Icc hs.1 ht.2)
  rcases pointedLine_le.1 (hc.le_of_le hs.1 hst ht.2) with ⟨heq, -⟩ | ⟨h0, hpos, -⟩
  · exact heq
  · -- `c s = 0 < c t`: the curve takes the value `c t / 2` on `[s, t]`, which is neither
    -- `0` nor `c t`
    obtain ⟨r, hr, hcr⟩ := intermediate_value_Icc hst hcont
      (show c t / 2 ∈ Icc (c s) (c t) from ⟨by rw [h0]; linarith, by linarith⟩)
    rcases pointedLine_le.1 (hc.le_of_le (hs.1.trans hr.1) hr.2 ht.2) with ⟨h, -⟩ | ⟨h, -, -⟩
    · rw [hcr] at h; linarith
    · rw [hcr] at h; linarith

/-- The pointed line is curve-nested in every precausality of `ℝ`, on every open set. -/
theorem pointedLine_curveNestedOn (P' : Precausality ℝ) (W : Opens ℝ) :
    Precausality.CurveNestedOn pointedLine P' W :=
  fun _ _ _ hc => Precausality.causalCurveOn_of_forall_eq hc.mem fun _ hs _ ht =>
    pointedLine_causalCurveOn_eq hc hs ht

theorem pointedLine_le_zero_one : pointedLine.le ⊤ 0 1 :=
  Or.inr ⟨rfl, one_pos, fun _ _ => trivial⟩

theorem pointedLine_not_leNested_spacelikeLine : ¬ pointedLine.LeNested spacelikeLine.toPrecausality := fun h =>
  zero_ne_one (h pointedLine_le_zero_one).1

/-- The pointed line is not causally arc-connected: `0 ≤ 1`, and its causal curves are constant. -/
theorem pointedLine_not_causallyArcConnected : ¬ pointedLine.CausallyArcConnected := fun h => by
  obtain ⟨c, hc, h0, h1⟩ := (h ⊤ le_rfl 0 1).1.1 pointedLine_le_zero_one
  exact zero_ne_one (h0.symm.trans ((pointedLine_causalCurveOn_eq hc (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)).trans h1))

theorem pointedLine_isCausal : pointedLine.IsCausal := by
  intro x y hxy hyx
  rcases pointedLine_le.1 hxy with ⟨h, -⟩ | ⟨rfl, hy, -⟩
  · exact h
  · rcases pointedLine_le.1 hyx with ⟨h, -⟩ | ⟨rfl, -, -⟩
    · exact h.symm
    · exact absurd hy (lt_irrefl 0)

/-- The pointed line has the push-up property, vacuously. -/
theorem pointedLine_pushUp : pointedLine.PushUp := by
  rw [Precausality.pushUp_iff]
  intro U x y z
  exact ⟨fun h _ => h.elim, fun _ h => h.elim⟩

/-- **Curve nesting at `M` does not give ≤-nesting** for a precausality with an open chronology, the
wider one a causality. -/
theorem not_leNested_of_curveNested_bare :
    ¬ ∀ (P : Precausality ℝ) (C' : Causality ℝ), P.OpenChronology →
      P.CurveNestedOn C'.toPrecausality ⊤ → P.LeNested C'.toPrecausality := fun h =>
  pointedLine_not_leNested_spacelikeLine
    (h _ _ pointedLine_openChronology (pointedLine_curveNestedOn spacelikeLine.toPrecausality ⊤))

/-- **Nor with the wider causality causally arc-connected**: the hypothesis is on the narrower. -/
theorem not_leNested_of_curveNested_wider_bare :
    ¬ ∀ (P : Precausality ℝ) (C' : Causality ℝ), P.OpenChronology → C'.CausallyArcConnected →
      P.CurveNestedOn C'.toPrecausality ⊤ → P.LeNested C'.toPrecausality := fun h =>
  pointedLine_not_leNested_spacelikeLine
    (h _ _ pointedLine_openChronology spacelikeLine_causallyArcConnected
      (pointedLine_curveNestedOn spacelikeLine.toPrecausality ⊤))

/-- The conjoined witness: the pointed line is curve-nested in the spacelike line on every open,
not ≤-nested in it, not causally arc-connected, causal and with push-up; the spacelike line is
causally arc-connected. -/
theorem pointedLine_separates_curveNested :
    pointedLine.OpenChronology ∧
      (∀ W : Opens ℝ, Precausality.CurveNestedOn pointedLine spacelikeLine.toPrecausality W) ∧
      ¬ pointedLine.LeNested spacelikeLine.toPrecausality ∧ ¬ pointedLine.CausallyArcConnected ∧
      pointedLine.IsCausal ∧ pointedLine.PushUp ∧ spacelikeLine.CausallyArcConnected :=
  ⟨pointedLine_openChronology, pointedLine_curveNestedOn spacelikeLine.toPrecausality, pointedLine_not_leNested_spacelikeLine,
    pointedLine_not_causallyArcConnected, pointedLine_isCausal, pointedLine_pushUp,
    spacelikeLine_causallyArcConnected⟩

/-! ### `rem:mesure_unilaterale_ptr`: the obstruction is not vacuous -/

/-- On the pointed line `K^+(0) = ∅`. -/
theorem pointedLineMR_Kplus_zero : pointedLineMR.Kplus ⊤ {0} = ∅ := pointedLine_Kplus_zero

/-- The hypotheses of `Precausality.not_admissiblePast_and_admissibleFuture` are satisfiable, for a
precausality: the pointed line at `p = 0`, `q = 1`, where `J^-(1) ∖ J^-(0) = {1} ⊂ J^+(0)`, `I^- = ∅`
and `K^+(0) = ∅ = I^+(0)`. For a gluing causality the witness is at `E₀`
(`Causal.SingularRowsGeroch.nonvacuous_e0_chain`). -/
theorem pointedLineMR_obstruction_hypotheses :
    pointedLineMR.le ⊤ 0 1 ∧ (0 : ℝ) ≠ 1 ∧
    pointedLineMR.Jminus ⊤ {1} \ pointedLineMR.Jminus ⊤ {0} ⊆ pointedLineMR.Jplus ⊤ {0} ∧
    (∀ r ∈ pointedLineMR.Jminus ⊤ {1} \ pointedLineMR.Jminus ⊤ {0},
      pointedLineMR.Iminus ⊤ {r} = ∅) ∧
    pointedLineMR.Kplus ⊤ {0} ⊆ pointedLineMR.Iplus ⊤ {0} := by
  refine ⟨Or.inr ⟨rfl, one_pos, fun _ _ => trivial⟩, zero_ne_one, ?_, fun r _ => ?_, ?_⟩
  · rintro r ⟨hr1, hr0⟩
    simp only [Precausality.mem_Jminus_singleton] at hr1 hr0
    simp only [Precausality.mem_Jplus_singleton]
    rcases hr1 with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · exact Or.inr ⟨rfl, one_pos, fun _ _ => trivial⟩
    · exact absurd (Or.inl ⟨rfl, trivial⟩) hr0
  · ext x
    simp [pointedLineMR, Precausality.mem_Iminus]
  · rw [pointedLineMR_Kplus_zero]
    exact empty_subset _

/-- The obstruction applied: no measure on the pointed line is admissible in the past and in the
future at once. -/
theorem pointedLineMR_not_admissible (μ : Measure ℝ) :
    ¬ (pointedLineMR.AdmissiblePast μ ∧ pointedLineMR.AdmissibleFuture μ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pointedLineMR_obstruction_hypotheses
  exact Precausality.not_admissiblePast_and_admissibleFuture h1 h2 h3 h4 h5

end NoGluing

end Causal
