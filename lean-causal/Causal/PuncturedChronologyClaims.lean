import Causal.PuncturedChronology
import Causal.SchwCausalLemmas
import Causal.StrongCausalityLiftsCurves

/-!
# Two claims about causal arc-connectedness, witnessed by a causality that glues

Programme target `T-abs-gluing-witnesses` (DEC-167; `lean-causal/docs/GLUING-DESIGN.md`, § 4,
before step 3). No label of `ETT.tex` is certified here. ETT-layer imports only, no model, no
metric notion. The witness is `Causal.puncturedChronology`, the timelike line without the
chronology of `0`, which glues on every open set and is not causally arc-connected
(`Causal.PuncturedChronology`): `-1 ≪ 1`, and no chronal curve goes from `-1` to `1`.

> If K is a closed set, then M ∖ K is again a Lorentzian manifold. In this case, we clearly have
> that A and B are timelike seperated by K if, and only if, I⁺(A, M ∖ K) ∩ B = ∅ and I⁻(A, M ∖ K)
> ∩ B = ∅. (Sbierski, arXiv 1507.00601, `InexSchwarzschild2.tex:393`)

* **Sbierski 1507.00601, Def 2.14** — `puncturedChronology_chronallySeparated_not_iff`: `{-1}` and
  `{1}` are timelike separated by every closed `K` which misses `[-1, 1]`, the empty set included,
  and `1 ∈ I⁺(-1, ℝ ∖ K)`. So causal arc-connectedness cannot be dropped from the `⇒` half of
  `Causality.schw_def_2_14_iff`, nor replaced by gluing
  (`not_Iplus_Iminus_of_chronallySeparated_glues`).
* **The hypothesis `harc` of `Causal.StrongCausalityLiftsCurves`** —
  `puncturedChronology_strongCausalityLift_of_le_realised`: `≤` at `⊤` is realised by causal
  curves over `[0, 1]`, causal arc-connectedness fails, and the `harc` forms of the lift apply.
  So `harc` is strictly weaker than causal arc-connectedness, for a causality that glues.

## Hypothesis checklist

| claim | here |
|---|---|
| Def 2.14, `⇒`: `K` closed; chronal curves of `C` or of `C.dual` over `[0, 1]` | ✓ carried (`Causality.ChronallySeparated`) |
| Def 2.14, `⇒`: `C.CausallyArcConnected` | ✗ dropped, and `C.Glues` in its place: refuted |
| `harc`: `≤_⊤` realised by causal curves of `⊤` over `[0, 1]` | ✓ holds |
| lift: `id` sends causal curves to causal curves of the timelike line, strongly causal; the basis | ✓ carried |

## SCOPE (disclosed)

* `puncturedChronology` is no Lorentzian spacetime: nothing here contradicts Sbierski's sentence,
  which is about the curves of a metric.
* These theorems are the gluing counterparts of `allRelated_chronallySeparated_not_iff` and
  `orderLine_strongCausalityLift_of_le_realised`, whose objects do not glue. In the first of
  these `K` is `{0}`, which every chronal curve from `-1` to `1` meets; here there is no such curve,
  so the separation holds with nothing to check, and `K` may be empty.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Causality

/-! ### Sbierski 1507.00601, Definition 2.14 -/

/-- No chronal curve of `puncturedChronology`, future or past, goes from `-1` to `1`. -/
theorem puncturedChronology_no_chronalCurveOn {σ : ℝ → ℝ} (h0 : σ 0 = -1) (h1 : σ 1 = 1) :
    ¬ (puncturedChronology.ChronalCurveOn ⊤ σ 0 1 ∨
      puncturedChronology.dual.ChronalCurveOn ⊤ σ 0 1) := by
  rintro (hσ | hσ)
  · obtain ⟨hσ', hne⟩ := (puncturedChronology_chronalCurveOn_iff zero_lt_one).1 hσ
    obtain ⟨t, ht, hct⟩ := intermediate_value_Icc zero_le_one
      (timelikeLine_chronalCurveOn_iff.1 hσ').2.1
      (show (0 : ℝ) ∈ Icc (σ 0) (σ 1) by rw [h0, h1]; constructor <;> norm_num)
    exact hne t ht hct
  · have h : puncturedChronology.lt ⊤ (σ 1) (σ 0) := hσ.lt_of_lt le_rfl zero_lt_one le_rfl
    have := h.1.1
    rw [h0, h1] at this
    norm_num at this

/-- **The `⇒` of the reformulation of Def 2.14 needs arc-connectedness, for a causality that
glues**: for every closed `K` which misses `[-1, 1]`, `{-1}` and `{1}` are timelike separated by
`K`, yet `1 ∈ I⁺(-1, ℝ ∖ K)`. -/
theorem puncturedChronology_chronallySeparated_not_iff :
    puncturedChronology.Glues ∧ ¬ puncturedChronology.CausallyArcConnected ∧
      ∀ (K : Set ℝ) (hK : IsClosed K), Disjoint K (Icc (-1) 1) →
        puncturedChronology.ChronallySeparated K {-1} {1} ∧
          ¬ (puncturedChronology.Iplus ⟨Kᶜ, hK.isOpen_compl⟩ {-1} ∩ {1} = ∅) := by
  refine ⟨puncturedChronology_glues, puncturedChronology_not_causallyArcConnected,
    fun K hK hd => ⟨fun σ hσ h0 h1 => (puncturedChronology_no_chronalCurveOn h0 h1 hσ).elim,
      fun h => ?_⟩⟩
  have hm : (1 : ℝ) ∈ puncturedChronology.Iplus ⟨Kᶜ, hK.isOpen_compl⟩ {-1} ∩ {1} :=
    ⟨⟨-1, rfl, ⟨by norm_num, fun z hz hzK => disjoint_left.1 hd hzK hz⟩, by norm_num,
      by norm_num⟩, rfl⟩
  rw [h] at hm
  exact hm

/-- The `⇒` half of `Causality.schw_def_2_14_iff`, with gluing in place of causal
arc-connectedness, is false. -/
theorem not_Iplus_Iminus_of_chronallySeparated_glues :
    ¬ ∀ C : Causality ℝ, C.Glues → ∀ (K A B : Set ℝ) (hK : IsClosed K),
      C.ChronallySeparated K A B →
        C.Iplus ⟨Kᶜ, hK.isOpen_compl⟩ A ∩ B = ∅ ∧ C.Iminus ⟨Kᶜ, hK.isOpen_compl⟩ A ∩ B = ∅ := by
  intro h
  obtain ⟨hs, hn⟩ := puncturedChronology_chronallySeparated_not_iff.2.2 ∅ isClosed_empty
    (empty_disjoint _)
  exact hn (h _ puncturedChronology_glues ∅ _ _ isClosed_empty hs).1

/-! ### Strong causality lifts beyond causal arc-connectedness -/

/-- **`≤` of `puncturedChronology` at `⊤` is realised by causal curves**: it is the timelike line's,
and so are its causal curves. -/
theorem puncturedChronology_le_realised :
    ∀ a z : ℝ, puncturedChronology.le ⊤ a z →
      ∃ c : ℝ → ℝ, puncturedChronology.CausalCurveOn ⊤ c 0 1 ∧ c 0 = a ∧ c 1 = z :=
  timelikeLine_causallyArcConnected.exists_causalCurveOn_top

/-- **The `harc` forms of the lift apply where the causally arc-connected forms do not, for a
causality that glues.** `puncturedChronology` is not causally arc-connected, but its `≤` at `⊤`
is realised by causal curves. `id` into the timelike line sends its causal curves to causal
curves, and the basis holds with the components in `ℝ`. So
`Causality.stronglyCausal_lift_self_of_le_realised` and
`Causality.stronglyCausalOpen_lift_of_le_realised` give its strong causality in both forms. -/
theorem puncturedChronology_strongCausalityLift_of_le_realised :
    puncturedChronology.Glues ∧ ¬ puncturedChronology.CausallyArcConnected ∧
      (∀ a z : ℝ, puncturedChronology.le ⊤ a z →
        ∃ c : ℝ → ℝ, puncturedChronology.CausalCurveOn ⊤ c 0 1 ∧ c 0 = a ∧ c 1 = z) ∧
      (∀ c : ℝ → ℝ, puncturedChronology.CausalCurveOn ⊤ c 0 1 →
        timelikeLine.CausalCurveOn ⊤ (id ∘ c) 0 1) ∧
      puncturedChronology.StronglyCausal ∧ puncturedChronology.StronglyCausalOpen := by
  obtain ⟨-, -, -, hsc, hsco, -⟩ := timelikeLine_strongCausalityLift
  have hp : ∀ c : ℝ → ℝ, puncturedChronology.CausalCurveOn ⊤ c 0 1 →
      timelikeLine.CausalCurveOn ⊤ (id ∘ c) 0 1 := fun _ hc => hc
  exact ⟨puncturedChronology_glues, puncturedChronology_not_causallyArcConnected,
    puncturedChronology_le_realised, hp,
    stronglyCausal_lift_self_of_le_realised puncturedChronology_le_realised hp hp hsc hsc
      real_hasBasis_connectedComponentIn_inter,
    stronglyCausalOpen_lift_of_le_realised _ le_rfl puncturedChronology_le_realised hp hp hsco hsco
      real_hasBasis_connectedComponentIn_inter⟩

end Causal
