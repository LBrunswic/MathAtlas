import Causal.CausalIsoInvariance
import Causal.StrongCausalityLiftsCurves
import Causal.NoGluing.Curves
import Causal.NoGluing.Morphisms

/-!
# The order of `ℝ` on each open set, as a precausality that does not glue

Programme target `T-abs-gluing-retype` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§ 4, step 2). Not marked: `defi:fonction_temps` — `ETT.tex:1028`. ETT-layer imports only, no model, no
metric notion. It restates, for the precausality `NoGluing.orderLine` (defined in
`NoGluing.Morphisms`), every theorem of `Causal.Morphism`, `Causal.CausalIsoInvariance`,
`Causal.StrongCausalityLiftsCurves` and `Causal.GluingModels.NonMinimal` on the causality
`Causal.orderLine`, under the same name with `NoGluing` after `Causal`. The theorems on
`Causality.IsTimeFunctionOrder` are in `NoGluing.Morphisms`.

* **The object** — `orderLine_openChronology`, `orderLine_not_glues`: `0 ≤ 1` in every open set
  containing both.
* **The history it carries** (DEC-309) — `orderLine_id_not_isTimeFunction`: the two readings (b) of
  DEC-12 of a time function differ without gluing;
  `orderLine_strongCausalityLift_of_le_realised`: `≤` realised by causal curves and strong
  causality, without causal arc-connectedness.

> A time function $T$ on $M$ is a morphism of topological spacetimes
> $(M,\leq,\ll)\xrightarrow{~~T~~}(\RR,\leq,<)$. (`defi:fonction_temps`, `ETT.tex:1028`)

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the order line as a causality | ⚠ restated: a precausality with `OpenChronology`, without `Glues` |

## SCOPE (disclosed)

* The separations have `OpenChronology` as first conjunct; for the other theorems it is
  `orderLine_openChronology`, and the failure of gluing is `orderLine_not_glues`.
* The original of `orderLine_strongCausalityLift_of_le_realised` obtains the strong causality of
  `orderLine` from the harc forms of `Causal.StrongCausalityLiftsCurves`, to show that they reach
  beyond causal arc-connectedness. Those theorems stay on `Causality`, so here strong causality is
  proved directly, and the statement no longer shows that the harc forms are strictly more general
  for causalities. `puncturedChronology_strongCausalityLift_of_le_realised`
  (`Causal.PuncturedChronologyClaims`) shows it, for a causality that glues.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NoGluing

open Set TopologicalSpace Topology

universe u v

/-! ### The object -/

/-- `orderLine` (defined in `NoGluing.Morphisms`) has an open chronology: it is a causality but for
gluing. -/
theorem orderLine_openChronology : orderLine.OpenChronology where
  le_of_lt h := ⟨h.1.le, h.2⟩
  isOpen_lt_right U x := by
    by_cases hx : x ∈ U
    · simp only [orderLine, hx, true_and]; exact isOpen_Ioi.inter U.isOpen
    · simp [orderLine, hx]
  isOpen_lt_left U x := by
    by_cases hx : x ∈ U
    · simp only [orderLine, hx, and_true]; exact isOpen_Iio.inter U.isOpen
    · simp [orderLine, hx]

/-! ### It does not glue -/

/-- The order of `ℝ` restricted to each open set is not absolutely minimal: `0 ≤ 1` in every open set
containing both, a non-local relation (`GluingModels.not_absolutelyMinimal_of_le_of_ne`). -/
theorem GluingModels.orderLine_not_minimal : ¬ orderLine.AbsolutelyMinimal :=
  Causal.GluingModels.not_absolutelyMinimal_of_le_of_ne zero_ne_one fun V h0 h1 =>
    (show (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ∈ V ∧ (1 : ℝ) ∈ V from ⟨zero_le_one, h0, h1⟩)

/-- **The order of `ℝ` restricted to each open set does not glue** (DEC-167). -/
theorem orderLine_not_glues : ¬ orderLine.Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal GluingModels.orderLine_not_minimal

theorem GluingModels.orderLine_not_hereditary : ¬ ∀ W, orderLine.AbsolutelyMinimalOn W :=
  orderLine_not_glues

/-! ### The two readings of a time function -/

/-- **The two readings (b) of `defi:fonction_temps` differ on a precausality**: the identity is a time
function on `orderLine` in the reading of the order, and not in the reading of the timelike line. On
a causally arc-connected causality they agree (`Causality.isTimeFunction_iff_order`). -/
theorem orderLine_id_not_isTimeFunction :
    orderLine.IsTimeFunctionOrder id ∧ ¬ orderLine.IsTimeFunction id := by
  refine ⟨Precausality.StrongMorphism.id, fun h => ?_⟩
  let O : Opens ℝ := ⟨Iio 1 ∪ Ioi 2, isOpen_Iio.union isOpen_Ioi⟩
  have hxy : orderLine.le O 0 3 :=
    ⟨by norm_num, Or.inl (by norm_num : (0 : ℝ) < 1), Or.inr (by norm_num : (2 : ℝ) < 3)⟩
  have := h.Icc_subset (O := O) (fun _ hp => hp) hxy
  have h15 : (3 / 2 : ℝ) ∈ (O : Set ℝ) := this ⟨by norm_num, by norm_num⟩
  rcases h15 with h15 | h15
  · exact absurd (mem_Iio.1 h15) (by norm_num)
  · exact absurd (mem_Ioi.1 h15) (by norm_num)

/-- The reading of the order is invariant under causal isomorphisms
(`Causal.IsCausalIso.isTimeFunctionOrder_comp_iff`, its target `orderLine` a precausality). -/
theorem IsCausalIso.isTimeFunctionOrder_comp_iff {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] {C : Causality M} {D : Causality N} {e : M ≃ₜ N} (h : IsCausalIso C D e)
    {T : N → ℝ} :
    Causality.IsTimeFunctionOrder C (T ∘ e) ↔ Causality.IsTimeFunctionOrder D T := by
  refine ⟨fun hT => ?_, fun hT => Precausality.StrongMorphism.comp hT
    ((C.strongMorphism_iff_toPrecausality D e).1 h.strong)⟩
  have := Precausality.StrongMorphism.comp hT
    ((D.strongMorphism_iff_toPrecausality C e.symm).1 h.strong_symm)
  have hTe : (T ∘ e) ∘ e.symm = T := funext fun a => by simp
  rwa [hTe] at this

/-! ### Its causal curves -/

/-- A causal curve of the timelike line is one of `orderLine`: `≤_U` of the timelike line lies
in `orderLine`'s. -/
theorem orderLine_causalCurveOn_of_timelikeLine {W : Opens ℝ} {c : ℝ → ℝ} {a b : ℝ}
    (hc : timelikeLine.CausalCurveOn W c a b) : orderLine.CausalCurveOn W c a b where
  mem := hc.mem
  rel t ht N hN htN := by
    obtain ⟨l, u, hl, hu, h⟩ := hc.rel t ht N hN htN
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => ?_⟩
    obtain ⟨hle, hsub⟩ := timelikeLine_le.1 (h s hs s' hs' h1 h2 h3)
    exact ⟨hle, hsub (left_mem_Icc.2 hle), hsub (right_mem_Icc.2 hle)⟩

/-- A causal curve of `orderLine` at `⊤` is one of the timelike line: near `c t` it is
non-decreasing inside an open interval around `c t`, which is convex. -/
theorem timelikeLine_causalCurveOn_of_orderLine {c : ℝ → ℝ} {a b : ℝ}
    (hc : orderLine.CausalCurveOn ⊤ c a b) : timelikeLine.CausalCurveOn ⊤ c a b where
  mem _ _ := trivial
  rel t ht N _ htN := by
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (N.isOpen.mem_nhds htN)
    obtain ⟨l', u', hl', hu', h⟩ := hc.rel t ht ⟨Ioo l u, isOpen_Ioo⟩ le_top ⟨hl, hu⟩
    refine ⟨l', u', hl', hu', fun s hs s' hs' h1 h2 h3 => ?_⟩
    obtain ⟨hle, hs1, hs2⟩ := h s hs s' hs' h1 h2 h3
    have hs1' : c s ∈ Ioo l u := hs1
    have hs2' : c s' ∈ Ioo l u := hs2
    exact timelikeLine_le.2 ⟨hle, fun z hz => hsub ⟨hs1'.1.trans_le hz.1, hz.2.trans_lt hs2'.2⟩⟩

/-- **`≤` of `orderLine` at `⊤` is realised by causal curves**: `a ≤ z` is joined by the
segment `t ↦ a + t (z - a)`. -/
theorem orderLine_le_realised :
    ∀ a z : ℝ, orderLine.le ⊤ a z →
      ∃ c : ℝ → ℝ, orderLine.CausalCurveOn ⊤ c 0 1 ∧ c 0 = a ∧ c 1 = z := by
  intro a z haz
  have hza : 0 ≤ z - a := sub_nonneg.2 haz.1
  refine ⟨fun t => a + t * (z - a), orderLine_causalCurveOn_of_timelikeLine
    (timelikeLine_causalCurveOn_of_monotone (fun s t hst => ?_) (by fun_prop) 0 1),
    by simp, by ring⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_right hst hza) a

/-- **`orderLine` is not causally arc-connected**: `0 ≤ 2` in `ℝ ∖ {1}`, and no curve of
`ℝ ∖ {1}` joins them. -/
theorem orderLine_not_causallyArcConnected : ¬ orderLine.CausallyArcConnected := by
  intro h
  let U : Opens ℝ := ⟨{1}ᶜ, isOpen_compl_singleton⟩
  have h02 : orderLine.le U 0 2 :=
    ⟨by norm_num, show (0 : ℝ) ∈ ({1}ᶜ : Set ℝ) by norm_num,
      show (2 : ℝ) ∈ ({1}ᶜ : Set ℝ) by norm_num⟩
  obtain ⟨c, hc, h0, h1⟩ := (h U le_top 0 2).1.1 h02
  have hcont : ContinuousOn c (Icc 0 1) := CurveOn.continuousOn orderLine.isRelFamily_le hc
  obtain ⟨t, ht, hct⟩ := intermediate_value_Icc zero_le_one hcont
    (show (1 : ℝ) ∈ Icc (c 0) (c 1) by rw [h0, h1]; norm_num)
  have hmem : c t ∈ ({1}ᶜ : Set ℝ) := hc.mem t ht
  exact hmem hct

/-! ### Strong causality beyond causal arc-connectedness -/

/-- **`orderLine` is strongly causal, open form**: its diamonds in `ℝ` are the segments, and an open
interval is convex. -/
theorem orderLine_stronglyCausalOpen : orderLine.StronglyCausalOpen := by
  intro p N hN
  obtain ⟨l, u, hp, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
  refine ⟨⟨Ioo l u, isOpen_Ioo⟩, hp, hsub, fun _ _ => trivial, fun a ha b hb z hz => ?_⟩
  obtain ⟨h1, h2⟩ := Precausality.mem_diamond.1 hz
  exact ⟨lt_of_lt_of_le (show a ∈ Ioo l u from ha).1 h1.1,
    lt_of_le_of_lt h2.1 (show b ∈ Ioo l u from hb).2⟩

/-- **Strong causality with `≤` realised by causal curves, without causal arc-connectedness.**
`orderLine` is not causally arc-connected, but its `≤` at `⊤` is realised by causal curves, which `id`
sends to causal curves of the timelike line; it is strongly causal in both forms, and does not glue.
For a causality these are the hypotheses and the conclusions of the harc forms of the lift
(`Causality.stronglyCausal_lift_self_of_le_realised`); here strong causality is proved directly. -/
theorem orderLine_strongCausalityLift_of_le_realised :
    orderLine.OpenChronology ∧
      ¬ orderLine.CausallyArcConnected ∧
      (∀ a z : ℝ, orderLine.le ⊤ a z →
        ∃ c : ℝ → ℝ, orderLine.CausalCurveOn ⊤ c 0 1 ∧ c 0 = a ∧ c 1 = z) ∧
      (∀ c : ℝ → ℝ, orderLine.CausalCurveOn ⊤ c 0 1 →
        timelikeLine.CausalCurveOn ⊤ (id ∘ c) 0 1) ∧
      ¬ orderLine.AbsolutelyMinimal ∧ orderLine.StronglyCausal ∧ orderLine.StronglyCausalOpen :=
  ⟨orderLine_openChronology, orderLine_not_causallyArcConnected, orderLine_le_realised,
    fun _ hc => timelikeLine_causalCurveOn_of_orderLine hc, GluingModels.orderLine_not_minimal,
    orderLine_stronglyCausalOpen.stronglyCausal, orderLine_stronglyCausalOpen⟩

end NoGluing

end Causal
