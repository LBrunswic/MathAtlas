import Causal.GluingCurves
import Causal.NoGluing.Curves
import Causal.NoGluing.PuncturedPlane

/-!
# The punctured null plane with the causality of its monotone curves: hypothesis (a) is needed among causalities that glue

Programme target `T-abs-gluing-witnesses` (DEC-167; `lean-causal/docs/GLUING-DESIGN.md`, § 4,
before step 3). Not marked: `rem:K_plongement_hypotheses` — `ETT.tex:951`. ETT-layer imports
only, no model, no metric notion.

> Neither hypothesis can be dispensed with. Without $(a)$ one only gets
> $x\in \overline{J^-(y)}$; global hyperbolicity supplies $(a)$ through Proposition
> \ref{prop:GH_Jferme}. (`rem:K_plongement_hypotheses`, `ETT.tex:951`)

* **The precausality of the curves of a precausality** — `Precausality.byCurves P`: `x ≤_U y` when a
  causal curve of `P` in `U` over `[0, 1]` runs from `x` to `y`, and `x ≪_U y` when a chronal one
  does. It always glues (`Precausality.byCurves_glues`) and is causally arc-connected
  (`Precausality.byCurves_causallyArcConnected`); its relations are relations of `P`.
* **The witness** — `puncturedPlaneCurve`, on `ℝ² ∖ {0}`: `x ≤_U y` iff a continuous curve of `U`,
  non-decreasing in both coordinates, runs from `x` to `y` (`puncturedPlaneCurve_le_iff`), and
  `x ≪_U y` iff one strictly increasing in both does (`puncturedPlaneCurve_lt_iff`). It glues
  (`puncturedPlaneCurve_glues`). In `M` its relations are those of the precausality
  `NoGluing.puncturedPlane`, the product order with the null rays through the puncture blocked
  (`puncturedPlaneCurve_le_top_iff`, `puncturedPlaneCurve_lt_top_iff`).
* **`puncturedPlaneCurve_hypothesis_a_needed`** — it is causal, hypothesis (b) of
  `prop:K_plongement_ordre` holds at every point for both signs, `J^-((1,0))` is not closed, and
  both implications of `prop:K_plongement_ordre` fail at the pair `(-1,0)`, `(1,0)`.

## Hypothesis checklist

| `rem:K_plongement_hypotheses`, "(a) cannot be dispensed with" | here |
|---|---|
| a causality, glued on every open set (DEC-167, DEC-308) | ✓ carried: `puncturedPlaneCurve_glues` |
| `M` causal; (b) at every point, both signs | ✓ carried |
| `M` second countable, Hausdorff | ✓ `ℝ² ∖ {0}`; found by instance, not stated |

## SCOPE (disclosed)

* Every conjunct about `J^±` and `K^±` reads the relations of `M` only. They are transferred from
  `NoGluing.hypothesis_a_needed`, whose precausality has the same relations in `M`.
* The statement is about half (a) of the remark. Half (b), on the spacelike line, is
  `hypothesis_b_needed` (`Causal.LinesReachable`).
* Push-up is not stated for `puncturedPlaneCurve`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

/-! ### The precausality of the curves of a precausality -/

section ByCurves

variable {M : Type u} [TopologicalSpace M]

/-- A curve for `r` is a curve for the relations "joined by a curve for `r`": near `t` it stays in
`N`, and its restrictions join its points there. -/
theorem CurveOn.curveOn_joined {r : Opens M → M → M → Prop} (hr : IsRelFamily r) {W : Opens M}
    {c : ℝ → M} {a b : ℝ} (hc : CurveOn r W c a b) :
    CurveOn (fun N x y => ∃ c' : ℝ → M, CurveOn r N c' 0 1 ∧ c' 0 = x ∧ c' 1 = y) W c a b where
  mem := hc.mem
  rel t ht N hN htN := by
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht N hN htN
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => ?_⟩
    refine (hc.restrict hs.1 hs'.2 hN fun σ hσ => ?_).exists_unit h2
    rcases hσ.2.lt_or_eq with h | rfl
    · exact hr.mem_left (hrel σ ⟨hs.1.trans hσ.1, hσ.2.trans hs'.2⟩ s' hs' (h1.trans_le hσ.1) h h3)
    · exact hr.mem_right (hrel s hs σ hs' h1 h2 h3)

/-- **The precausality of the curves of `P`**: `x ≤_U y` when a causal curve of `P` in `U` over
`[0, 1]` runs from `x` to `y`, and `x ≪_U y` when a chronal curve of `P` does. -/
def Precausality.byCurves (P : Precausality M) : Precausality M where
  le U x y := ∃ c : ℝ → M, CurveOn P.le U c 0 1 ∧ c 0 = x ∧ c 1 = y
  lt U x y := ∃ c : ℝ → M, CurveOn P.lt U c 0 1 ∧ c 0 = x ∧ c 1 = y
  le_mem_left := by rintro U _ _ ⟨c, hc, rfl, rfl⟩; exact hc.mem 0 ⟨le_rfl, zero_le_one⟩
  le_mem_right := by rintro U _ _ ⟨c, hc, rfl, rfl⟩; exact hc.mem 1 ⟨zero_le_one, le_rfl⟩
  lt_mem_left := by rintro U _ _ ⟨c, hc, rfl, rfl⟩; exact hc.mem 0 ⟨le_rfl, zero_le_one⟩
  lt_mem_right := by rintro U _ _ ⟨c, hc, rfl, rfl⟩; exact hc.mem 1 ⟨zero_le_one, le_rfl⟩
  le_refl hx := CurveOn.exists_const (fun _ => P.le_refl) hx
  le_trans := by
    rintro U _ _ _ ⟨c, hc, rfl, rfl⟩ ⟨c', hc', h, rfl⟩
    exact CurveOn.exists_concat P.isRelFamily_le hc hc' h.symm
  lt_trans := by
    rintro U _ _ _ ⟨c, hc, rfl, rfl⟩ ⟨c', hc', h, rfl⟩
    exact CurveOn.exists_concat P.isRelFamily_lt hc hc' h.symm
  le_mono hVU _ _ := fun ⟨c, hc, h⟩ => ⟨c, hc.mono_opens P.isRelFamily_le hVU, h⟩
  lt_mono hVU _ _ := fun ⟨c, hc, h⟩ => ⟨c, hc.mono_opens P.isRelFamily_lt hVU, h⟩

namespace Precausality

variable (P : Precausality M) {U : Opens M} {x y : M}

/-- The causal relations of `P.byCurves` are causal relations of `P`. -/
theorem le_of_byCurves_le (h : P.byCurves.le U x y) : P.le U x y := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  exact hc.rel_of_lt P.isRelFamily_le le_rfl zero_lt_one le_rfl

/-- The chronological relations of `P.byCurves` are chronological relations of `P`. -/
theorem lt_of_byCurves_lt (h : P.byCurves.lt U x y) : P.lt U x y := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  exact hc.rel_of_lt P.isRelFamily_lt le_rfl zero_lt_one le_rfl

/-- **`P.byCurves` is causally arc-connected**: the curves of `P` are curves of `P.byCurves`. -/
theorem byCurves_causallyArcConnected : P.byCurves.CausallyArcConnected := by
  intro U _ p q
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc.curveOn_joined P.isRelFamily_le, h⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact CurveOn.rel_of_lt P.byCurves.isRelFamily_le hc le_rfl zero_lt_one le_rfl
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc.curveOn_joined P.isRelFamily_lt, h⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact CurveOn.rel_of_lt P.byCurves.isRelFamily_lt hc le_rfl zero_lt_one le_rfl

/-- **The precausality of the curves of any precausality glues**, on every open set. -/
theorem byCurves_glues : P.byCurves.Glues :=
  P.byCurves.glues_of_curves
    (fun _ _ _ ⟨c, hc, h⟩ => ⟨c, hc.curveOn_joined P.isRelFamily_le, h⟩)
    fun _ _ _ ⟨c, hc, h⟩ => ⟨c, hc.curveOn_joined P.isRelFamily_lt, h⟩

end Precausality

/-- The curves for a transitive relation `T` restricted to each open set are the continuous maps
into `W` which are increasing for `T`. -/
theorem curveOn_restrict_iff {T : M → M → Prop} (hT : ∀ x y z, T x y → T y z → T x z)
    {W : Opens M} {c : ℝ → M} {a b : ℝ} :
    CurveOn (fun U x y => x ∈ U ∧ y ∈ U ∧ T x y) W c a b ↔
      ContinuousOn c (Icc a b) ∧ MapsTo c (Icc a b) W ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → T (c s) (c t) := by
  constructor
  · intro hc
    have hr : IsRelFamily (fun (U : Opens M) x y => x ∈ U ∧ y ∈ U ∧ T x y) :=
      ⟨fun h => h.1, fun h => h.2.1, fun h h' => ⟨h.1, h'.2.1, hT _ _ _ h.2.2 h'.2.2⟩,
        fun hV _ _ h => ⟨hV h.1, hV h.2.1, h.2.2⟩⟩
    exact ⟨hc.continuousOn hr, hc.mem, fun s hs t ht hst =>
      (hc.rel_of_lt hr hs.1 hst ht.2).2.2⟩
  · rintro ⟨hcont, hmaps, hmono⟩
    refine ⟨hmaps, fun t ht N _ htN => ?_⟩
    have hN : c ⁻¹' N ∈ 𝓝[Icc a b] t := hcont t ht (N.isOpen.mem_nhds htN)
    obtain ⟨O, hO, hON⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hO
    exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 =>
      ⟨hON ⟨hlu ⟨h1, h2.trans h3⟩, hs⟩, hON ⟨hlu ⟨h1.trans h2, h3⟩, hs'⟩, hmono s hs s' hs' h2⟩⟩

end ByCurves

/-! ### The precausality of the monotone curves of the punctured plane, and its gluing -/

open Causal.PuncturedPlane (R S S_trans not_both_zero xm xp)

/-- The product order of `ℝ² ∖ {0}` and its strict form, restricted to each open set. It serves to
define `puncturedPlaneCurvePre`, through its curves. -/
def puncturedPlaneOrder : Precausality PuncturedPlane :=
  Precausality.ofRelation (fun p q => p.1.1 ≤ q.1.1 ∧ p.1.2 ≤ q.1.2) S
    (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩) S_trans

/-- **The monotone curves of the punctured null plane**, as a precausality: `x ≤_U y` iff a
continuous curve of `U`, non-decreasing in both coordinates, runs from `x` to `y`, and `x ≪_U y`
iff one strictly increasing in both does (`puncturedPlaneCurve_le_iff`,
`puncturedPlaneCurve_lt_iff`). -/
def puncturedPlaneCurvePre : Precausality PuncturedPlane := puncturedPlaneOrder.byCurves

/-- **It glues**, on every open set. -/
theorem puncturedPlaneCurvePre_glues : puncturedPlaneCurvePre.Glues :=
  puncturedPlaneOrder.byCurves_glues

namespace PuncturedPlaneCurve

variable {U : Opens PuncturedPlane} {p q : PuncturedPlane}

theorem pre_le_iff : puncturedPlaneCurvePre.le U p q ↔ ∃ c : ℝ → PuncturedPlane,
    ContinuousOn c (Icc 0 1) ∧ MapsTo c (Icc 0 1) U ∧ MonotoneOn (fun t => (c t).1.1) (Icc 0 1) ∧
      MonotoneOn (fun t => (c t).1.2) (Icc 0 1) ∧ c 0 = p ∧ c 1 = q := by
  refine exists_congr fun c => ?_
  have h := curveOn_restrict_iff (T := fun p q : PuncturedPlane => p.1.1 ≤ q.1.1 ∧ p.1.2 ≤ q.1.2)
    (fun _ _ _ h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩) (W := U) (c := c) (a := 0) (b := 1)
  refine (and_congr_left' h).trans ⟨?_, ?_⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h2, monotoneOn_iff_forall_lt.2 fun s hs t ht hst => (h3 s hs t ht hst).1,
      monotoneOn_iff_forall_lt.2 fun s hs t ht hst => (h3 s hs t ht hst).2, h4⟩
  · rintro ⟨h1, h2, h3, h3', h4⟩
    exact ⟨⟨h1, h2, fun s hs t ht hst => ⟨h3 hs ht hst.le, h3' hs ht hst.le⟩⟩, h4⟩

theorem pre_lt_iff : puncturedPlaneCurvePre.lt U p q ↔ ∃ c : ℝ → PuncturedPlane,
    ContinuousOn c (Icc 0 1) ∧ MapsTo c (Icc 0 1) U ∧ StrictMonoOn (fun t => (c t).1.1) (Icc 0 1) ∧
      StrictMonoOn (fun t => (c t).1.2) (Icc 0 1) ∧ c 0 = p ∧ c 1 = q := by
  refine exists_congr fun c => ?_
  refine (and_congr_left' (curveOn_restrict_iff S_trans)).trans ⟨?_, ?_⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h2, fun s hs t ht hst => (h3 s hs t ht hst).1,
      fun s hs t ht hst => (h3 s hs t ht hst).2, h4⟩
  · rintro ⟨h1, h2, h3, h3', h4⟩
    exact ⟨⟨h1, h2, fun s hs t ht hst => ⟨h3 hs ht hst, h3' hs ht hst⟩⟩, h4⟩

/-! ### Segments -/

/-- A straight segment of `ℝ²` lying in `U` (so avoiding `0`), as a continuous curve. -/
theorem exists_segment (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ h0 : p.1 + t • (q.1 - p.1) ≠ 0,
      (⟨_, h0⟩ : PuncturedPlane) ∈ U) :
    ∃ c : ℝ → PuncturedPlane, Continuous c ∧ MapsTo c (Icc 0 1) U ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (c t).1 = p.1 + t • (q.1 - p.1)) ∧ c 0 = p ∧ c 1 = q := by
  let π : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  have hπ : ∀ t ∈ Icc (0 : ℝ) 1, (π t : ℝ) = t := fun t ht => by
    simp only [π, projIcc_of_mem zero_le_one ht]
  let c : ℝ → PuncturedPlane := fun t => ⟨p.1 + (π t : ℝ) • (q.1 - p.1), (h _ (π t).2).1⟩
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, (c t).1 = p.1 + t • (q.1 - p.1) := fun t ht => by
    simp only [c, hπ t ht]
  refine ⟨c, Continuous.subtype_mk (continuous_const.add
    ((continuous_subtype_val.comp continuous_projIcc).smul continuous_const)) _,
    fun t _ => (h _ (π t).2).2, hc, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [hc 0 ⟨le_rfl, zero_le_one⟩]; simp
  · rw [hc 1 ⟨zero_le_one, le_rfl⟩]; simp

theorem lt_of_segment (hpq : S p q) (h : ∀ t ∈ Icc (0 : ℝ) 1,
    ∃ h0 : p.1 + t • (q.1 - p.1) ≠ 0, (⟨_, h0⟩ : PuncturedPlane) ∈ U) :
    puncturedPlaneCurvePre.lt U p q := by
  obtain ⟨c, hc, hU, hval, h0, h1⟩ := exists_segment h
  have h1' := hpq.1
  have h2' := hpq.2
  refine pre_lt_iff.2 ⟨c, hc.continuousOn, hU, fun s hs t ht hst => ?_, fun s hs t ht hst => ?_,
    h0, h1⟩
  · simp only [hval s hs, hval t ht, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    nlinarith
  · simp only [hval s hs, hval t ht, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    nlinarith

theorem le_of_segment (h1' : p.1.1 ≤ q.1.1) (h2' : p.1.2 ≤ q.1.2) (h : ∀ t ∈ Icc (0 : ℝ) 1,
    ∃ h0 : p.1 + t • (q.1 - p.1) ≠ 0, (⟨_, h0⟩ : PuncturedPlane) ∈ U) :
    puncturedPlaneCurvePre.le U p q := by
  obtain ⟨c, hc, hU, hval, h0, h1⟩ := exists_segment h
  refine pre_le_iff.2 ⟨c, hc.continuousOn, hU, fun s hs t ht hst => ?_, fun s hs t ht hst => ?_,
    h0, h1⟩
  · simp only [hval s hs, hval t ht, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    nlinarith
  · simp only [hval s hs, hval t ht, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    nlinarith

/-! ### The chronology is open -/

/-- Around a point of `U`, strict order in both coordinates gives `≪_U`: in a small disc of `ℝ²` the
segments stay in `U`. -/
theorem exists_nhds_lt (hp : p ∈ U) : ∃ V : Opens PuncturedPlane, p ∈ V ∧
    ∀ a ∈ V, ∀ b ∈ V, S a b → puncturedPlaneCurvePre.lt U a b := by
  have hO : IsOpen (Subtype.val '' (U : Set PuncturedPlane) : Set (ℝ × ℝ)) :=
    isOpen_ne.isOpenMap_subtype_val _ U.isOpen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO p.1 ⟨p, hp, rfl⟩
  refine ⟨⟨Subtype.val ⁻¹' Metric.ball p.1 ε, Metric.isOpen_ball.preimage continuous_subtype_val⟩,
    Metric.mem_ball_self hε, fun a ha b hb hab => lt_of_segment hab fun t ht => ?_⟩
  obtain ⟨z, hz, hz'⟩ := hball ((convex_ball p.1 ε).add_smul_sub_mem ha hb ht)
  have h0 : a.1 + t • (b.1 - a.1) ≠ 0 := hz' ▸ z.2
  have hzt : z = ⟨_, h0⟩ := Subtype.ext hz'
  exact ⟨h0, hzt ▸ hz⟩

theorem isOpen_lt_right (U : Opens PuncturedPlane) (x : PuncturedPlane) :
    IsOpen {y | puncturedPlaneCurvePre.lt U x y} := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨V, hyV, hV⟩ := exists_nhds_lt (puncturedPlaneCurvePre.lt_mem_right hy)
  obtain ⟨c, hc, rfl, rfl⟩ := hy
  -- a point of the curve just before its end, in `V`
  obtain ⟨l, u, hl, hu, hrel⟩ := (hc.curveOn_joined puncturedPlaneOrder.isRelFamily_lt).rel 1
    ⟨zero_le_one, le_rfl⟩ (V ⊓ U) inf_le_right ⟨hyV, hc.mem 1 ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hl zero_lt_one)
  have ht0 : 0 < t := (le_max_right _ _).trans_lt ht1
  have h1 : puncturedPlaneCurvePre.lt (V ⊓ U) (c t) (c 1) :=
    hrel t ⟨ht0.le, ht2.le⟩ 1 ⟨zero_le_one, le_rfl⟩ ((le_max_left _ _).trans_lt ht1) ht2 hu
  have hxt : puncturedPlaneCurvePre.lt U (c 0) (c t) :=
    CurveOn.rel_of_lt puncturedPlaneCurvePre.isRelFamily_lt
      (hc.curveOn_joined puncturedPlaneOrder.isRelFamily_lt) le_rfl ht0 ht2.le
  refine Filter.mem_of_superset (inter_mem (V.isOpen.mem_nhds hyV)
    ((PuncturedPlane.isOpen_S_right (c t)).mem_nhds (puncturedPlaneOrder.lt_of_byCurves_lt h1).2.2))
    fun z hz => ?_
  exact puncturedPlaneCurvePre.lt_trans hxt
    (hV _ (puncturedPlaneCurvePre.lt_mem_left h1).1 z hz.1 hz.2)

theorem isOpen_lt_left (U : Opens PuncturedPlane) (y : PuncturedPlane) :
    IsOpen {x | puncturedPlaneCurvePre.lt U x y} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨V, hxV, hV⟩ := exists_nhds_lt (puncturedPlaneCurvePre.lt_mem_left hx)
  obtain ⟨c, hc, rfl, rfl⟩ := hx
  -- a point of the curve just after its start, in `V`
  obtain ⟨l, u, hl, hu, hrel⟩ := (hc.curveOn_joined puncturedPlaneOrder.isRelFamily_lt).rel 0
    ⟨le_rfl, zero_le_one⟩ (V ⊓ U) inf_le_right ⟨hxV, hc.mem 0 ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min hu zero_lt_one)
  have ht0 : t < 1 := ht2.trans_le (min_le_right _ _)
  have h1 : puncturedPlaneCurvePre.lt (V ⊓ U) (c 0) (c t) :=
    hrel 0 ⟨le_rfl, zero_le_one⟩ t ⟨ht1.le, ht0.le⟩ hl ht1 (ht2.trans_le (min_le_left _ _))
  have hty : puncturedPlaneCurvePre.lt U (c t) (c 1) :=
    CurveOn.rel_of_lt puncturedPlaneCurvePre.isRelFamily_lt
      (hc.curveOn_joined puncturedPlaneOrder.isRelFamily_lt) ht1.le ht0 le_rfl
  refine Filter.mem_of_superset (inter_mem (V.isOpen.mem_nhds hxV)
    ((PuncturedPlane.isOpen_S_left (c t)).mem_nhds (puncturedPlaneOrder.lt_of_byCurves_lt h1).2.2))
    fun z hz => ?_
  exact puncturedPlaneCurvePre.lt_trans
    (hV z hz.1 _ (puncturedPlaneCurvePre.lt_mem_right h1).1 hz.2) hty

end PuncturedPlaneCurve

/-! ### The causality -/

/-- **The punctured null plane with the causality of its monotone curves.** It glues
(`puncturedPlaneCurve_glues`), unlike `NoGluing.puncturedPlane`, which has the same relations in `M`
(`puncturedPlaneCurve_le_top_iff`, `puncturedPlaneCurve_lt_top_iff`). -/
def puncturedPlaneCurve : Causality PuncturedPlane where
  toPrecausality := puncturedPlaneCurvePre
  le_of_lt := by
    rintro U _ _ ⟨c, hc, h⟩
    exact ⟨c, hc.imp fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1.le, h.2.2.2.le⟩, h⟩
  isOpen_lt_right := PuncturedPlaneCurve.isOpen_lt_right
  isOpen_lt_left := PuncturedPlaneCurve.isOpen_lt_left

theorem puncturedPlaneCurve_toPrecausality :
    puncturedPlaneCurve.toPrecausality = puncturedPlaneCurvePre := rfl

/-- It glues, on every open set. -/
theorem puncturedPlaneCurve_glues : puncturedPlaneCurve.Glues := puncturedPlaneCurvePre_glues

/-- It is causally arc-connected. -/
theorem puncturedPlaneCurve_causallyArcConnected : puncturedPlaneCurve.CausallyArcConnected :=
  puncturedPlaneCurve.causallyArcConnected_iff_toPrecausality.2
    puncturedPlaneOrder.byCurves_causallyArcConnected

variable {U : Opens PuncturedPlane} {p q : PuncturedPlane}

/-- `x ≤_U y` iff a continuous curve of `U`, non-decreasing in both coordinates, runs from `x` to
`y`. -/
theorem puncturedPlaneCurve_le_iff : puncturedPlaneCurve.le U p q ↔ ∃ c : ℝ → PuncturedPlane,
    ContinuousOn c (Icc 0 1) ∧ MapsTo c (Icc 0 1) U ∧ MonotoneOn (fun t => (c t).1.1) (Icc 0 1) ∧
      MonotoneOn (fun t => (c t).1.2) (Icc 0 1) ∧ c 0 = p ∧ c 1 = q :=
  PuncturedPlaneCurve.pre_le_iff

/-- `x ≪_U y` iff a continuous curve of `U`, strictly increasing in both coordinates, runs from `x`
to `y`. -/
theorem puncturedPlaneCurve_lt_iff : puncturedPlaneCurve.lt U p q ↔ ∃ c : ℝ → PuncturedPlane,
    ContinuousOn c (Icc 0 1) ∧ MapsTo c (Icc 0 1) U ∧ StrictMonoOn (fun t => (c t).1.1) (Icc 0 1) ∧
      StrictMonoOn (fun t => (c t).1.2) (Icc 0 1) ∧ c 0 = p ∧ c 1 = q :=
  PuncturedPlaneCurve.pre_lt_iff

/-! ### Its relations in `M` -/

/-- **In `M`, `≪` is the strict order in both coordinates.** When the segment from `p` to `q` passes
through `0`, a point off that segment serves as a relay. -/
theorem puncturedPlaneCurve_lt_top_iff : puncturedPlaneCurve.lt ⊤ p q ↔ S p q := by
  refine ⟨fun h => (puncturedPlaneOrder.lt_of_byCurves_lt h).2.2, fun h => ?_⟩
  -- a segment whose ends are not aligned with `0` avoids `0`
  have key : ∀ a b : PuncturedPlane, S a b → a.1.1 * b.1.2 - a.1.2 * b.1.1 ≠ 0 →
      puncturedPlaneCurvePre.lt ⊤ a b := by
    refine fun a b hab hd => PuncturedPlaneCurve.lt_of_segment hab fun t _ =>
      ⟨fun h0 => hd ?_, trivial⟩
    have e1 := congrArg Prod.fst h0
    have e2 := congrArg Prod.snd h0
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero,
      Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.snd_zero] at e1 e2
    linear_combination (b.1.2 - a.1.2) * e1 - (b.1.1 - a.1.1) * e2
  by_cases hd : p.1.1 * q.1.2 - p.1.2 * q.1.1 = 0
  · obtain ⟨h1, h2⟩ := h
    have hp := not_both_zero p
    have hq := not_both_zero q
    have hp1 : p.1.1 ≠ 0 := fun h0 => by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at hd
      rcases mul_eq_zero.1 hd with h | h
      · exact hp ⟨h0, h⟩
      · rw [h0, h] at h1; exact lt_irrefl _ h1
    have hq2 : q.1.2 ≠ 0 := fun h0 => by
      rw [h0, mul_zero, zero_sub, neg_eq_zero] at hd
      rcases mul_eq_zero.1 hd with h | h
      · rw [h0, h] at h2; exact lt_irrefl _ h2
      · exact hq ⟨h, h0⟩
    have hdm : p.1.1 * ((p.1.2 + q.1.2) / 2) - p.1.2 * ((2 * p.1.1 + q.1.1) / 3) ≠ 0 := by
      have : p.1.1 * ((p.1.2 + q.1.2) / 2) - p.1.2 * ((2 * p.1.1 + q.1.1) / 3)
          = p.1.1 * (q.1.2 - p.1.2) / 6 := by linear_combination hd / 3
      rw [this]
      exact div_ne_zero (mul_ne_zero hp1 (sub_pos.2 h2).ne') (by norm_num)
    have hdm' : (2 * p.1.1 + q.1.1) / 3 * q.1.2 - (p.1.2 + q.1.2) / 2 * q.1.1 ≠ 0 := by
      have : (2 * p.1.1 + q.1.1) / 3 * q.1.2 - (p.1.2 + q.1.2) / 2 * q.1.1
          = q.1.2 * (p.1.1 - q.1.1) / 6 := by linear_combination hd / 2
      rw [this]
      exact div_ne_zero (mul_ne_zero hq2 (sub_neg.2 h1).ne) (by norm_num)
    let m : PuncturedPlane := ⟨((2 * p.1.1 + q.1.1) / 3, (p.1.2 + q.1.2) / 2), fun h0 => hdm (by
      have e1 : (2 * p.1.1 + q.1.1) / 3 = 0 := congrArg Prod.fst h0
      have e2 : (p.1.2 + q.1.2) / 2 = 0 := congrArg Prod.snd h0
      rw [e1, e2]; ring)⟩
    have hpm : S p m := ⟨show p.1.1 < (2 * p.1.1 + q.1.1) / 3 by linarith,
      show p.1.2 < (p.1.2 + q.1.2) / 2 by linarith⟩
    have hmq : S m q := ⟨show (2 * p.1.1 + q.1.1) / 3 < q.1.1 by linarith,
      show (p.1.2 + q.1.2) / 2 < q.1.2 by linarith⟩
    exact puncturedPlaneCurvePre.lt_trans (key p m hpm hdm) (key m q hmq hdm')
  · exact key p q h hd

/-- **In `M`, `≤` is the product order with the null rays through the puncture blocked.** A
horizontal segment followed by a vertical one, or the reverse, avoids `0`. -/
theorem puncturedPlaneCurve_le_top_iff : puncturedPlaneCurve.le ⊤ p q ↔ R p q := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (puncturedPlaneOrder.le_of_byCurves_le h).2.2
    obtain ⟨c, hc, -, hm1, hm2, rfl, rfl⟩ := puncturedPlaneCurve_le_iff.1 h
    have hv : ContinuousOn (fun t => (c t).1) (Icc 0 1) :=
      continuous_subtype_val.comp_continuousOn hc
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rintro ⟨e0, e1, l0, l1⟩
      obtain ⟨t, ht, hct⟩ := intermediate_value_Icc zero_le_one
        (continuous_fst.comp_continuousOn hv)
        (show (0 : ℝ) ∈ Icc _ _ from ⟨l0.le, l1.le⟩)
      exact not_both_zero (c t) ⟨hct, le_antisymm (e1 ▸ hm2 ht h1' ht.2) (e0 ▸ hm2 h0 ht ht.1)⟩
    · rintro ⟨e0, e1, l0, l1⟩
      obtain ⟨t, ht, hct⟩ := intermediate_value_Icc zero_le_one
        (continuous_snd.comp_continuousOn hv)
        (show (0 : ℝ) ∈ Icc _ _ from ⟨l0.le, l1.le⟩)
      exact not_both_zero (c t) ⟨le_antisymm (e1 ▸ hm1 ht h1' ht.2) (e0 ▸ hm1 h0 ht ht.1), hct⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hp := not_both_zero p
    have hq := not_both_zero q
    -- horizontal and vertical segments
    have hor : ∀ a b : PuncturedPlane, a.1.1 ≤ b.1.1 → a.1.2 = b.1.2 →
        ¬ (a.1.2 = 0 ∧ a.1.1 ≤ 0 ∧ 0 ≤ b.1.1) → puncturedPlaneCurvePre.le ⊤ a b := by
      refine fun a b hab e hn => PuncturedPlaneCurve.le_of_segment hab e.le fun t ht =>
        ⟨fun h0 => hn ?_, trivial⟩
      have e1 := congrArg Prod.fst h0
      have e2 := congrArg Prod.snd h0
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero,
        Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.snd_zero] at e1 e2
      rw [← e, sub_self, mul_zero, add_zero] at e2
      exact ⟨e2, by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have ver : ∀ a b : PuncturedPlane, a.1.2 ≤ b.1.2 → a.1.1 = b.1.1 →
        ¬ (a.1.1 = 0 ∧ a.1.2 ≤ 0 ∧ 0 ≤ b.1.2) → puncturedPlaneCurvePre.le ⊤ a b := by
      refine fun a b hab e hn => PuncturedPlaneCurve.le_of_segment e.le hab fun t ht =>
        ⟨fun h0 => hn ?_, trivial⟩
      have e1 := congrArg Prod.fst h0
      have e2 := congrArg Prod.snd h0
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero,
        Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.snd_zero] at e1 e2
      rw [← e, sub_self, mul_zero, add_zero] at e1
      exact ⟨e1, by nlinarith [ht.1], by nlinarith [ht.2]⟩
    by_cases hA : (p.1.2 = 0 ∧ p.1.1 ≤ 0 ∧ 0 ≤ q.1.1) ∨ (q.1.1 = 0 ∧ p.1.2 ≤ 0 ∧ 0 ≤ q.1.2)
    · -- vertical first, through `(p.1.1, q.1.2)`
      have hB : ¬ (p.1.1 = 0 ∧ p.1.2 ≤ 0 ∧ 0 ≤ q.1.2) := by
        rintro ⟨e, l, l'⟩
        rcases hA with ⟨e', -, -⟩ | ⟨e', -, -⟩
        · exact hp ⟨e, e'⟩
        · exact h4 ⟨e, e', lt_of_le_of_ne l fun h => hp ⟨e, h⟩,
            lt_of_le_of_ne l' fun h => hq ⟨e', h.symm⟩⟩
      have hB' : ¬ (q.1.2 = 0 ∧ p.1.1 ≤ 0 ∧ 0 ≤ q.1.1) := by
        rintro ⟨e, l, l'⟩
        rcases hA with ⟨e', -, -⟩ | ⟨e', -, -⟩
        · exact h3 ⟨e', e, lt_of_le_of_ne l fun h => hp ⟨h, e'⟩,
            lt_of_le_of_ne l' fun h => hq ⟨h.symm, e⟩⟩
        · exact hq ⟨e', e⟩
      let m : PuncturedPlane := ⟨(p.1.1, q.1.2), fun h0 => by
        have e1 : p.1.1 = 0 := congrArg Prod.fst h0
        have e2 : q.1.2 = 0 := congrArg Prod.snd h0
        exact hB ⟨e1, e2 ▸ h2, e2.ge⟩⟩
      exact puncturedPlaneCurvePre.le_trans (ver p m h2 rfl hB) (hor m q h1 rfl hB')
    · -- horizontal first, through `(q.1.1, p.1.2)`
      rw [not_or] at hA
      let m : PuncturedPlane := ⟨(q.1.1, p.1.2), fun h0 => by
        have e1 : q.1.1 = 0 := congrArg Prod.fst h0
        have e2 : p.1.2 = 0 := congrArg Prod.snd h0
        exact hA.1 ⟨e2, e1 ▸ h1, e1.ge⟩⟩
      exact puncturedPlaneCurvePre.le_trans (hor p m h1 rfl hA.1) (ver m q h2 rfl hA.2)

/-! ### `rem:K_plongement_hypotheses`: (a) cannot be dispensed with -/

private theorem jplus_top_eq : puncturedPlaneCurve.Jplus ⊤ = NoGluing.puncturedPlane.Jplus ⊤ := by
  ext A y
  exact exists_congr fun x => and_congr_right fun _ =>
    puncturedPlaneCurve_le_top_iff.trans NoGluing.PuncturedPlane.le_top_iff.symm

private theorem jminus_top_eq :
    puncturedPlaneCurve.Jminus ⊤ = NoGluing.puncturedPlane.Jminus ⊤ := by
  ext A y
  exact exists_congr fun x => and_congr_right fun _ =>
    puncturedPlaneCurve_le_top_iff.trans NoGluing.PuncturedPlane.le_top_iff.symm

private theorem kplus_top_eq : puncturedPlaneCurve.Kplus ⊤ = NoGluing.puncturedPlane.Kplus ⊤ := by
  ext1 A
  rw [Causality.Kplus_eq_toPrecausality]
  simp only [Precausality.Kplus, jplus_top_eq]

private theorem kminus_top_eq :
    puncturedPlaneCurve.Kminus ⊤ = NoGluing.puncturedPlane.Kminus ⊤ := by
  ext1 A
  rw [Causality.Kminus_eq_toPrecausality]
  simp only [Precausality.Kminus, jminus_top_eq]

/-- `rem:K_plongement_hypotheses`: **(a) is needed, among causalities that glue.** The punctured
null plane with the causality of its monotone curves glues on every open set and is causal,
hypothesis (b) of `prop:K_plongement_ordre` holds at every point for both signs, the causal past
of `(1,0)` is not closed (it misses `(-1,0)`, which is in its closure), and both implications of
`prop:K_plongement_ordre` fail at the pair `(-1,0)`, `(1,0)`. -/
theorem puncturedPlaneCurve_hypothesis_a_needed :
    puncturedPlaneCurve.Glues ∧ puncturedPlaneCurve.IsCausal ∧
      (∀ x, puncturedPlaneCurve.Jplus ⊤ {x} ⊆ closure (puncturedPlaneCurve.Kplus ⊤ {x})) ∧
      (∀ x, puncturedPlaneCurve.Jminus ⊤ {x} ⊆ closure (puncturedPlaneCurve.Kminus ⊤ {x})) ∧
      xm ∈ closure (puncturedPlaneCurve.Jminus ⊤ {xp}) ∧ xm ∉ puncturedPlaneCurve.Jminus ⊤ {xp} ∧
      ¬ IsClosed (puncturedPlaneCurve.Jminus ⊤ {xp}) ∧
      puncturedPlaneCurve.Kminus ⊤ {xm} ⊆ puncturedPlaneCurve.Kminus ⊤ {xp} ∧
      puncturedPlaneCurve.Kplus ⊤ {xp} ⊆ puncturedPlaneCurve.Kplus ⊤ {xm} ∧
      ¬ puncturedPlaneCurve.le ⊤ xm xp := by
  have hle : ∀ x y, puncturedPlaneCurve.le ⊤ x y ↔ NoGluing.puncturedPlane.le ⊤ x y := fun _ _ =>
    puncturedPlaneCurve_le_top_iff.trans NoGluing.PuncturedPlane.le_top_iff.symm
  rw [jplus_top_eq, jminus_top_eq, kplus_top_eq, kminus_top_eq, hle]
  obtain ⟨-, hcaus, h⟩ := NoGluing.hypothesis_a_needed
  exact ⟨puncturedPlaneCurve_glues, fun x y hxy hyx => hcaus ((hle x y).1 hxy) ((hle y x).1 hyx), h⟩

end Causal
