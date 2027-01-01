import Causal.GalileoCurveForm
import Causal.MarginMeasure
import Causal.Model.CollapseTools
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Two colours: `K⁻` is smaller than the opening to the future

Examples, with no geometric structure. No paper label is certified. (D) fails for two spacetimes which are causally open and tarentin. In both, there are two
dense sets of points: the points of the first one act on all the later points, and the points of the second one act on the later points of the second one only.

## What is proved

* **`twoColourLine_collapses`**: on the line with two colours (`Causal.twoColourLine`), (A) holds, and (B), (C), (D) fail.
* `twoColourLine_Kminus_of_irrational`: `K⁻(x)`, for an irrational `x`, is the set of the earlier irrational points. It is empty for a rational `x`.
  So **`twoColourLine_Kminus_not_pushUp`**: `√2 - 1 ∈ K⁻(√2)` and `√2 ≤ 2`, and `√2 - 1 ∉ K⁻(2)`.
* `twoColourSpace`, on `ℝ × ℝ³`: `p ≤_U q` if `p = q`, or if a curve of `U` along which the time increases goes from `p` to `q`, and `q` is on the grid if `p` is.
  The *grid* is the set of the points of `ℝ³` whose coordinates are rational, but one at most. One can move on the grid along the axes, and one can avoid it.
* **`twoColourSpace_collapses`**: it is tarentin, causally open, **causally arc-connected**, without time loops; (A) holds, and (D) fails.

## Hypothesis checklist

| the question | here |
|---|---|
| (D) fails, tarentin, causally open | ✓ for both |
| causally arc-connected | ✓ `TwoColourSpace.causallyArcConnected`. By hand, false for the line |
| `≤` closed | false: `TwoColourSpace.not_isClosed_le`. See `Causal.Model.CollapseOrdered` |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace Relation

/-! ## 1. The line with two colours -/

/-- **(A) holds, and (B), (C), (D) fail on the line with two colours.** -/
theorem twoColourLine_collapses : twoColourLine.CoreCollapse ∧ ¬ twoColourLine.SidesCollapse ∧ ¬ twoColourLine.ChronologyCollapse ∧
    ¬ twoColourLine.ReachCollapse ⊤ := by
  have hA := Causality.coreCollapse_iff.2 twoColourLine_causallyOpen
  have h2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨hA, fun hB => ?_, fun hC => ?_, fun hD => ?_⟩
  · -- nothing opens to the past on an irrational point
    have h1 := (Causality.margin_core_iff hA).2.1 ((hB ⊤ (√2 - 1) √2).1 ((Causality.margin_core_iff hA).1.2
      (twoColourLine_margin (by simpa using irrational_sqrt_two.sub_ratCast 1) (by linarith))))
    have h3 : √2 - 1 ∈ interior (twoColourLine.Jminus ⊤ {√2}) := h1
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h3)
    rw [Real.ball_eq_Ioo] at hb
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show √2 - 1 < √2 - 1 + ε by linarith)
    have h4 := hb ⟨by linarith, hr2⟩
    rw [Precausality.mem_Jminus_singleton] at h4
    exact r.not_irrational ((twoColourLine_le_top.1 h4).2 irrational_sqrt_two)
  · exact (hC ⊤ √2 2).2 ((Causality.margin_core_iff hA).1.2 (twoColourLine_margin irrational_sqrt_two h2))
  · have h1 := (Causality.K_core_iff hA).1.1 ((hD √2 2).1.2 ((Causality.margin_core_iff hA).1.2 (twoColourLine_margin irrational_sqrt_two h2)))
    rw [show ({2} : Set ℝ) = {((2 : ℚ) : ℝ)} by norm_num, twoColourLine_Kminus] at h1
    exact h1

/-- On the line with two colours, `K⁻` of an irrational point is the set of the earlier irrational points. -/
theorem twoColourLine_Kminus_of_irrational {x : ℝ} (hx : Irrational x) : twoColourLine.Kminus ⊤ {x} = {z | Irrational z ∧ z < x} := by
  ext z
  constructor
  · intro hz
    have h1 : twoColourLine.le ⊤ z x := by simpa using Causality.Kminus_subset_Jminus hz
    have h2 := twoColourLine_le_top.1 h1
    refine ⟨h2.2 hx, lt_of_le_of_ne h2.1 ?_⟩
    rintro rfl
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (Causality.margin_iff_mem_nhds.1 (Causality.margin_of_mem_Kminus hz))
    have h3 := hb (show z - ε / 2 ∈ Metric.ball z ε by rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    rw [Precausality.mem_Jplus_singleton] at h3
    linarith [(twoColourLine_le_top.1 h3).1]
  · rintro ⟨hz, hzx⟩
    obtain ⟨w, hw, h1, h2⟩ := exists_irrational_btwn hzx
    refine Causality.mem_Kminus_of_within (w := w) ?_ (twoColourLine_le_top.2 ⟨hzx.le, fun _ => hz⟩) (twoColourLine_margin hw h2)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1), self_mem_nhdsWithin] with v hv hvx
    rw [Precausality.mem_Jminus_singleton] at hvx
    exact twoColourLine_le_top.2 ⟨le_of_lt hv, fun _ => (twoColourLine_le_top.1 hvx).2 hx⟩

/-- **The relation « `z ∈ K⁻(x)` » has no push-up**: `√2 ≤ 2`, `√2 - 1 ∈ K⁻(√2)`, and `√2 - 1 ∉ K⁻(2)`. -/
theorem twoColourLine_Kminus_not_pushUp : twoColourLine.le ⊤ √2 2 ∧ √2 - 1 ∈ twoColourLine.Kminus ⊤ {√2} ∧
    √2 - 1 ∉ twoColourLine.Kminus ⊤ {2} := by
  have h2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨twoColourLine_le_top.2 ⟨h2.le, fun _ => irrational_sqrt_two⟩, ?_, ?_⟩
  · rw [twoColourLine_Kminus_of_irrational irrational_sqrt_two]
    exact ⟨by simpa using irrational_sqrt_two.sub_ratCast 1, by linarith⟩
  · rw [show ({2} : Set ℝ) = {((2 : ℚ) : ℝ)} by norm_num, twoColourLine_Kminus]
    exact notMem_empty _

/-! ## 2. The same with curves: two colours in the space of dimension three -/

namespace TwoColourSpace

/-- The space, `ℝ³`. -/
abbrev E := Fin 3 → ℝ

/-- **The grid**: the points whose coordinates are rational, but one at most. -/
def grid : Set E := {v | ∃ i, ∀ j, j ≠ i → v j ∈ range ((↑) : ℚ → ℝ)}

theorem exists_grid {O : Set E} (hO : IsOpen O) (hne : O.Nonempty) : ∃ v ∈ O, v ∈ grid := by
  have hd : Dense (univ.pi fun _ : Fin 3 => range ((↑) : ℚ → ℝ)) := dense_pi univ fun _ _ => Rat.denseRange_cast
  obtain ⟨v, hv, hvO⟩ := hd.exists_mem_open hO hne
  exact ⟨v, hvO, 0, fun j _ => hv j trivial⟩

/-- Two different coordinates of a point of the grid are rational. -/
theorem grid_pair {v : E} (hv : v ∈ grid) : ∃ j k : Fin 3, j ≠ k ∧ v j ∈ range ((↑) : ℚ → ℝ) ∧ v k ∈ range ((↑) : ℚ → ℝ) := by
  obtain ⟨i, hi⟩ := hv
  refine ⟨i + 1, i + 2, ?_, hi _ ?_, hi _ ?_⟩ <;> clear hi <;> revert i <;> decide

/-- **From a point `a`, a generic segment does not meet the grid**, but at `a`. -/
theorem dense_segment (a : E) : ∃ G : Set E, Dense G ∧ IsGδ G ∧
    ∀ m ∈ G, ∀ s : ℝ, 0 < s → a + s • (m - a) ∉ grid := by
  classical
  -- one plane for two coordinates and two rational numbers
  let α : (Fin 3 × Fin 3) × ℚ × ℚ → ℝ := fun x => if (x.2.1 : ℝ) = a x.1.1 ∧ (x.2.2 : ℝ) = a x.1.2 then 1 else x.2.2 - a x.1.2
  let β : (Fin 3 × Fin 3) × ℚ × ℚ → ℝ := fun x => if (x.2.1 : ℝ) = a x.1.1 ∧ (x.2.2 : ℝ) = a x.1.2 then 0 else x.2.1 - a x.1.1
  let L : (Fin 3 × Fin 3) × ℚ × ℚ → (E →L[ℝ] ℝ) := fun x =>
    α x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) x.1.1 - β x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) x.1.2
  let F : (Fin 3 × Fin 3) × ℚ × ℚ → Set E := fun x => if x.1.1 = x.1.2 then univ else L x ⁻¹' {L x a}ᶜ
  have hL : ∀ x, x.1.1 ≠ x.1.2 → L x ≠ 0 := fun x hx h0 => by
    have h1 := congrArg (fun T : E →L[ℝ] ℝ => T (Pi.single x.1.1 1)) h0
    have h2 := congrArg (fun T : E →L[ℝ] ℝ => T (Pi.single x.1.2 1)) h0
    simp [L, hx, hx.symm] at h1 h2
    by_cases h : (x.2.1 : ℝ) = a x.1.1 ∧ (x.2.2 : ℝ) = a x.1.2
    · simp [α, h] at h1
    · simp only [α, β, h, if_false] at h1 h2
      exact h ⟨by linarith, by linarith⟩
  have hFo : ∀ x, IsOpen (F x) := fun x => by
    by_cases h : x.1.1 = x.1.2
    · simp [F, h]
    · simp only [F, h, if_false]; exact isOpen_compl_singleton.preimage (L x).continuous
  have hFd : ∀ x, Dense (F x) := fun x => by
    by_cases h : x.1.1 = x.1.2
    · simp [F, h]
    · simp only [F, h, if_false]
      exact (dense_compl_singleton _).preimage (ContinuousLinearMap.isOpenMap_of_ne_zero _ (hL x h))
  obtain ⟨e, he⟩ := exists_surjective_nat ((Fin 3 × Fin 3) × ℚ × ℚ)
  refine ⟨⋂ n, F (e n), dense_iInter_of_isOpen (fun n => hFo _) fun n => hFd _, IsGδ.iInter_of_isOpen fun n => hFo _,
    fun m hm s hs hg => ?_⟩
  obtain ⟨j, k, hjk, ⟨r, hr⟩, ⟨t, ht⟩⟩ := grid_pair hg
  obtain ⟨n, hn⟩ := he ((j, k), r, t)
  have h1 := mem_iInter.1 hm n
  rw [hn] at h1
  simp only [F, hjk, if_false, mem_preimage, mem_compl_iff, mem_singleton_iff] at h1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hr ht
  refine h1 ?_
  simp only [L, α, β, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  by_cases h : (r : ℝ) = a j ∧ (t : ℝ) = a k
  · simp only [h, and_self, if_true]
    have h2 : s * (m j - a j) = 0 := by linarith [h.1]
    rcases mul_eq_zero.1 h2 with h2 | h2
    · exact absurd h2 hs.ne'
    · linarith
  · simp only [h, if_false]
    rw [hr, ht]; ring

/-- A generic point of a given open set is joined to `a` and to `b` by segments which do not meet the grid, but at `a` and `b`. -/
theorem exists_generic (a b : E) {O : Set E} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ m ∈ O, (∀ s : ℝ, 0 < s → a + s • (m - a) ∉ grid) ∧ ∀ s : ℝ, 0 < s → b + s • (m - b) ∉ grid := by
  obtain ⟨G, h1, h2, h3⟩ := dense_segment a
  obtain ⟨G', h1', h2', h3'⟩ := dense_segment b
  obtain ⟨m, hm, hmO⟩ := (Dense.inter_of_Gδ h2 h2' h1 h1').exists_mem_open hO hne
  exact ⟨m, hmO, h3 m hm.1, h3' m hm.2⟩

theorem exists_notMem_grid {O : Set E} (hO : IsOpen O) (hne : O.Nonempty) : ∃ v ∈ O, v ∉ grid := by
  obtain ⟨m, hm, h, -⟩ := exists_generic 0 0 hO hne
  exact ⟨m, hm, by simpa using h 1 one_pos⟩

/-- Each colour is dense. -/
theorem exists_colour (c : Prop) {O : Set E} (hO : IsOpen O) (hne : O.Nonempty) : ∃ v ∈ O, (v ∈ grid ↔ c) := by
  by_cases hc : c
  · obtain ⟨v, h1, h2⟩ := exists_grid hO hne; exact ⟨v, h1, by simp [h2, hc]⟩
  · obtain ⟨v, h1, h2⟩ := exists_notMem_grid hO hne; exact ⟨v, h1, by simp [h2, hc]⟩

/-! ### The precausality -/

/-- The precausality: `p = q`, or `p ≪_U q` for Galileo's spacetime of dimension `1 + 3`, and `q` is on the grid if `p` is. `≪` is empty. -/
def pre : Precausality (ℝ × E) where
  le U p q := (p = q ∧ p ∈ U) ∨ ((galileoCurve 3).lt U p q ∧ (p.2 ∈ grid → q.2 ∈ grid))
  lt _ _ _ := False
  le_mem_left h := h.elim (·.2) fun h => (galileoCurve 3).lt_mem_left h.1
  le_mem_right h := h.elim (fun h => h.1 ▸ h.2) fun h => (galileoCurve 3).lt_mem_right h.1
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl h := .inl ⟨rfl, h⟩
  le_trans h h' := by
    rcases h with ⟨rfl, -⟩ | h
    · exact h'
    · rcases h' with ⟨rfl, -⟩ | h'
      · exact .inr h
      · exact .inr ⟨(galileoCurve 3).lt_trans h.1 h'.1, h'.2 ∘ h.2⟩
  lt_trans h _ := h
  le_mono hV _ _ h := h.imp (fun h => ⟨h.1, hV h.2⟩) fun h => ⟨(galileoCurve 3).lt_mono hV h.1, h.2⟩
  lt_mono _ _ _ h := h

/-- `x` and `y` are the ends of a causal curve of `W`. -/
def Joined (W : Opens (ℝ × E)) (x y : ℝ × E) : Prop := ∃ c : ℝ → ℝ × E, CurveOn pre.le W c 0 1 ∧ c 0 = x ∧ c 1 = y

theorem Joined.trans {W : Opens (ℝ × E)} {x y z : ℝ × E} (h : Joined W x y) (h' : Joined W y z) : Joined W x z :=
  CurveOn.exists_of_transGen (step := Joined W) pre.isRelFamily_le (fun _ _ h => h) (.tail (.single h) h')

/-- A segment which does not leave the grid is a causal curve. -/
theorem joined_segment {W : Opens (ℝ × E)} {a b : ℝ × E} (hW : Convex ℝ (W : Set (ℝ × E))) (ha : a ∈ W) (hb : b ∈ W) (hab : a.1 < b.1)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s < s' → (a + s • (b - a)).2 ∈ grid → (a + s' • (b - a)).2 ∈ grid) : Joined W a b := by
  have h1 : (galileoCurve 3).ChronalCurveOn W (fun s => a + s • (b - a)) 0 1 := by
    refine galileoCurve_chronalCurveOn_iff.2 ⟨by fun_prop, fun s hs => hW.add_smul_sub_mem ha hb hs, fun s _ s' _ hss => ?_⟩
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    nlinarith
  refine ⟨_, ⟨h1.mem, fun t ht N hN htN => ?_⟩, by simp, by simp⟩
  obtain ⟨l, u, hl, hu, h⟩ := h1.rel t ht N hN htN
  exact ⟨l, u, hl, hu, fun s hs s' hs' k1 k2 k3 => .inr ⟨h s hs s' hs' k1 k2 k3, hc s hs s' hs' k2⟩⟩

/-- A box: a product of intervals. -/
def box (c : ℝ × E) (ε : ℝ) : Opens (ℝ × E) := ⟨Metric.ball c ε, Metric.isOpen_ball⟩

theorem mem_box {c z : ℝ × E} {ε : ℝ} (hε : 0 < ε) : z ∈ box c ε ↔ |z.1 - c.1| < ε ∧ ∀ i, |z.2 i - c.2 i| < ε := by
  change z ∈ Metric.ball c ε ↔ _
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε]; rfl

theorem convex_box (c : ℝ × E) (ε : ℝ) : Convex ℝ (box c ε : Set (ℝ × E)) := convex_ball c ε

/-- A step where only one coordinate moves, on the grid. -/
private theorem joined_update {c : ℝ × E} {ε : ℝ} (hε : 0 < ε) {t t' : ℝ} {v : E} {i : Fin 3} {z : ℝ} (hv : ∀ j, j ≠ i → v j ∈ range ((↑) : ℚ → ℝ))
    (h1 : (t, v) ∈ box c ε) (ht : t < t') (ht' : |t' - c.1| < ε) (hz : |z - c.2 i| < ε) :
    Joined (box c ε) (t, v) (t', Function.update v i z) := by
  refine joined_segment (convex_box c ε) h1 ((mem_box hε).2 ⟨ht', fun j => ?_⟩) ht fun s _ s' _ _ _ => ⟨i, fun j hj => ?_⟩
  · by_cases hj : j = i
    · subst hj; simpa using hz
    · simpa [hj] using ((mem_box hε).1 h1).2 j
  · simpa [hj] using hv j hj

/-- **In a box, two points of different times, of suitable colours, are joined.** -/
theorem joined_box {c : ℝ × E} {ε : ℝ} (hε : 0 < ε) {a b : ℝ × E} (ha : a ∈ box c ε) (hb : b ∈ box c ε) (hab : a.1 < b.1)
    (hcol : a.2 ∈ grid → b.2 ∈ grid) : Joined (box c ε) a b := by
  have ha' := (mem_box hε).1 ha
  have hb' := (mem_box hε).1 hb
  have htime : ∀ t ∈ Icc a.1 b.1, |t - c.1| < ε := fun t ht => by
    have h1 := abs_lt.1 ha'.1
    have h2 := abs_lt.1 hb'.1
    exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  by_cases hg : a.2 ∈ grid
  · -- on the grid, one coordinate after the other
    have hbg := hcol hg
    obtain ⟨i, hi⟩ := hg
    obtain ⟨k, hk⟩ := hbg
    have hrat : ∀ j : Fin 3, ∃ r : ℚ, |(r : ℝ) - c.2 j| < ε := fun j => by
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show c.2 j - ε < c.2 j + ε by linarith)
      exact ⟨r, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    obtain ⟨r, hr⟩ := hrat i
    obtain ⟨r', hr'⟩ := hrat k
    set δ := (b.1 - a.1) / 5 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have ht : ∀ n : ℝ, 0 ≤ n → n ≤ 5 → |a.1 + n * δ - c.1| < ε := fun n h0 h5 => htime _ ⟨by nlinarith, by rw [hδ]; nlinarith⟩
    -- two points with three rational coordinates
    set v := Function.update a.2 i (r : ℝ) with hv
    set w := Function.update b.2 k (r' : ℝ) with hw
    have hvq : ∀ j, v j ∈ range ((↑) : ℚ → ℝ) := fun j => by
      by_cases hj : j = i
      · subst hj; simp [hv]
      · simpa [hv, hj] using hi j hj
    have hwq : ∀ j, w j ∈ range ((↑) : ℚ → ℝ) := fun j => by
      by_cases hj : j = k
      · subst hj; simp [hw]
      · simpa [hw, hj] using hk j hj
    have hwb : ∀ j, |w j - c.2 j| < ε := fun j => by
      by_cases hj : j = k
      · subst hj; simpa [hw] using hr'
      · simpa [hw, hj] using hb'.2 j
    have hupd : ∀ {u : E} (j : Fin 3), (∀ l, u l ∈ range ((↑) : ℚ → ℝ)) → ∀ l, Function.update u j (w j) l ∈ range ((↑) : ℚ → ℝ) := fun j hu l => by
      by_cases hl : l = j
      · subst hl; simpa using hwq l
      · simpa [hl] using hu l
    have mem : ∀ {x y : ℝ × E}, Joined (box c ε) x y → y ∈ box c ε := fun ⟨γ, h, _, h1⟩ => h1 ▸ h.mem 1 ⟨zero_le_one, le_rfl⟩
    have s0 : Joined (box c ε) a (a.1 + 1 * δ, v) := joined_update (t := a.1) (v := a.2) hε hi ha (by linarith) (ht 1 (by norm_num) (by norm_num)) hr
    have s1 := joined_update (z := w 0) hε (fun j _ => hvq j) (mem s0) (show a.1 + 1 * δ < a.1 + 2 * δ by linarith) (ht 2 (by norm_num) (by norm_num)) (hwb 0)
    have q1 := hupd 0 hvq
    have s2 := joined_update (z := w 1) hε (fun j _ => q1 j) (mem s1) (show a.1 + 2 * δ < a.1 + 3 * δ by linarith) (ht 3 (by norm_num) (by norm_num)) (hwb 1)
    have q2 := hupd 1 q1
    have s3 := joined_update (z := w 2) hε (fun j _ => q2 j) (mem s2) (show a.1 + 3 * δ < a.1 + 4 * δ by linarith) (ht 4 (by norm_num) (by norm_num)) (hwb 2)
    have e3 : Function.update (Function.update (Function.update v 0 (w 0)) 1 (w 1)) 2 (w 2) = w := by
      funext j; fin_cases j <;> simp
    rw [e3] at s3
    have s4 := joined_update (i := k) (z := b.2 k) hε (fun j _ => hwq j) (mem s3) (show a.1 + 4 * δ < a.1 + 5 * δ by linarith) (ht 5 (by norm_num) (by norm_num)) (hb'.2 k)
    have e4 : ((a.1 + 5 * δ, Function.update w k (b.2 k)) : ℝ × E) = b := Prod.ext (by simp only [hδ]; ring) (by simp [hw])
    rw [e4] at s4
    exact (((s0.trans s1).trans s2).trans s3).trans s4
  · -- through a generic point
    obtain ⟨m, hm, h1, h2⟩ := exists_generic a.2 b.2 (Metric.isOpen_ball (x := c.2) (ε := ε)) ⟨c.2, Metric.mem_ball_self hε⟩
    have hm' : ((a.1 + b.1) / 2, m) ∈ box c ε := (mem_box hε).2 ⟨htime _ ⟨by linarith, by linarith⟩, fun i => (dist_pi_lt_iff hε).1 hm i⟩
    refine (joined_segment (convex_box c ε) ha hm' (by simp only; linarith) fun s hs s' _ _ h => absurd h ?_).trans
      (joined_segment (convex_box c ε) hm' hb (by simp only; linarith) fun s _ s' hs' hss h => absurd h ?_)
    · rcases hs.1.eq_or_lt with e | h
      · rw [← e]; simpa using hg
      · simpa using h1 s h
    · have h3 := h2 (1 - s) (by linarith [hs'.2])
      have e : ((((a.1 + b.1) / 2, m) : ℝ × E) + s • (b - ((a.1 + b.1) / 2, m))).2 = b.2 + (1 - s) • (m - b.2) := by
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; module
      rwa [e]

theorem exists_box {U : Opens (ℝ × E)} {x : ℝ × E} (hx : x ∈ U) : ∃ ε, 0 < ε ∧ box x ε ≤ U :=
  Metric.isOpen_iff.1 U.isOpen x hx

/-- **Each relation is realised by a curve.** -/
theorem joined_of_le {U : Opens (ℝ × E)} {p q : ℝ × E} (h : pre.le U p q) : Joined U p q := by
  rcases h with ⟨rfl, hp⟩ | ⟨h, hcol⟩
  · exact CurveOn.exists_const (fun _ h => pre.le_refl h) hp
  have hmono : ∀ {c ε} {x y : ℝ × E}, box c ε ≤ U → Joined (box c ε) x y → Joined U x y := fun {c ε x y} hU ⟨γ, hγ, h0, h1⟩ =>
    ⟨γ, ⟨fun t ht => hU (hγ.mem t ht), fun t ht N _ htN => by
      obtain ⟨l, u, hl, hu, h⟩ := hγ.rel t ht (N ⊓ box c ε) inf_le_right ⟨htN, hγ.mem t ht⟩
      exact ⟨l, u, hl, hu, fun s hs s' hs' k1 k2 k3 => pre.le_mono inf_le_left (h s hs s' hs' k1 k2 k3)⟩⟩, h0, h1⟩
  -- a chain of Galileo's spacetime, in small boxes
  have hch := ((galileoCurve 3).glues U {O | O ≤ U ∧ ∃ c ε, 0 < ε ∧ O = box c ε} (fun x hx => by
    obtain ⟨ε, hε, h⟩ := exists_box hx
    exact ⟨box x ε, ⟨h, x, ε, hε, rfl⟩, Metric.mem_ball_self hε⟩) U le_rfl p q).2 h
  have step : ∀ x y, (∃ O ∈ {O : Opens (ℝ × E) | O ≤ U ∧ ∃ c ε, 0 < ε ∧ O = box c ε}, (galileoCurve 3).lt (U ⊓ O) x y) →
      ∃ c ε, 0 < ε ∧ box c ε ≤ U ∧ x ∈ box c ε ∧ y ∈ box c ε ∧ x.1 < y.1 := by
    rintro x y ⟨_, ⟨h1, c, ε, hε, rfl⟩, h2⟩
    exact ⟨c, ε, hε, h1, ((galileoCurve 3).lt_mem_left h2).2, ((galileoCurve 3).lt_mem_right h2).2, galileoCurve_lt_fst h2⟩
  suffices hs : ∀ᶠ x in 𝓝 p, (x.2 ∈ grid → q.2 ∈ grid) → Joined U x q from hs.self_of_nhds hcol
  clear h hcol
  induction hch using TransGen.head_induction_on with
  | single h =>
    obtain ⟨c, ε, hε, hU, h1, h2, h3⟩ := step _ _ h
    filter_upwards [(box c ε).isOpen.mem_nhds h1, continuous_fst.continuousAt.eventually (gt_mem_nhds h3)] with x hx hxq hcol
    exact hmono hU (joined_box hε hx h2 hxq hcol)
  | @head a b h _ ih =>
    obtain ⟨c, ε, hε, hU, h1, h2, h3⟩ := step _ _ h
    filter_upwards [(box c ε).isOpen.mem_nhds h1, continuous_fst.continuousAt.eventually (gt_mem_nhds h3)] with x hx hxb hcol
    -- a point near `b` with the colour of `x`
    have hc : Tendsto (fun v : E => ((b.1, v) : ℝ × E)) (𝓝 b.2) (𝓝 b) := (by fun_prop : Continuous fun v : E => ((b.1, v) : ℝ × E)).tendsto b.2
    obtain ⟨O, hOs, hO, hbO⟩ := mem_nhds_iff.1 (hc.eventually (ih.and ((box c ε).isOpen.mem_nhds h2)))
    obtain ⟨v, hvO, hv⟩ := exists_colour (x.2 ∈ grid) hO ⟨b.2, hbO⟩
    obtain ⟨k1, k2⟩ := hOs hvO
    exact (hmono hU (joined_box hε hx k2 hxb hv.2)).trans (k1 fun h => hcol (hv.1 h))

end TwoColourSpace

open TwoColourSpace in
/-- **The space with two colours**: on `ℝ × ℝ³`, `p ≤_U q` if `p = q`, or if a curve of `U` along which the time increases goes from `p` to `q`, and `q` is on the
grid if `p` is on it. The second relation is empty. -/
def twoColourSpace : Causality (ℝ × TwoColourSpace.E) where
  toPrecausality := TwoColourSpace.pre
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues := pre.glues_of_curves (fun _ _ _ h => joined_of_le h) fun _ _ _ h => h.elim

namespace TwoColourSpace

variable {U : Opens (ℝ × E)} {p q x y : ℝ × E}

theorem le_iff : twoColourSpace.le U p q ↔ (p = q ∧ p ∈ U) ∨ ((galileoCurve 3).lt U p q ∧ (p.2 ∈ grid → q.2 ∈ grid)) := Iff.rfl

/-- On the whole space, `p ≤ q` if `p = q`, or if `p` is earlier, and `q` is on the grid if `p` is. -/
theorem le_top_iff : twoColourSpace.le ⊤ p q ↔ p = q ∨ (p.1 < q.1 ∧ (p.2 ∈ grid → q.2 ∈ grid)) := by
  rw [le_iff, galileoCurve_lt_top]; simp

theorem isCausal : twoColourSpace.IsCausal := by
  intro p q h h'
  rw [le_top_iff] at h h'
  rcases h with h | h
  · exact h
  · rcases h' with h' | h'
    · exact h'.symm
    · exact absurd h.1 (lt_asymm h'.1)

/-- **It is causally arc-connected.** -/
theorem causallyArcConnected : twoColourSpace.CausallyArcConnected := by
  intro U _ p q
  refine ⟨⟨fun h => joined_of_le h, ?_⟩, ⟨fun h => h.elim, ?_⟩⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.le_of_le le_rfl zero_le_one le_rfl
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.lt_of_lt le_rfl zero_lt_one le_rfl

/-- A point near `x`, with a given colour. -/
theorem exists_near (c : Prop) {V : Set (ℝ × E)} (hV : V ∈ 𝓝 x) : ∃ z ∈ V, z.1 = x.1 ∧ (z.2 ∈ grid ↔ c) := by
  have hc : Tendsto (fun v : E => ((x.1, v) : ℝ × E)) (𝓝 x.2) (𝓝 x) := (by fun_prop : Continuous fun v : E => ((x.1, v) : ℝ × E)).tendsto x.2
  obtain ⟨O, hOs, hO, hxO⟩ := mem_nhds_iff.1 (hc.eventually hV)
  obtain ⟨v, hvO, hv⟩ := exists_colour c hO ⟨x.2, hxO⟩
  exact ⟨(x.1, v), hOs hvO, rfl, hv⟩

/-- **It is causally open.** -/
theorem causallyOpen : twoColourSpace.CausallyOpen := by
  refine ⟨fun U V hVU => isOpen_iff_mem_nhds.2 ?_, fun U V hVU => isOpen_iff_mem_nhds.2 ?_⟩
  · rintro y ⟨x, hx, ⟨rfl, -⟩ | ⟨h, -⟩⟩
    · exact mem_of_superset (V.isOpen.mem_nhds hx) fun z hz => ⟨z, hz, twoColourSpace.le_refl (hVU hz)⟩
    · obtain ⟨z, ⟨hzV, hz⟩, -, hzc⟩ := exists_near (x := x) False
        (inter_mem (V.isOpen.mem_nhds hx) (((galileoCurve 3).isOpen_lt_left U y).mem_nhds h))
      exact mem_of_superset (((galileoCurve 3).isOpen_lt_right U z).mem_nhds hz) fun w hw => ⟨z, hzV, .inr ⟨hw, fun h => (hzc.1 h).elim⟩⟩
  · rintro x ⟨y, hy, ⟨rfl, -⟩ | ⟨h, -⟩⟩
    · exact mem_of_superset (V.isOpen.mem_nhds hy) fun z hz => ⟨z, hz, twoColourSpace.le_refl (hVU hz)⟩
    · obtain ⟨z, ⟨hzV, hz⟩, -, hzc⟩ := exists_near (x := y) True
        (inter_mem (V.isOpen.mem_nhds hy) (((galileoCurve 3).isOpen_lt_right U x).mem_nhds h))
      exact mem_of_superset (((galileoCurve 3).isOpen_lt_left U z).mem_nhds hz) fun w hw => ⟨z, hzV, .inr ⟨hw, fun _ => hzc.2 trivial⟩⟩

/-- A point which is not on the grid opens on all the later points. -/
theorem margin_of_notMem (hx : x.2 ∉ grid) (h : x.1 < y.1) : twoColourSpace.Margin ⊤ x y :=
  interior_maximal (t := {z : ℝ × E | x.1 < z.1}) (fun z hz => by
    rw [Precausality.mem_Jplus_singleton, le_top_iff]
    exact .inr ⟨hz, fun h => absurd h hx⟩) (isOpen_lt continuous_const continuous_fst) h

/-- **It is tarentin.** -/
theorem tarentin : twoColourSpace.Tarentin := by
  intro x N hN
  have h1 : ∃ p ∈ N, p.1 < x.1 ∧ p.2 ∉ grid := by
    have hc : Tendsto (fun s : ℝ => ((x.1 - s, x.2) : ℝ × E)) (𝓝[>] 0) (𝓝 x) := by
      have := ((by fun_prop : Continuous fun s : ℝ => ((x.1 - s, x.2) : ℝ × E)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    obtain ⟨s, hs, hs0⟩ := ((hc.eventually (eventually_mem_nhds_iff.2 hN)).and self_mem_nhdsWithin).exists
    obtain ⟨z, hz, h1, h2⟩ := exists_near False hs
    exact ⟨z, hz, by rw [h1]; exact sub_lt_self _ hs0, fun h => h2.1 h⟩
  have h2 : ∃ q ∈ N, x.1 < q.1 ∧ q.2 ∈ grid := by
    have hc : Tendsto (fun s : ℝ => ((x.1 + s, x.2) : ℝ × E)) (𝓝[>] 0) (𝓝 x) := by
      have := ((by fun_prop : Continuous fun s : ℝ => ((x.1 + s, x.2) : ℝ × E)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    obtain ⟨s, hs, hs0⟩ := ((hc.eventually (eventually_mem_nhds_iff.2 hN)).and self_mem_nhdsWithin).exists
    obtain ⟨z, hz, h1, h2⟩ := exists_near True hs
    exact ⟨z, hz, by rw [h1]; exact lt_add_of_pos_right _ hs0, h2.2 trivial⟩
  obtain ⟨p, hp, hp1, hp2⟩ := h1
  obtain ⟨q, hq, hq1, hq2⟩ := h2
  refine ⟨p, hp, q, hq, interior_maximal (t := {z : ℝ × E | p.1 < z.1 ∧ z.1 < q.1}) (fun z hz => ?_)
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)) ⟨hp1, hq1⟩⟩
  rw [Causality.mem_diamond, le_top_iff, le_top_iff]
  exact ⟨.inr ⟨hz.1, fun h => absurd h hp2⟩, .inr ⟨hz.2, fun _ => hq2⟩⟩

/-- **`K⁻` is not the opening to the future**: `x` is not on the grid, `y` is on it, and later. Then `x` opens on `y`, and `x ∉ K⁻(y)`. -/
theorem notMem_Kminus (hx : x.2 ∉ grid) (hy : y.2 ∈ grid) : x ∉ twoColourSpace.Kminus ⊤ {y} := fun hK => by
  have hxy : x.1 < y.1 := by
    rcases le_top_iff.1 (by simpa using Causality.Kminus_subset_Jminus hK : twoColourSpace.le ⊤ x y) with h | h
    · exact absurd (h ▸ hy) hx
    · exact h.1
  -- a sequence out of the grid
  have hcl : y ∈ closure {z : ℝ × E | z.2 ∉ grid} := by
    rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨z, hz, -, h⟩ := exists_near False hN
    exact ⟨z, hz, fun h' => h.1 h'⟩
  obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.1 hcl
  obtain ⟨N, -, hN⟩ := Causality.mem_Kminus_singleton.1 hK u hul
  obtain ⟨O, hO, hxO, hsub⟩ := mem_nhdsWithin.1 hN
  -- a point of the grid near `x`
  obtain ⟨z, hzO, hz1, hz⟩ := exists_near True (hO.mem_nhds hxO)
  have h1 := (hsub ⟨hzO, by
    rw [Precausality.mem_Jminus_singleton, le_top_iff]; exact .inr ⟨by rw [hz1]; exact hxy, fun _ => hy⟩⟩).2
  simp only [mem_iInter] at h1
  have h2 := h1 N le_rfl
  rw [Precausality.mem_Jminus_singleton, le_top_iff] at h2
  rcases h2 with h2 | h2
  · exact hu N (h2 ▸ hz.2 trivial)
  · exact hu N (h2.2 (hz.2 trivial))

/-- `≤` is not closed. -/
theorem not_isClosed_le : ¬ IsClosed {z : (ℝ × E) × (ℝ × E) | twoColourSpace.le ⊤ z.1 z.2} := fun h => by
  obtain ⟨a, -, ha⟩ := exists_grid (isOpen_univ (X := E)) univ_nonempty
  obtain ⟨b, -, hb⟩ := exists_notMem_grid (isOpen_univ (X := E)) univ_nonempty
  have h1 : (((0 : ℝ), a), ((1 : ℝ), b)) ∈ closure {z : (ℝ × E) × (ℝ × E) | twoColourSpace.le ⊤ z.1 z.2} := by
    rw [mem_closure_iff_nhds]
    intro N hN
    have hc : Tendsto (fun w : ℝ × E => (((0 : ℝ), a), w)) (𝓝 (1, b)) (𝓝 ((0, a), (1, b))) :=
      (by fun_prop : Continuous fun w : ℝ × E => (((0 : ℝ), a), w)).tendsto _
    obtain ⟨z, hz, hz1, hz2⟩ := exists_near True (hc hN)
    exact ⟨_, hz, le_top_iff.2 (.inr ⟨by rw [hz1]; exact one_pos, fun _ => hz2.2 trivial⟩)⟩
  rw [h.closure_eq] at h1
  rcases le_top_iff.1 h1 with h2 | h2
  · exact zero_ne_one (congrArg Prod.fst h2)
  · exact hb (h2.2 ha)

end TwoColourSpace

open TwoColourSpace in
/-- **(D) may fail on a tarentin, causally open and causally arc-connected spacetime, without time loops**, here a manifold: (A) holds, and `K⁻` is not the
opening to the future. Here `≤` is not closed. -/
theorem twoColourSpace_collapses : twoColourSpace.Tarentin ∧ twoColourSpace.CausallyOpen ∧ twoColourSpace.CausallyArcConnected ∧
    twoColourSpace.IsCausal ∧ twoColourSpace.CoreCollapse ∧ ¬ twoColourSpace.ReachCollapse ⊤ ∧
    ∃ x y, twoColourSpace.Margin ⊤ x y ∧ x ∉ twoColourSpace.Kminus ⊤ {y} := by
  have hA := Causality.coreCollapse_iff.2 causallyOpen
  obtain ⟨a, -, ha⟩ := exists_grid (isOpen_univ (X := E)) univ_nonempty
  obtain ⟨b, -, hb⟩ := exists_notMem_grid (isOpen_univ (X := E)) univ_nonempty
  have h1 : twoColourSpace.Margin ⊤ ((0 : ℝ), b) (1, a) := margin_of_notMem hb one_pos
  have h2 : ((0 : ℝ), b) ∉ twoColourSpace.Kminus ⊤ {(1, a)} := notMem_Kminus hb ha
  exact ⟨tarentin, causallyOpen, causallyArcConnected, isCausal, hA, fun hD => h2 ((Causality.K_core_iff hA).1.1
    ((hD _ _).1.2 ((Causality.margin_core_iff hA).1.2 h1))), _, _, h1, h2⟩

end Causal
