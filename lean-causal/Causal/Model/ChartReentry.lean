import Causal.ChartReentry
import Causal.Model.MinkowskiPastBoundaryChart
import Causal.Model.CompactSlabs

/-!
# Prop 2.6 of Sbierski 2312.07443 on the boundary chart of a half-space of Minkowski space

Programme target `T-abs-chart-reentry`, the instance. No label is marked. A model file: it is not of layer 1.

`N = {t > 0}` in `ℝ^{1,n}`, `n ≥ 1`, as a space of its own, and the past boundary chart
`Causal.minkowskiPastBoundaryChartData` at `0`. `ChartReentryMinkowski.instance_pastBoundaryChart`: all the
hypotheses of `Causal.image_Jminus_inter_subset_of_pastBoundaryChartData` hold together for explicit `r`, `s`, `t`;
the set the conclusion is about is not empty; the past of `r` in `N` leaves the chart.

## SCOPE (disclosed)

* The two causalities of the chart are both that of `ℝ^{1,n}`: `g̃_w = g̃ = g`. An instance with a wider cone is not built.
* The conclusion is easy here, `V` being convex; the instance shows the hypotheses consistent.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology GluingGeneric

namespace ChartReentryMinkowski

variable {n : ℕ}

/-- The spacetime `N = {t > 0}` of `ℝ^{1,n}`, as a space of its own. -/
noncomputable abbrev halfSpace (n : ℕ) : Causality (minkowskiPosHalfSpace n) :=
  ((minkowski n).restrict (minkowskiPosHalfSpace n)).toSubtype

theorem isOpenEmbedding_val : IsOpenEmbedding (Subtype.val : minkowskiPosHalfSpace n → Minkowski n) :=
  (minkowskiPosHalfSpace n).isOpen.isOpenEmbedding_subtypeVal

/-- `N` has the four hypotheses. -/
theorem halfSpace_hypotheses (n : ℕ) : (halfSpace n).GloballyHyperbolic ∧ (halfSpace n).Tarentin ∧
    (halfSpace n).CausallyArcConnected ∧ (halfSpace n).PushUp := by
  refine ⟨Causality.globallyHyperbolicOn_iff_toSubtype.1 (Flat.globallyHyperbolicOn_of_Jplus_subset ?_),
    Causality.tarentinOn_iff_toSubtype.1 (Causality.ChronalNeighboursOn.tarentinOn fun V _ v hv =>
      ⟨minkowski_chronalNeighbours.1 V v hv, minkowski_chronalNeighbours.2 V v hv⟩),
    Causality.causallyArcConnectedOn_iff_toSubtype.1 (minkowski_causallyArcConnected.mono le_top),
    Causality.pushUpOn_iff_toSubtype.1 (staticCausality.pushUpOn _)⟩
  rintro y ⟨x, hx, hxy⟩
  have h1 := minkowski_le_top_iff.1 hxy
  have h0 : 0 < x.1 := hx
  change 0 < y.1
  linarith [norm_nonneg (y.2 - x.2)]

theorem halfSpace_le_iff {U : Opens (Minkowski n)} (hU : U ≤ minkowskiPosHalfSpace n)
    {x y : minkowskiPosHalfSpace n} :
    (halfSpace n).le (preimageOpens isOpenEmbedding_val.continuous U) x y ↔ (minkowski n).le U x y :=
  Causality.restrict_toSubtype_le_iff hU x y

theorem halfSpace_lt_iff {U : Opens (Minkowski n)} (hU : U ≤ minkowskiPosHalfSpace n)
    {x y : minkowskiPosHalfSpace n} :
    (halfSpace n).lt (preimageOpens isOpenEmbedding_val.continuous U) x y ↔ (minkowski n).lt U x y :=
  Causality.restrict_toSubtype_lt_iff hU x y

theorem halfSpace_lt_top_iff {x y : minkowskiPosHalfSpace n} :
    (halfSpace n).lt ⊤ x y ↔ (minkowski n).lt ⊤ (x : Minkowski n) y := by
  have h := halfSpace_lt_iff (x := x) (y := y) (le_refl (minkowskiPosHalfSpace n))
  rw [show preimageOpens isOpenEmbedding_val.continuous (minkowskiPosHalfSpace n) = ⊤ from
    Opens.ext (eq_univ_of_forall fun z => z.2)] at h
  exact h.trans ((Flat.lt_iff_of_convex convex_minkowskiPosHalfSpace).trans
    ⟨fun h => h.2.2, fun h => ⟨x.2, y.2, h⟩⟩)

/-- The chart of `Causal.Model.MinkowskiPastBoundaryChart`, read for the range of the inclusion. -/
theorem exists_chart (hn : 0 < n) : ∃ d : (minkowski n).PastBoundaryChartData
    ⟨range (Subtype.val : minkowskiPosHalfSpace n → Minkowski n), isOpenEmbedding_val.isOpen_range⟩
    (minkowskiChartBox n) 0, d.inside = minkowskiPosHalfSpace n ⊓ minkowskiChartBox n := by
  have key : ∀ W : Opens (Minkowski n), W = minkowskiPosHalfSpace n →
      ∃ d : (minkowski n).PastBoundaryChartData W (minkowskiChartBox n) 0,
        d.inside = minkowskiPosHalfSpace n ⊓ minkowskiChartBox n := by
    rintro _ rfl
    exact ⟨minkowskiPastBoundaryChartData hn, rfl⟩
  exact key _ (Opens.ext Subtype.range_coe)

/-- The point `(a, 0)` of `N`, `a > 0`. -/
def pt (n : ℕ) (a : ℝ) (ha : 0 < a) : minkowskiPosHalfSpace n := ⟨(a, 0), ha⟩

/-- **The hypotheses of `image_Jminus_inter_subset_of_pastBoundaryChartData` hold together**, on the past
boundary chart `Ũ = (-1, 1) × B(0, 1/10)` of `N = {t > 0}` in `ℝ^{1,n}`, `n ≥ 1`, at `0`, with
`r = (1/2, 0)`, `s = (11/20, 0)`, `t = (2/5, 0)`, both causalities of the chart being that of `ℝ^{1,n}`.
The last three clauses: the conclusion; it is about something, as `(9/20, 0)` is in the left-hand side; and the
past of `r` in `N` does leave the chart. -/
theorem instance_pastBoundaryChart (hn : 0 < n) :
    ∃ d : (minkowski n).PastBoundaryChartData
        ⟨range (Subtype.val : minkowskiPosHalfSpace n → Minkowski n), isOpenEmbedding_val.isOpen_range⟩
        (minkowskiChartBox n) 0,
      ∃ r s : minkowskiPosHalfSpace n, ∃ t : Minkowski n,
      ((halfSpace n).GloballyHyperbolic ∧ (halfSpace n).Tarentin ∧ (halfSpace n).CausallyArcConnected ∧
        (halfSpace n).PushUp) ∧
      (∀ U : Opens (Minkowski n), U ≤ d.inside → ∀ x y : minkowskiPosHalfSpace n,
        (halfSpace n).lt (preimageOpens isOpenEmbedding_val.continuous U) x y ↔ (minkowski n).lt U x y) ∧
      (∀ x : minkowskiPosHalfSpace n, (x : Minkowski n) ∈ minkowskiChartBox n →
        (x : Minkowski n) ∉ frontier (d.inside : Set (Minkowski n))) ∧
      (∀ x y : minkowskiPosHalfSpace n,
        (halfSpace n).le (preimageOpens isOpenEmbedding_val.continuous d.inside) x y →
          (minkowski n).le (minkowskiChartBox n) x y) ∧
      (r : Minkowski n) ∈ d.inside ∧ (minkowski n).lt (minkowskiChartBox n) r s ∧
      closure ((minkowski n).diamond (minkowskiChartBox n) t s) ⊆ minkowskiChartBox n ∧
      (∀ x : minkowskiPosHalfSpace n,
        (halfSpace n).le (preimageOpens isOpenEmbedding_val.continuous d.inside) x s →
        (halfSpace n).lt ⊤ x s →
          (halfSpace n).lt (preimageOpens isOpenEmbedding_val.continuous d.inside) x s) ∧
      Subtype.val '' (halfSpace n).Jminus ⊤ {r} ∩
          Subtype.val '' (halfSpace n).Jminus (preimageOpens isOpenEmbedding_val.continuous d.inside) {s} ∩
            (minkowski n).Jplus (minkowskiChartBox n) {t} ⊆
        Subtype.val '' (halfSpace n).Jminus (preimageOpens isOpenEmbedding_val.continuous d.inside) {r} ∧
      (Subtype.val '' (halfSpace n).Jminus ⊤ {r} ∩
          Subtype.val '' (halfSpace n).Jminus (preimageOpens isOpenEmbedding_val.continuous d.inside) {s} ∩
            (minkowski n).Jplus (minkowskiChartBox n) {t}).Nonempty ∧
      ∃ x ∈ (halfSpace n).Jminus ⊤ {r}, (x : Minkowski n) ∉ minkowskiChartBox n := by
  obtain ⟨d, hd⟩ := exists_chart hn
  have hin : d.inside ≤ minkowskiPosHalfSpace n := hd ▸ inf_le_left
  have hcv : Convex ℝ (d.inside : Set (Minkowski n)) := hd ▸ convex_minkowskiChartInside
  have hbox : ∀ a ∈ Ioo (-1 : ℝ) 1, ((a, 0) : Minkowski n) ∈ minkowskiChartBox n := fun a ha =>
    mem_minkowskiChartBox.2 ⟨ha, by simp⟩
  have hins : ∀ a ∈ Ioo (0 : ℝ) 1, ((a, 0) : Minkowski n) ∈ d.inside := fun a ha =>
    hd ▸ ⟨ha.1, hbox a ⟨by linarith [ha.1], ha.2⟩⟩
  have hvert : ∀ a b : ℝ, a < b → (minkowski n).lt ⊤ ((a, 0) : Minkowski n) (b, 0) := fun a b hab =>
    minkowski_lt_top_iff.2 (by simpa using hab)
  have hagree : ∀ U : Opens (Minkowski n), U ≤ d.inside → ∀ x y : minkowskiPosHalfSpace n,
      (halfSpace n).lt (preimageOpens isOpenEmbedding_val.continuous U) x y ↔ (minkowski n).lt U x y :=
    fun U hU x y => halfSpace_lt_iff (hU.trans hin)
  have hfr : ∀ x : minkowskiPosHalfSpace n, (x : Minkowski n) ∈ minkowskiChartBox n →
      (x : Minkowski n) ∉ frontier (d.inside : Set (Minkowski n)) := fun x hx h => by
    rw [d.inside.isOpen.frontier_eq] at h
    exact h.2 (hd ▸ ⟨x.2, hx⟩)
  have hnest : ∀ x y : minkowskiPosHalfSpace n,
      (halfSpace n).le (preimageOpens isOpenEmbedding_val.continuous d.inside) x y →
        (minkowski n).le (minkowskiChartBox n) x y := fun x y h =>
    (minkowski n).le_mono (d.inside_le.trans inf_le_right) ((halfSpace_le_iff hin).1 h)
  have hcl : closure ((minkowski n).diamond (minkowskiChartBox n) (2 / 5, 0) (11 / 20, 0)) ⊆
      minkowskiChartBox n := by
    have hK : IsClosed (Icc (2 / 5 : ℝ) (11 / 20) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 40)) :=
      isClosed_Icc.prod Metric.isClosed_closedBall
    refine (closure_minimal (fun x hx => ?_) hK).trans fun x hx => ?_
    · obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hx
      have e1 := minkowski_le_top_iff.1 ((minkowski n).le_mono le_top h1)
      have e2 := minkowski_le_top_iff.1 ((minkowski n).le_mono le_top h2)
      simp only [sub_zero, zero_sub, norm_neg] at e1 e2
      have := norm_nonneg x.2
      exact ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.2 (by linarith)⟩
    · have := mem_closedBall_zero_iff.1 hx.2
      exact mem_minkowskiChartBox.2 ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, by linarith⟩
  have hnull : ∀ x : minkowskiPosHalfSpace n,
      (halfSpace n).le (preimageOpens isOpenEmbedding_val.continuous d.inside) x (pt n (11 / 20) (by norm_num)) →
      (halfSpace n).lt ⊤ x (pt n (11 / 20) (by norm_num)) →
        (halfSpace n).lt (preimageOpens isOpenEmbedding_val.continuous d.inside) x (pt n (11 / 20) (by norm_num)) :=
    fun x hx hxs => (halfSpace_lt_iff hin).2 ((Flat.lt_iff_of_convex hcv).2
      ⟨(minkowski n).le_mem_left ((halfSpace_le_iff hin).1 hx),
        (minkowski n).le_mem_right ((halfSpace_le_iff hin).1 hx), halfSpace_lt_top_iff.1 hxs⟩)
  have hrs : (minkowski n).lt (minkowskiChartBox n) (pt n (1 / 2) (by norm_num) : Minkowski n)
      (pt n (11 / 20) (by norm_num)) := (Flat.lt_iff_of_convex convex_minkowskiChartBox).2
    ⟨hbox _ (by norm_num), hbox _ (by norm_num), hvert _ _ (by norm_num)⟩
  obtain ⟨hG, hT, hC, hP⟩ := halfSpace_hypotheses n
  refine ⟨d, pt n (1 / 2) (by norm_num), pt n (11 / 20) (by norm_num), (2 / 5, 0), ⟨hG, hT, hC, hP⟩, hagree, hfr,
    hnest, hins _ (by norm_num), hrs, hcl, hnull, ?_, ?_, ?_⟩
  · exact image_Jminus_inter_subset_of_pastBoundaryChartData isOpenEmbedding_val hG hT hC hP d hagree hfr hnest
      (hins _ (by norm_num)) hrs hcl hnull
  · refine ⟨(9 / 20, 0), ⟨⟨pt n (9 / 20) (by norm_num), Precausality.mem_Jminus_singleton.2
      ((halfSpace n).le_of_lt (halfSpace_lt_top_iff.2 (hvert _ _ (by norm_num)))), rfl⟩,
      ⟨pt n (9 / 20) (by norm_num), Precausality.mem_Jminus_singleton.2 ((halfSpace n).le_of_lt
        ((halfSpace_lt_iff hin).2 ((Flat.lt_iff_of_convex hcv).2
          ⟨hins _ (by norm_num), hins _ (by norm_num), hvert _ _ (by norm_num)⟩))), rfl⟩⟩,
      Precausality.mem_Jplus_singleton.2 ((minkowski n).le_of_lt
        ((Flat.lt_iff_of_convex convex_minkowskiChartBox).2
          ⟨hbox _ (by norm_num), hbox _ (by norm_num), hvert _ _ (by norm_num)⟩))⟩
  · have hv : ‖(1 / 5 : ℝ) • unitVec n hn‖ = 1 / 5 := by
      rw [norm_smul, norm_unitVec, Real.norm_eq_abs]; norm_num
    refine ⟨⟨(1 / 4, (1 / 5 : ℝ) • unitVec n hn), show (0 : ℝ) < 1 / 4 by norm_num⟩,
      Precausality.mem_Jminus_singleton.2 ((halfSpace n).le_of_lt (halfSpace_lt_top_iff.2
        (minkowski_lt_top_iff.2 ?_))), fun h => ?_⟩
    · change ‖(0 : EuclideanSpace ℝ (Fin n)) - (1 / 5 : ℝ) • unitVec n hn‖ < 1 / 2 - 1 / 4
      rw [zero_sub, norm_neg, hv]; norm_num
    · have h2 : ‖(1 / 5 : ℝ) • unitVec n hn‖ < 1 / 10 := (mem_minkowskiChartBox.1 h).2
      rw [hv] at h2
      norm_num at h2

end ChartReentryMinkowski

end Causal
