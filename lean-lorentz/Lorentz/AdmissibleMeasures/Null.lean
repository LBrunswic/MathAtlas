import Lorentz.C0ConeSandwich
import Lorentz.SpacelikeDiameter
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# The frontier of an open past set is a null set

Programme target T-loc-smooth-admissible-measures (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/orig/ETT.tex`, `prop:mesure_dieckmann_Lorentz`, `:1054–1061`, and
`defi:mesure_dieckmann`, `:1032–1041`. **No label is marked.**

* **`measure_eq_zero_of_ball_disjoint`**: a measurable set of `ℝ^n` is null if at each of its points a ball of a fixed cone is disjoint from it at every small scale: no point is a point of density one.
* **`volume_frontier_past_future`**: in a near-Minkowskian chart the frontier of an open past set, and of an open future set, has Lebesgue measure zero.
* **`exists_measure_frontier_null`**: one finite regular Borel measure on the manifold, positive on the non-empty open sets, null on all these frontiers: a finite measure of the class of the sum of the Lebesgue measures of
  countably many charts.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the metric | ⚠ weakened: continuous |
| strongly causal | ⚠ weakened: no causality condition |
| Hausdorff, second countable, of finite dimension | ✓ carried, for `exists_measure_frontier_null` |

## SCOPE (disclosed)

* That the frontier is a Lipschitz hypersurface (Hawking–Ellis, Proposition 6.3.1) is not proved and not used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Lorentz

universe u v

/-! ### A set without points of density one -/

/-- **A measurable set is null if at each of its points a ball of a cone is missing at every small scale**: `F ∩ B(z + t v, t ρ) = ∅` for `t` small. No point of `F` is then a point of density one. -/
theorem measure_eq_zero_of_ball_disjoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    {F : Set V} (hF : MeasurableSet F) {v : V} {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ z ∈ F, ∀ᶠ t in 𝓝[>] (0 : ℝ), Disjoint F (_root_.Metric.closedBall (z + t • v) (t * ρ))) : μ F = 0 := by
  haveI : IsLocallyFiniteMeasure μ := inferInstance
  have h1 := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hF
  refine measure_eq_zero_iff_ae_notMem.2 (h1.mono fun z hz hzF ↦ ?_)
  rw [indicator_of_mem hzF, Pi.one_apply] at hz
  set R := ‖v‖ + ρ with hR
  have hR0 : 0 < R := by positivity
  set c : ℝ≥0∞ := ENNReal.ofReal ((ρ / R) ^ finrank ℝ V) with hc
  have hc0 : c ≠ 0 := by rw [hc, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  -- at the scale `t R` the ratio is at most `1 - c`
  have hscale : Tendsto (fun t : ℝ ↦ t * R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht hR0⟩
    have : Tendsto (fun t : ℝ ↦ t * R) (𝓝 0) (𝓝 (0 * R)) := (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ (F ∩ _root_.Metric.closedBall z (t * R)) / μ (_root_.Metric.closedBall z (t * R)) ≤ 1 - c := by
    filter_upwards [h z hzF, self_mem_nhdsWithin] with t ht ht0
    have ht0 : 0 < t := ht0
    have htR : 0 < t * R := mul_pos ht0 hR0
    set B := _root_.Metric.closedBall z (t * R) with hB
    set B' := _root_.Metric.closedBall (z + t • v) (t * ρ) with hB'
    have hsub : B' ⊆ B := _root_.Metric.closedBall_subset_closedBall' (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, hR]; linarith)
    have hBfin : μ B ≠ ⊤ := measure_closedBall_lt_top.ne
    have hB0 : μ B ≠ 0 := (_root_.Metric.measure_closedBall_pos μ z htR).ne'
    have hB'm : μ B' = c * μ B := by
      rw [hB, hB', Measure.addHaar_closedBall μ _ (by positivity : 0 ≤ t * ρ), Measure.addHaar_closedBall μ _ htR.le, ← mul_assoc, hc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      congr 3; field_simp
    have hadd : μ (F ∩ B) + μ B' ≤ μ B := by
      rw [← measure_union (ht.mono_left inter_subset_left) _root_.Metric.isClosed_closedBall.measurableSet]
      exact measure_mono (union_subset inter_subset_right hsub)
    have h3 : μ (F ∩ B) ≤ (1 - c) * μ B := by
      rw [ENNReal.sub_mul fun _ _ ↦ hBfin, one_mul, ← hB'm]
      exact ENNReal.le_sub_of_add_le_right (measure_closedBall_lt_top.ne) hadd
    exact ENNReal.div_le_of_le_mul h3
  have h3 : (1 : ℝ≥0∞) ≤ 1 - c := le_of_tendsto (hz.comp hscale) h2
  exact absurd h3 (not_le.2 (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc0))

/-! ### Past sets in a near-Minkowskian chart -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {τ : TimeOrientation g} {d : ℕ} {n : ℕ∞ω} {ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)}

omit [IsManifold 𝓘(ℝ, E) 1 M] [ChartedSpace E M] [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- **The frontier of an open set is null in a chart**, if `P` contains, with a point `z` of its closure, the points of the chart in a cone at `z`: the backward cone for `s = 1`, the forward one for `s = -1`. -/
theorem volume_frontier_of_cone {s : ℝ} (hs : |s| = 1) {P : Set M} (hP : IsOpen P)
    (hcone : ∀ x ∈ φ.target, ∀ z ∈ φ.target, s • (z - x) ∈ conePlus d (5 / 6) → φ.symm z ∈ closure P → φ.symm x ∈ P) : volume (φ.target ∩ φ.symm ⁻¹' frontier P) = 0 := by
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  have hm : MeasurableSet (φ.target ∩ φ.symm ⁻¹' frontier P) := by
    obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 φ.continuousOn_symm (frontier P) isClosed_frontier
    rw [inter_comm, hu']
    exact hu.measurableSet.inter φ.open_target.measurableSet
  refine measure_eq_zero_of_ball_disjoint volume hm (v := (-s) • stdVec 0) (ρ := 1 / 20) (by norm_num) fun z hz ↦ ?_
  have hv : ‖(-s) • (stdVec 0 : CoordSpace d)‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_neg, hs]; simp
  -- the balls are in the chart
  have hbox : ∀ᶠ t in 𝓝[>] (0 : ℝ), _root_.Metric.closedBall (z + t • ((-s) • stdVec 0 : CoordSpace d)) (t * (1 / 20)) ⊆ φ.target := by
    obtain ⟨r, hr, hr'⟩ := _root_.Metric.isOpen_iff.1 φ.open_target z hz.1
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r / 2 by linarith)] with t ht x hx
    refine hr' (_root_.Metric.mem_ball.2 ?_)
    have h1 := dist_triangle x (z + t • ((-s) • stdVec 0 : CoordSpace d)) z
    have h2 : dist (z + t • ((-s) • stdVec 0 : CoordSpace d)) z = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, Real.norm_of_nonneg ht.1.le, mul_one]
    have h3 := _root_.Metric.mem_closedBall.1 hx
    linarith [ht.1, ht.2]
  filter_upwards [hbox, self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  refine disjoint_left.2 fun x hx hxb ↦ ?_
  have hxP := hcone x (ht hxb) z hz.1 (by
    rw [mem_conePlus (by norm_num)]
    set b := x - (z + t • ((-s) • stdVec 0 : CoordSpace d)) with hb
    have hbn : ‖b‖ ≤ t * (1 / 20) := by rw [hb, ← dist_eq_norm]; exact hxb
    have e : s • (z - x) = t • (stdVec 0 : CoordSpace d) - s • b := by
      have e0 : z - x = (t * s) • (stdVec 0 : CoordSpace d) - b := by rw [hb, smul_smul, mul_neg, neg_smul]; abel
      rw [e0, smul_sub, smul_smul, show s * (t * s) = t * (s * s) by ring, hss, mul_one]
    have hsb : ‖s • b‖ ≤ t * (1 / 20) := by rw [norm_smul, Real.norm_eq_abs, hs, one_mul]; exact hbn
    have e1 : ‖s • (z - x)‖ ≤ t + t * (1 / 20) := by
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ hsb)
      rw [norm_smul, Real.norm_of_nonneg ht0.le]; simp
    have e2 : (s • (z - x)) 0 = t - (s • b) 0 := by rw [e]; simp
    have e3 := (abs_le.1 ((PiLp.norm_apply_le (s • b) 0).trans hsb)).2
    rw [e2]; linarith) hz.2.1
  have := hx.2.2
  rw [hP.interior_eq] at this
  exact this hxP

/-- **The frontier of an open past set, and of an open future set, is null in a near-Minkowskian chart.** The metric is only continuous. At a point `z` of the frontier of the past set `P` the points `x` of the chart with
`z - x` in the cone `C⁺_{5/6}` are `≪ z`, so in `P`, which is disjoint from its frontier. -/
theorem volume_frontier_past_future (hn : n ≠ 0) (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) (hτ : τ.IsFutureChart φ) {P : Set M} (hP : IsOpen P) :
    ((∀ x y, τ.causality.lt ⊤ x y → y ∈ P → x ∈ P) → volume (φ.target ∩ φ.symm ⁻¹' frontier P) = 0) ∧
      ((∀ x y, τ.causality.lt ⊤ x y → x ∈ P → y ∈ P) → volume (φ.target ∩ φ.symm ⁻¹' frontier P) = 0) := by
  have hlt : ∀ x ∈ φ.target, ∀ z ∈ φ.target, z - x ∈ conePlus d (5 / 6) → τ.causality.lt ⊤ (φ.symm x) (φ.symm z) := fun x hx z hz hc ↦ by
    have h1 : τ.causality.lt (chartDomain φ) (φ.symm x) (φ.symm z) :=
      Relation.TransGen.single ⟨_, TimeOrientation.isArc_segment (P := fun v ↦ τ.IsFutureTimelike v) hn h (h.mem_target.1 hx) (h.mem_target.1 hz) fun y hy ↦
        TimeOrientation.isFutureTimelike_of_mem_conePlus h hτ hy hc⟩
    exact τ.causality.lt_mono le_top h1
  refine ⟨fun hpast ↦ volume_frontier_of_cone (s := 1) (by simp) hP fun x hx z hz hc hzP ↦ ?_, fun hfut ↦ volume_frontier_of_cone (s := -1) (by simp) hP fun x hx z hz hc hzP ↦ ?_⟩
  · rw [one_smul] at hc
    obtain ⟨y, hxy, hyP⟩ := mem_closure_iff_nhds.1 hzP _ ((τ.causality.isOpen_lt_right ⊤ _).mem_nhds (hlt x hx z hz hc))
    exact hpast _ _ hxy hyP
  · rw [neg_one_smul, neg_sub] at hc
    obtain ⟨y, hyx, hyP⟩ := mem_closure_iff_nhds.1 hzP _ ((τ.causality.isOpen_lt_left ⊤ _).mem_nhds (hlt z hz x hx hc))
    exact hfut _ _ hyx hyP

/-- Around every point there is a chart in which the frontiers of the open past sets and of the open future sets are null, for a continuous metric. -/
theorem exists_chart_volume_frontier [FiniteDimensional ℝ E] (τ : TimeOrientation g) {d : ℕ} (hd : finrank ℝ E = d + 1) (p : M) : ∃ φ : OpenPartialHomeomorph M (CoordSpace d), p ∈ φ.source ∧
    ∀ P : Set M, IsOpen P → ((∀ x y, τ.causality.lt ⊤ x y → y ∈ P → x ∈ P) ∨ ∀ x y, τ.causality.lt ⊤ x y → x ∈ P → y ∈ P) → volume (φ.target ∩ φ.symm ⁻¹' frontier P) = 0 := by
  obtain ⟨k, hk, h1⟩ := g.exists_nearMinkowskiChart hd one_ne_zero p (τ.timelike p)
  obtain ⟨ε, φ, h, -, hp, -⟩ := h1 (coneDelta d) (coneDelta_pos d) univ univ_mem
  refine ⟨φ, hp, fun P hP hc ↦ ?_⟩
  rcases τ.isFutureChart_or_reverse one_ne_zero h with hτ | hτ
  · exact hc.elim (volume_frontier_past_future one_ne_zero h hτ hP).1 (volume_frontier_past_future one_ne_zero h hτ hP).2
  · exact hc.elim (fun h' ↦ (volume_frontier_past_future one_ne_zero h hτ hP).2 fun x y hxy ↦ h' y x (TimeOrientation.reverse_lt_iff.1 hxy))
      fun h' ↦ (volume_frontier_past_future one_ne_zero h hτ hP).1 fun x y hxy ↦ h' y x (TimeOrientation.reverse_lt_iff.1 hxy)

/-! ### A measure in the class of the Lebesgue measures of the charts -/

/-- **On a second countable Lorentzian manifold with a continuous metric there is a finite regular Borel measure, positive on the non-empty open sets, for which the frontier of every open past set and of every open
future set is null.** No causality condition. -/
theorem exists_measure_frontier_null [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (τ : TimeOrientation g) :
    ∃ μ : Measure M, μ.Regular ∧ μ univ < ⊤ ∧ (∀ O : Set M, IsOpen O → O.Nonempty → 0 < μ O) ∧
      ∀ P : Set M, IsOpen P → ((∀ x y, τ.causality.lt ⊤ x y → y ∈ P → x ∈ P) ∨ ∀ x y, τ.causality.lt ⊤ x y → x ∈ P → y ∈ P) → μ (frontier P) = 0 := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨p₀⟩⟩
  · exact ⟨0, inferInstance, by simp, fun O _ hO ↦ (hM.false hO.some).elim, fun _ _ _ ↦ by simp⟩
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E = d + 1 := by
    haveI : Nontrivial E := ⟨⟨(τ.field p₀ : E), 0, (τ.timelike p₀).isCausalVector.1⟩⟩
    exact ⟨finrank ℝ E - 1, by have := finrank_pos (R := ℝ) (M := E); omega⟩
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  choose φ hφ hnull using fun p ↦ exists_chart_volume_frontier τ hd p
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.countable_cover_nhds fun p ↦ (φ p).open_source.mem_nhds (hφ p)
  haveI : Countable t := htc.to_subtype
  -- the sum of the Lebesgue measures of the charts
  let ν : t → Measure M := fun p ↦ (volume.restrict (φ p).target).map (φ p).symm
  have hae : ∀ p : t, AEMeasurable (φ p).symm (volume.restrict (φ p).target) := fun p ↦ (φ p).continuousOn_symm.aemeasurable (φ p).open_target.measurableSet
  have hνapp : ∀ (p : t) {S : Set M}, MeasurableSet S → ν p S = volume ((φ p).target ∩ (φ p).symm ⁻¹' S) := fun p S hS ↦ by
    change (volume.restrict (φ p).target).map (φ p).symm S = _
    rw [Measure.map_apply_of_aemeasurable (hae p) hS, Measure.restrict_apply' (φ p).open_target.measurableSet, inter_comm]
  let μ₀ : Measure M := Measure.sum ν
  haveI : ∀ p : t, SFinite (ν p) := fun p ↦ by change SFinite ((volume.restrict (φ p).target).map (φ p).symm); infer_instance
  haveI : SFinite μ₀ := inferInstance
  refine ⟨μ₀.toFinite, inferInstance, measure_lt_top _ _, fun O hO ⟨x, hx⟩ ↦ ?_, fun P hP hc ↦ ?_⟩
  · rw [pos_iff_ne_zero, Ne, toFinite_apply_eq_zero_iff, Measure.sum_apply_eq_zero]
    intro hz
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht ▸ mem_univ x)
    have h1 := hz ⟨p, hp⟩
    rw [hνapp _ hO.measurableSet] at h1
    have h2 : IsOpen ((φ p).target ∩ (φ p).symm ⁻¹' O) := (φ p).isOpen_inter_preimage_symm hO
    exact (h2.measure_pos volume ⟨φ p x, (φ p).map_source hxp, by rw [mem_preimage, (φ p).left_inv hxp]; exact hx⟩).ne' h1
  · rw [toFinite_apply_eq_zero_iff, Measure.sum_apply_eq_zero]
    exact fun p ↦ by rw [hνapp p isClosed_frontier.measurableSet]; exact hnull p P hP hc

end Lorentz
