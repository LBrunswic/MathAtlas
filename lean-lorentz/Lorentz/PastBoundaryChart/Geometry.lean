import Lorentz.BoundaryGraph
import Lorentz.PastBoundaryChart.ConvexChart
import Lorentz.QuasilinearNesting

/-!
# The past boundary chart: vertical lines, the chart diamond, (4.1), and the agreement of the chronologies

Programme target T-loc-c0-past-boundary-chart (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`.

`h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p`, `σ` the time orientation of the domain `Ũ` by `∂/∂x₀`. The causality of `Ũ` is read on `M` by `TimeOrientation.ambientCausality`.

* `aboveGraph`: `Ũ_> = {x₀ > f(x)}`, in `ι(M)` ((2.2)). `notMem_frontier`: its frontier in `Ũ` misses `ι(M)` ((2.3)).
* `exists_vertical`: the vertical lines are timelike curves. **`lt_aboveGraph`**: `Ũ_>` is future closed in `Ũ` ((2.4)).
* **`isCompact_closure_diamond`**: the diamond between `p` and `(s, 0)` has a compact closure in `Ũ` (`:1077`).
* **`exists_avoiding`**: (4.1), and the vertical line off a compact set (`:1062–1072`, `:1137–1143`).
* **`lt_iff`**: `≪` of `M` and `≪` of the chart agree on the open sets of `Ũ_>` (`:348–349`).

## SCOPE (disclosed)

* (4.1) is printed for the slab `]19/20 ε₀, ε₀[` with the metric `g̃_n`; it is used for the end of one line, and proved for it, with the cone `C⁺_{5/6}` and a base in the ball of radius `(297/1000) ε₀`.
* The diamond of `:1077` is that of `J` for `g̃_w`; here that of `I` for `g̃`, which the field of the data asks.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN} {d : ℕ} {S : Set N} {δ ε₀ ε₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {ψ : OpenPartialHomeomorph M (CoordSpace d)} {p : M} {σ : TimeOrientation (gM.restrict (chartDomain ψ))}

private theorem inf_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-! ### The causality of the chart, read on `M` -/

/-- `≪` of the chart on an open set `U` of its domain, for the causality carried to `M`. -/
theorem ambient_lt_iff {U : Opens M} (hU : U ≤ chartDomain ψ) {a b : M} : σ.ambientCausality.lt U a b ↔
    ∃ (ha : a ∈ chartDomain ψ) (hb : b ∈ chartDomain ψ), σ.causality.lt (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ chartDomain ψ))) U) ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · intro h
    have ha := hU (σ.ambientCausality.lt_mem_left h)
    have hb := hU (σ.ambientCausality.lt_mem_right h)
    exact ⟨ha, hb, (σ.ambientCausality_lt_iff hU ⟨a, ha⟩ ⟨b, hb⟩).1 h⟩
  · rintro ⟨ha, hb, h⟩
    exact (σ.ambientCausality_lt_iff hU ⟨a, ha⟩ ⟨b, hb⟩).2 h

/-- A timelike curve of the chart is a chronal curve of `M` in its domain. -/
theorem chronalCurveOn_ambient {c : ℝ → chartDomain ψ} (hc : σ.IsPiecewiseTimelike ∞ (Icc 0 1) c) : σ.ambientCausality.ChronalCurveOn (chartDomain ψ) (fun t ↦ (c t).1) 0 1 where
  mem t _ := (c t).2
  rel t ht O hO htO := by
    have h1 := hc.chronalCurveOn inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    obtain ⟨a, b, ha, hb, h2⟩ := h1.rel t ht (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ chartDomain ψ))) O) le_top htO
    exact ⟨a, b, ha, hb, fun s hs s' hs' h3 h4 h5 ↦ (ambient_lt_iff hO).2 ⟨(c s).2, (c s').2, h2 s hs s' hs' h3 h4 h5⟩⟩

namespace IsPastBoundaryChart

section Basic

variable (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p)
include h

theorem isNearChart (hδ : δ ≤ coneDelta d) : IsNearChart gM ψ := ⟨h.contMDiffOn, h.contMDiffOn_symm, fun x hx μ ν ↦ (h.near x hx μ ν).trans_le hδ⟩

theorem flowPoint_mem {s : ℝ} {y : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ioo (-ε₀) ε₀) (hy : y ∈ spaceCube d ε₁) : (flowPoint s y : CoordSpace d) ∈ ψ.target :=
  (h.mem_target _).2 ⟨hs, by rwa [spacePart_flowPoint]⟩

/-- **The region over the graph**, `Ũ_> = {x₀ > f(x)}`, an open set of `M`. -/
def aboveGraph : Opens M := ⟨{q | q ∈ ψ.source ∧ f (spacePart d (ψ q)) < ψ q 0}, by
  obtain ⟨K, hK⟩ := h.lipschitz
  have h1 : ContinuousOn (fun q ↦ ψ q 0 - f (spacePart d (ψ q))) ψ.source :=
    ((by fun_prop : Continuous fun x : CoordSpace d ↦ x 0).comp_continuousOn ψ.continuousOn).sub
      (hK.continuousOn.comp ((spacePart d).continuous.comp_continuousOn ψ.continuousOn) fun q hq ↦ ((h.mem_target _).1 (ψ.map_source hq)).2)
  have h2 := h1.isOpen_inter_preimage ψ.open_source isOpen_Ioi (t := Ioi 0)
  convert h2 using 1
  ext q; exact and_congr_right fun _ ↦ sub_pos.symm⟩

theorem mem_aboveGraph {q : M} : q ∈ h.aboveGraph ↔ q ∈ ψ.source ∧ f (spacePart d (ψ q)) < ψ q 0 := Iff.rfl

theorem aboveGraph_le : h.aboveGraph ≤ chartDomain ψ := fun _ hq ↦ hq.1

/-- `Ũ_>` is in `ι(M)`: (2.2). -/
theorem aboveGraph_subset_range : (h.aboveGraph : Set M) ⊆ range ι := fun q hq ↦ by
  obtain ⟨n, -, hn⟩ := h.above _ (ψ.map_source hq.1) hq.2
  exact ⟨n, hn.trans (ψ.left_inv hq.1)⟩

theorem p_notMem (X : τ.IsExtensionOfClass gM l k ι) : p ∉ range ι := by
  have h1 := h.graph (ψ p) (ψ.map_source h.mem_source) (by rw [h.apply_eq_zero, map_zero, h.zero]; rfl)
  rw [ψ.left_inv h.mem_source] at h1
  exact (X.isOpenEmbedding.isOpen_range.frontier_eq ▸ h1.1).2

/-- The graph is not in `ι(M)`: (2.3). -/
theorem graph_notMem_range (X : τ.IsExtensionOfClass gM l k ι) {q : M} (hq : q ∈ ψ.source) (hqf : ψ q 0 = f (spacePart d (ψ q))) : q ∉ range ι := by
  have h1 := h.graph (ψ q) (ψ.map_source hq) hqf
  rw [ψ.left_inv hq] at h1
  exact (X.isOpenEmbedding.isOpen_range.frontier_eq ▸ h1.1).2

/-- **The frontier of `Ũ_>` in the chart misses `ι(M)`**: it is the graph. -/
theorem notMem_frontier (X : τ.IsExtensionOfClass gM l k ι) (n : N) (hn : ι n ∈ ψ.source) : ι n ∉ frontier (h.aboveGraph : Set M) := fun hfr ↦ by
  rw [h.aboveGraph.isOpen.frontier_eq] at hfr
  obtain ⟨K, hK⟩ := h.lipschitz
  have h1 : ContinuousOn (fun q ↦ ψ q 0 - f (spacePart d (ψ q))) ψ.source :=
    ((by fun_prop : Continuous fun x : CoordSpace d ↦ x 0).comp_continuousOn ψ.continuousOn).sub
      (hK.continuousOn.comp ((spacePart d).continuous.comp_continuousOn ψ.continuousOn) fun q hq ↦ ((h.mem_target _).1 (ψ.map_source hq)).2)
  have h2 : 0 ≤ ψ (ι n) 0 - f (spacePart d (ψ (ι n))) := by
    have h3 : ContinuousWithinAt (fun q ↦ ψ q 0 - f (spacePart d (ψ q))) (h.aboveGraph : Set M) (ι n) := (h1 _ hn).mono h.aboveGraph_le
    exact closure_minimal (s := Ioi (0 : ℝ)) (t := Ici 0) Ioi_subset_Ici_self isClosed_Ici (h3.mem_closure hfr.1 fun q hq ↦ sub_pos.2 hq.2)
  have h4 : ψ (ι n) 0 ≤ f (spacePart d (ψ (ι n))) := not_lt.1 fun h5 ↦ hfr.2 ⟨hn, h5⟩
  exact h.graph_notMem_range X hn (le_antisymm h4 (sub_nonneg.1 h2)) (mem_range_self n)

end Basic

section Causality

variable (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p) (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ)
include h hδ hσ

/-- **The vertical line over `y`**, from the height `a` to the height `b`, as a timelike curve of the chart. -/
theorem exists_vertical {a b : ℝ} (ha : a ∈ Ioo (-ε₀) ε₀) (hb : b ∈ Ioo (-ε₀) ε₀) (hab : a < b) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ spaceCube d ε₁) :
    ∃ c : ℝ → chartDomain ψ, σ.IsPiecewiseTimelike ∞ (Icc 0 1) c ∧ ∀ t ∈ Icc (0 : ℝ) 1, (c t).1 = ψ.symm (flowPoint (a + t * (b - a)) y) ∧ ψ (c t) = flowPoint (a + t * (b - a)) y := by
  have e : ∀ t : ℝ, (flowPoint a y : CoordSpace d) + t • (flowPoint b y - flowPoint a y) = flowPoint (a + t * (b - a)) y := fun t ↦ by
    ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
  obtain ⟨c, hc, h1⟩ := (h.isNearChart hδ).exists_segment hσ (x := flowPoint a y) (y := flowPoint b y) (mem_conePlus_56_of_le (by change 0 < b - a; linarith) (by
      rw [map_sub, spacePart_flowPoint, spacePart_flowPoint, sub_self, norm_zero]; change 0 ≤ 33 / 50 * (b - a); linarith)) fun t ht ↦ by
    rw [e]; exact h.flowPoint_mem ⟨by nlinarith [ha.1, ht.1], by nlinarith [hb.2, ht.2]⟩ hy
  exact ⟨c, hc, fun t ht ↦ by rw [← e]; exact h1 t ht⟩

/-- **(2.4) for the past boundary, for the chronology of the chart**: `Ũ_>` is future closed in `Ũ`, and the relation is one of `Ũ_>`. -/
theorem lt_aboveGraph [IsManifold 𝓘(ℝ, E') ∞ M] {x y : M} (hx : x ∈ h.aboveGraph) (hxy : σ.ambientCausality.lt (chartDomain ψ) x y) : σ.ambientCausality.lt h.aboveGraph x y := by
  have hN := h.isNearChart hδ
  obtain ⟨hx', hy', h1⟩ := (ambient_lt_iff le_rfl).1 hxy
  obtain ⟨c, hc, -, hc0, hc1⟩ := (TimeOrientation.causality_lt_iff_exists_curveOn_Icc (n := ∞) inf_ne_zero zero_lt_one).1 h1
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hall : ∀ t ∈ Icc (0 : ℝ) 1, (c t).1 ∈ h.aboveGraph := fun t ht ↦ by
    rcases ht.1.eq_or_lt with h2 | h2
    · rw [← h2, hc0]; exact hx
    · -- the part of the curve before `t`, over `[0, 1]`
      have h3 := (hc.mono (Icc_subset_Icc_right ht.2) ordConnected_Icc).comp_affine inf_ne_zero h2 0
      have e : (fun u : ℝ ↦ t * u + 0) ⁻¹' Icc 0 t = Icc 0 1 := by
        ext u; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> nlinarith
      rw [e] at h3
      have h4 : gM.IsPiecewiseTimelikeCurve ∞ (Icc 0 1) fun u ↦ (c (t * u + 0)).1 :=
        ((Metric.isPiecewiseTimelikeCurve_iff σ inf_ne_zero).2 ⟨⟨0, i0, 1, i1, zero_ne_one⟩, .inl h3⟩).opens_val
      have h5 := (h.stays_above _ h4 fun u _ ↦ (c (t * u + 0)).2).1
      simp only [mul_zero, mul_one, add_zero] at h5
      exact ⟨(c t).2, h5 (hN.coord_lt hσ (hc.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) i0 ht h2)) (by rw [hc0]; exact hx.2)⟩
  refine (ambient_lt_iff h.aboveGraph_le).2 ⟨hx', hy', ?_⟩
  rw [← hc0, ← hc1]
  exact hc.lt_of_lt inf_ne_zero (W := Causal.preimageOpens (continuous_subtype_val (p := (· ∈ chartDomain ψ))) h.aboveGraph) hall i0 i1 zero_lt_one

/-- **The chart diamond at `p` has a compact closure in `Ũ`** (2312.07443, `:1077`): the chronological one, between `p` and the point `(s, 0)`, for `(8/5) s` less than `ε₀` and `ε₁`. -/
theorem isCompact_closure_diamond [T2Space M] {s : ℝ} (hs : 0 < s) (hs₀ : 8 / 5 * s < ε₀) (hs₁ : 8 / 5 * s < ε₁) :
    IsCompact (closure (σ.ambientCausality.Iplus (chartDomain ψ) {p} ∩ σ.ambientCausality.Iminus (chartDomain ψ) {ψ.symm (flowPoint s (0 : EuclideanSpace ℝ (Fin d)))})) ∧
      closure (σ.ambientCausality.Iplus (chartDomain ψ) {p} ∩ σ.ambientCausality.Iminus (chartDomain ψ) {ψ.symm (flowPoint s (0 : EuclideanSpace ℝ (Fin d)))}) ⊆ chartDomain ψ := by
  have hN := h.isNearChart hδ
  have hball : _root_.Metric.closedBall (0 : CoordSpace d) (8 / 5 * s) ⊆ ψ.target := fun y hy ↦ by
    rw [mem_closedBall_zero_iff] at hy
    have h1 : ∀ i, |y i| ≤ 8 / 5 * s := fun i ↦ (by simpa using PiLp.norm_apply_le y i : |y i| ≤ ‖y‖).trans hy
    exact (h.mem_target y).2 ⟨abs_lt.1 ((h1 0).trans_lt hs₀), fun i ↦ abs_lt.1 ((h1 i.succ).trans_lt hs₁)⟩
  have hK : IsCompact (ψ.symm '' _root_.Metric.closedBall (0 : CoordSpace d) (8 / 5 * s)) := (isCompact_closedBall _ _).image_of_continuousOn (ψ.symm.continuousOn.mono hball)
  have hsub : σ.ambientCausality.Iplus (chartDomain ψ) {p} ∩ σ.ambientCausality.Iminus (chartDomain ψ) {ψ.symm (flowPoint s (0 : EuclideanSpace ℝ (Fin d)))} ⊆ ψ.symm '' _root_.Metric.closedBall (0 : CoordSpace d) (8 / 5 * s) := by
    rintro q ⟨h1, h2⟩
    obtain ⟨hp', hq, h3⟩ := (ambient_lt_iff le_rfl).1 (Causal.Precausality.mem_Iplus_singleton.1 h1)
    obtain ⟨hq', hs', h4⟩ := (ambient_lt_iff le_rfl).1 (Causal.Precausality.mem_Iminus_singleton.1 h2)
    have h5 := (mem_conePlus (by norm_num)).1 (hN.sub_mem_conePlus_of_lt hσ h3)
    have h6 := hN.coord_lt hσ h4
    have hst : (flowPoint s (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) ∈ ψ.target := h.flowPoint_mem ⟨by linarith [h.pos₀], by linarith⟩ fun i ↦ by simpa using h.pos₁
    rw [show ψ (⟨ψ.symm (flowPoint s (0 : EuclideanSpace ℝ (Fin d))), hs'⟩ : chartDomain ψ) = flowPoint s (0 : EuclideanSpace ℝ (Fin d)) from ψ.right_inv hst] at h6
    simp only [h.apply_eq_zero, sub_zero] at h5
    have h6 : ψ q 0 < s := h6
    refine ⟨ψ q, ?_, ψ.left_inv hq⟩
    rw [mem_closedBall_zero_iff]; linarith
  have hcl := closure_minimal hsub hK.isClosed
  refine ⟨hK.of_isClosed_subset isClosed_closure hcl, hcl.trans ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ψ.map_target (hball hy)

/-- **(4.1), and the vertical line that avoids a compact set** (`:1062–1072`, `:1137–1143`): if the base is in the ball of radius `(297/1000) ε₀`, for every compact `K ⊆ Ũ` there is a vertical line which
starts on the graph, is then over the graph and off `K`, and ends in the future of `(ε₀/2, 0)`. -/
theorem exists_avoiding (hd : 0 < d) (X : τ.IsExtensionOfClass gM l k ι) (hr : ∀ y ∈ spaceCube d ε₁, ‖y‖ ≤ 297 / 1000 * ε₀) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ ψ.source) :
    ∃ c : ℝ → chartDomain ψ, σ.IsPiecewiseTimelike ∞ (Icc 0 1) c ∧ (c 0).1 ∉ range ι ∧ (∀ t ∈ Ioc (0 : ℝ) 1, (c t).1 ∈ h.aboveGraph ∧ (c t).1 ∉ K) ∧
      σ.ambientCausality.lt (chartDomain ψ) (ψ.symm (flowPoint (ε₀ / 2) (0 : EuclideanSpace ℝ (Fin d)))) (c 1) := by
  have hN := h.isNearChart hδ
  have hε₀ := h.pos₀
  have hε₁ := h.pos₁
  -- a point `y₀` of the base off the projection of `K`
  obtain ⟨y₀, hy₀, hy₀K⟩ : ∃ y₀ ∈ spaceCube d ε₁, ∀ q ∈ K, spacePart d (ψ q) ≠ y₀ := by
    let i₀ : Fin d := ⟨0, hd⟩
    have hc : ContinuousOn (fun q ↦ spacePart d (ψ q) i₀) K :=
      ((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ y i₀).comp (spacePart d).continuous).comp_continuousOn (ψ.continuousOn.mono hKU)
    obtain ⟨m, hm0, hm1, hm⟩ : ∃ m, 0 ≤ m ∧ m < ε₁ ∧ ∀ q ∈ K, spacePart d (ψ q) i₀ ≤ m := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, le_rfl, hε₁, fun q hq ↦ hq.elim⟩
      · obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne hc
        exact ⟨max 0 (spacePart d (ψ q) i₀), le_max_left _ _, max_lt hε₁ (((h.mem_target _).1 (ψ.map_source (hKU hq))).2 i₀).2, fun q' hq' ↦ (hmax hq').trans (le_max_right _ _)⟩
    refine ⟨EuclideanSpace.single i₀ ((m + ε₁) / 2), fun i ↦ ?_, fun q hq e ↦ ?_⟩
    · by_cases hi : i = i₀
      · subst hi; simp only [PiLp.single_apply, if_true]; exact ⟨by linarith, by linarith⟩
      · simp only [PiLp.single_apply, if_neg hi]; exact ⟨by linarith, hε₁⟩
    · have h1 := hm q hq
      rw [e] at h1; simp at h1; linarith
  have hf := h.mem_Ioo y₀ hy₀
  -- the height of the end
  obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt hf.2 (by linarith : 19 / 20 * ε₀ < ε₀))
  have hb3 := (le_max_left _ _).trans_lt hb1
  have hb4 := (le_max_right _ _).trans_lt hb1
  have hbI : b ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, hb2⟩
  obtain ⟨c, hc, hce⟩ := h.exists_vertical hδ hσ hf hbI hb3 hy₀
  have h0c : (0 : EuclideanSpace ℝ (Fin d)) ∈ spaceCube d ε₁ := fun i ↦ by simpa using hε₁
  refine ⟨c, hc, h.graph_notMem_range X (c 0).2 ?_, fun t ht ↦ ⟨⟨(c t).2, ?_⟩, fun hK' ↦ hy₀K _ hK' ?_⟩, ?_⟩
  · rw [(hce 0 (by simp)).2, spacePart_flowPoint]; simp
  · rw [(hce t (Ioc_subset_Icc_self ht)).2, spacePart_flowPoint]
    change f y₀ < f y₀ + t * (b - f y₀); nlinarith [ht.1]
  · rw [(hce t (Ioc_subset_Icc_self ht)).2, spacePart_flowPoint]
  · -- (4.1)
    have hx : (flowPoint (ε₀ / 2) (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) ∈ ψ.target := h.flowPoint_mem ⟨by linarith, by linarith⟩ h0c
    have hy : (flowPoint b y₀ : CoordSpace d) ∈ ψ.target := h.flowPoint_mem hbI hy₀
    have e1 : c 1 = ⟨ψ.symm (flowPoint b y₀), ψ.map_target hy⟩ := Subtype.ext (by rw [(hce 1 (by simp)).1]; simp)
    have hsegc : ∀ t ∈ Icc (0 : ℝ) 1, (flowPoint (ε₀ / 2) (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) + t • (flowPoint b y₀ - flowPoint (ε₀ / 2) (0 : EuclideanSpace ℝ (Fin d))) ∈ ψ.target := fun t ht ↦ by
      rw [h.mem_target] at hx hy ⊢
      refine ⟨?_, ?_⟩
      · exact (convex_Ioo (-ε₀) ε₀).add_smul_sub_mem hx.1 hy.1 ht
      · rw [map_add, map_smul, map_sub]; exact (convex_spaceCube d ε₁).add_smul_sub_mem hx.2 hy.2 ht
    obtain ⟨c', hc', hce'⟩ := hN.exists_segment hσ (mem_conePlus_56_of_le (by change 0 < b - ε₀ / 2; linarith) (by
      rw [map_sub, spacePart_flowPoint, spacePart_flowPoint, sub_zero]; change ‖y₀‖ ≤ 33 / 50 * (b - ε₀ / 2); linarith [hr y₀ hy₀])) hsegc
    have h1 := hc'.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1) zero_lt_one
    refine (ambient_lt_iff le_rfl).2 ⟨ψ.map_target hx, (c 1).2, ?_⟩
    have e2 : c' 0 = ⟨ψ.symm (flowPoint (ε₀ / 2) (0 : EuclideanSpace ℝ (Fin d))), ψ.map_target hx⟩ := Subtype.ext (by rw [(hce' 0 (by simp)).1]; simp)
    have e3 : c' 1 = c 1 := Subtype.ext (by rw [(hce' 1 (by simp)).1, e1]; simp)
    rw [e2, e3] at h1
    exact σ.causality.lt_mono (fun q _ ↦ q.2) h1

omit hδ in
/-- **The time orientations agree over the graph** (`:348–349`). -/
theorem mem_agreeSet (X : τ.IsExtensionOfClass gM l k ι) {n : N} (hn : ι n ∈ h.aboveGraph) : n ∈ TimeOrientation.agreeSet ι τ σ := by
  have h1 := h.orientation n hn.1 hn.2
  have h2 := hσ ⟨ι n, hn.1⟩
  refine ⟨hn.1, ?_⟩
  exact (gM.restrict (chartDomain ψ)).val_neg_of_val_neg (x := ⟨ι n, hn.1⟩) (t := (chartVector (E := E') ψ (ψ (ι n)) (stdVec 0) : E')) (t' := σ.field ⟨ι n, hn.1⟩)
    (v := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι n (τ.field n) : E')) h2.1 (σ.timelike _) (by rw [(gM.restrict (chartDomain ψ)).symm]; exact h2.2)
    (X.isIsometricMap.isCausalVector_iff.2 (τ.isFutureTimelike_field n).isFutureCausal.1) h1

omit hδ in
/-- **The chronologies of `M` and of the chart agree over the graph**, on every open set. -/
theorem lt_iff (X : τ.IsExtensionOfClass gM l k ι) {U : Opens M} (hU : U ≤ h.aboveGraph) (x y : N) :
    τ.causality.lt (Causal.preimageOpens X.isEmbedding.continuous U) x y ↔ σ.ambientCausality.lt U (ι x) (ι y) := by
  haveI := X.setting_source.finiteDimensional
  haveI := X.setting.finiteDimensional
  let A : Opens N := Causal.preimageOpens X.isEmbedding.continuous h.aboveGraph
  have hAU : ∀ n ∈ A, ι n ∈ chartDomain ψ := fun n hn ↦ hn.1
  have hκ := X.isIsometricMap.opensMap hAU
  have ho : (τ.restrict A).PreservesTimeOrientation σ (opensMap ι hAU) := fun n ↦ by
    have hd := (mfderiv_opens_val_comp (hκ.contMDiff.mdifferentiable one_ne_zero n) (τ.field n.1)).symm.trans
      (mfderiv_comp_opens_val (X.isIsometricMap.contMDiff.mdifferentiable one_ne_zero n.1) (τ.field n.1))
    have h1 : (gM.restrict (chartDomain ψ)).form ⟨ι n, hAU n n.2⟩ (σ.field ⟨ι n, hAU n n.2⟩) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι n.1 (τ.field n.1) : E') < 0 := (h.mem_agreeSet hσ X n.2).2
    rw [← hd] at h1
    exact h1
  have hinj : Injective (opensMap ι hAU) := fun a b hab ↦ Subtype.ext (X.isEmbedding.injective (congrArg Subtype.val hab))
  have hUA : Causal.preimageOpens X.isEmbedding.continuous U ≤ A := fun n hn ↦ hU hn
  have himg : ((Causal.preimageOpens (continuous_subtype_val (p := (· ∈ chartDomain ψ))) U : Opens (chartDomain ψ)) : Set (chartDomain ψ)) =
      opensMap ι hAU '' (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ A))) (Causal.preimageOpens X.isEmbedding.continuous U) : Opens A) := by
    ext q
    constructor
    · intro hq
      obtain ⟨n, hn⟩ := h.aboveGraph_subset_range (hU hq)
      have hnU : ι n ∈ U := by rw [hn]; exact hq
      exact ⟨⟨n, hU hnU⟩, hnU, Subtype.ext hn⟩
    · rintro ⟨n, hn, rfl⟩; exact hn
  have key : ∀ (hx : x ∈ A) (hy : y ∈ A), τ.causality.lt (Causal.preimageOpens X.isEmbedding.continuous U) x y ↔ σ.ambientCausality.lt U (ι x) (ι y) := fun hx hy ↦
    (τ.precausality_lt_iff_restrict A hUA ⟨x, hx⟩ ⟨y, hy⟩).trans ((hκ.rel_iff X.finrank_eq ho hinj himg).2.trans
      (σ.ambientCausality_lt_iff (hU.trans h.aboveGraph_le) ⟨ι x, hx.1⟩ ⟨ι y, hy.1⟩).symm)
  exact ⟨fun h1 ↦ (key (hUA (τ.causality.lt_mem_left h1)) (hUA (τ.causality.lt_mem_right h1))).1 h1,
    fun h1 ↦ (key (hU (σ.ambientCausality.lt_mem_left h1)) (hU (σ.ambientCausality.lt_mem_right h1))).2 h1⟩

end Causality

end IsPastBoundaryChart

end Lorentz
