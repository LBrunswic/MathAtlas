import Lorentz.ChartTwoEnds.Cones

/-!
# Two boundary points in one chart: the set-up of the proof of Theorem 1.6 (Sbierski 2312.07443, § 4.2, Step 1)

Programme target T-loc-c0-chart-two-ends (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, `:1158–1228` of
`references/sbierski/text/sbierski2023c.txt`, read against the PDF (pages 15–16).

* `IsPastBoundaryChart.dataAt`: ETT's past boundary chart data (`Causal.Causality.PastBoundaryChartData`) in one chart, at **any** point of the graph from which `(α, 0)` is seen in the inner cone.
* **`IsPastBoundaryChart.TwoEnds`**: the points `s̃ = (α, 0)`, `t̃ = (-α, 0)`, `q̃ = (f(β e_i), β e_i)`, `r̃ = (β/10, -β e_i)`, the two curves, and their properties (4.5)–(4.8).
* **`IsPastBoundaryChart.exists_twoEnds`**: they exist, if `∂_i f(0) = 0`.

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

/-- `simp` writes `flowPoint s 0` for `flowPoint s (0 : EuclideanSpace ℝ (Fin d))`; this form of `spacePart_flowPoint` still applies. -/
private theorem spacePart_flowPoint' (s : ℝ) (y : Fin d → ℝ) : spacePart d (flowPoint s y) = WithLp.toLp 2 y := by ext i; simp

attribute [local simp] spacePart_flowPoint'

namespace IsPastBoundaryChart

section Geometry

variable (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p) (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ)
include h hδ hσ

/-- **A point strictly in the inner cone of a point of the graph is over the graph** (« from the achronality of graph(f) », `:1224`). -/
theorem mem_aboveGraph_of_cone [IsManifold 𝓘(ℝ, E') ∞ M] {x y : CoordSpace d} (hx : x ∈ ψ.target) (hy : y ∈ ψ.target) (hxf : f (spacePart d x) = x 0)
    (hc : ‖spacePart d y - spacePart d x‖ < 33 / 50 * (y 0 - x 0)) : ψ.symm y ∈ h.aboveGraph := by
  set e := ((y 0 - x 0) - 50 / 33 * ‖spacePart d y - spacePart d x‖) / 2 with he
  have h0 : 0 < e := by rw [he]; linarith
  have h1 : e < y 0 - x 0 := by rw [he]; linarith [norm_nonneg (spacePart d y - spacePart d x)]
  have hx' : (flowPoint (x 0 + e) (spacePart d x) : CoordSpace d) ∈ ψ.target := by
    rw [h.mem_target] at hx hy
    exact h.flowPoint_mem ⟨by linarith [hx.1.1], by linarith [hy.1.2]⟩ hx.2
  have h2 := h.ambient_lt_of_cone hδ hσ hx' hy (by simp; linarith) (by simp; linarith)
  exact σ.ambientCausality.lt_mem_right (h.lt_aboveGraph hδ hσ ⟨ψ.map_target hx', by rw [ψ.right_inv hx']; simp [hxf, h0]⟩ h2)

/-- **The causal diamond of the chart between `(-α, 0)` and `(α, 0)` has a compact closure in the chart** (`:1172`, `:1197`), for `α` small. The causality is the one of `g̃`; the print has the wider `g̃_w`. -/
theorem isCompact_closure_causalDiamond [T2Space M] {α : ℝ} (hα : 0 < α) (hα₀ : 7 / 2 * α < ε₀) (hα₁ : 7 / 2 * α < ε₁) :
    IsCompact (closure (σ.ambientCausality.diamond (chartDomain ψ) (ψ.symm (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)))) (ψ.symm (flowPoint α (0 : EuclideanSpace ℝ (Fin d)))))) ∧
      closure (σ.ambientCausality.diamond (chartDomain ψ) (ψ.symm (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)))) (ψ.symm (flowPoint α (0 : EuclideanSpace ℝ (Fin d))))) ⊆ chartDomain ψ := by
  have hN := h.isNearChart hδ
  have hball : _root_.Metric.closedBall (0 : CoordSpace d) (7 / 2 * α) ⊆ ψ.target := fun y hy ↦ by
    rw [mem_closedBall_zero_iff] at hy
    have h1 : ∀ i, |y i| ≤ 7 / 2 * α := fun i ↦ (by simpa using PiLp.norm_apply_le y i : |y i| ≤ ‖y‖).trans hy
    exact (h.mem_target y).2 ⟨abs_lt.1 ((h1 0).trans_lt hα₀), fun i ↦ abs_lt.1 ((h1 i.succ).trans_lt hα₁)⟩
  have hK : IsCompact (ψ.symm '' _root_.Metric.closedBall (0 : CoordSpace d) (7 / 2 * α)) := (isCompact_closedBall _ _).image_of_continuousOn (ψ.symm.continuousOn.mono hball)
  have h0c : (0 : EuclideanSpace ℝ (Fin d)) ∈ spaceCube d ε₁ := fun i ↦ by simpa using h.pos₁
  have ht : (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) ∈ ψ.target := h.flowPoint_mem ⟨by linarith, by linarith⟩ h0c
  have hs : (flowPoint α (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) ∈ ψ.target := h.flowPoint_mem ⟨by linarith, by linarith⟩ h0c
  have hsub : σ.ambientCausality.diamond (chartDomain ψ) (ψ.symm (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)))) (ψ.symm (flowPoint α (0 : EuclideanSpace ℝ (Fin d)))) ⊆
      ψ.symm '' _root_.Metric.closedBall (0 : CoordSpace d) (7 / 2 * α) := by
    intro q hq
    obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hq
    have hqs : q ∈ ψ.source := σ.ambientCausality.le_mem_right h1
    refine ⟨ψ q, ?_, ψ.left_inv hqs⟩
    have h3 : -α ≤ ψ q 0 ∧ ‖spacePart d (ψ q)‖ ≤ 5 / 4 * (ψ q 0 + α) := by
      rcases hN.eq_or_cone_of_ambient_le hσ le_rfl h1 with h3 | h3
      · rw [← h3, ψ.right_inv ht]; simp
      · rw [ψ.right_inv ht] at h3; simp only [flowPoint_zero, spacePart_flowPoint, sub_zero] at h3
        exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    have h4 : ψ q 0 ≤ α := by
      rcases hN.eq_or_cone_of_ambient_le hσ le_rfl h2 with h3 | h3
      · rw [h3, ψ.right_inv hs]; simp
      · rw [ψ.right_inv hs] at h3; simp only [flowPoint_zero] at h3; linarith [h3.1]
    rw [mem_closedBall_zero_iff]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_eq_spacePart]
    have h5 : ‖spacePart d (ψ q)‖ ≤ 5 / 2 * α := by linarith
    nlinarith [norm_nonneg (spacePart d (ψ q))]
  have hcl := closure_minimal hsub hK.isClosed
  refine ⟨hK.of_isClosed_subset isClosed_closure hcl, hcl.trans ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ψ.map_target (hball hy)

/-- **A curve of the chart that is over the graph after its start, read in `N`**: a future time-like curve; if it starts off `ι(N)`, it has no past end point in `N`. -/
theorem exists_lift_above (X : τ.IsExtensionOfClass gM l k ι) {c : ℝ → chartDomain ψ} (hc : σ.IsPiecewiseTimelike ∞ (Icc 0 1) c) (hr : ∀ t ∈ Ioc (0 : ℝ) 1, (c t).1 ∈ h.aboveGraph) :
    ∃ γ : ℝ → N, τ.IsPiecewiseTimelike ∞ (Ioc 0 1) γ ∧ (∀ t ∈ Ioc (0 : ℝ) 1, ι (γ t) = c t) ∧ ((c 0).1 ∉ range ι → ∀ x, ¬ IsPastEnd (Ioc 0 1) γ x) := by
  haveI := X.setting.smooth
  haveI := X.setting.t2
  haveI := X.setting.finiteDimensional
  haveI := X.setting_source.smooth
  haveI := X.setting_source.finiteDimensional
  have hT : gM.IsPiecewiseTimelikeCurve ∞ (Ioc 0 1) fun t ↦ (c t).1 :=
    ((Metric.isPiecewiseTimelikeCurve_iff σ inf_ne_zero).2 ⟨⟨1 / 2, by norm_num, 1, by norm_num, by norm_num⟩, .inl (hc.mono Ioc_subset_Icc_self ordConnected_Ioc)⟩).opens_val
  obtain ⟨γ, hγ, hγe⟩ := X.isIsometricMap.exists_lift X.finrank_eq X.isEmbedding.injective inf_ne_zero X.contMDiff hT fun t ht ↦ h.aboveGraph_subset_range (hr t ht)
  have hγe : ∀ t ∈ Ioc (0 : ℝ) 1, ι (γ t) = (c t).1 := fun t ht ↦ (hγe ht).symm
  refine ⟨γ, ((Metric.isPiecewiseTimelikeCurve_iff τ inf_ne_zero).1 hγ).2.resolve_right fun h1 ↦ ?_, hγe, fun hno x hx ↦ hno ⟨x, ?_⟩⟩
  · -- the direction
    have i1 : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
    have i2 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
    let A : Opens N := Causal.preimageOpens X.isOpenEmbedding.continuous h.aboveGraph
    have hA : MapsTo γ (Ioc 0 1) A := fun t ht ↦ by change ι (γ t) ∈ h.aboveGraph; rw [hγe t ht]; exact hr t ht
    have h2 := h1.lt_of_lt inf_ne_zero (W := A) hA i1 i2 (by norm_num)
    rw [TimeOrientation.reverse_causality] at h2
    have h3 := (h.lt_iff hσ X le_rfl _ _).1 (h2 : τ.causality.lt A (γ 1) (γ (1 / 2)))
    obtain ⟨ha, hb, h4⟩ := (ambient_lt_iff h.aboveGraph_le).1 h3
    have h5 := (h.isNearChart hδ).coord_lt hσ h4
    have h6 := (h.isNearChart hδ).coord_lt hσ (hc.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1) (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1) (by norm_num))
    simp only [hγe _ i1, hγe _ i2] at h5
    exact lt_asymm h5 h6
  · -- a past end point of `γ` would be sent to `c 0`
    have h1 : Tendsto (fun t ↦ (c t).1) (𝓝[>] 0) (𝓝 (c 0).1) := by
      have h2 := (continuous_subtype_val.comp_continuousOn (hc.continuousOn inf_ne_zero)) 0 (by simp)
      have h3 := h2.mono (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1)
      rwa [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at h3
    have h4 : Tendsto (fun t ↦ (c t).1) (𝓝[>] 0) (𝓝 (ι x)) := by
      intro O hO
      obtain ⟨t, ht, h5⟩ := hx _ (X.isEmbedding.continuous.continuousAt hO)
      change ∀ᶠ s in 𝓝[>] (0 : ℝ), (c s).1 ∈ O
      filter_upwards [Ioc_mem_nhdsGT ht.1] with s hs
      have h6 := h5 s ⟨hs.1, hs.2.trans ht.2⟩ hs.2
      rw [← hγe s ⟨hs.1, hs.2.trans ht.2⟩]; exact h6
    exact tendsto_nhds_unique h4 h1

end Geometry

/-- The end of the curve of `dataAt`: the point `(α, 0)` is in the middle of the segment from `(f y, y)` to it. -/
def farEnd (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) : CoordSpace d := flowPoint (2 * α - f y) (-y)

theorem segment_farEnd (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (flowPoint (f y) y : CoordSpace d) + t • (farEnd f α y - flowPoint (f y) y) = flowPoint (f y + t * (2 * (α - f y))) ((1 - 2 * t) • y) := by
  ext j; refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [farEnd]
  · ring_nf; simp
  · ring

/-- **ETT's past boundary chart data at any point `(f y, y)` of the graph**, in the same chart, with `(α, 0)` as the second vertex `γ̃ s₀`, `s₀ = 1/2`. The hypotheses say that `(α, 0)` is in the inner cone of the point,
that the end of the curve is in the past of `(ε₀/2, 0)`, and that the point is in the future of `(-α, 0)`. -/
def dataAt [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M] (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p) (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ) (hd : 0 < d)
    (X : τ.IsExtensionOfClass gM l k ι) (hr : ∀ y ∈ spaceCube d ε₁, ‖y‖ ≤ 297 / 1000 * ε₀) {α : ℝ} (hα : 0 < α) (hα₀ : 7 / 2 * α < ε₀) (hα₁ : 7 / 2 * α < ε₁)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ spaceCube d ε₁) (hyα : ‖y‖ < 33 / 50 * (α - f y)) (hye : ‖y‖ < 33 / 50 * (ε₀ / 2 - (2 * α - f y))) (hyt : ‖y‖ < 33 / 50 * (α + f y)) :
    σ.ambientCausality.PastBoundaryChartData X.rangeOpens (chartDomain ψ) (ψ.symm (flowPoint (f y) y)) := by
  have hε₀ := h.pos₀
  have hf := h.mem_Ioo y hy
  have hnn := norm_nonneg y
  have h0c : (0 : EuclideanSpace ℝ (Fin d)) ∈ spaceCube d ε₁ := fun i ↦ by simpa using h.pos₁
  have hz : (flowPoint (f y) y : CoordSpace d) ∈ ψ.target := h.flowPoint_mem hf hy
  have hw : farEnd f α y ∈ ψ.target := h.flowPoint_mem ⟨by linarith, by linarith⟩ fun i ↦ ⟨by simpa using (hy i).2, by simpa using neg_lt.1 (hy i).1⟩
  have hs : (flowPoint α (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) ∈ ψ.target := h.flowPoint_mem ⟨by linarith, by linarith⟩ h0c
  have ht : (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) ∈ ψ.target := h.flowPoint_mem ⟨by linarith, by linarith⟩ h0c
  have hm : (flowPoint (ε₀ / 2) (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) ∈ ψ.target := h.flowPoint_mem ⟨by linarith, by linarith⟩ h0c
  have htz : σ.ambientCausality.lt (chartDomain ψ) (ψ.symm (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)))) (ψ.symm (flowPoint (f y) y)) :=
    h.ambient_lt_of_cone hδ hσ ht hz (by simp; linarith) (by simp; linarith)
  have hmid : (flowPoint (f y) y : CoordSpace d) + (1 / 2 : ℝ) • (farEnd f α y - flowPoint (f y) y) = flowPoint α (0 : EuclideanSpace ℝ (Fin d)) := by
    rw [segment_farEnd]; congr 1
    · ring
    · simp
  have hdia : σ.ambientCausality.Iplus (chartDomain ψ) {ψ.symm (flowPoint (f y) y)} ∩
      σ.ambientCausality.Iminus (chartDomain ψ) {ψ.symm ((flowPoint (f y) y : CoordSpace d) + (1 / 2 : ℝ) • (farEnd f α y - flowPoint (f y) y))} ⊆
        σ.ambientCausality.diamond (chartDomain ψ) (ψ.symm (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)))) (ψ.symm (flowPoint α (0 : EuclideanSpace ℝ (Fin d)))) := by
    rw [hmid]
    rintro q ⟨h1, h2⟩
    exact Causal.Causality.mem_diamond.2 ⟨σ.ambientCausality.le_of_lt (σ.ambientCausality.lt_trans htz (Causal.Precausality.mem_Iplus_singleton.1 h1)),
      σ.ambientCausality.le_of_lt (Causal.Precausality.mem_Iminus_singleton.1 h2)⟩
  have hcomp := h.isCompact_closure_causalDiamond hδ hσ hα hα₀ hα₁
  exact
  { mem := ψ.map_target hz
    not_mem := h.graph_notMem_range X (ψ.map_target hz) (by rw [ψ.right_inv hz]; simp)
    inside := h.aboveGraph
    inside_le := fun q hq ↦ ⟨h.aboveGraph_subset_range hq, hq.1⟩
    futureClosed := fun x hx y hy ↦ Causal.Precausality.mem_Iplus_singleton.2 (h.lt_aboveGraph hδ hσ hx (Causal.Precausality.mem_Iplus_singleton.1 hy))
    curve := fun t ↦ ψ.symm ((flowPoint (f y) y : CoordSpace d) + t • (farEnd f α y - flowPoint (f y) y))
    chronalCurveOn := by
      have h1 := h.exists_curve_of_cone hδ hσ hz hw (by simp [farEnd]; linarith) (by
        have e : (-y - y : EuclideanSpace ℝ (Fin d)) = -((2 : ℝ) • y) := by module
        have e' : spacePart d (farEnd f α y) = -y := by simp [farEnd]
        rw [e', spacePart_flowPoint, e, norm_neg, norm_smul]
        simp only [farEnd, flowPoint_zero]
        norm_num; linarith)
      obtain ⟨c, hc, hce⟩ := h1
      exact Causal.CurveOn.congr (chronalCurveOn_ambient hc) fun t ht ↦ (hce t ht).1
    curve_zero := by simp
    curve_mem := fun t ht ↦ by
      refine h.mem_aboveGraph_of_cone hδ hσ hz (h.convex_target.add_smul_sub_mem hz hw (Ioc_subset_Icc_self ht)) (by simp) ?_
      have e : ((1 - 2 * t) • y - y : EuclideanSpace ℝ (Fin d)) = -((2 * t) • y) := by module
      rw [segment_farEnd]
      simp only [spacePart_flowPoint, flowPoint_zero, e, norm_neg, norm_smul]
      rw [Real.norm_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.1]
    s₀ := 1 / 2
    s₀_mem := by norm_num
    isCompact_closure := hcomp.1.of_isClosed_subset isClosed_closure (closure_mono hdia)
    closure_subset := (closure_mono hdia).trans hcomp.2
    avoid := fun K hK hKU ↦ by
      obtain ⟨c, hc, h0, h1, h2⟩ := h.exists_avoiding hδ hσ hd X hr hK hKU
      refine ⟨fun t ↦ (c t).1, chronalCurveOn_ambient hc, h0, h1, σ.ambientCausality.lt_trans ?_ h2⟩
      have e : (flowPoint (f y) y : CoordSpace d) + (1 : ℝ) • (farEnd f α y - flowPoint (f y) y) = farEnd f α y := by simp
      change σ.ambientCausality.lt (chartDomain ψ) (ψ.symm ((flowPoint (f y) y : CoordSpace d) + (1 : ℝ) • (farEnd f α y - flowPoint (f y) y))) _
      rw [e]
      exact h.ambient_lt_of_cone hδ hσ hw hm (by simp [farEnd]; linarith) (by simp [farEnd]; linarith) }

/-- `dataAt`, with its curve in coordinates and the curve of `N` it comes from. -/
theorem exists_dataAt [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M] (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p) (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ) (hd : 0 < d)
    (X : τ.IsExtensionOfClass gM l k ι) (hr : ∀ y ∈ spaceCube d ε₁, ‖y‖ ≤ 297 / 1000 * ε₀) {α : ℝ} (hα : 0 < α) (hα₀ : 7 / 2 * α < ε₀) (hα₁ : 7 / 2 * α < ε₁)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ spaceCube d ε₁) (hyα : ‖y‖ < 33 / 50 * (α - f y)) (hye : ‖y‖ < 33 / 50 * (ε₀ / 2 - (2 * α - f y))) (hyt : ‖y‖ < 33 / 50 * (α + f y))
    {z : M} (hz : ψ.symm (flowPoint (f y) y) = z) :
    ∃ D : σ.ambientCausality.PastBoundaryChartData X.rangeOpens (chartDomain ψ) z, D.inside = h.aboveGraph ∧ D.s₀ = 1 / 2 ∧
      (∀ t, D.curve t = ψ.symm (flowPoint (f y + t * (2 * (α - f y))) ((1 - 2 * t) • y))) ∧
      ∃ γ : ℝ → N, τ.IsPiecewiseTimelike ∞ (Ioc 0 1) γ ∧ (∀ t ∈ Ioc (0 : ℝ) 1, ι (γ t) = D.curve t) ∧ ∀ x, ¬ IsPastEnd (Ioc 0 1) γ x := by
  subst hz
  have hf := h.mem_Ioo y hy
  have hnn := norm_nonneg y
  let D := h.dataAt hδ hσ hd X hr hα hα₀ hα₁ hy hyα hye hyt
  refine ⟨D, rfl, rfl, fun t ↦ congrArg ψ.symm (segment_farEnd (f := f) α y t), ?_⟩
  have hzt : (flowPoint (f y) y : CoordSpace d) ∈ ψ.target := h.flowPoint_mem hf hy
  have hw : farEnd f α y ∈ ψ.target := h.flowPoint_mem ⟨by linarith, by linarith [h.pos₀]⟩ fun i ↦ ⟨by simpa using (hy i).2, by simpa using neg_lt.1 (hy i).1⟩
  obtain ⟨c, hc, hce⟩ := h.exists_curve_of_cone hδ hσ hzt hw (by simp [farEnd]; linarith) (by
    have e : (-y - y : EuclideanSpace ℝ (Fin d)) = -((2 : ℝ) • y) := by module
    have e' : spacePart d (farEnd f α y) = -y := by simp [farEnd]
    rw [e', spacePart_flowPoint, e, norm_neg, norm_smul]
    simp only [farEnd, flowPoint_zero]
    norm_num; linarith)
  have hcD : ∀ t ∈ Icc (0 : ℝ) 1, (c t).1 = D.curve t := fun t ht ↦ (hce t ht).1
  obtain ⟨γ, h1, h2, h3⟩ := h.exists_lift_above hδ hσ X hc fun t ht ↦ by rw [hcD t (Ioc_subset_Icc_self ht)]; exact D.curve_mem t ht
  exact ⟨γ, h1, fun t ht ↦ (h2 t ht).trans (hcD t (Ioc_subset_Icc_self ht)), h3 (by rw [hcD 0 (by simp), D.curve_zero]; exact D.not_mem)⟩

/-! ### The set-up of Step 1 -/

/-- The point of the chart image over `b e_i` at the height `u` above the graph. -/
def over (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (b u : ℝ) : CoordSpace d := flowPoint (f (EuclideanSpace.single i b) + u) (EuclideanSpace.single i b)

/-- **The set-up of the proof of Theorem 1.6, Step 1** (`:1158–1228`), in a past boundary chart `Ũ` of an extension `ι : N → M`, along the axis `e_i`; `C' = σ.ambientCausality` is the causality of the chart, `Ũ_>`
(`h.aboveGraph`) the part over the graph. `s̃ = (α, 0)`, `t̃ = (-α, 0)`, `p̃ = p`, `q̃ = (f(β e_i), β e_i)`, `r̃ = (β/10, -β e_i)`, `s = ι⁻¹(s̃)`, `r = ι⁻¹(r̃)`. The curves are run to the future: the print's `γ̃ᵢ(τ)` is
`Dᵢ.curve ((1 - τ)/2)`, and `Dᵢ.curve (1/2) = s̃`. -/
structure TwoEnds (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p) (σ : TimeOrientation (gM.restrict (chartDomain ψ))) (X : τ.IsExtensionOfClass gM l k ι) (i : Fin d) where
  α : ℝ
  β : ℝ
  α_pos : 0 < α
  β_pos : 0 < β
  α_lt₀ : 7 / 2 * α < ε₀
  α_lt₁ : 7 / 2 * α < ε₁
  β_le : β ≤ α / 4
  /-- (4.5) -/
  abs_lt : ∀ b, b ≠ 0 → |b| ≤ β → |f (EuclideanSpace.single i b)| < |b| / 10
  s : N
  r : N
  ι_s : ι s = ψ.symm (flowPoint α (0 : EuclideanSpace ℝ (Fin d)))
  ι_r : ι r = ψ.symm (flowPoint (β / 10) (EuclideanSpace.single i (-β)))
  /-- `Ũ` is a past boundary chart at `p̃`, with the straight curve from `p̃` through `s̃`. -/
  D₁ : σ.ambientCausality.PastBoundaryChartData X.rangeOpens (chartDomain ψ) p
  /-- `Ũ` is a past boundary chart at `q̃`, with the straight curve from `q̃` through `s̃`. -/
  D₂ : σ.ambientCausality.PastBoundaryChartData X.rangeOpens (chartDomain ψ) (ψ.symm (over f i β 0))
  inside₁ : D₁.inside = h.aboveGraph
  inside₂ : D₂.inside = h.aboveGraph
  s₀₁ : D₁.s₀ = 1 / 2
  s₀₂ : D₂.s₀ = 1 / 2
  curve₁ : ∀ t, D₁.curve t = ψ.symm (flowPoint (2 * α * t) (0 : EuclideanSpace ℝ (Fin d)))
  curve₂ : ∀ t, D₂.curve t = ψ.symm (flowPoint (f (EuclideanSpace.single i β) + t * (2 * (α - f (EuclideanSpace.single i β)))) (EuclideanSpace.single i ((1 - 2 * t) * β)))
  /-- The curves of `N`, `γᵢ = ι⁻¹ ∘ γ̃ᵢ`. -/
  γ₁ : ℝ → N
  γ₂ : ℝ → N
  timelike₁ : τ.IsPiecewiseTimelike ∞ (Ioc 0 1) γ₁
  timelike₂ : τ.IsPiecewiseTimelike ∞ (Ioc 0 1) γ₂
  lift₁ : ∀ t ∈ Ioc (0 : ℝ) 1, ι (γ₁ t) = D₁.curve t
  lift₂ : ∀ t ∈ Ioc (0 : ℝ) 1, ι (γ₂ t) = D₂.curve t
  noEnd₁ : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ₁ x
  noEnd₂ : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ₂ x
  p_mem : p ∈ τ.pastBoundary gM ι
  q_mem : ψ.symm (over f i β 0) ∈ τ.pastBoundary gM ι
  /-- (4.6), and its analogue for `p̃` -/
  t_lt_p : σ.ambientCausality.lt (chartDomain ψ) (ψ.symm (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)))) p
  p_lt_s : σ.ambientCausality.lt (chartDomain ψ) p (ι s)
  t_lt_q : σ.ambientCausality.lt (chartDomain ψ) (ψ.symm (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)))) (ψ.symm (over f i β 0))
  q_lt_s : σ.ambientCausality.lt (chartDomain ψ) (ψ.symm (over f i β 0)) (ι s)
  /-- (4.6), and `r̃ ∈ Ũ_>` -/
  r_lt_s : σ.ambientCausality.lt h.aboveGraph (ι r) (ι s)
  /-- the choice of `α`: `J⁺(t̃, Ũ) ∩ J⁻(s̃, Ũ)` has a compact closure in `Ũ` -/
  isCompact_closure : IsCompact (closure (σ.ambientCausality.diamond (chartDomain ψ) (ψ.symm (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)))) (ι s)))
  closure_subset : closure (σ.ambientCausality.diamond (chartDomain ψ) (ψ.symm (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)))) (ι s)) ⊆ chartDomain ψ
  /-- (4.7): neither set is contained in the other, so both are non-empty -/
  not_subset₁ : ¬ σ.ambientCausality.Iplus (chartDomain ψ) {p} ∩ σ.ambientCausality.Iminus (chartDomain ψ) {ι s} ⊆
    σ.ambientCausality.Iplus (chartDomain ψ) {ψ.symm (over f i β 0)} ∩ σ.ambientCausality.Iminus (chartDomain ψ) {ι s}
  not_subset₂ : ¬ σ.ambientCausality.Iplus (chartDomain ψ) {ψ.symm (over f i β 0)} ∩ σ.ambientCausality.Iminus (chartDomain ψ) {ι s} ⊆
    σ.ambientCausality.Iplus (chartDomain ψ) {p} ∩ σ.ambientCausality.Iminus (chartDomain ψ) {ι s}
  /-- (4.8), as it is used: **no** point over the graph and over `[0, β] e_i` is in `J⁻(r̃, Ũ_>)` -/
  not_le_r : ∀ b ∈ Icc 0 β, ∀ u > 0, over f i b u ∈ ψ.target → ¬ σ.ambientCausality.le h.aboveGraph (ψ.symm (over f i b u)) (ι r)
  /-- The strip of (4.9), of height `ε = β/10`, is in `I⁺(t̃, Ũ) ∩ I⁻(s̃, Ũ_>)` (`:1290–1296`) -/
  strip : ∀ b ∈ Icc 0 β, ∀ u ∈ Ioo 0 (β / 10), over f i b u ∈ ψ.target ∧ σ.ambientCausality.lt (chartDomain ψ) (ψ.symm (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)))) (ψ.symm (over f i b u)) ∧
    σ.ambientCausality.lt h.aboveGraph (ψ.symm (over f i b u)) (ι s)

theorem exists_twoEnds [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M] (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p) (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ)
    (X : τ.IsExtensionOfClass gM l k ι) (hr : ∀ y ∈ spaceCube d ε₁, ‖y‖ ≤ 297 / 1000 * ε₀) {i : Fin d} (hf : DifferentiableAt ℝ f 0) (hi : fderiv ℝ f 0 (EuclideanSpace.single i 1) = 0) :
    Nonempty (h.TwoEnds σ X i) := by
  have hd : 0 < d := i.pos
  have hε₀ := h.pos₀
  have hε₁ := h.pos₁
  have hN := h.isNearChart hδ
  obtain ⟨μ, hμ, hμf⟩ := exists_abs_le_of_fderiv_eq_zero hf h.zero hi (by norm_num : (0 : ℝ) < 1 / 20)
  obtain ⟨α, hα, hα0, hα1⟩ : ∃ α > 0, α ≤ ε₀ / 10 ∧ α ≤ ε₁ / 5 := ⟨min (ε₀ / 10) (ε₁ / 5), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨β, hβ, hβα, hβμ⟩ : ∃ β > 0, β ≤ α / 4 ∧ β < μ := ⟨min (α / 4) (μ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  have hf1 : ∀ b, |b| ≤ β → |f (EuclideanSpace.single i b)| ≤ 1 / 20 * |b| := fun b hb ↦ hμf b (hb.trans_lt hβμ)
  have hf2 : ∀ b, |b| ≤ β → -(1 / 20 * |b|) ≤ f (EuclideanSpace.single i b) ∧ f (EuclideanSpace.single i b) ≤ 1 / 20 * |b| := fun b hb ↦ _root_.abs_le.1 (hf1 b hb)
  have hcube : ∀ b, |b| ≤ β → (EuclideanSpace.single i b : EuclideanSpace ℝ (Fin d)) ∈ spaceCube d ε₁ := fun b hb j ↦ by
    have := _root_.abs_le.1 hb
    by_cases hj : j = i
    · subst hj; simp only [PiLp.single_apply, if_true]; exact ⟨by linarith, by linarith⟩
    · simp only [PiLp.single_apply, if_neg hj]; exact ⟨by linarith, hε₁⟩
  have hn : ∀ b, ‖(EuclideanSpace.single i b : EuclideanSpace ℝ (Fin d))‖ = |b| := fun b ↦ by simp
  have hββ : |β| = β := abs_of_pos hβ
  have h0c : (0 : EuclideanSpace ℝ (Fin d)) ∈ spaceCube d ε₁ := fun i ↦ by simpa using hε₁
  have hs : (flowPoint α (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) ∈ ψ.target := h.flowPoint_mem ⟨by linarith, by linarith⟩ h0c
  have ht : (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) ∈ ψ.target := h.flowPoint_mem ⟨by linarith, by linarith⟩ h0c
  have hrt : (flowPoint (β / 10) (EuclideanSpace.single i (-β)) : CoordSpace d) ∈ ψ.target := h.flowPoint_mem ⟨by linarith, by linarith⟩ (hcube _ (by rw [abs_neg, hββ]))
  have hov : ∀ b, |b| ≤ β → ∀ u, 0 ≤ u → u < ε₀ / 2 → over f i b u ∈ ψ.target := fun b hb u hu hu' ↦
    h.flowPoint_mem ⟨by linarith [(hf2 b hb).1], by linarith [(hf2 b hb).2]⟩ (hcube b hb)
  have hsV : ψ.symm (flowPoint α (0 : EuclideanSpace ℝ (Fin d))) ∈ h.aboveGraph := ⟨ψ.map_target hs, by rw [ψ.right_inv hs, spacePart_flowPoint, h.zero]; exact hα⟩
  have hrV : ψ.symm (flowPoint (β / 10) (EuclideanSpace.single i (-β))) ∈ h.aboveGraph := ⟨ψ.map_target hrt, by
    rw [ψ.right_inv hrt, spacePart_flowPoint, flowPoint_zero]
    have := (hf2 (-β) (by rw [abs_neg, hββ])).2
    rw [abs_neg, hββ] at this; linarith⟩
  obtain ⟨s, hιs⟩ := h.aboveGraph_subset_range hsV
  obtain ⟨r, hιr⟩ := h.aboveGraph_subset_range hrV
  have hq := hf2 β hββ.le
  rw [hββ] at hq
  have hs0 : (EuclideanSpace.single i 0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext j; simp
  have hf0 : f (EuclideanSpace.single i 0) = 0 := by rw [hs0, h.zero]
  have hp0 : ψ.symm (over f i 0 0) = p := by
    have e : over f i 0 0 = ψ p := by rw [h.apply_eq_zero, over, hs0, h.zero, add_zero]; ext j; refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp
    rw [e, ψ.left_inv h.mem_source]
  have hover : ∀ b b' : ℝ, ‖(EuclideanSpace.single i b : EuclideanSpace ℝ (Fin d)) - EuclideanSpace.single i b'‖ = |b - b'| := fun b b' ↦ by
    have e : (EuclideanSpace.single i b : EuclideanSpace ℝ (Fin d)) - EuclideanSpace.single i b' = EuclideanSpace.single i (b - b') := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [e]; exact hn _
  have hab : ∀ b ∈ Icc 0 β, |b| ≤ β ∧ |b| = b := fun b hb ↦ by rw [abs_of_nonneg hb.1]; exact ⟨hb.2, rfl⟩
  have i0 : (0 : ℝ) ∈ Icc 0 β := ⟨le_rfl, hβ.le⟩
  have iβ : β ∈ Icc 0 β := ⟨hβ.le, le_rfl⟩
  -- the relations with `t̃` and `s̃`
  have hT : ∀ b ∈ Icc 0 β, ∀ u, 0 ≤ u → u ≤ β / 10 → σ.ambientCausality.lt (chartDomain ψ) (ψ.symm (flowPoint (-α) (0 : EuclideanSpace ℝ (Fin d)))) (ψ.symm (over f i b u)) := fun b hb u hu hu' ↦ by
    obtain ⟨h1, h2⟩ := hab b hb
    have h3 := hf2 b h1
    rw [h2] at h3
    refine h.ambient_lt_of_cone hδ hσ ht (hov b h1 u hu (by linarith)) (by simp only [over, flowPoint_zero]; linarith [hb.2, h3.1]) ?_
    rw [over, spacePart_flowPoint, spacePart_flowPoint, sub_zero, hn, h2]
    simp only [flowPoint_zero]; linarith [hb.2, h3.1]
  have hSt : ∀ b ∈ Icc 0 β, ∀ u, 0 ≤ u → u ≤ β / 10 → σ.ambientCausality.lt (chartDomain ψ) (ψ.symm (over f i b u)) (ψ.symm (flowPoint α (0 : EuclideanSpace ℝ (Fin d)))) := fun b hb u hu hu' ↦ by
    obtain ⟨h1, h2⟩ := hab b hb
    have h3 := hf2 b h1
    rw [h2] at h3
    refine h.ambient_lt_of_cone hδ hσ (hov b h1 u hu (by linarith)) hs (by simp only [over, flowPoint_zero]; linarith [hb.2, h3.2]) ?_
    rw [over, spacePart_flowPoint, spacePart_flowPoint, zero_sub, norm_neg, hn, h2]
    simp only [flowPoint_zero]; linarith [hb.2, h3.2]
  -- the vertical relations
  have hV : ∀ b ∈ Icc 0 β, σ.ambientCausality.lt (chartDomain ψ) (ψ.symm (over f i b 0)) (ψ.symm (over f i b (β / 10))) := fun b hb ↦
    h.ambient_lt_of_cone hδ hσ (hov b (hab b hb).1 0 le_rfl (by linarith)) (hov b (hab b hb).1 _ (by linarith) (by linarith)) (by simp only [over, flowPoint_zero]; linarith)
      (by simp only [over, spacePart_flowPoint, sub_self, norm_zero, flowPoint_zero]; linarith)
  -- the outer cone
  have hout : ∀ {x y : CoordSpace d}, x ∈ ψ.target → y ∈ ψ.target → ∀ {U : Opens M}, U ≤ chartDomain ψ → σ.ambientCausality.le U (ψ.symm x) (ψ.symm y) →
      x = y ∨ 0 < y 0 - x 0 ∧ ‖spacePart d y - spacePart d x‖ < 5 / 4 * (y 0 - x 0) := fun {x y} hx hy U hU hxy ↦ by
    have := hN.eq_or_cone_of_ambient_le hσ hU hxy
    rw [ψ.right_inv hx, ψ.right_inv hy] at this
    exact this.imp_left fun e ↦ by rw [← ψ.right_inv hx, e, ψ.right_inv hy]
  -- the points `(β/10, 0)` and `(f(β e_i) + β/10, β e_i)` are not above the other boundary point
  have hno : ∀ b ∈ Icc 0 β, ∀ b' ∈ Icc 0 β, |b - b'| = β → ¬ σ.ambientCausality.lt (chartDomain ψ) (ψ.symm (over f i b' 0)) (ψ.symm (over f i b (β / 10))) := fun b hb b' hb' hbb hlt ↦ by
    rcases hout (hov b' (hab b' hb').1 0 le_rfl (by linarith)) (hov b (hab b hb).1 _ (by linarith) (by linarith)) le_rfl (σ.ambientCausality.le_of_lt hlt) with e | ⟨-, e⟩
    · have e1 := congrArg (spacePart d) e
      rw [over, over, spacePart_flowPoint, spacePart_flowPoint] at e1
      have e2 := hover b b'
      rw [e1, sub_self, norm_zero, hbb] at e2; exact hβ.ne e2
    · rw [over, over, spacePart_flowPoint, spacePart_flowPoint, hover, hbb] at e
      simp only [flowPoint_zero] at e
      have h1 := (hf2 b (hab b hb).1).2
      have h2 := (hf2 b' (hab b' hb').1).1
      rw [(hab b hb).2] at h1; rw [(hab b' hb').2] at h2
      linarith [hb.2, hb'.2]
  have hcomp := h.isCompact_closure_causalDiamond hδ hσ hα (by linarith) (by linarith)
  obtain ⟨D₁, a1, a2, a3, γ₁, a4, a5, a6⟩ := h.exists_dataAt hδ hσ hd X hr hα (by linarith) (by linarith) h0c (by rw [norm_zero, h.zero]; linarith) (by rw [norm_zero, h.zero]; linarith) (by rw [norm_zero, h.zero]; linarith)
    (z := p) (by rw [← hp0, over, hf0, h.zero, add_zero]; congr 2; ext j; simp)
  obtain ⟨D₂, b1, b2, b3, γ₂, b4, b5, b6⟩ := h.exists_dataAt hδ hσ hd X hr hα (by linarith) (by linarith) (hcube β hββ.le) (by rw [hn, hββ]; linarith) (by rw [hn, hββ]; linarith) (by rw [hn, hββ]; linarith)
    (z := ψ.symm (over f i β 0)) (by rw [over, add_zero])
  have hSV : ∀ {x : M}, x ∈ h.aboveGraph → ∀ {y}, σ.ambientCausality.lt (chartDomain ψ) x y → σ.ambientCausality.lt h.aboveGraph x y := fun hx _ hxy ↦ h.lt_aboveGraph hδ hσ hx hxy
  have hovV : ∀ b ∈ Icc 0 β, ∀ u, 0 < u → u < ε₀ / 2 → ψ.symm (over f i b u) ∈ h.aboveGraph := fun b hb u hu hu' ↦ by
    have h1 := hov b (hab b hb).1 u hu.le hu'
    refine ⟨ψ.map_target h1, ?_⟩
    rw [ψ.right_inv h1, over, spacePart_flowPoint, flowPoint_zero]; linarith
  refine ⟨⟨α, β, hα, hβ, by linarith, by linarith, hβα, fun b hb0 hb ↦ (hf1 b hb).trans_lt (by have := abs_pos.2 hb0; linarith), s, r, hιs, hιr, D₁, D₂, a1, b1, a2, b2, fun t ↦ ?_, fun t ↦ ?_, γ₁, γ₂, a4, b4, a5, b5, a6, b6,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [a3, h.zero]; congr 2
    · ring
    · ext j; simp
  · rw [b3]; congr 2; ext j
    by_cases hj : j = i <;> simp [PiLp.single_apply, hj]
  · rw [← hp0]
    exact h.graph _ (hov 0 (by simpa using hβ.le) 0 le_rfl (by linarith)) (by rw [over, spacePart_flowPoint, flowPoint_zero, add_zero])
  · exact h.graph _ (hov β hββ.le 0 le_rfl (by linarith)) (by rw [over, spacePart_flowPoint, flowPoint_zero, add_zero])
  · have := hT 0 i0 0 le_rfl (by linarith); rwa [hp0] at this
  · have := hSt 0 i0 0 le_rfl (by linarith); rwa [hp0, ← hιs] at this
  · exact hT β iβ 0 le_rfl (by linarith)
  · rw [hιs]; exact hSt β iβ 0 le_rfl (by linarith)
  · rw [hιs, hιr]
    refine hSV hrV (h.ambient_lt_of_cone hδ hσ hrt hs (by simp only [flowPoint_zero]; linarith) ?_)
    rw [spacePart_flowPoint, spacePart_flowPoint, zero_sub, norm_neg, hn, abs_neg, hββ]; simp only [flowPoint_zero]; linarith
  · rw [hιs]; exact hcomp.1
  · rw [hιs]; exact hcomp.2
  · intro hsub
    have h1 := (hsub (a := ψ.symm (over f i 0 (β / 10))) ⟨Causal.Precausality.mem_Iplus_singleton.2 (by have := hV 0 i0; rwa [hp0] at this),
      Causal.Precausality.mem_Iminus_singleton.2 (by rw [hιs]; exact hSt 0 i0 _ (by linarith) le_rfl)⟩).1
    exact hno 0 i0 β iβ (by rw [zero_sub, abs_neg, hββ]) (Causal.Precausality.mem_Iplus_singleton.1 h1)
  · intro hsub
    have h1 := (hsub (a := ψ.symm (over f i β (β / 10))) ⟨Causal.Precausality.mem_Iplus_singleton.2 (hV β iβ),
      Causal.Precausality.mem_Iminus_singleton.2 (by rw [hιs]; exact hSt β iβ _ (by linarith) le_rfl)⟩).1
    exact hno β iβ 0 i0 (by rw [sub_zero, hββ]) (by have := Causal.Precausality.mem_Iplus_singleton.1 h1; rwa [← hp0] at this)
  · intro b hb u hu hxt hle
    rw [hιr] at hle
    have h1 := (hf2 b (hab b hb).1).1
    rw [(hab b hb).2] at h1
    rcases hout hxt hrt h.aboveGraph_le hle with e | ⟨-, e⟩
    · have e1 := congrArg (spacePart d) e
      rw [over, spacePart_flowPoint, spacePart_flowPoint] at e1
      have e2 := hover b (-β)
      rw [e1, sub_self, norm_zero, sub_neg_eq_add, abs_of_pos (by linarith [hb.1])] at e2; linarith [hb.1]
    · rw [over, spacePart_flowPoint, spacePart_flowPoint, hover, abs_of_neg (by linarith [hb.1])] at e
      simp only [flowPoint_zero] at e
      linarith [hb.1, hb.2]
  · intro b hb u hu
    refine ⟨hov b (hab b hb).1 u hu.1.le (by linarith [hu.2]), hT b hb u hu.1.le hu.2.le, ?_⟩
    rw [hιs]; exact hSV (hovV b hb u hu.1 (by linarith [hu.2])) (hSt b hb u hu.1.le hu.2.le)

end IsPastBoundaryChart

end Lorentz
