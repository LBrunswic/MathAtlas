import Lorentz.C0ConeSandwich

/-! Tests of T-loc-c0-cone-sandwich: the printed case, the ladder's definition, the axioms. -/

open Set Topology TopologicalSpace Lorentz
open scoped Manifold ContDiff

/-- Lemma 2.4 in the paper's words: a smooth manifold modelled on `ℝ^{d+1}`, a piecewise smooth timelike curve over
`[-1, 0]`, the chart in mathlib's maximal atlas. -/
example (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordSpace d) M]
    [IsManifold 𝓘(ℝ, CoordSpace d) 1 M] [IsManifold 𝓘(ℝ, CoordSpace d) ∞ M] (g : Metric (CoordSpace d) M) (γ : ℝ → M)
    (hγ : g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ) :
    ∃ k > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordSpace d) ∞ M,
      γ 0 ∈ φ.source ∧ φ.target = {x : CoordSpace d | ∀ μ, x μ ∈ Ioo (-ε) ε} ∧ φ (γ 0) = 0 ∧
      (∀ s ∈ Ioc (-ε) 0, γ (k * s) ∈ φ.source ∧ φ (γ (k * s)) = s • EuclideanSpace.single 0 (1 : ℝ)) ∧
      (∀ μ ν, g.components φ 0 μ ν = minkowskiMatrix d μ ν) ∧
      ∀ x : CoordSpace d, (∀ μ, x μ ∈ Ioo (-ε) ε) → ∀ μ ν, |g.components φ x μ ν - minkowskiMatrix d μ ν| < δ := by
  obtain ⟨k, hk, h⟩ := g.sbierski_lemma_2_4 (d := d) (n := ⊤) (by simp) (by simp) hγ
  refine ⟨k, hk, fun δ hδ ↦ ?_⟩
  obtain ⟨ε, φ, h1, -, h2, h3, h4, h5, -⟩ := h δ hδ univ Filter.univ_mem
  exact ⟨ε, h1.pos, φ, h1.mem_maximalAtlas, h2, h1.target_eq, h3,
    fun s hs ↦ (h4 s hs).2, h5, h1.near⟩

/-- The ladder property, and lean-causal's consumer of it. -/
example {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [T2Space M] {g : Metric E M} (τ : TimeOrientation g) (p : M) :
    τ.causality.LocallyStronglyCausal ∧ ∃ U : Opens M, p ∈ U ∧ τ.causality.StronglyCausalOn U ∧ ∃ V ∈ 𝓝 p, ∀ x ∈ V,
      ∀ y ∈ V, IsCompact (closure (τ.causality.Iplus U {x} ∩ τ.causality.Iminus U {y})) ∧
        closure (τ.causality.Iplus U {x} ∩ τ.causality.Iminus U {y}) ⊆ U := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨U, h1, -, h2, h3⟩ := τ.causality_locallyStronglyCausal.exists_isCompact_closure p Filter.univ_mem
  exact ⟨τ.causality_locallyStronglyCausal, U, h1, h2, h3⟩

/-- Steps 1.1 and 1.2 at the curved curve of the non-Lipschitz metric. -/
example := rootMetric.exists_chart_steps_1_1_1_2 (d := 1) (n := ⊤) (by simp) (by simp) rootCurve_isFutureDirectedCurve.1

/-- The printed constants are on the two sides of `1 / √2`. -/
example : (5 / 8 : ℝ) < 1 / √2 ∧ 1 / √2 < (5 / 6 : ℝ) := by
  have h : (0 : ℝ) < √2 := by positivity
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  constructor
  · rw [lt_div_iff₀ h]; nlinarith
  · rw [div_lt_iff₀ h]; nlinarith

#print axioms Lorentz.exists_contDiff_iteratedDeriv_eq
#print axioms Lorentz.exists_contDiffOn_extension
#print axioms Lorentz.IsLorentzForm.exists_frame
#print axioms Lorentz.Metric.exists_nearMinkowskiChart_of_curve
#print axioms Lorentz.Metric.exists_nearMinkowskiChart
#print axioms Lorentz.Metric.sbierski_lemma_2_4
#print axioms Lorentz.Metric.IsNearMinkowskiChart.val_pos_of_mem_coneSpace
#print axioms Lorentz.TimeOrientation.isFutureTimelike_of_mem_conePlus
#print axioms Lorentz.TimeOrientation.isPastTimelike_of_mem_coneMinus
#print axioms Lorentz.TimeOrientation.lt_of_sub_mem_conePlus
#print axioms Lorentz.TimeOrientation.sub_mem_conePlus_of_lt
#print axioms Lorentz.TimeOrientation.eq_or_sub_mem_conePlus_of_le
#print axioms Lorentz.TimeOrientation.exists_isChartOrientation
#print axioms Lorentz.TimeOrientation.IsChartOrientation.vectors
#print axioms Lorentz.TimeOrientation.cone_sandwich
#print axioms Lorentz.TimeOrientation.isCompact_closure_chartDiamond
#print axioms Lorentz.TimeOrientation.isCompact_closure_diamond
#print axioms Lorentz.TimeOrientation.stronglyCausalOn_chartDomain
#print axioms Lorentz.TimeOrientation.stronglyCausal_restrict_chartDomain
#print axioms Lorentz.TimeOrientation.exists_small_diamonds
#print axioms Lorentz.TimeOrientation.causality_locallyStronglyCausal
#print axioms Lorentz.Metric.exists_chart_steps_1_1_1_2
#print axioms Lorentz.rootMetric_instance
#print axioms Lorentz.rootMetric_lemma_2_4
#print axioms Lorentz.rootTime_cones
