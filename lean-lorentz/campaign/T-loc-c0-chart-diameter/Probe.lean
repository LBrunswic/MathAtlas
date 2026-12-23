import Lorentz.ChartDiameter
/-! Checks for T-loc-c0-chart-diameter: Step 1.3 read at the paper's setting, the vertices, and the axioms. -/
open Set Topology TopologicalSpace Lorentz
open scoped Manifold ContDiff ENNReal

/-- The printed setting: `M̃` smooth, modelled on `ℝ^{d+1}`, a continuous metric, smooth curves; `C_td = √(39/32) s₀`. -/
example {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (CoordSpace d) M] [IsManifold 𝓘(ℝ, CoordSpace d) 1 M]
    [IsManifold 𝓘(ℝ, CoordSpace d) ∞ M] (g : Lorentz.Metric (CoordSpace d) M) {ε : ℝ}
    {φ : OpenPartialHomeomorph M (CoordSpace d)} (h : g.IsNearMinkowskiChart ∞ (coneDelta d) ε φ)
    {σ : TimeOrientation (g.restrict (chartDomain φ))} (hσ : TimeOrientation.IsChartOrientation φ σ) {s₀ : ℝ}
    (hs : s₀ ∈ Ioo 0 ε) : ∃ C_td : ℝ, 0 < C_td ∧ ∃ p q : chartDomain φ, φ p = -s₀ • stdVec 0 ∧ φ q = 0 ∧
      (σ.restrict (σ.timelikeDiamond (n := ∞) (by simp) p q)).timelikeDiam ∞ ≤ ENNReal.ofReal C_td := by
  obtain ⟨p, q, h1, h2, -, h3, -, h4⟩ := TimeOrientation.step_1_3 (n := ∞) (by simp) h hσ hs
  exact ⟨√(39 / 32) * s₀, mul_pos (by positivity) hs.1, p, q, h1, h2, h3 ▸ h4⟩

/-- `C_td ≤ (21/19) s₀`. -/
example (s₀ : ℝ) (hs : 0 < s₀) : √(39 / 32) * s₀ < 21 / 19 * s₀ := by
  have := (chartSpeed_coneDelta_lt 0).2
  rw [chartSpeed_coneDelta] at this
  exact mul_lt_mul_of_pos_right this hs

/-- The vertices are not in the diamond when the spacetime is chronological: `p ≪ p` fails. So the bound on `diam_t` alone is not a
bound for a curve that starts at the vertex `γ(-s₀)`, as in Step 3; the bound on `d`, or on lengths, is. -/
example {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {g : Lorentz.Metric E M} {τ : TimeOrientation g} (h : ∀ p, ¬ τ.CurveLt ∞ p p) (x y : M) :
    x ∉ τ.timelikeDiamond (n := ∞) (by simp) x y ∧ y ∉ τ.timelikeDiamond (n := ∞) (by simp) x y :=
  ⟨fun h' ↦ h x ((TimeOrientation.mem_timelikeDiamond _).1 h').1, fun h' ↦ h y ((TimeOrientation.mem_timelikeDiamond _).1 h').2⟩

/-- The last sentence of Step 3 (`:623`), given that the curve `ι ∘ c` stays in the chart: for a C⁰-extension `ι : N → M` in the sense
of Definition 2.15, with no time orientation of `M`, no timelike curve `c` of `N` from `γ(-s₀)` to `γ(-s₁)` with `ι ∘ c` in the chart
is longer than `C_td = √(39/32) s₀`. -/
example {d : ℕ} {E N E' M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) 1 N] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M] [ChartedSpace E' M]
    [IsManifold 𝓘(ℝ, E') 1 M] {gN : Lorentz.Metric E N} {gM : Lorentz.Metric E' M} {τ : TimeOrientation gN} {ι : N → M}
    (hι : τ.IsCkExtension gM 0 ι) {ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)}
    (h : gM.IsNearMinkowskiChart ∞ (coneDelta d) ε φ) {s₀ s₁ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₀) {c : ℝ → N}
    (hc : τ.IsFutureDirectedCurve ∞ (Icc 0 1) c) (h0 : φ (ι (c 0)) = -s₀ • stdVec 0) (h1 : φ (ι (c 1)) = -s₁ • stdVec 0)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ι (c t) ∈ φ.source) : ¬ √(39 / 32) * s₀ < gN.lorentzLength c 0 1 := by
  have h2 := hι.isIsometricMap.lorentzLength_le_chart τ hι.contMDiff h (by simp) (by simp) le_rfl zero_lt_one hc.1 hU
  rw [h0, h1, chartSpeed_coneDelta] at h2
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true, mul_one] at h2
  rw [abs_of_pos (by linarith)] at h2
  have h3 : 0 < √(39 / 32 : ℝ) := by positivity
  exact not_lt.2 (h2.trans (mul_le_mul_of_nonneg_left (by linarith) h3.le))

#print axioms Metric.IsNearMinkowskiChart.neg_val_le
#print axioms conePlus_slope_iff
#print axioms slope_iff
#print axioms slope_misprint
#print axioms chartSpeed_coneDelta
#print axioms TimeOrientation.lorentzLength_le_chart
#print axioms TimeOrientation.lorentzLength_le_chart_of_reverse
#print axioms TimeOrientation.lorentzLength_le_chart_abs
#print axioms Metric.tendsto_lorentzLength_shorten
#print axioms TimeOrientation.timelikeDiamond
#print axioms TimeOrientation.restrict_timelikeDiamond_lorentzDist
#print axioms TimeOrientation.timelikeDiam_timelikeDiamond
#print axioms TimeOrientation.iSup_lorentzDist_timelikeDiamond
#print axioms Metric.IsPiecewiseTimelikeCurve.lift_opens
#print axioms Metric.IsIsometricMap.lorentzLength_comp
#print axioms Metric.IsIsometricMap.isPiecewiseTimelikeCurve_comp
#print axioms Metric.IsNearMinkowskiChart.lorentzLength_le
#print axioms Metric.IsIsometricMap.lorentzLength_le_chart
#print axioms TimeOrientation.lorentzDist_le_chart
#print axioms TimeOrientation.timelikeDiam_le_chart
#print axioms TimeOrientation.image_timelikeDiamond
#print axioms TimeOrientation.step_1_3
#print axioms Metric.exists_chart_step_1_3
#print axioms rootLevel_length
#print axioms rootDiamond_diam
#print axioms rootHalf_length
#print axioms rootCurve_step_1_3
