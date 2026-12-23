import Lorentz.FlowChart

/-! Probe for T-loc-c0-flow-chart: axioms, and consequences read off the definitions. -/

open Set Lorentz
open scoped Manifold ContDiff

#print axioms Lorentz.TimeOrientation.sbierski_proposition_2_8
#print axioms Lorentz.TimeOrientation.exists_flowChart_connected
#print axioms Lorentz.exists_isFlowChart
#print axioms Lorentz.exists_chart_of_parametrisation
#print axioms Lorentz.IsFlowChart.mfderiv_apply
#print axioms Lorentz.IsFlowChart.narrow
#print axioms Lorentz.IsFlowChart.isMIntegralCurveOn
#print axioms Lorentz.IsFlowChart.exists_eq_flowPoint
#print axioms Lorentz.IsFlowChart.exists_segments
#print axioms Lorentz.IsFlowChart.exists_narrow_connected
#print axioms Lorentz.IsFlowChart.closed_curve_of_past
#print axioms Lorentz.TimeOrientation.hasFutureCurveIn_iff
#print axioms Lorentz.tilt_instance
#print axioms Lorentz.neg_tilt_instance
#print axioms Lorentz.coord_instance

/-- The image of the chart, spelled out. -/
example {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordSpace d) M]
    {T : ∀ x : M, TangentSpace 𝓘(ℝ, CoordSpace d) x} {Δ ε : ℝ} {p : M} {φ : OpenPartialHomeomorph M (CoordSpace d)}
    (h : IsFlowChart T ∞ Δ ε p φ) :
    0 < Δ ∧ 0 < ε ∧ IsOpen φ.source ∧ p ∈ φ.source ∧ φ p = 0 ∧
      ∀ x : CoordSpace d, x ∈ φ.target ↔ x 0 ∈ Ioo (-Δ) Δ ∧ ∀ i : Fin d, x i.succ ∈ Ioo (-ε) ε :=
  ⟨h.pos_time, h.pos_space, φ.open_source, h.mem_source, h.centred, fun _ ↦ h.mem_target⟩

/-- Read in the spacetime `(U, g|_U)`: some point of the orbit `y` is `≪_U` some point of the orbit `z`. -/
example {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordSpace d) M] [IsManifold 𝓘(ℝ, CoordSpace d) 1 M]
    [IsManifold 𝓘(ℝ, CoordSpace d) ∞ M] {g : Metric (CoordSpace d) M} (τ : TimeOrientation g) {Δ ε : ℝ}
    {φ : OpenPartialHomeomorph M (CoordSpace d)} (h : τ.HasTimelikeConnectedOrbits ∞ Δ ε φ) {y z : Fin d → ℝ}
    (hy : ∀ i, y i ∈ Ioo (-ε) ε) (hz : ∀ i, z i ∈ Ioo (-ε) ε) :
    ∃ q ∈ flowOrbit φ Δ y, ∃ r ∈ flowOrbit φ Δ z, τ.causality.lt (chartDomain φ) q r := by
  obtain ⟨⟨q, hq, r, hr, h1⟩, -⟩ := h y z hy hz
  exact ⟨q, hq, r, hr, (TimeOrientation.hasFutureCurveIn_iff (by simp) (U := chartDomain φ)).1 h1⟩
