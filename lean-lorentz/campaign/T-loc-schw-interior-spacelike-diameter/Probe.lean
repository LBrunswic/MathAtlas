import Lorentz

/-! Probe for T-loc-schw-interior-spacelike-diameter: axioms, the consumers, and the same shape as Theorem 4.10. -/

open Set Filter Topology Module Lorentz Lorentz.Schwarzschild
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

#print axioms Lorentz.Schwarzschild.sbierski_theorem_4_11
#print axioms Lorentz.Schwarzschild.interior_not_extends
#print axioms Lorentz.Schwarzschild.not_interiorExit
#print axioms Lorentz.Schwarzschild.InteriorExit.not_stepOneChart
#print axioms Lorentz.Schwarzschild.StepOneChart.exists_regular_cover
#print axioms Lorentz.Schwarzschild.StepOneChart.isBoundaryChart
#print axioms Lorentz.Schwarzschild.StepData.exists_finite_rotations
#print axioms Lorentz.Schwarzschild.StepData.exists_convex_trace
#print axioms Lorentz.Schwarzschild.StepData.not_lt_of_mem_region
#print axioms Lorentz.Schwarzschild.StepData.isIsometricMap_rot
#print axioms Lorentz.Schwarzschild.exists_interior_extends
#print axioms Lorentz.Schwarzschild.InteriorExit.exists_stepOneChart

/-- Theorem 4.9 with no hypothesis left (T-loc-schw-c0-inextendible). -/
theorem probe_theorem_4_9 (d : ℕ) (m : ℝ) [Fact (3 ≤ d)] [Fact (0 < m)] {c : ℝ} (hc : 0 ≤ c) :
    IsSettingManifold (Model d) (Maximal d m c) ∧ ConnectedSpace (Maximal d m c) ∧ finrank ℝ (Model d) = d + 1 ∧ (maxMetric (d := d) (m := m) hc).IsCkMetric ∞ ∧
      (maxTime (d := d) (m := m) hc).IsCkInextendible 0 :=
  sbierski_theorem_4_9_of_interior d m hc fun _ _ _ _ _ _ _ g ↦ sbierski_theorem_4_11 d m g

#print axioms probe_theorem_4_9

/-- The statement is `InteriorNotExtends`, by definition. -/
example (d : ℕ) (m : ℝ) [Fact (3 ≤ d)] [Fact (0 < m)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M) : InteriorNotExtends d m g ↔ ¬ ∃ (ι : Interior d m → M) (γ : ℝ → Interior d m), (intTime d m).IsCkExtension g 0 ι ∧
    (intMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ ∧ Tendsto (fun s ↦ (γ s).1.1.2) (𝓝[<] 0) (𝓝 0) ∧
      ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) := Iff.rfl

/-- The hypothesis is that no `InteriorExit` exists. -/
example (d : ℕ) (m : ℝ) [Fact (3 ≤ d)] [Fact (0 < m)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M) : InteriorNotExtends d m g ↔ ∀ (ι : Interior d m → M) (γ : ℝ → Interior d m) (γ' : ℝ → M), ¬ InteriorExit g ι γ γ' :=
  ⟨fun h ι γ γ' X ↦ h ⟨ι, γ, X.isCkExtension, X.timelike, X.tendsto_radius, γ', X.timelike', X.eqOn⟩,
    fun h ⟨ι, γ, h1, h2, h3, γ', h4, h5⟩ ↦ h ι γ γ' ⟨h1, h2, h4, h5, h3⟩⟩
