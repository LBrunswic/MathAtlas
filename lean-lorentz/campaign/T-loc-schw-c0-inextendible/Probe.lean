import Lorentz.MaximalInextendible

#print axioms Lorentz.TimeOrientation.IsCkExtension.trans
#print axioms Lorentz.TimeOrientation.IsCkExtension.exists_lift_end
#print axioms Lorentz.TimeOrientation.PreservesTimeOrientation.reverse_left
#print axioms Lorentz.Schwarzschild.InteriorNotExtends
#print axioms Lorentz.Schwarzschild.max_not_extends_future
#print axioms Lorentz.Schwarzschild.max_not_isCkExtension_of_interiorNotExtends
#print axioms Lorentz.Schwarzschild.max_isCkInextendible_zero_of_interior
#print axioms Lorentz.Schwarzschild.max_not_isCkExtension_of_interior
#print axioms Lorentz.Schwarzschild.sbierski_theorem_4_9_of_interior

/-! `T` is Theorem 4.11 written out as `sbierski_theorem_4_10` is, with `r → 0` for `v^* → ∞`: Theorem 4.9 is then one line. -/

open Set Filter Topology Module Lorentz Lorentz.Schwarzschild
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

example {d : ℕ} {m c : ℝ} [Fact (3 ≤ d)] [Fact (0 < m)] (hc : 0 ≤ c)
    (T : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (g : Lorentz.Metric E M),
      ¬ ∃ (ι : Interior d m → M) (γ : ℝ → Interior d m), (intTime d m).IsCkExtension g 0 ι ∧ (intMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ ∧
        Tendsto (fun s ↦ (γ s).1.1.2) (𝓝[<] 0) (𝓝 0) ∧ ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0)) :
    IsSettingManifold (Model d) (Maximal d m c) ∧ ConnectedSpace (Maximal d m c) ∧ finrank ℝ (Model d) = d + 1 ∧ (maxMetric (d := d) (m := m) hc).IsCkMetric ∞ ∧
      (maxTime (d := d) (m := m) hc).IsCkInextendible 0 :=
  sbierski_theorem_4_9_of_interior d m hc fun _ _ _ _ _ _ _ g ↦ T g
