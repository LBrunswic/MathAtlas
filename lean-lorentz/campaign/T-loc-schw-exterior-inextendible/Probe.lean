import Lorentz

/-! Probe of T-loc-schw-exterior-inextendible: no name clash with the strict library; the printed statement, extensions in any universe; axioms. -/

open Set Filter Topology
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

namespace Lorentz.Schwarzschild.Probe

universe u v

/-- The printed statement, `r^*` vanishing at some `c > r₊`, `M̃` in any universe and over any model space. -/
example {d : ℕ} {m c : ℝ} [Fact (3 ≤ d)] [Fact (0 < m)] (hc : rPlus d m < c) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M) : ¬ ∃ (ι : Exterior d m → M) (γ : ℝ → Exterior d m), (extTime d m).IsCkExtension g 0 ι ∧
      (extMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ ∧ Tendsto (fun s ↦ vStar d m c (γ s).1.1) (𝓝[<] 0) atTop ∧
        ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) :=
  sbierski_theorem_4_10 d m (rPlus_pos.trans hc).le g

/-- The auditor's statement (AUDIT-1.json of T-loc-schw-exterior-one-connected, `lean_for_the_plan`) is `exterior_not_extends`. -/
example {d : ℕ} {m : ℝ} [Fact (3 ≤ d)] [Fact (0 < m)] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} {k : ℕ∞} {ι : Exterior d m → M} (h : (extTime d m).IsCkExtension g k ι) {c : ℝ} (hc : 0 ≤ c) {γ : ℝ → Exterior d m}
    (hγ : (extMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ) (hv : Tendsto (fun s ↦ vStar d m c (γ s).1.1) (𝓝[<] 0) atTop) :
    ¬ ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) := exterior_not_extends h hc hγ hv

end Lorentz.Schwarzschild.Probe

#print axioms Lorentz.Schwarzschild.exterior_not_extends
#print axioms Lorentz.Schwarzschild.sbierski_theorem_4_10
#print axioms Lorentz.Schwarzschild.sbierski_theorem_4_10_three
#print axioms Lorentz.Schwarzschild.eddForm
#print axioms Lorentz.Schwarzschild.eddForm_apply
#print axioms Lorentz.Schwarzschild.isLorentzForm_eddForm
#print axioms Lorentz.Schwarzschild.eddPlane
#print axioms Lorentz.Schwarzschild.contDiffOn_eddForm
#print axioms Lorentz.Schwarzschild.eddPlaneMetric
#print axioms Lorentz.Schwarzschild.eddMetric
#print axioms Lorentz.Schwarzschild.eddMetric_form
#print axioms Lorentz.Schwarzschild.eddMetric_isCkMetric
#print axioms Lorentz.Schwarzschild.eddPlaneMap
#print axioms Lorentz.Schwarzschild.eddMap
#print axioms Lorentz.Schwarzschild.contMDiff_eddPlaneMap
#print axioms Lorentz.Schwarzschild.mfderiv_eddPlaneMap
#print axioms Lorentz.Schwarzschild.contMDiff_eddMap
#print axioms Lorentz.Schwarzschild.mfderiv_eddMap
#print axioms Lorentz.Schwarzschild.eddMap_isIsometricMap
#print axioms Lorentz.Schwarzschild.eddMap_injective
#print axioms Lorentz.Schwarzschild.eddMap_isCkExtension
#print axioms Lorentz.Schwarzschild.nontrivial_Ico_neg_one
#print axioms Lorentz.Schwarzschild.slopeCurve
#print axioms Lorentz.Schwarzschild.slopeCurve_isFutureDirectedCurve
#print axioms Lorentz.Schwarzschild.tendsto_neg_inv
#print axioms Lorentz.Schwarzschild.slopeCurve_vStar
#print axioms Lorentz.Schwarzschild.tendsto_radius_atTop
#print axioms Lorentz.Schwarzschild.tendsto_radius_atBot
#print axioms Lorentz.Schwarzschild.slopeCurve_not_extends
#print axioms Lorentz.Schwarzschild.crossRadius
#print axioms Lorentz.Schwarzschild.lt_crossRadius
#print axioms Lorentz.Schwarzschild.crossCurve
#print axioms Lorentz.Schwarzschild.crossing_isPiecewiseTimelikeCurve
#print axioms Lorentz.Schwarzschild.eddMap_extends
