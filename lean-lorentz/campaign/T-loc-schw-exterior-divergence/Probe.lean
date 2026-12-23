import Lorentz

/-! Probe of T-loc-schw-exterior-divergence: no name clash with the whole strict library, the printed statement, its use by Theorem 4.10, axioms. -/

open Set Filter Topology
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

namespace Lorentz.Schwarzschild.Probe

/-- The printed statement: smooth curves, `r^*` vanishing at some `c > r₊`. -/
example {d : ℕ} {m c : ℝ} [Fact (3 ≤ d)] [Fact (0 < m)] (hc : rPlus d m < c) {γ : ℝ → Exterior d m} (hγ : (extTime d m).IsFutureDirectedCurve ∞ (Ici 0) γ)
    (hv : Tendsto (fun s ↦ vStar d m c (γ s).1.1) atTop atTop) : Tendsto (fun s ↦ (extTime d m).lorentzDist ∞ (γ 0) (γ s)) atTop (𝓝 ⊤) :=
  tendsto_lorentzDist_exterior (by simp) (rPlus_pos.trans hc).le hγ hv

/-- The use in Theorem 4.10, for a timelike curve of any direction. `hN` is Proposition 4.12, a hypothesis here: it is not proved by this target. -/
theorem consumer {d : ℕ} {m c : ℝ} [Fact (3 ≤ d)] [Fact (0 < m)] (hc : 0 ≤ c) {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} {k : ℕ∞} {ι : Exterior d m → M} (h : (extTime d m).IsCkExtension g k ι)
    (hN : (extTime d m).IsFutureOneConnected ∞) {γ : ℝ → Exterior d m} (hγ : (extMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ)
    (hv : Tendsto (fun s ↦ vStar d m c (γ s).1.1) (𝓝[<] 0) atTop) :
    ¬ ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) := by
  have h0 : ∀ᶠ s : ℝ in 𝓝[<] 0, s ∈ Ico (-1 : ℝ) 0 := Ico_mem_nhdsLT (by norm_num)
  have h1 := isFutureDirectedCurve_of_vStar (by simp) hc hγ (isLeast_Ico (by norm_num)) fun V ↦ (h0.and (hv.eventually_gt_atTop V)).exists
  exact h.not_extends_of_tendsto_lorentzDist hN h1 (tendsto_lorentzDist_exterior_Ico (by simp) hc h1 hv)

end Lorentz.Schwarzschild.Probe

#print axioms Lorentz.Schwarzschild.Probe.consumer
#print axioms Lorentz.Schwarzschild.nontrivial_Ici_zero
#print axioms Lorentz.Schwarzschild.ext_rest_divergence
#print axioms Lorentz.Schwarzschild.rPlus_lt_add_exp
#print axioms Lorentz.Schwarzschild.ext_outgoing_divergence
#print axioms Lorentz.Schwarzschild.ext_rest_divergence_Ico
#print axioms Lorentz.Schwarzschild.exists_lt_lorentzDist_exterior
#print axioms Lorentz.Schwarzschild.tendsto_lorentzDist_exterior_Ici
#print axioms Lorentz.Schwarzschild.tendsto_lorentzDist_exterior
#print axioms Lorentz.Schwarzschild.tendsto_lorentzDist_exterior_three
#print axioms Lorentz.Schwarzschild.tendsto_lorentzDist_exterior_Ico
#print axioms Lorentz.Schwarzschild.stretch
#print axioms Lorentz.Schwarzschild.ext_isTimelikeSegment_stretch
#print axioms Lorentz.Schwarzschild.ext_isPiecewiseTimelike_stretch
#print axioms Lorentz.Schwarzschild.sqrt_le_lorentzLength_stretch
#print axioms Lorentz.Schwarzschild.exists_stretch
#print axioms Lorentz.Schwarzschild.ext_exists_lt_sub
#print axioms Lorentz.TimeOrientation.lorentzDist_mono_right
#print axioms Lorentz.TimeOrientation.lorentzDist_mono_left
#print axioms Lorentz.Schwarzschild.ext_isFutureDirectedCurve_of_hasDerivAt
#print axioms Lorentz.Schwarzschild.ext_rest_isFutureDirectedCurve
#print axioms Lorentz.Schwarzschild.ext_rest_le_lorentzDist
#print axioms Lorentz.Schwarzschild.exists_lt_lorentzDist_of_radius_lt
#print axioms Lorentz.Schwarzschild.exists_lt_lorentzDist_of_radius_frequently_lt
#print axioms Lorentz.Schwarzschild.exists_half_lt_D
#print axioms Lorentz.Schwarzschild.sqrt_half_mul_le_lorentzLength
#print axioms Lorentz.Schwarzschild.exists_lt_lorentzDist_of_radius_atTop
#print axioms Lorentz.Metric.speedOn_of_conformal
#print axioms Lorentz.Metric.lorentzLength_of_conformal
#print axioms Lorentz.Metric.lorentzLength_conformal_le
#print axioms Lorentz.Metric.le_lorentzLength_conformal
#print axioms Lorentz.Metric.sub_le_lorentzLength
#print axioms Lorentz.Metric.IsConformalTo.lorentzDist_le
#print axioms Lorentz.Metric.IsConformalTo.le_lorentzDist
#print axioms Lorentz.Schwarzschild.isFutureDirectedCurve_of_vStar
