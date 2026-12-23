import Lorentz.InteriorChart
import Lorentz.RegularFlowCharts

open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

namespace Lorentz.Schwarzschild

#print axioms norm_sq_eq_spacePart
#print axioms mem_doubleCone67_iff
#print axioms isCompact_closedDoubleCone67
#print axioms exists_way_down
#print axioms TimeOrientation.IsPiecewiseTimelike.exists_concat
#print axioms exists_intIso_dist_lt
#print axioms exists_forall_meets
#print axioms ExitChart.exists_segment
#print axioms ExitChart.exists_segment_below
#print axioms ExitChart.exists_future_subset_doubleCone
#print axioms StepOneChart.sSup_lt
#print axioms InteriorExit.exists_stepOneChart
#check @exists_forall_meets
#check @InteriorExit.exists_stepOneChart

universe u v
variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gM : Metric E' M} {ι : Interior d m → M} {γ : ℝ → Interior d m} {γ' : ℝ → M} {μ ε ρ δ : ℝ} {ψ : OpenPartialHomeomorph M (CoordSpace d)}

/-- `StepOneChart` gives the chart that `spacelikeDiam_lt_top_of_boundaryChart` asks for. -/
example (h : StepOneChart gM ι γ γ' μ ε ρ δ ψ) : IsBoundaryChart gM ι ψ ε (-(19 / 20 * ε)) (_root_.Metric.ball 0 (ρ + δ)) :=
  have hε := h.eps_pos
  ⟨h.contMDiffOn, h.contMDiffOn_symm, h.mem_target, _root_.Metric.isOpen_ball, h.bounds, ⟨by linarith, by linarith⟩, fun x hx h0 ↦ (h.slab x hx h0).imp fun _ hp ↦ hp.2⟩

/-- The hypotheses `h3`, `h4`, `h25` of `spacelikeDiam_lt_top_of_boundaryChart` (`Lorentz.RegularFlowCharts.Assembly`), copied: `b = -19/20 ε`,
`P = ball 0 (ρ + δ)`, `P₀ = closedBall 0 ρ`, `w = γ(-μ)`. -/
example (h : StepOneChart gM ι γ γ' μ ε ρ δ ψ) :
    (-(19 / 20 * ε) ∈ Ioo (-ε) ε ∧ ∀ x ∈ ψ.target, x 0 ≤ -(19 / 20 * ε) → ψ.symm x ∈ range ι) ∧
    (IsPreconnected (_root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ + δ)) ∧ IsCompact (_root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) ∧
      _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ⊆ _root_.Metric.ball 0 (ρ + δ)) ∧
    (∀ x ∈ ψ.target, x 0 ≤ -(19 / 20 * ε) → ∃ p, (intTime d m).causality.lt ⊤ p (γ (-μ)) ∧ ι p = ψ.symm x) ∧
    (∀ y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ + δ), ∃ s ∈ Ioo (-ε) ε, ψ.symm (flowPoint s y) ∉ range ι) ∧
    ∀ p, (intTime d m).causality.lt ⊤ (γ (-μ)) p → ι p ∈ ψ.source ∧ spacePart d (ψ (ι p)) ∈ _root_.Metric.closedBall 0 ρ ∧
      ∀ s ∈ Ioc (-ε) (ψ (ι p) 0), ψ.symm (flowPoint s (spacePart d (ψ (ι p)))) ∈ range ι :=
  have hε := h.eps_pos
  ⟨⟨⟨by linarith, by linarith⟩, fun x hx h0 ↦ (h.slab x hx h0).imp fun _ hp ↦ hp.2⟩,
    ⟨(convex_ball _ _).isPreconnected, isCompact_closedBall _ _, _root_.Metric.closedBall_subset_ball (by linarith [h.delta_pos])⟩, h.slab, h.leaves,
    fun p hp ↦ ⟨(h.future p hp).1, _root_.Metric.ball_subset_closedBall (h.future p hp).2, h.below p hp⟩⟩

end Lorentz.Schwarzschild
