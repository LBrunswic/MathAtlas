import Lorentz.SpacelikeDiameter

/-! Probe for T-loc-spacelike-diameter-finite: axioms, and the statements read off the definitions. -/

open Set Lorentz
open scoped Manifold ContDiff

#print axioms Lorentz.sbierski_theorem_5_3
#print axioms Lorentz.exists_hypersurfaceDiam_le
#print axioms Lorentz.exists_subsetDiam_lt_top_spacelikeDiam_eq_top
#print axioms Lorentz.TimeOrientation.spacelikeDiam
#print axioms Lorentz.Metric.IsRegularFlowChart
#print axioms Lorentz.Metric.arcLength_inducedSpeed_eq
#print axioms Lorentz.Metric.hypersurfaceDiam_eq_of_range_eq
#print axioms Lorentz.TimeOrientation.IsCauchyHypersurface.val_mfderiv_nonneg
#print axioms Lorentz.TimeOrientation.IsCauchyHypersurface.preconnectedSpace
#print axioms Lorentz.Metric.IsFlowLineChart.exists_graph
#print axioms Lorentz.Metric.IsFlowLineChart.pathDiam_preimage_le
#print axioms Lorentz.Metric.IsFlowLineChart.inextendible_of_bounded
#print axioms Lorentz.pathDiam_univ_le_sum
#print axioms Lorentz.minkowski_spacelikeDiam
#print axioms Lorentz.exists_spacelikeDiam_pos_lt_top
#print axioms Lorentz.pathEDist_smoothStep_eq_zero
#print axioms Lorentz.pathDiam_eq_ediam_of_convex
#print axioms Lorentz.IsMaximalFlowLine.not_isEnd
#print axioms Lorentz.exists_isMaximalFlowLine

section

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}

/-- Definition 5.1, unfolded: for each Cauchy hypersurface and two of its points, the infimum of the printed lengths is at most `diam_s`. -/
example {τ : TimeOrientation g} {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type v} [TopologicalSpace Sig] [ChartedSpace F Sig]
    {ι : Sig → M} (h : τ.IsCauchyHypersurface F ι) (p q : Sig) :
    (⨅ (γ : ℝ → Sig) (_ : IsPiecewiseContMDiff F ∞ (Icc 0 1) γ ∧ γ 0 = p ∧ γ 1 = q), ENNReal.ofReal (∫ s in (0 : ℝ)..1,
      √(g.val (ι (γ s)) (Metric.velocityOn (E := E) (fun s ↦ ι (γ s)) (Icc 0 1) s) (Metric.velocityOn (E := E) (fun s ↦ ι (γ s)) (Icc 0 1) s))))
      ≤ τ.spacelikeDiam := by
  refine le_trans ?_ ((pathEDist_le_pathDiam (mem_univ p) (mem_univ q)).trans h.hypersurfaceDiam_le_spacelikeDiam)
  refine le_pathEDist fun γ hγ ↦ (iInf₂_le γ ⟨hγ.piecewise, hγ.source, hγ.target⟩).trans (le_of_eq ?_)
  exact (Metric.arcLength_inducedSpeed_eq h.isEmbeddedHypersurface.contMDiff hγ.piecewise).symm

/-- Definition 5.2, the domain. -/
example {d : ℕ} {ψ : OpenPartialHomeomorph M (CoordSpace d)} (h : g.IsRegularFlowChart ψ) :
    ∃ (B : Set (EuclideanSpace ℝ (Fin d))) (I : EuclideanSpace ℝ (Fin d) → Set ℝ),
      (∀ x, x ∈ ψ.target ↔ ∃ y ∈ B, ∃ s ∈ I y, flowPoint s y = x) ∧ (∀ y ∈ B, IsOpen (I y) ∧ (I y).OrdConnected ∧ (I y).Nonempty) ∧
        IsPreconnected B := by
  obtain ⟨B, I, h1, h2⟩ := h
  refine ⟨B, I, fun x ↦ ?_, fun y hy ↦ ⟨h1.isOpen y hy, h1.ordConnected y hy, h1.nonempty y hy⟩, isPreconnected_of_pathDiam_lt_top h2⟩
  rw [h1.target_eq]; simp

end
