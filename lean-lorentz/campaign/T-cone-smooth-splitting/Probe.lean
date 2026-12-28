import Lorentz.ConeSplitting

open Set Module
open scoped Manifold ContDiff

namespace Lorentz

#print axioms exists_unit_field
#print axioms IsMaximalFlow.eq_univ_of_proper
#print axioms RegularLevel.contMDiff_of_val
#print axioms exists_diffeomorph_of_flow
#print axioms exists_isConeSplitting
#print axioms Causal.ConePair.exists_smooth_splitting
#print axioms Causal.ConePair.exists_smooth_splitting_timelike
#print axioms IsConeSplitting.isHyperbolic
#print axioms IsConeSplitting.lt
#print axioms TimeOrientation.exists_smooth_splitting
#print axioms slope_splitting
#print axioms forkField_isHyperbolic
#print axioms fork_splitting
#print axioms fork_no_causal_splitting
#check @Causal.ConePair.exists_smooth_splitting

universe u v w

/-- Corollary 1.8 as printed: `C` a hyperbolic closed cone field with nowhere empty cones, `N` a smooth manifold, the first component steep. -/
example {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SigmaCompactSpace M] {d : ℕ} (hd : finrank ℝ E = d + 1) (C : Causal.ClosedConeField E M) (hC : C.IsHyperbolic) (hne : ∀ x, (Causal.coneAt C.carrier x).Nonempty) :
    ∃ (N : Type v) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) N) (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ N)
      (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))⟯ (ℝ × N)) (ρ : M → ℝ), IsProperMap ρ ∧ Causal.IsSteep C ρ fun x ↦ (ψ x).1 := by
  obtain ⟨Ω, h1, -⟩ := hC.exists_enlargement
  obtain ⟨R, ψ, h⟩ := (Causal.ConePair.ofClosed C).exists_smooth_splitting (K := EuclideanSpace ℝ (Fin d)) hne hC Ω h1 (by rw [finrank_euclideanSpace_fin, hd])
  obtain ⟨-, ρ, -, h2, h3⟩ := h.steep
  exact ⟨R.Carrier, inferInstance, inferInstance, inferInstance, ψ, ρ, h2, by rw [show (fun x ↦ (ψ x).1) = R.f from funext h.time]; exact h3⟩

end Lorentz
