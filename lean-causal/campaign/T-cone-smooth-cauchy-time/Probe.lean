import Causal.Cone.Time.Cauchy
import Causal.Model.ConeFieldTime
open Causal
open scoped Manifold ContDiff
/-- On a `C^∞` manifold the `C¹` instance is found. -/
example {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] (P : ConePair E M)
    (hne : ∀ x, (coneAt P.causal.carrier x).Nonempty) (Ω : OpenConeField E M) (h : P.causal.carrier ⊆ Ω.carrier)
    (hΩ : (ClosedConeField.hull Ω.carrier).IsHyperbolic) :
    ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ T ∧ P.causality.IsCauchyTimeFunction T := by
  obtain ⟨T, h1, -, -, -, h2, -⟩ := exists_smooth_cauchyTimeFunction_of_stable (n := ∞) (by exact_mod_cast le_top) le_rfl P
    (fun _ ↦ ⟨Ω, h, hΩ⟩) hne (.of_enlargement h hΩ)
  exact ⟨T, h1, h2⟩
#print axioms exists_contMDiff_isProperMap
#print axioms exists_isSteep
#print axioms IsSteep.isHyperbolic
#print axioms exists_isSteep_iff
#print axioms ClosedConeField.IsHyperbolic.of_enlargement
#print axioms ClosedConeField.exists_ne_coneLe
#print axioms ClosedConeField.exists_ne_coneLe_left
#print axioms IsSteep.isTimeFunction
#print axioms IsSteep.isCauchyTimeFunction
#print axioms IsSteep.isCauchySurface_level
#print axioms exists_smooth_cauchyTimeFunction
#print axioms exists_smooth_cauchyTimeFunction_of_stable
#print axioms slopePair_isHyperbolic
#print axioms slope_one_cauchyTimeFunction_minkowski
#print axioms slope_one_cauchyTimeFunction_ofClosed
