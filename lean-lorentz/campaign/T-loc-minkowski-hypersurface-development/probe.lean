import Lorentz.HypersurfaceDevelopment
import Lorentz.QuasilinearEquation.Examples
open Lorentz Quasilinear Set TopologicalSpace
open scoped Manifold ContDiff
-- `hDm` of the consumers is discharged: the terms elaborate with the hypothesis filled in.
set_option maxSynthPendingDepth 3
section
universe u v w
variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] (D : WaveData g K Sig) [PreconnectedSpace Sig]
  (hsub : IsSubluminal g) (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2))
  (hac : (minkowskiTime X).causality.IsAcausal D.surface)
#check fun hex ↦ D.ers_theorem_4_79 (F := F) hsub hg hac hex (D.hDm_of_isAcausal hac)
#check fun hex ↦ D.ers_theorem_4_80 (F := F) hsub hg hac hex (D.hDm_of_isAcausal hac)
#check fun hex ↦ D.ers_theorem_4_79_printed (F := F) hsub hg hac hex (D.hDm_printed_of_isAcausal hac)
#check fun hex ↦ D.ers_theorem_4_80_printed (F := F) hsub hg hac hex (D.hDm_printed_of_isAcausal hac)
-- the hypotheses of `WaveData.exists_isDevelopmentIn` hold for the flat data of the package
example (U : Opens (ℝ × X)) (hU : (exData X).surface ⊆ U) : ∃ W, Minkowski.IsDevelopmentIn (exData X).surface U W :=
  (exData X).exists_isDevelopmentIn (exData_isAcausal X) hU
-- dimension 0 of `F`
example (U : Opens (ℝ × EuclideanSpace ℝ (Fin 0))) (hU : cap (EuclideanSpace ℝ (Fin 0)) ⊆ U) : ∃ W, Minkowski.IsDevelopmentIn (cap (EuclideanSpace ℝ (Fin 0))) U W := cap_isDevelopmentIn hU
end
#print axioms graphBox_isCauchySurfaceOn
#print axioms minkowskiTime_not_isFutureEnd_of_inextensible
#print axioms minkowskiTime_not_isPastEnd_of_inextensible
#print axioms exists_graph_of_isAcausal
#print axioms exists_isDevelopmentIn_of_isAcausal
#print axioms isOpen_snd_range_of_immersion
#print axioms exists_isDevelopmentIn_of_immersion
#print axioms Metric.IsSpacelikeHypersurface.exists_isDevelopmentIn
#print axioms exists_isDevelopmentIn_iff
#print axioms Minkowski.IsDevelopmentIn.globallyHyperbolic
#print axioms Quasilinear.WaveData.exists_isDevelopmentIn
#print axioms Quasilinear.WaveData.hDm_of_isAcausal
#print axioms Quasilinear.WaveData.hDm_printed_of_isAcausal
#print axioms cap_isDevelopmentIn
#print axioms cap_isDevelopmentIn_thin
#print axioms cap_isBounded
#print axioms cap_not_isClosed
#print axioms cap_not_affine
#print axioms cap_isSpacelikeHypersurface
#print axioms nullTangent_isDevelopmentIn
#print axioms nullTangent_isAcausal
#print axioms nullTangent_not_isSpacelikeHypersurface
#print axioms segment_not_isDevelopmentIn
