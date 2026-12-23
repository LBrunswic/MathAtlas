import CausalScaffold.MinimalitySubset
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
open Causal TopologicalSpace
#print axioms twoTrackLine_le_iff
#print axioms twoTrackLine_absolutelyMinimal
#print axioms twoTrackLine_not_absolutelyMinimalOn
#print axioms exists_absolutelyMinimal_not_on_of_locPathConnected
#print axioms exists_absolutelyMinimal_not_on_of_t35
#print axioms forall_absolutelyMinimalOn_iff_isClopen_of_locPathConnected
#print axioms forall_absolutelyMinimalOn_iff_isClopen_of_t35
#print axioms Precausality.AbsolutelyMinimal.absolutelyMinimalOn_of_clopen_basis
#print axioms exists_not_isClosed_forall_absolutelyMinimalOn
#print axioms sierpinski_forall_absolutelyMinimalOn
-- Euclidean spaces are in both classes
example (n : ℕ) (U : Opens (EuclideanSpace ℝ (Fin n))) (hU : ¬ IsClosed (U : Set (EuclideanSpace ℝ (Fin n)))) :=
  exists_absolutelyMinimal_not_on_of_locPathConnected U hU
example (n : ℕ) (U : Opens (EuclideanSpace ℝ (Fin n))) (hU : ¬ IsClosed (U : Set (EuclideanSpace ℝ (Fin n)))) :=
  exists_absolutelyMinimal_not_on_of_t35 U hU
-- Hausdorff topological manifolds
example {M : Type*} [TopologicalSpace M] [T2Space M] (n : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (U : Opens M) (hU : ¬ IsClosed (U : Set M)) :
    ∃ P : Precausality M, P.AbsolutelyMinimal ∧ ¬ P.AbsolutelyMinimalOn U := by
  have := ChartedSpace.locPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨P, -, h⟩ := exists_absolutelyMinimal_not_on_of_locPathConnected U hU
  exact ⟨P, h⟩
