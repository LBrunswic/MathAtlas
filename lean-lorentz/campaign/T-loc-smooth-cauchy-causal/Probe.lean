import Lorentz
import Lorentz.SmoothCauchyCausal

/-! Probe of T-loc-smooth-cauchy-causal: the definitions behind the statement, instances with no hypothesis left, the axioms. Run with `lake env lean`. -/

open Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace CauchyCausalProbe

open Lorentz

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} (τ : TimeOrientation g)

/-- The theorem with the definitions of « causal » and of a Cauchy surface unfolded, for a C¹ metric. -/
example [IsManifold 𝓘(ℝ, E) 2 M] [T2Space M] [SecondCountableTopology M] (hg : g.IsCkMetric 1) (hE : 2 ≤ finrank ℝ E) {S : Set M}
    (hS : ∀ (I : Set ℝ) (c : ℝ → M), τ.causality.Inextensible ⊤ I c → ∃! x, x ∈ c '' I ∩ S) (x y : M) (h : τ.causality.le ⊤ x y) (h' : τ.causality.le ⊤ y x) : x = y :=
  τ.isCausal_of_isCauchySurface (hg.isLocallyLipschitz_of_one_le le_rfl) hE hS h h'

/-- The circle: the count is on the image. -/
example : ∀ (I : Set ℝ) (c : ℝ → UnitAddCircle),
    (letI := circleChartedSpace; haveI := circle_isManifold_one; circleTime.causality).Inextensible ⊤ I c → ∃! x, x ∈ c '' I ∩ {0} := circleTime_isCauchySurface_not_isCausal.1

/-- The circle is a compact connected Hausdorff second countable space. -/
example : CompactSpace UnitAddCircle ∧ ConnectedSpace UnitAddCircle ∧ T2Space UnitAddCircle ∧ SecondCountableTopology UnitAddCircle :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- A closed manifold of dimension 4 with closed timelike curves: no Cauchy surface. -/
example := circleSphere_not_isCauchySurface 3 (by norm_num)

example := minkowskiTime_splitting (EuclideanSpace ℝ (Fin 3)) (by simp)

end CauchyCausalProbe

#check @Lorentz.TimeOrientation.isCausal_of_isCauchySurface
#print axioms Lorentz.TimeOrientation.causality_hasChronalDetourAt
#print axioms Lorentz.TimeOrientation.isCausal_of_isCauchySurface_of_pushUp
#print axioms Lorentz.TimeOrientation.isCausal_of_isCauchySurface
#print axioms Lorentz.TimeOrientation.splitting_of_isCauchySurface
#print axioms Lorentz.isLocalDiffeomorph_toCircle
#print axioms Lorentz.circleTime_causality
#print axioms Lorentz.circleTime_isCauchySurface_not_isCausal
#print axioms Lorentz.exists_circle_isCauchySurface_not_isCausal
#print axioms Lorentz.circleProduct_not_isCauchySurface
#print axioms Lorentz.circleSphere_not_isCauchySurface
#print axioms Lorentz.minkowskiTime_splitting
