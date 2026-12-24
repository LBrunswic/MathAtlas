import Lorentz
import Lorentz.SmoothGeroch

/-! Probe of T-loc-smooth-geroch-splitting: the definitions behind the statement, clause by clause; the axioms. Run with `lake env lean`. -/

open Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace GerochProbe

open Lorentz

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] [T2Space M] {g : Metric E M} (τ : TimeOrientation g)

/-- `def:globally_hyperbolic`: causal, with compact `J(p, q)`. -/
example : τ.causality.GloballyHyperbolic ↔ τ.causality.IsCausal ∧ ∀ p q : M, IsCompact (τ.causality.diamond ⊤ p q) := Iff.rfl

/-- `def:cauchy_surface` (DEC-14): every inextensible causal curve meets `S` in exactly one point. -/
example (S : Set M) : τ.causality.IsCauchySurface S ↔ ∀ (I : Set ℝ) (c : ℝ → M), τ.causality.Inextensible ⊤ I c → ∃! x, x ∈ c '' I ∩ S := Iff.rfl

/-- The statement of `theo:geroch_mr`, (i) ⇒ (ii) and the last sentence, with nothing hidden. -/
example [IsManifold 𝓘(ℝ, E) ∞ M] [SecondCountableTopology M] (hg : g.IsCkMetric ∞)
    (hG : τ.causality.IsCausal ∧ ∀ p q : M, IsCompact (τ.causality.diamond ⊤ p q)) :
    (∃ S : Set M, ∀ (I : Set ℝ) (c : ℝ → M), τ.causality.Inextensible ⊤ I c → ∃! x, x ∈ c '' I ∩ S) ∧
      ∀ S : Set M, (∀ (I : Set ℝ) (c : ℝ → M), τ.causality.Inextensible ⊤ I c → ∃! x, x ∈ c '' I ∩ S) → Nonempty (M ≃ₜ S × ℝ) :=
  τ.geroch_mr_i_imp_ii hg hG

/-- On a non-empty globally hyperbolic manifold a Cauchy surface is not empty, so the statement is not about `S = ∅`. -/
example [IsManifold 𝓘(ℝ, E) ∞ M] [SecondCountableTopology M] [Nonempty M] (hG : τ.causality.GloballyHyperbolic) {S : Set M} (hS : τ.causality.IsCauchySurface S) : S.Nonempty := by
  obtain ⟨ψ, -⟩ := τ.exists_isCauchySplitting hG.1 hS
  exact ⟨_, (ψ.symm (Classical.arbitrary M)).1.2⟩

/-- A concrete instance with no hypothesis left: the Minkowski space of dimension 4. -/
example : ∃ S : Set (ℝ × EuclideanSpace ℝ (Fin 3)), (minkowskiTime (EuclideanSpace ℝ (Fin 3))).causality.IsCauchySurface S ∧ Nonempty ((ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₜ S × ℝ) :=
  have h := minkowskiTime_homeomorph_of_isCauchySurface (EuclideanSpace ℝ (Fin 3))
  ⟨_, h.1, (h.2 _ h.1).2⟩

/-- The FLRW instance: the hypotheses on `a(t) = t` hold. -/
example : ContinuousOn (id : ℝ → ℝ) (WarpedProduct.posLine : Set ℝ) ∧ ∀ t ∈ WarpedProduct.posLine, 0 < (id : ℝ → ℝ) t := ⟨continuousOn_id, fun _ h ↦ h⟩

end GerochProbe

#check @Lorentz.TimeOrientation.geroch_mr_i_imp_ii
#print axioms Lorentz.TimeOrientation.exists_complete_flow
#print axioms Lorentz.TimeOrientation.causality_hasChronalCausalFlow
#print axioms Lorentz.TimeOrientation.exists_isCauchySplitting
#print axioms Lorentz.TimeOrientation.isClosed_of_isCauchySurface
#print axioms Lorentz.TimeOrientation.nonempty_homeomorph_isCauchySurface
#print axioms Lorentz.TimeOrientation.exists_chart_isCauchySurface
#print axioms Lorentz.TimeOrientation.exists_isCauchyTimeFunction
#print axioms Lorentz.TimeOrientation.exists_isCauchySurface
#print axioms Lorentz.TimeOrientation.geroch_mr_of_isLocallyLipschitz
#print axioms Lorentz.TimeOrientation.geroch_mr_i_imp_ii
#print axioms Lorentz.TimeOrientation.geroch_mr_i_imp_ii_of_connected
#print axioms Lorentz.minkowskiTime_homeomorph_of_isCauchySurface
#print axioms Lorentz.flrwSphere_homeomorph_of_isCauchySurface
