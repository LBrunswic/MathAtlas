import Lorentz.MinkowskiComparison
import Lorentz.ChronalNeighbours
import Causal.TimelikeHomotopy

/-! Probe of T-lor-minkowski-comparison: the instances asked for, and the axioms. -/

open Set TopologicalSpace Module

namespace Lorentz

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! The five properties the target provides, as the ladder's definitions. -/

example [FiniteDimensional ℝ F] : (minkowskiTime F).causality.GloballyHyperbolic :=
  minkowskiTime_globallyHyperbolic
example : (minkowskiTime F).causality.StronglyCausal := minkowskiTime_stronglyCausal F
example : (minkowskiTime F).causality.CausallyArcConnected :=
  (minkowskiTime F).causality_causallyArcConnected
example : (minkowskiTime F).causality.AbsolutelyMinimal :=
  (minkowskiTime F).causality_absolutelyMinimal
example : (minkowskiTime F).causality.ChronalNeighbours :=
  (minkowskiTime F).causality_chronalNeighbours

/-! Transfer from lean-causal, by the equality. -/

example (n : ℕ) : (minkowskiTime (EuclideanSpace ℝ (Fin n))).causality.GloballyHyperbolic := by
  rw [minkowskiTime_causality_eq_minkowski]; exact Causal.minkowski_globallyHyperbolic

/-! The consumer: `IsCausalIso.futureOneConnectedOn_iff` applies, on every open set. -/

example [FiniteDimensional ℝ F] {n : ℕ} (hn : finrank ℝ F = n) (W : Opens (ℝ × F)) :
    ∃ e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (minkowskiTime F).causality.FutureOneConnectedOn W ↔
        (Causal.minkowski n).FutureOneConnectedOn ((spaceIsometryHomeo e).opensCongr W) :=
  let ⟨e, he⟩ := minkowskiTime_isCausalIso_minkowski hn
  ⟨e, he.futureOneConnectedOn_iff⟩

example [FiniteDimensional ℝ F] (h : (Causal.minkowski (finrank ℝ F)).FutureOneConnected) :
    (minkowskiTime F).causality.FutureOneConnected :=
  let ⟨_, he⟩ := minkowskiTime_isCausalIso_minkowski (F := F) rfl
  he.futureOneConnected_iff.2 h

/-! The equality on an open set that is not convex: the plane minus the origin. -/

def punctured : Opens (ℝ × ℝ) := ⟨{0}ᶜ, isOpen_compl_singleton⟩

example (x y : ℝ × ℝ) : (minkowskiTime ℝ).causality.le punctured x y ↔
    Causal.staticLe (punctured : Set (ℝ × ℝ)) x y := minkowskiTime_le_iff_staticLe

/-- The null line through the removed point is cut: `(-1, -1) ≤ (1, 1)` in the plane, not in the
punctured plane. So the relations over `U` are not the cone restricted to `U`. -/
example : (minkowskiTime ℝ).causality.le ⊤ (-1, -1) (1, 1) ∧
    ¬ (minkowskiTime ℝ).causality.le punctured (-1, -1) (1, 1) := by
  refine ⟨minkowskiTime_le_iff.2 (by norm_num), fun h ↦ ?_⟩
  obtain ⟨-, γ, h1, h2, h3⟩ := minkowskiTime_le_iff_staticLe.1 h
  simp only at h1 h2
  have a := h3.lip (-1) (by norm_num) 0 (by norm_num)
  have b := h3.lip 0 (by norm_num) 1 (by norm_num)
  rw [h1, Real.dist_eq] at a
  rw [h2, Real.dist_eq] at b
  norm_num at a b
  have h0 : γ 0 = 0 := by
    rw [abs_le] at a b
    linarith
  have := h3.mem 0 (by norm_num)
  rw [h0] at this
  exact this rfl

#print axioms minkowskiTime_causality_eq_staticCausality
#print axioms minkowskiTime_causality_eq_minkowski
#print axioms minkowskiTime_isCausalIso
#print axioms minkowskiTime_isCausalIso_minkowski
#print axioms minkowskiTime_stronglyCausal
#print axioms minkowskiTime_pushUp
#print axioms staticCausality_le_iff_of_convex
#print axioms staticCausality_lt_iff_of_convex

end Lorentz
