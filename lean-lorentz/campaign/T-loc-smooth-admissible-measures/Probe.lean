import Lorentz
import Lorentz.AdmissibleMeasures

/-! Probe for T-loc-smooth-admissible-measures: axioms, and the definition of an admissible measure read off. -/

open Set MeasureTheory

#print axioms Lorentz.TimeOrientation.mesure_dieckmann_Lorentz
#print axioms Lorentz.TimeOrientation.mesure_dieckmann_Lorentz_of_isLocallyLipschitz
#print axioms Lorentz.TimeOrientation.exists_admissible_of_distinguishing
#print axioms Lorentz.TimeOrientation.admissible_of_frontier_null
#print axioms Lorentz.TimeOrientation.eq_of_stronglyCausal
#print axioms Lorentz.admissiblePast_of_frontier
#print axioms Lorentz.measure_eq_zero_of_ball_disjoint
#print axioms Lorentz.volume_frontier_past_future
#print axioms Lorentz.exists_measure_frontier_null
#print axioms Lorentz.minkowskiTime_exists_admissible
#print axioms Lorentz.exists_not_admissible_of_points
#print axioms Lorentz.interior_diamond_lightlike

/-- `defi:mesure_dieckmann`, past, in the words of the print. -/
example {M : Type*} [TopologicalSpace M] [MeasurableSpace M] (C : Causal.Causality M) (μ : Measure M) : C.AdmissiblePast μ ↔ μ.Regular ∧ μ univ < ⊤ ∧
    (∀ p q, C.le ⊤ p q ∧ p ≠ q → 0 < μ (C.Jminus ⊤ {q} \ C.Jminus ⊤ {p})) ∧ ∀ A : Set M, μ (C.Jminus ⊤ A \ C.Kminus ⊤ A) = 0 :=
  ⟨fun h ↦ ⟨h.regular, h.finite, fun _ _ hpq ↦ h.pos hpq.1 hpq.2, h.null⟩, fun h ↦ ⟨h.1, h.2.1, fun _ _ h1 h2 ↦ h.2.2.1 _ _ ⟨h1, h2⟩, h.2.2.2⟩⟩

/-- `defi:mesure_dieckmann`, future. -/
example {M : Type*} [TopologicalSpace M] [MeasurableSpace M] (C : Causal.Causality M) (μ : Measure M) : C.AdmissibleFuture μ ↔ μ.Regular ∧ μ univ < ⊤ ∧
    (∀ p q, C.le ⊤ p q ∧ p ≠ q → 0 < μ (C.Jplus ⊤ {p} \ C.Jplus ⊤ {q})) ∧ ∀ A : Set M, μ (C.Jplus ⊤ A \ C.Kplus ⊤ A) = 0 :=
  ⟨fun h ↦ ⟨h.regular, h.finite, fun _ _ hpq ↦ h.pos hpq.1 hpq.2, h.null⟩, fun h ↦ ⟨h.1, h.2.1, fun _ _ h1 h2 ↦ h.2.2.1 _ _ ⟨h1, h2⟩, h.2.2.2⟩⟩
