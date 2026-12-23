import Lorentz.VacuumRestart

/-! Probe of T-loc-vacuum-restart: the restart against the fields `restart_future`, `restart_past` of the pinned
`Causal.CBG.Geometry`, by projection. No `sorry`; no axiom beyond the three standard ones. -/

open Lorentz Set TopologicalSpace Function Module
open scoped Manifold ContDiff

noncomputable section

universe u w

/-- The pre-geometry of the smooth Lorentzian structures whose metric is in the class `P`. -/
def classPreGeometry (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop) :
    Causal.CBG.PreGeometry.{u} where
  Str M _ := {s : LorentzStructure E ∞ ∞ M // s.InClass P}
  causality s := s.1.causality
  IsMor s t W f := s.1.IsMor t.1 W f

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop}

/-- For every `Geometry` over this pre-geometry the type of its field `restart_future` is inhabited by our theorem. -/
theorem probe_future (hP : LocalUniqueness.{u, u, w} E K P) (hK : finrank ℝ K + 1 = finrank ℝ E)
    (𝔊 : Causal.CBG.Geometry.{u}) (h : 𝔊.toPreGeometry = classPreGeometry E P) :
    type_of% (@Causal.CBG.Geometry.restart_future 𝔊) := by
  cases 𝔊
  dsimp only at h
  subst h
  intro M N _ _ _ _ _ _ _ _ s t U ψ S hψ hinj hGM hGN _ _ hSU hS hSU' hS' _ p q hp h310 hpq
  exact LorentzStructure.restart_future hP hK s.2 t.2 hψ hinj hGM hGN hSU hS hSU' hS' hp h310 hpq

theorem probe_past (hP : LocalUniqueness.{u, u, w} E K P) (hK : finrank ℝ K + 1 = finrank ℝ E)
    (𝔊 : Causal.CBG.Geometry.{u}) (h : 𝔊.toPreGeometry = classPreGeometry E P) :
    type_of% (@Causal.CBG.Geometry.restart_past 𝔊) := by
  cases 𝔊
  dsimp only at h
  subst h
  intro M N _ _ _ _ _ _ _ _ s t U ψ S hψ hinj hGM hGN _ _ hSU hS hSU' hS' _ p q hp h310 hpq
  exact LorentzStructure.restart_past hP hK s.2 t.2 hψ hinj hGM hGN hSU hS hSU' hS' hp h310 hpq

/-- For flat metrics the two fields have no hypothesis left. -/
theorem probe_flat (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (𝔊 : Causal.CBG.Geometry.{u}) (h : 𝔊.toPreGeometry = classPreGeometry (ℝ × F) (fun M _ _ _ g ↦ IsFlatMetric F M g)) :
    type_of% (@Causal.CBG.Geometry.restart_future 𝔊) ∧ type_of% (@Causal.CBG.Geometry.restart_past 𝔊) :=
  ⟨probe_future (localUniqueness_flat (K := F)) (by simp [finrank_prod, add_comm]) 𝔊 h,
    probe_past (localUniqueness_flat (K := F)) (by simp [finrank_prod, add_comm]) 𝔊 h⟩

#check @LocalUniqueness
#check @TimeOrientation.IsCommonDevelopment.sbierski_theorem_3_6
#print axioms probe_future
#print axioms probe_past
#print axioms probe_flat
#print axioms TimeOrientation.IsCommonDevelopment.exists_isMorOn_of_localUniqueness
#print axioms TimeOrientation.IsCommonDevelopment.sbierski_theorem_3_6
#print axioms LorentzStructure.restart_future
#print axioms LorentzStructure.restart_past
#print axioms LorentzStructure.causality_reverse
#print axioms LorentzStructure.isMor_reverse_iff
#print axioms LocalUniqueness.exists_isMorOn
#print axioms exists_doubleCone
#print axioms localUniqueness_flat
#print axioms sbierski_theorem_3_6_flat
#print axioms boost_halfSpace_theorem_3_6
#print axioms boost_halfSpace_restart
#print axioms not_localUniqueness_all
