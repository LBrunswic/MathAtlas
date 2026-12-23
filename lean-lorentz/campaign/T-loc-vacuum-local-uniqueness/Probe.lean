import Lorentz.VacuumUniqueness

#print axioms Lorentz.Metric.val_mfderiv_of_pullField_eq
#print axioms Lorentz.Metric.IsSpacelikeHypersurface.exists_isometry_of_sameDataAt
#print axioms Lorentz.Metric.IsSpacelikeHypersurface.exists_isometry_of_sameDataAt_of_isInducing
#print axioms Lorentz.Metric.IsSpacelikeHypersurface.eventually_sameDataAt_iff_exists_isometry
#print axioms Lorentz.vacuumLocalUniqueness
#print axioms Lorentz.vacuumCommonDevelopment
#print axioms Lorentz.vacuum_dataLocalUniqueness
#print axioms Lorentz.vacuumLocalTheory_iff_exists
#print axioms Lorentz.GHD.exists_isCGHD
#print axioms Lorentz.GHD.exists_isCGHDIn
#print axioms Lorentz.GHD.exists_isExtension
#print axioms Lorentz.GHD.existsUnique_isMCGHD
#print axioms Lorentz.GHD.exists_maximal_isCGHD
#print axioms Lorentz.GHD.IsCGHDIn.exists_larger
#print axioms Lorentz.GHD.IsMCGHD.not_corresponding
#print axioms Lorentz.GHD.consequences_of_not_isExtension
#print axioms Lorentz.GHD.exists_isMGHD
#print axioms Lorentz.GHD.existsUnique_isometryClass_of_ghd
#print axioms Lorentz.VacuumDevelopmentExists.exists_isMGHD
#print axioms Lorentz.diffAt_comp_opens_val
#print axioms Lorentz.Metric.IsSpacelikeHypersurface.comp_opens_val
#print axioms Lorentz.Metric.IsSpacelikeHypersurface.secondFundamentalForm_comp_opens_val
#print axioms Lorentz.TimeOrientation.IsDevelopmentOf.le_of_isMorOn
#print axioms Lorentz.Kasner.Slice
#print axioms Lorentz.Kasner.time
#print axioms Lorentz.Kasner.sliceMap
#print axioms Lorentz.Kasner.sliceMap_apply
#print axioms Lorentz.Kasner.diffAt_sliceMap
#print axioms Lorentz.Kasner.form_sliceMap
#print axioms Lorentz.Kasner.slice_isSpacelikeHypersurface
#print axioms Lorentz.Kasner.slice_secondFundamentalForm
#print axioms Lorentz.Kasner.ball
#print axioms Lorentz.Kasner.ballMap
#print axioms Lorentz.Kasner.logChart
#print axioms Lorentz.Kasner.properChart
#print axioms Lorentz.Kasner.properChart_apply
#print axioms Lorentz.Kasner.mem_logCone
#print axioms Lorentz.Kasner.mem_properCone
#print axioms Lorentz.Kasner.cones_not_le
#print axioms Lorentz.Kasner.range_ballMap
#print axioms Lorentz.Kasner.ball_isSpacelikeHypersurface
#print axioms Lorentz.Kasner.contMDiff_ballMap
#print axioms Lorentz.Kasner.isEmbedding_ballMap
#print axioms Lorentz.Kasner.exists_isDevelopmentOf
#print axioms Lorentz.Kasner.ballData
#print axioms Lorentz.Kasner.ballData_metric
#print axioms Lorentz.Kasner.ballData_second
#print axioms Lorentz.Kasner.ghd
#print axioms Lorentz.Kasner.le_of_ghd_isExtension
#print axioms Lorentz.Kasner.exists_two_developments
#print axioms Lorentz.Kasner.riemann_ghd_ne_zero
#print axioms Lorentz.Kasner.not_exists_isometry_of_ne
#print axioms Lorentz.Kasner.instance_two_thirds
#print axioms Lorentz.minkowskiGHD_isMGHD_of_uniqueness
#print axioms Lorentz.minkowski_vacuum_isUniversal_of_uniqueness
#print axioms Lorentz.minkowskiGHD_halfSpace_exists_larger

/-! The theorems of `Lorentz/Ricci/Vacuum.lean`, `Lorentz/InitialData.lean`, `Lorentz/CommonDevelopments.lean` and `Lorentz/Constraints/Development.lean` that take
the uniqueness as a hypothesis: each hypothesis is discharged. The word after `#check` is a proof term. -/

section
open Lorentz Module
universe u w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [FiniteDimensional ℝ K] (hK : finrank ℝ K + 1 = finrank ℝ E) {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (hF : finrank ℝ F + 1 = finrank ℝ (ℝ × F))
#check vacuumGeometry (vacuumLocalUniqueness (E := E) (K := K)) hK
#check fun {M₀} [TopologicalSpace M₀] [T2Space M₀] [ConnectedSpace M₀] {s₀ : (vacuumPreGeometry E).Str M₀} ↦
  vacuum_exists_common_extension (s₀ := s₀) (vacuumLocalUniqueness (E := E) (K := K)) hK
#check fun {M₀} [TopologicalSpace M₀] [T2Space M₀] [ConnectedSpace M₀] {s₀ : (vacuumPreGeometry E).Str M₀} ↦
  vacuum_exists_isUniversal (s₀ := s₀) (vacuumLocalUniqueness (E := E) (K := K)) hK
#check @vacuum_jetClass_exists_common_extension E _ _ _ K _ _ _
#check fun {Sig : Type u} [TopologicalSpace Sig] [ConnectedSpace Sig] [ChartedSpace K Sig] [IsManifold (modelWithCornersSelf ℝ K) ((⊤ : ℕ∞) : WithTop ℕ∞) Sig]
    {N₀ : Causal.CBG.DataDev (vacuumPreGeometry E) Sig} ↦
  And.intro (@vacuum_jetClass_exists_common_extension E _ _ _ K _ _ _ Sig _ _ _ _ N₀ vacuumLocalUniqueness hK)
    (@vacuum_jetClass_exists_isUniversalIn E _ _ _ K _ _ _ Sig _ _ _ _ N₀ vacuumLocalUniqueness hK)
#check fun {Sig : Type u} [TopologicalSpace Sig] [ConnectedSpace Sig] [ChartedSpace K Sig] [IsManifold (modelWithCornersSelf ℝ K) ((⊤ : ℕ∞) : WithTop ℕ∞) Sig]
    {M₀ : Type u} [TopologicalSpace M₀] [T2Space M₀] [ConnectedSpace M₀] {s₀ : (vacuumPreGeometry E).Str M₀} {ι₀ : Sig → M₀} ↦
  vacuum_paperDev_exists_maximal (s₀ := s₀) (ι₀ := ι₀) (vacuumLocalUniqueness (E := E) (K := K)) hK
#check minkowski_vacuum_isUniversal (F := F) vacuumLocalUniqueness
#check minkowski_isMaximalGHD (F := F) (vacuumCommonDevelopment hF)
end
