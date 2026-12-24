import Lorentz.FlrwInextendible

namespace Lorentz.WarpedProduct

#print axioms isSettingManifold_flrwSphere
#print axioms flrwSphere_isPastCkInextendible
#print axioms sbierski_theorem_1_5
#print axioms sbierski_theorem_1_5_instance
#print axioms dustScale_particleHorizons
#print axioms constScale_particleHorizons
#print axioms not_isPastCkInextendible_constScale
#check @sbierski_theorem_1_5
#check @flrwSphere_isPastCkInextendible
#print Lorentz.TimeOrientation.IsPastCkInextendible
#print NoParticleHorizons

/-- The scale factor of `dustTime` satisfies the other printed hypotheses: only the horizons exclude it. -/
example : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ (2 / 3 : ℝ)) (Set.Ioi 0) ∧ (∀ t ∈ Set.Ioi (0 : ℝ), 0 < t ^ (2 / 3 : ℝ)) ∧
    Filter.Tendsto (fun t : ℝ ↦ t ^ (2 / 3 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine ⟨contDiffOn_dustScale 2, fun t ht ↦ Real.rpow_pos_of_pos ht _, ?_⟩
  have := (Real.continuous_rpow_const (q := 2 / 3) (by norm_num)).tendsto 0
  rw [Real.zero_rpow (by norm_num)] at this
  exact this.mono_left nhdsWithin_le_nhds

end Lorentz.WarpedProduct
