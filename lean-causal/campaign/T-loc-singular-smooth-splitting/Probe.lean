import Causal.Remarks.SingularSplit
import Causal.Remarks.SingularSmoothTime.Models

/-! Probe of `T-loc-singular-smooth-splitting`: axioms, instances with a singular line, module check. Not built by lake. -/

open Causal Causal.SingularSmooth Causal.SingularCone Causal.SingularSmoothTime Causal.SmoothSplit Causal.SingularSplit Causal.MassAModelsInstance Set
open scoped Manifold ContDiff

noncomputable section

#print axioms Causal.ContDiffOn.exists_localFlow
#print axioms Causal.SmoothSplit.contDiffOn_chartField_infty
#print axioms Causal.SmoothSplit.exists_contMDiffOn_of_isMIntegralCurve
#print axioms Causal.SmoothSplit.contMDiff_uncurry_of_isMIntegralCurve
#print axioms Causal.SmoothSplit.contMDiff_dT
#print axioms Causal.SmoothSplit.hasDerivAt_of_comp_smulRight'
#print axioms Causal.SmoothSplit.hasDerivAt_comp_integralCurve
#print axioms Causal.SmoothSplit.dAt_smul'
#print axioms Causal.SmoothSplit.exists_isMIntegralCurve_reparam
#print axioms Causal.SmoothSplit.IsSlice
#print axioms Causal.SmoothSplit.HasSlices
#print axioms Causal.SmoothSplit.symm_mem_level
#print axioms Causal.SmoothSplit.eq_zero_snd
#print axioms Causal.SmoothSplit.levelChart
#print axioms Causal.SmoothSplit.levelChart_symm
#print axioms Causal.SmoothSplit.levelStructure
#print axioms Causal.SmoothSplit.isManifold_level
#print axioms Causal.SmoothSplit.contMDiff_val
#print axioms Causal.SmoothSplit.contMDiffAt_of_val
#print axioms Causal.SmoothSplit.exists_diffeomorph
#print axioms Causal.SingularSplit.mem_singularField_of_isFutureParallel
#print axioms Causal.SingularSplit.exists_smooth_splitting_along
#print axioms Causal.SingularSplit.exists_smooth_splitting

def oBTZ : Option {κ : ℝ // 0 < κ} := none
def oPi : Option {κ : ℝ // 0 < κ} := some ⟨Real.pi, Real.pi_pos⟩
theorem oBTZ_ne : oBTZ ≠ some twoPi := by simp [oBTZ]
theorem oPi_ne : oPi ≠ some twoPi := fun h ↦ by
  have h1 : Real.pi = 2 * Real.pi := congrArg Subtype.val (Option.some.inj h)
  linarith [Real.pi_pos]

/-- On each model with a singular line (`E₀`, `E_π`): a diffeomorphism `Σ × ℝ → M` one line of which is singular. -/
theorem model_splitting (o : Option {κ : ℝ // 0 < κ}) (ho : o ≠ some twoPi) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover (isoChartsCoverDEC25_model o)) AxisChange.refl
    haveI := isManifold_infty (SFALocal.massACovered_of_isoChartsCover (isoChartsCoverDEC25_model o)) AxisChange.refl
    ∃ T : MassAModel o → ℝ, (massAModelCausality o).IsCauchySurface (T ⁻¹' {0}) ∧ ∃ hS : HasSlices ℂ T 0, letI := levelStructure hS
      ∃ ψ : Diffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ((T ⁻¹' {0} : Set (MassAModel o)) × ℝ) (MassAModel o) ∞,
        ∃ x : (T ⁻¹' {0} : Set (MassAModel o)), ∀ t, ψ (x, t) ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) := by
  haveI : T2Space (MassAModel o) := (modelCoord o).symm.t2Space
  haveI : SecondCountableTopology (MassAModel o) := (modelCoord o).secondCountableTopology
  obtain ⟨T, -, -, -, h1, Y, φ, -, -, -, -, -, h2, h3⟩ := exists_smooth_splitting (isoChartsCoverDEC25_model o) (massAModel_globallyHyperbolic o)
  obtain ⟨hS, ψ, h4, -, -⟩ := h3 0
  refine ⟨T, h1 0, hS, ψ, ?_⟩
  -- the point of the level on the line
  have h5 : (modelCoord o).symm (0, 0) ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) :=
    (mem_sing_model_iff o _).2 ⟨ho, by rw [Homeomorph.apply_symm_apply]⟩
  obtain ⟨⟨x, t⟩, h6⟩ := ψ.surjective ((modelCoord o).symm (0, 0))
  have h6 : ψ (x, t) = _ := h6
  rw [h4] at h6
  have h7 := (h2 x t).1 (h6 ▸ h5)
  exact ⟨x, fun r ↦ by rw [h4]; exact (h2 x r).2 h7⟩

example := model_splitting oBTZ oBTZ_ne
example := model_splitting oPi oPi_ne
#print axioms model_splitting

open Lean in
run_cmd do
  let e ← getEnv
  let bad := e.header.moduleNames.filter fun m ↦ (toString m).startsWith "CausalScaffold" && !(toString m).startsWith "CausalScaffold.SingularSplit"
  logInfo m!"other scaffold modules: {bad}"
