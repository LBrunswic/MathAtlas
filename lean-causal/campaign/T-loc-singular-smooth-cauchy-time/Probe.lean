import Causal.Remarks.SingularSmoothTime.Models

/-! Probe of `T-loc-singular-smooth-cauchy-time`: axioms, instances with a singular line, module check. Not built by lake. -/

open Causal Causal.SingularSmooth Causal.SingularCone Causal.SingularSmoothTime Causal.MassAModelsInstance Set
open scoped Manifold ContDiff

noncomputable section

#print axioms Causal.Causality.isCauchySurface_iff_of_le_eq
#print axioms Causal.Causality.IsCauchyTimeFunction.of_le_eq
#print axioms Causal.ClosedConeField.IsHyperbolic.not_lt_self
#print axioms Causal.ClosedConeField.IsHyperbolic.exists_smooth_cauchyTimeFunction
#print axioms Causal.shearEquiv
#print axioms Causal.coe_shearEquiv
#print axioms Causal.trans_mem_maximalAtlas
#print axioms Causal.exists_chart_fst_eq
#print axioms Causal.SingularSmoothTime.coneAt_nonempty_of_matches
#print axioms Causal.SingularSmoothTime.fderiv_pos_of_matches
#print axioms Causal.SingularSmoothTime.one_zero_mem_modelCone
#print axioms Causal.SingularSmoothTime.fderiv_pos_of_mem_smoothAtlas
#print axioms Causal.SingularSmoothTime.singularField_nonempty
#print axioms Causal.SingularSmoothTime.exists_smooth_cauchyTimeFunction_steep
#print axioms Causal.SingularSmoothTime.exists_smooth_cauchyTimeFunction
#print axioms Causal.SingularSmoothTime.globallyHyperbolic_iff_exists_isSteep
#print axioms Causal.SingularSmoothTime.IsClosedSurface
#print axioms Causal.SingularSmoothTime.exists_chart_fst_eq_time
#print axioms Causal.SingularSmoothTime.isClosedSurface_level
#print axioms Causal.SingularSmoothTime.deriv_line_pos
#print axioms Causal.SingularSmoothTime.massAModel_globallyHyperbolic
#print axioms Causal.SingularSmoothTime.exists_smooth_cauchyTimeFunction_coord
#print axioms Causal.SingularSmoothTime.exists_smooth_cauchyTimeFunction_model

/-- `E₀`. -/
def oBTZ : Option {κ : ℝ // 0 < κ} := none
/-- `E_π`. -/
def oPi : Option {κ : ℝ // 0 < κ} := some ⟨Real.pi, Real.pi_pos⟩

theorem sing_model {o : Option {κ : ℝ // 0 < κ}} (ho : o ≠ some twoPi) (t : ℝ) :
    (modelCoord o).symm (t, 0) ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) :=
  (mem_sing_model_iff o _).2 ⟨ho, by rw [Homeomorph.apply_symm_apply]⟩

theorem oBTZ_ne : oBTZ ≠ some twoPi := by simp [oBTZ]
theorem oPi_ne : oPi ≠ some twoPi := fun h ↦ by
  have h1 : Real.pi = 2 * Real.pi := congrArg Subtype.val (Option.some.inj h)
  linarith [Real.pi_pos]

-- on `E₀` and `E_π`: through each point of the line a level that is a smooth surface, transverse to the line, not a vacuous clause
example (o : Option {κ : ℝ // 0 < κ}) (ho : o ≠ some twoPi) (t : ℝ) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover (isoChartsCoverDEC25_model o)) AxisChange.refl
    ∃ T : MassAModel o → ℝ, (massAModelCausality o).IsCauchyTimeFunction T ∧
      ∃ b ∈ maxAtlas (smoothStructure (SFALocal.massACovered_of_isoChartsCover (isoChartsCoverDEC25_model o)) AxisChange.refl) ∞,
        (modelCoord o).symm (t, 0) ∈ b.source ∧ ∀ y ∈ b.source, (T y = T ((modelCoord o).symm (t, 0)) ↔ (b y).1 = 0) ∧
          (y ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) ↔ (b y).2 = 0) := by
  obtain ⟨T, -, h1, h2⟩ := exists_smooth_cauchyTimeFunction_model o
  obtain ⟨b, hb, hx, h3⟩ := (h2 (T ((modelCoord o).symm (t, 0)))).2.2 _ ⟨rfl, sing_model ho t⟩
  exact ⟨T, h1, b, hb, hx, h3⟩

example := exists_smooth_cauchyTimeFunction_coord oBTZ
example := exists_smooth_cauchyTimeFunction_coord oPi

-- the `≪` of the pair that gives `T` is empty, that of `E₀` is not: the transfer is needed
example (U : TopologicalSpace.Opens (ℝ × ℂ)) (x y : ℝ × ℂ) : ¬ (ConePair.ofClosed (modelField oBTZ)).causality.lt U x y := by
  intro h
  obtain ⟨_, ⟨γ, a, b, hγ, -, -⟩, -⟩ := Relation.TransGen.head'_iff.1 h
  exact (hγ.vel_mem a ⟨le_rfl, hγ.lt.le⟩).elim
example : ∃ x y, (massAModelCausality oBTZ).lt ⊤ x y := by
  obtain ⟨z, -, hz⟩ := SFALocal.locZplus (isoChartsCoverDEC25_model oBTZ) ⊤ ((modelCoord oBTZ).symm (0, 0)) trivial univ Filter.univ_mem
  exact ⟨_, z, hz⟩

open Lean in
run_cmd do
  let e ← getEnv
  let bad := e.header.moduleNames.filter fun m ↦ (toString m).startsWith "CausalScaffold" && !(toString m).startsWith "CausalScaffold.SingularSmoothTime"
  logInfo m!"other scaffold modules: {bad}"
