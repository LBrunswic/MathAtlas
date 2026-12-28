import Causal.Remarks.SingularSmoothTime

/-!
# Smooth Cauchy time functions on the models `E_κ`, `κ ≥ 0`

Target `T-loc-singular-smooth-cauchy-time`, instances. No label of ETT is certified; cited: `defi:causal_Ealpha`, `defi:causal_E0` — `ETT.tex:1336–1347`.

* `massAModel_globallyHyperbolic`: every model is globally hyperbolic.
* **`exists_smooth_cauchyTimeFunction_coord`**: in the coordinates `(t, z)` of `E_κ`, `(τ, z)` of `E₀`, a function of class `C^∞` on `ℝ × ℂ`, with `∂T/∂t > 0` everywhere, is a Cauchy time function of the model, and its levels
  are Cauchy surfaces. On `E₀` the line `z = 0` is a BTZ line, and `T` is smooth across it.
* `exists_smooth_cauchyTimeFunction_model`: the same out of the theorem on `E_{≥0}`-manifolds, with the levels transverse to the line.

## SCOPE (disclosed)

* The functions come from the general theorem; none is written down.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

namespace SingularSmoothTime

open SingularSmooth SingularCone MassAModelsInstance

theorem massAModel_globallyHyperbolic : ∀ o : Option {κ : ℝ // 0 < κ}, (massAModelCausality o).GloballyHyperbolic
  | none => E0.globallyHyperbolic
  | some κ => haveI : Fact (0 < κ.1) := ⟨κ.2⟩; massive_globallyHyperbolic

/-- **Every model has a smooth Cauchy time function, in its coordinates**, `E₀` included. -/
theorem exists_smooth_cauchyTimeFunction_coord (o : Option {κ : ℝ // 0 < κ}) :
    ∃ T : ℝ × ℂ → ℝ, ContDiff ℝ ∞ T ∧ (∀ x, 0 < fderiv ℝ T x (1, 0)) ∧ (∀ x y, (modelCausality o).le ⊤ x y → x ≠ y → T x < T y) ∧
      (modelCausality o).IsCauchyTimeFunction T ∧ ∀ s, (modelCausality o).IsCauchySurface (T ⁻¹' {s}) := by
  obtain ⟨ρ, hρ, -, hprop⟩ := exists_contMDiff_isProperMap V V (n := 1) le_rfl (by exact_mod_cast le_top)
  obtain ⟨T, h1, h2, h3, -, h4, h5⟩ := (modelField_isHyperbolic o).exists_smooth_cauchyTimeFunction (D := modelCausality o) (n := ∞)
    (by norm_cast) le_rfl (fun x ↦ ⟨((1, 0) : V), one_zero_mem_modelCone o x.2⟩) (fun U x y ↦ modelField_le_iff)
    (modelCausality_causallyArcConnected o) hρ hprop
  refine ⟨T, contMDiff_iff_contDiff.1 h1, fun x ↦ ?_, h3, h4, h5⟩
  have h6 := h2.incAt x ((1, 0) : V) (one_zero_mem_modelCone o x.2)
  rw [dAt, mfderiv_eq_fderiv] at h6
  exact h6

/-- **The models as `E_{≥0}`-manifolds**: the theorem, with levels transverse to the singular line. -/
theorem exists_smooth_cauchyTimeFunction_model (o : Option {κ : ℝ // 0 < κ}) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover (isoChartsCoverDEC25_model o)) AxisChange.refl
    ∃ T : MassAModel o → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ T ∧ (massAModelCausality o).IsCauchyTimeFunction T ∧
      ∀ s, (massAModelCausality o).IsCauchySurface (T ⁻¹' {s}) ∧
        IsClosedSurface (smoothStructure (SFALocal.massACovered_of_isoChartsCover (isoChartsCoverDEC25_model o)) AxisChange.refl) ∞ (T ⁻¹' {s})  ∧
        ∀ x ∈ T ⁻¹' {s} ∩ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o),
          ∃ b ∈ maxAtlas (smoothStructure (SFALocal.massACovered_of_isoChartsCover (isoChartsCoverDEC25_model o)) AxisChange.refl) ∞, x ∈ b.source ∧
            ∀ y ∈ b.source, (y ∈ T ⁻¹' {s} ↔ (b y).1 = 0) ∧ (y ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) ↔ (b y).2 = 0) := by
  haveI : T2Space (MassAModel o) := (modelCoord o).symm.t2Space
  haveI : SecondCountableTopology (MassAModel o) := (modelCoord o).secondCountableTopology
  have hC := isoChartsCoverDEC25_model o
  obtain ⟨T, h1, h2, -, -, h3, h4⟩ := exists_smooth_cauchyTimeFunction hC (massAModel_globallyHyperbolic o)
  exact ⟨T, h1, h3, fun s ↦ ⟨h4 s, isClosedSurface_level (SFALocal.massACovered_of_isoChartsCover hC) T h1 h2 s⟩⟩

end SingularSmoothTime

end Causal
