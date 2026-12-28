import Causal.Cone.Hyperbolic
import Causal.Remarks.SingularCone
import Causal.Remarks.SingularRowsLocal

/-!
# Hyperbolicity on the singular flat spacetimes

Target `T-cone-hyperbolic`. No label of ETT is certified; cited: `def:globally_hyperbolic` — `ETT.tex:995`, `defi:causal_E0` — `ETT.tex:1344`.

`IsHyperbolic` reads the closed cones only. On a BTZ line no open cone fits inside the hull
(`SingularCone.e0_openConeField_eq_empty`), so `ConePair.isHyperbolic_iff` does not apply there; but the causality of an
`E_{≥0}`-manifold is tarentin, with its own `≪`, and its `≤` is that of the hull. That is what the comparison asks.

* **`singularField_isHyperbolic_iff`**: on a Hausdorff `E_{≥0}`-manifold, the closed cone field of the hull is hyperbolic iff the
  spacetime is globally hyperbolic. BTZ points and massive lines included.
* `modelField_isHyperbolic`: the field of each model `E_κ`, `κ ≥ 0`, is hyperbolic. For `E₀`, no open cone fits on the line.

## SCOPE (disclosed)

* The smooth structure is the cylindrical one, as in `Causal.Remarks.SingularCone`. In others the hull may have full cones on the lines, and is not hyperbolic then; global hyperbolicity does not
  depend on it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u

namespace SingularCone

open SingularSmooth MassAModelsInstance

/-- **On an `E_{≥0}`-manifold, hyperbolic is globally hyperbolic**: the closed hull of the causal cones of the regular part is a hyperbolic
cone field iff the spacetime is globally hyperbolic. -/
theorem singularField_isHyperbolic_iff {M : Type u} [TopologicalSpace M] [T2Space M]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M}
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI := isManifold_infty (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    (singularField M).IsHyperbolic ↔ C.GloballyHyperbolic := by
  have hcov := SFALocal.massACovered_of_isoChartsCover hC
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  have hD : (singularField M).HasOrder C := fun x y ↦ (hull_le_iff hC ⊤ x y).symm
  exact (ClosedConeField.isHyperbolic_iff_globallyHyperbolic hD (SingularRowsLocal.tarentin hC)).trans
    (and_iff_right (hull_isRegular hcov))

/-- **The field of every model `E_κ`, `κ ≥ 0`, is hyperbolic**, `E₀` included. -/
theorem modelField_isHyperbolic (o : Option {κ : ℝ // 0 < κ}) : (modelField o).IsHyperbolic := by
  have hD : (modelField o).HasOrder (modelCausality o) := fun x y ↦ (modelField_le_iff (U := ⊤)).symm
  have hiso := isCausalIso_modelCausality o
  have h : (massAModelCausality o).Tarentin ∧ (massAModelCausality o).GloballyHyperbolic := by
    rcases o with _ | κ
    · exact ⟨E0.tarentin, E0.globallyHyperbolic⟩
    · haveI : Fact (0 < κ.1) := ⟨κ.2⟩
      exact ⟨massive_tarentin, massive_globallyHyperbolic⟩
  exact (ClosedConeField.isHyperbolic_iff_globallyHyperbolic hD (hiso.tarentin_iff.1 h.1)).2
    ⟨modelField_isRegular o, hiso.globallyHyperbolic_iff.1 h.2⟩

end SingularCone

end Causal
