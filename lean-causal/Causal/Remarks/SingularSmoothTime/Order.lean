import Causal.Cone.Order.Times
import Causal.Remarks.SingularSmoothTime

/-!
# On a globally hyperbolic singular flat spacetime the smooth Cauchy time functions determine `≤`

Target `T-cone-order-from-times`, a corollary (layer 3, `E_{≥0}`). No label of ETT is certified; cited: `theo:geroch_sing` — `ETT.tex:1771–1779`.

`M` is an `E_{≥0}`-manifold, Hausdorff, second countable, globally hyperbolic, `C` its causality of record, with the smooth structure of `Causal.Remarks.SingularSmooth` (cylindrical coordinates at the singular
lines, BTZ lines included).

* **`SingularSmoothTime.le_iff_forall_cauchyTimeFunction`**: `x ≤ y` iff `T x ≤ T y` for every Cauchy time function `T` of class `C^∞`.
* `SingularSmoothTime.lt_iff_forall_cauchyTimeFunction`: `x ≤ y` and `x ≠ y` iff `T x < T y` for every such `T` with `dT > 0` on the closed hull of the causal cones.

## SCOPE (disclosed)

* « `C^∞` » is for the structure `AxisChange.refl`: another structure has other smooth functions (`Causal.Remarks.SingularSmoothTime`, SCOPE), and nothing is said of them. `≤` itself does not depend on the structure.
* « Every Cauchy time function » cannot be put in the strict form: see `Causal.Cone.Order.Times`, SCOPE.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u

namespace SingularSmoothTime

open SingularSmooth SingularCone MassAModelsInstance

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M}

/-- **The `C^∞` Cauchy time functions determine `≤`** on a globally hyperbolic `E_{≥0}`-manifold. -/
theorem le_iff_forall_cauchyTimeFunction [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hG : C.GloballyHyperbolic) (x y : M) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    C.le ⊤ x y ↔ ∀ T : M → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ T → C.IsCauchyTimeFunction T → T x ≤ T y := by
  have hcov := SFALocal.massACovered_of_isoChartsCover hC
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  exact (((singularField_isHyperbolic_iff hC).2 hG).le_iff_forall_cauchyTimeFunction (n := ∞) (by norm_cast) le_rfl (singularField_nonempty hcov)
    (hull_le_iff hC) (SFALocal.causallyArcConnected C.absolutelyMinimal hC)).1

/-- **The strict order**, read by the `C^∞` Cauchy time functions that increase on the closed hull of the causal cones. -/
theorem lt_iff_forall_cauchyTimeFunction [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hG : C.GloballyHyperbolic) (x y : M) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI := isManifold_infty (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    C.le ⊤ x y ∧ x ≠ y ↔ ∀ T : M → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ T → (∀ z, IncAt (singularField M) T z) → C.IsCauchyTimeFunction T → T x < T y := by
  have hcov := SFALocal.massACovered_of_isoChartsCover hC
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  exact ((singularField_isHyperbolic_iff hC).2 hG).lt_iff_forall_cauchyTimeFunction (n := ∞) (by norm_cast) le_rfl (singularField_nonempty hcov)
    (hull_le_iff hC) (SFALocal.causallyArcConnected C.absolutelyMinimal hC)

end SingularSmoothTime

end Causal
