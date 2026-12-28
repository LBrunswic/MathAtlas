import Causal.Cone.Stable
import Causal.Cone.Time.Cauchy
import Causal.Cone.Time.Converse

/-!
# Smooth Cauchy time functions of hyperbolic cone fields

Programme target T-cone-smooth-cauchy-time (DEC-343). No label of ETT is certified. The stability of hyperbolicity
(`ClosedConeField.IsHyperbolic.exists_enlargement`, Bernard–Suhr, Corollary 1.7) put in the construction of
`Causal.Cone.Time.Cauchy` and in the converse of `Causal.Cone.Time.Converse`: Bernard–Suhr, arXiv 1512.08410, Theorem 3,
« steep » read for a proper function (`Causal.Cone.Time.Steep`). Its last sentence, `J_C = F_C`, is in `Causal.Cone.Order.Stable`.

* `ClosedConeField.isHyperbolic_iff_exists_isSteep`: a closed cone field is hyperbolic iff there are a proper function `ρ` and a function
  steep for `ρ`. For an arbitrary `ρ` it is false: steep for `ρ = 0` is `dT > 0` on the cones.
* **`ConePair.exists_smooth_cauchyTimeFunction`**: a cone pair whose closed cones are nowhere empty and hyperbolic has a
  `C^n` Cauchy time function, and its levels are Cauchy surfaces. For a given proper `ρ`, or another `≪` with the same `≤`:
  `ClosedConeField.IsHyperbolic.exists_smooth_cauchyTimeFunction` (`Causal.Cone.Time.Transfer`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [T2Space M] [SigmaCompactSpace M]
  {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]

/-- **Bernard–Suhr, Theorem 3**, `1 ≤ n ≤ ∞`: `C` is hyperbolic iff there are a proper `C^n` function `ρ` and a `C^n`
function `T` with `dT > 0` and `|dρ| ≤ dT` on the cones. Empty cones are allowed. -/
theorem ClosedConeField.isHyperbolic_iff_exists_isSteep (hn1 : 1 ≤ n) (hn : n ≤ ∞) {C : ClosedConeField E M} :
    C.IsHyperbolic ↔ ∃ ρ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n ρ ∧ IsProperMap ρ ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T ∧ IsSteep C ρ T :=
  exists_isSteep_iff hn1 hn fun h ↦ h.exists_enlargement

/-- **A hyperbolic cone field has a smooth Cauchy time function**, `1 ≤ n ≤ ∞`: closed cones nowhere empty, open cones
possibly empty. `T` increases strictly along `≤`, has no critical point, and each level is a Cauchy surface. -/
theorem ConePair.exists_smooth_cauchyTimeFunction (hn1 : 1 ≤ n) (hn : n ≤ ∞) (P : ConePair E M)
    (hne : ∀ x, (coneAt P.causal.carrier x).Nonempty) (hP : P.causal.IsHyperbolic) :
    ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T ∧ (∀ x, IncAt P.causal T x) ∧
      (∀ x y, P.causality.le ⊤ x y → x ≠ y → T x < T y) ∧ (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x ≠ 0) ∧
        P.causality.IsCauchyTimeFunction T ∧ ∀ s, P.causality.IsCauchySurface (T ⁻¹' {s}) :=
  exists_smooth_cauchyTimeFunction_of_stable hn1 hn P (fun h ↦ h.exists_enlargement) hne hP

end Causal
