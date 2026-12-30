import Causal.Retract
import Causal.Model.StaticCauchy

/-!
# The static spacetime of a non-expanding retract

An instance of `Causal.Retract` with no corner, beside `Causal.Model.NoSplitting.Sector`. Target `T-abs-no-splitting`, written by its audit.
No label of ETT is certified by this file.

`X` is a geodesic space, and `r : X → Y` retracts it on `j : Y → X` with `d(j(r x), j(r x')) ≤ d(x, x')`. Then `ℝ × X` retracts on `ℝ × Y` in the
sense of `Causality.IsRetraction` (`staticCausality.isRetraction_prodMap`). For the half-line `[0, +∞[ ⊂ ℝ`, folded by `x ↦ |x|`: a
half-plane with its time-like edge is globally hyperbolic (`staticCausality.isRetraction_halfPlane`, `staticCausality.globallyHyperbolic_halfPlane`).

The condition on `r` is needed for a map of this form: if `r` moves two points apart, a light ray between them is sent to a signal faster
than light.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

universe u v

namespace staticCausality

variable {X : Type u} [MetricSpace X] [GeodesicSpace X] {Y : Type v} [TopologicalSpace Y]

/-- **`ℝ × X` retracts on `ℝ × Y`** if `X` retracts on `Y` by a map which does not increase the distances. -/
theorem isRetraction_prodMap (j : C(Y, X)) (r : C(X, Y)) (hj : ∀ y, r (j y) = y) (hr : ∀ x x', dist (j (r x)) (j (r x')) ≤ dist x x') :
    (staticCausality X).IsRetraction ((ContinuousMap.id ℝ).prodMap j) ((ContinuousMap.id ℝ).prodMap r) := by
  have hc : ∀ {W : Opens (ℝ × Y)} {L : ℝ} {γ : ℝ → X} {a b : ℝ},
      StaticCurve L ((W.comap ((ContinuousMap.id ℝ).prodMap r) : Opens (ℝ × X)) : Set (ℝ × X)) γ a b →
      StaticCurve L ((W.comap ((ContinuousMap.id ℝ).prodMap r) : Opens (ℝ × X)) : Set (ℝ × X)) (fun t => j (r (γ t))) a b := by
    intro W L γ a b hγ
    refine ⟨fun τ hτ τ' hτ' => (hr _ _).trans (hγ.lip τ hτ τ' hτ'), fun τ hτ => ?_⟩
    have h : (τ, r (γ τ)) ∈ W := hγ.mem τ hτ
    change (τ, r (j (r (γ τ)))) ∈ W
    rwa [hj]
  refine ⟨fun x => Prod.ext rfl (hj x.2), fun W p q ⟨h1, γ, hp, hq, hγ⟩ => ?_, fun W p q ⟨h1, L, hL, γ, hp, hq, hγ⟩ => ?_⟩
  · exact ⟨h1, _, congrArg (fun x => j (r x)) hp, congrArg (fun x => j (r x)) hq, hc hγ⟩
  · exact ⟨h1, L, hL, _, congrArg (fun x => j (r x)) hp, congrArg (fun x => j (r x)) hq, hc hγ⟩

/-- The plane folded on a half-plane. -/
theorem isRetraction_halfPlane : (staticCausality ℝ).IsRetraction ((ContinuousMap.id ℝ).prodMap ⟨((↑) : Ici (0 : ℝ) → ℝ), continuous_subtype_val⟩)
    ((ContinuousMap.id ℝ).prodMap ⟨fun x : ℝ => (⟨|x|, abs_nonneg x⟩ : Ici (0 : ℝ)), by fun_prop⟩) :=
  isRetraction_prodMap _ _ (fun y => Subtype.ext (abs_of_nonneg y.2)) fun x x' => by
    change dist |x| |x'| ≤ dist x x'
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_abs_sub_abs_le_abs_sub x x'

/-- A half-plane with its time-like edge is globally hyperbolic. -/
theorem globallyHyperbolic_halfPlane : isRetraction_halfPlane.causality.GloballyHyperbolic :=
  isRetraction_halfPlane.globallyHyperbolic globallyHyperbolic

end staticCausality

end Causal
