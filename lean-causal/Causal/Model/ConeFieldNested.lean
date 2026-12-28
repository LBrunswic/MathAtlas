import Causal.Cone.Nested
import Causal.Model.ConeFieldConstant
import Causal.Splitting

/-!
# Slow cones in Minkowski space

ETT programme, layer 3 (T-abs-nested-local-closedness). **No label is marked.** The instance of `Causal.Cone.Nested`
with a strictly narrower `≤`: the cones `‖dx‖ ≤ a dt`, `0 < a ≤ 1`, inside those of Minkowski space.

* `slopePair_globallyHyperbolic_isCauchySurface`: they are globally hyperbolic, `{t = 0}` is a Cauchy surface, and every
  Cauchy surface of an open `W` for Minkowski space is one for them. No closedness, strong causality or global
  hyperbolicity of the slow cones is given: they come out.
* `slopePair_ne_minkowski`: for `a < 1` and `n ≥ 1` the relation `≤` is strictly narrower.

## SCOPE (disclosed)

* These facts follow also from the dilation of Minkowski space. The module is an instance of the hypotheses.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Causality TopologicalSpace Set
open scoped Manifold

/-- **Slow cones in Minkowski space**, `‖dx‖ ≤ a dt` with `0 < a ≤ 1`: globally hyperbolic, with the Cauchy surface
`{t = 0}`, and with every Cauchy surface of every open `W`. -/
theorem slopePair_globallyHyperbolic_isCauchySurface (n : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (slopePair (EuclideanSpace ℝ (Fin n)) a a ha le_rfl).causality.GloballyHyperbolic ∧
      (slopePair (EuclideanSpace ℝ (Fin n)) a a ha le_rfl).causality.IsCauchySurface (minkowskiSlice n 0) ∧
      ∀ (W : Opens (ℝ × EuclideanSpace ℝ (Fin n))) (S : Set (ℝ × EuclideanSpace ℝ (Fin n))),
        (minkowski n).IsCauchySurfaceOn W S →
        (slopePair (EuclideanSpace ℝ (Fin n)) a a ha le_rfl).causality.IsCauchySurfaceOn W S := by
  set P := slopePair (EuclideanSpace ℝ (Fin n)) a a ha le_rfl with hP
  set Q := slopePair (EuclideanSpace ℝ (Fin n)) 1 1 one_pos le_rfl with hQ
  have hQc : Q.causality = minkowski n := slopePair_one_one_causality n
  have hle : P.causal.carrier ⊆ Q.causal.carrier := (slopePair_le ha le_rfl one_pos le_rfl ha1 ha1).2
  have hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x) := fun x => slopeClosed_isRegular ha
  have hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty := fun x =>
    ⟨((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))), show ‖(0 : EuclideanSpace ℝ (Fin n))‖ < a * 1 by simpa using ha⟩
  have hneQ : ∀ x, (coneAt Q.timelike.carrier x).Nonempty := fun x =>
    ⟨((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))), show ‖(0 : EuclideanSpace ℝ (Fin n))‖ < 1 * 1 by simp⟩
  have h := ConePair.globallyHyperbolic_isCauchySurface_of_subset hle hreg hne hneQ
    (hQc ▸ minkowski_globallyHyperbolic) (S := minkowskiSlice n 0) (hQc ▸ minkowski_isCauchySurface_slice 0)
  exact ⟨h.1, h.2, fun W S hS => ConePair.isCauchySurfaceOn_of_subset hle hreg hne h.1.1 (hQc ▸ hS)⟩

/-- For `a < 1` and `n ≥ 1` a light ray of Minkowski space is not causal for the slow cones. -/
theorem slopePair_ne_minkowski {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (minkowski n).le ⊤ (0, 0) (1, unitVec n hn) ∧
      ¬ (slopePair (EuclideanSpace ℝ (Fin n)) a a ha le_rfl).causality.le ⊤ (0, 0) (1, unitVec n hn) := by
  refine ⟨minkowski_le_top_iff.2 (by simp [norm_unitVec hn]), fun h => ?_⟩
  have h1 := ((constPair_le_iff_of_convex (U := ⊤) convex_univ).1 h).2.2
  rw [slopeClosed_union_zero] at h1
  have h2 : ‖(unitVec n hn - 0 : EuclideanSpace ℝ (Fin n))‖ ≤ a * (1 - 0) := h1
  rw [sub_zero, norm_unitVec hn] at h2
  linarith

end Causal
