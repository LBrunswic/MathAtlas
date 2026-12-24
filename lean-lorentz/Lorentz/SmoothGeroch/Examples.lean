import Lorentz.SmoothGeroch.Theorem
import Lorentz.FlrwCausal.Sphere

/-!
# Geroch's theorem on Minkowski space and on a closed FLRW spacetime

Programme target T-loc-smooth-geroch-splitting (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/labeled/ETT.tex`, `theo:geroch_mr`, `:1002–1008`.
**No label is marked.**

* `minkowskiTime_homeomorph_of_isCauchySurface`: every Cauchy surface `S` of Minkowski space `ℝ × F` is homeomorphic to `F`, and `S × ℝ` to `ℝ × F`; the slice `{t = 0}` is one.
* `flrwSphere_homeomorph_of_isCauchySurface`: every Cauchy surface of `(]0, ∞[ × S³, -dt² + t² g_{S³})` is homeomorphic to `S³`, and `S × ℝ` to `]0, ∞[ × S³`. The Cauchy surfaces are compact and the
  topology is not trivial.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| those of `geroch_mr_i_imp_ii` | ✓ all proved |

## SCOPE (disclosed)

* Instances only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

section Minkowski

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Instance**: Minkowski space `ℝ × F` satisfies the hypotheses of `geroch_mr_i_imp_ii`; `{t = 0}` is a Cauchy surface; every Cauchy surface `S` is homeomorphic to `F`, and `ℝ × F` to `S × ℝ`. -/
theorem minkowskiTime_homeomorph_of_isCauchySurface : (minkowskiTime F).causality.IsCauchySurface {z : ℝ × F | z.1 = 0} ∧
    ∀ S : Set (ℝ × F), (minkowskiTime F).causality.IsCauchySurface S → Nonempty (S ≃ₜ F) ∧ Nonempty ((ℝ × F) ≃ₜ S × ℝ) := by
  haveI : SecondCountableTopology F := haveI : ProperSpace F := FiniteDimensional.proper ℝ F; inferInstance
  refine ⟨minkowskiTime_isCauchySurface, fun S hS ↦ ⟨?_, ((minkowskiTime F).geroch_mr_i_imp_ii (minkowski_isCkMetric F ∞) minkowskiTime_globallyHyperbolic).2 S hS⟩⟩
  obtain ⟨e⟩ := (minkowskiTime F).nonempty_homeomorph_isCauchySurface minkowskiTime_globallyHyperbolic.1 hS minkowskiTime_isCauchySurface
  exact ⟨e.trans
    { toFun := fun z ↦ z.1.2
      invFun := fun x ↦ ⟨(0, x), rfl⟩
      left_inv := fun z ↦ Subtype.ext (Prod.ext z.2.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩

end Minkowski

section Flrw

open WarpedProduct
open scoped Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

/-- **Instance**, with compact Cauchy surfaces: the closed FLRW spacetime `(]0, ∞[ × S³, -dt² + t² g_{S³})`. It has a Cauchy surface; every Cauchy surface `S` is homeomorphic to `S³`, and
`]0, ∞[ × S³` to `S × ℝ`. `ha` and `ha0` say that `a(t) = t` is continuous and positive on `]0, ∞[`; they are true, and are there because the metric is built from them. -/
theorem flrwSphere_homeomorph_of_isCauchySurface : haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    ∀ (ha : ContinuousOn (id : ℝ → ℝ) (posLine : Set ℝ)) (ha0 : ∀ t ∈ posLine, 0 < (id : ℝ → ℝ) t),
      (∃ S, (flrwSphere (EuclideanSpace ℝ (Fin 4)) 3 ha ha0).causality.IsCauchySurface S) ∧
      ∀ S, (flrwSphere (EuclideanSpace ℝ (Fin 4)) 3 ha ha0).causality.IsCauchySurface S →
        Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧ Nonempty ((posLine × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ S × ℝ) := by
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro ha ha0
  have hG := flrwSphere_globallyHyperbolic (V := EuclideanSpace ℝ (Fin 4)) (n := 3) (ha := ha) (ha0 := ha0) contDiffOn_id
  have hg := flrwMetric_isCkMetric ha ha0 (isCkForm_roundMetric (V := EuclideanSpace ℝ (Fin 4)) (n := 3) ∞) contDiffOn_id
  have h := (flrwSphere (EuclideanSpace ℝ (Fin 4)) 3 ha ha0).geroch_mr_i_imp_ii hg hG
  refine ⟨h.1, fun S hS ↦ ⟨?_, h.2 S hS⟩⟩
  let t₀ : posLine := ⟨1, show (0 : ℝ) < 1 from one_pos⟩
  obtain ⟨e⟩ := (flrwSphere (EuclideanSpace ℝ (Fin 4)) 3 ha ha0).nonempty_homeomorph_isCauchySurface hG.1 hS (flrwSphere_isCauchySurface contDiffOn_id t₀)
  exact ⟨e.trans
    { toFun := fun z ↦ z.1.2
      invFun := fun x ↦ ⟨(t₀, x), rfl⟩
      left_inv := fun z ↦ Subtype.ext (Prod.ext z.2.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩

end Flrw

end Lorentz
