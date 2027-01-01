import Causal.MarginMeasure
import Causal.Model.MarginHalfPlane
import Causal.Model.MarginSingular
import Causal.Remarks.SingularRowsGeroch

/-!
# No measure for both sides of time

For the admissible measures of the lecture notes `lectures/ett` (`Causal.MarginMeasure`): Examples `ex:two-sides` and `ex:one-sided`. No
paper label is certified: `rem:mesure_unilaterale` is in `Causal.Remarks.SingularRowsGeroch`, for the measures of the paper, which are fewer.

* `Causality.not_marginAdmissible_both`: if `x ≤ y`, `x ≠ y`, and no point `z` of `J⁻(y) ∖ J⁻(x)` has `x` in the interior of its past, while all of
  them are after `x`, no measure is admissible for both sides.
* **`edgePlane_not_marginAdmissible_both`**: the half-plane whose edge nothing reaches.
* `MarginSingular.lt_iff_dual_margin`: on an `𝔼_{≥0}`-manifold, `x ≪_U y` iff `x` is in the interior of `J⁻_U(y)`, BTZ points included. So `K⁺(x)`,
  the future with a margin for the opposite causality, is `I⁺(x)` (`marginPast_dual_eq_Iplus`).
* **`MarginSingular.not_marginAdmissible_both`**: an `𝔼_{≥0}`-manifold with two points `p ≤ q`, `p ≠ q`, `q` a BTZ point.

## Hypothesis checklist

| the notes | here |
|---|---|
| a finite Borel measure | ⚠ weakened: any measure for a σ-algebra on `M`; finiteness is not used |
| `M` Hausdorff | ✓ for the manifolds |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology MeasureTheory
open scoped NNReal

universe u

theorem Causality.not_marginAdmissible_both {M : Type u} [TopologicalSpace M] [MeasurableSpace M] {C : Causality M} {μ : Measure M}
    {x y : M} (hxy : C.le ⊤ x y) (hne : x ≠ y)
    (hD : C.Jminus ⊤ {y} \ C.Jminus ⊤ {x} ⊆ C.Jplus ⊤ {x}) (hK : ∀ z ∈ C.Jminus ⊤ {y} \ C.Jminus ⊤ {x}, ¬ C.dual.Margin ⊤ z x) :
    ¬ (C.MarginAdmissiblePast μ ∧ C.MarginAdmissibleFuture μ) := by
  rintro ⟨h1, h2⟩
  have hsub : C.Jminus ⊤ {y} \ C.Jminus ⊤ {x} ⊆ C.dual.Jminus ⊤ {x} \ C.dual.MarginPast ⊤ {x} := fun z hz =>
    ⟨hD hz, fun hzK => hK z hz (Causality.mem_MarginPast_singleton.1 hzK)⟩
  exact (h1.pos hxy hne).ne' (measure_mono_null hsub (h2.null {x}))

/-- **On the half-plane with an edge, no measure is admissible for both sides.** -/
theorem edgePlane_not_marginAdmissible_both [MeasurableSpace (ℝ × ℝ≥0)] {μ : Measure (ℝ × ℝ≥0)} :
    ¬ (edgePlane.MarginAdmissiblePast μ ∧ edgePlane.MarginAdmissibleFuture μ) := by
  refine Causality.not_marginAdmissible_both (x := (0, 0)) (y := (1, 0)) ?_ (by simp) ?_ ?_
  · rw [edgePlane_le_top_iff]; simp
  · rintro z ⟨hz, hz'⟩
    rw [edgePlane_Jminus_edge] at hz hz'
    have h0 : 0 < z.1 := by
      by_contra h
      exact hz' ⟨not_lt.1 h, hz.2⟩
    rw [Precausality.mem_Jplus_singleton, edgePlane_le_top_iff]
    exact ⟨zero_le, by simpa [hz.2] using h0.le⟩
  · rintro z ⟨hz, -⟩ h
    rw [edgePlane_Jminus_edge] at hz
    have h2 : z = (z.1, 0) := Prod.ext rfl hz.2
    rw [h2] at h
    have h3 : ((0 : ℝ), (0 : ℝ≥0)) ∈ interior (edgePlane.Jminus ⊤ {(z.1, 0)}) := h
    rw [edgePlane_interior_Jminus_edge] at h3
    exact h3

namespace MarginSingular

open SFALocal MassAModelsInstance SingularGeneral

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} {U : Opens M} {x y p q : M}

/-- **On an `𝔼_{≥0}`-manifold, `x ≪_U y` if and only if `x` is in the interior of `J⁻_U(y)`**, for all points. -/
theorem lt_iff_dual_margin (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    C.lt U x y ↔ C.dual.Margin U y x :=
  Causality.lt_iff_dual_margin (SFALocal.pushUp C.absolutelyMinimal hC) (SFALocal.locZplus hC).chronalFutureNeighbours

/-- The future with a margin, for the opposite causality, is the chronological future. -/
theorem marginPast_dual_eq_Iplus (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (A : Set M) :
    C.dual.MarginPast U A = C.Iplus U A := by
  ext z
  exact exists_congr fun a => and_congr_right fun _ => (lt_iff_dual_margin hC).symm

/-- **With a BTZ point which has another point before it, no measure is admissible for both sides.** -/
theorem not_marginAdmissible_both [T2Space M] [MeasurableSpace M] {μ : Measure M}
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hq : q ∈ sing M 0) (hpq : C.le ⊤ p q) (hne : p ≠ q) :
    ¬ (C.MarginAdmissiblePast μ ∧ C.MarginAdmissibleFuture μ) := fun h => by
  have hseg := Causal.SingularRowsGeroch.segment_subset C.absolutelyMinimal hC h.1.isCausal hq hpq
  refine Causality.not_marginAdmissible_both hpq hne (fun z hz => (hseg hz).1.1) (fun z hz hm => ?_) h
  have h1 : p ∈ C.Iminus ⊤ {z} := by simpa using (lt_iff_dual_margin hC).2 hm
  rw [SFALocal.Iminus_eq_empty C.absolutelyMinimal hC z (hseg hz).2] at h1
  exact h1

end MarginSingular

end Causal
