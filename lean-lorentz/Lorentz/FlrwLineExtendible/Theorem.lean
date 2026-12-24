import Lorentz.FlrwLineExtendible.Fibres

/-!
# In dimension `1 + 1` every FLRW spacetime is past `C⁰`-extendible

Programme target T-loc-flrw-line-extendible (`programme/roadmap.toml`; layer 3, model `flrw`), part 3. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`, a text extraction.

* **`flrw_dim_two_not_isPastCkInextendible`**: `a > 0` of class C², `a → 0`: the line with `K = 0`, `ℍ¹`, and the circle; the types and the time orientations of Theorems 1.5 and 1.6 for `d = 1`.
* `flrwFlat_line_…`, `flrwHyp_line_…`, `flrwSphere_circle_not_isPastCkInextendible`: the same for `a` continuous.
* `sbierski_theorem_1_5_dim`, `sbierski_theorem_1_6_dim`: `a(t) = t` over the circle and `a(t) = t²` over `ℍ¹` have the other hypotheses of the two theorems, which are false for `d = 1`.

## Hypothesis checklist

| paper | here |
|---|---|
| `a` of class C², `a → 0` | ✓; ⚠ weakened to continuous in the three general statements |
| with or without particle horizons | ✓ no condition |

## SCOPE (disclosed)

* `IsPastCkInextendible` is taken with extensions in the universe of the spacetime.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter MeasureTheory
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace WarpedProduct

attribute [local instance] fact_finrank_succ

section General

variable {a : ℝ → ℝ} (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) {l : ℕ∞} (hal : ContDiffOn ℝ l a posLine) (hz : Tendsto a (𝓝[>] 0) (𝓝 0))
include hal hz

/-- **`d = 1`, the line**: `]0, ∞[ × ℝ¹` with `-dt² + a(t)² dx²`, `a > 0` of class C^l, `l = 0` included, `a → 0`, is past `C⁰`-extendible; with or without particle horizons. -/
theorem flrwFlat_line_not_isPastCkInextendible : ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwTime posLine (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 1))) ha ha0) l 0 :=
  isNullModel_flat.not_isPastCkInextendible (isSettingManifold_flrwHyp le_rfl) (by rw [finrank_prod, finrank_self]) finrank_euclideanSpace_fin
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 1))).contMDiff.of_le le_top) ha ha0 hal hz

/-- **`d = 1`, the type of Theorem 1.6**: `]0, ∞[ × ℍ¹`. -/
theorem flrwHyp_line_not_isPastCkInextendible : ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwHyp (EuclideanSpace ℝ (Fin 1)) ha ha0) l 0 :=
  isNullModel_hyp.not_isPastCkInextendible (isSettingManifold_flrwHyp le_rfl) (by rw [finrank_prod, finrank_self]) finrank_euclideanSpace_fin (isCkForm_hypMetric _) ha ha0 hal hz

/-- **`d = 1`, the type of Theorem 1.5**: `]0, ∞[ × S¹` (`:200–202`). -/
theorem flrwSphere_circle_not_isPastCkInextendible : ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (1 + 1))) 1) ha ha0) l 0 :=
  isNullModel_circle.not_isPastCkInextendible (isSettingManifold_flrwSphere (V := EuclideanSpace ℝ (Fin (1 + 1))) le_rfl) finrank_euclideanSpace_fin finrank_euclideanSpace_fin (isCkForm_roundMetric _) ha ha0 hal hz

end General

/-- **In dimension `1 + 1` every FLRW spacetime is past `C⁰`-extendible** (Sbierski 2312.07443, `:171–202`): `a > 0` of class C² on `]0, ∞[`, `a → 0`; the spatial geometry is the line, for `K = 0` and for `K = -1`, or the circle, for
`K = 1`. The types and the time orientations are those of Theorems 1.5 and 1.6. -/
theorem flrw_dim_two_not_isPastCkInextendible {a : ℝ → ℝ} (haC : ContDiffOn ℝ 2 a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) (hz : Tendsto a (𝓝[>] 0) (𝓝 0)) :
    ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwTime posLine (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 1))) (a := a) haC.continuousOn ha0) 2 0 ∧
      ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwHyp (EuclideanSpace ℝ (Fin 1)) (a := a) haC.continuousOn ha0) 2 0 ∧
      ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (1 + 1))) 1) (a := a) haC.continuousOn ha0) 2 0 :=
  ⟨flrwFlat_line_not_isPastCkInextendible _ _ (l := 2) haC hz, flrwHyp_line_not_isPastCkInextendible _ _ (l := 2) haC hz, flrwSphere_circle_not_isPastCkInextendible _ _ (l := 2) haC hz⟩

/-- **`d ≥ 2` cannot be dropped in Theorem 1.5**: `a(t) = t` has its other hypotheses, and `]0, ∞[ × S¹` with `-dt² + t² g_{S¹}` is past `C⁰`-extendible. -/
theorem sbierski_theorem_1_5_dim : ContDiffOn ℝ 2 (id : ℝ → ℝ) (Ioi 0) ∧ (∀ t ∈ Ioi (0 : ℝ), 0 < (id : ℝ → ℝ) t) ∧ Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) ∧ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (id t)⁻¹ = ⊤ ∧
    ∀ (ha : ContinuousOn (id : ℝ → ℝ) (Ioi (0 : ℝ))) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < (id : ℝ → ℝ) t),
      ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (1 + 1))) 1) (a := id) ha ha0) 2 0 := by
  have hz : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact ⟨contDiffOn_id, fun _ ht ↦ ht, hz, noParticleHorizons_id, fun _ ha0 ↦ (flrw_dim_two_not_isPastCkInextendible contDiffOn_id ha0 hz).2.2⟩

/-- **`d ≥ 2` cannot be dropped in Theorem 1.6**: `a(t) = t²` has its other hypotheses, the growth included, and `]0, ∞[ × ℍ¹` with `-dt² + t⁴ g_{ℍ¹}` is past `C⁰`-extendible. -/
theorem sbierski_theorem_1_6_dim : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Ioi 0) ∧ (∀ t ∈ Ioi (0 : ℝ), 0 < t ^ 2) ∧ Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) ∧
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ 2)⁻¹ = ⊤ ∧ Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (∫ s in t..1, (s ^ 2)⁻¹)) (𝓝[>] 0) atTop ∧
    ∀ (ha : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Ioi (0 : ℝ))) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < t ^ 2),
      ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwHyp (EuclideanSpace ℝ (Fin 1)) (a := fun t ↦ t ^ 2) ha ha0) 2 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sq_hypotheses
  exact ⟨h1, h2, h3, h4, h5, fun _ ha0 ↦ (flrw_dim_two_not_isPastCkInextendible (a := fun t ↦ t ^ 2) h1 ha0 h3).2.1⟩

end WarpedProduct

end Lorentz
