import Lorentz.PastBoundaryChart.Data
import Lorentz.ChronalPolygons

/-!
# Two instances: the half `{t < 0}` of the static cylinder `ℝ × S^d`, with the time reversed and not

Programme target T-loc-c0-past-boundary-chart (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`.

* **`WarpedProduct.half_pastBoundaryChartData`**, the time reversed: all the hypotheses of `exists_pastBoundaryChartData` hold, with `Σ = {t = -1}` and the boundary point `(0, q₀)`; so do its conclusions.
* **`WarpedProduct.half_pastBoundary_eq_empty`**, the time not reversed, `d ≥ 2`: all the hypotheses of `pastBoundary_eq_empty` hold, and the extension is not trivial: the future boundary is not empty.

## SCOPE (disclosed)

* No spacetime can serve for both theorems with one extension: with the time reversed the half has a past boundary point, so it does not satisfy all the hypotheses of `pastBoundary_eq_empty`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace WarpedProduct

private theorem fact_dim (d : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) := ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_dim

/-- **An instance** of every hypothesis, and of the conclusion. -/
theorem half_pastBoundaryChartData {d : ℕ} (hd : 1 ≤ d) (q₀ : unitSph d) :
    ∃ (X : (halfCylTime d).reverse.IsExtensionOfClass (wholeMetric d) ⊤ 0 (halfIncl d)) (Ũ : Opens (ℝ × unitSph d)) (C' : Causal.Causality (ℝ × unitSph d))
      (D : C'.PastBoundaryChartData ⟨range (halfIncl d), X.isOpenEmbedding.isOpen_range⟩ Ũ (0, q₀)),
      (∀ U : Opens (ℝ × unitSph d), U ≤ D.inside → ∀ x y, (halfCylTime d).reverse.causality.lt (Causal.preimageOpens X.isOpenEmbedding.continuous U) x y ↔ C'.lt U (halfIncl d x) (halfIncl d y)) ∧
      (∀ x, halfIncl d x ∈ Ũ → halfIncl d x ∉ frontier (D.inside : Set (ℝ × unitSph d))) ∧
      ∀ x y, halfIncl d x ∈ D.inside → (halfCylTime d).reverse.causality.lt (Causal.preimageOpens X.isOpenEmbedding.continuous Ũ) x y → halfIncl d y ∈ D.inside := by
  have X := half_isExtensionOfClass d hd q₀
  have hS := flrwTime_isCauchyHypersurface (ha := continuousOn_const) (ha0 := fun _ _ ↦ one_pos) (isBoundedEmbedding_sphere (V := EuclideanSpace ℝ (Fin (d + 1))) (n := d)) (J := negLine)
    ordConnected_Iio (a := fun _ ↦ 1) contDiffOn_const (isCkForm_roundMetric 2) (by rwa [finrank_euclideanSpace_fin]) ⟨-1, by change (-1 : ℝ) < 0; norm_num⟩
  have hp : ((0 : ℝ), q₀) ∈ (halfCylTime d).reverse.pastBoundary (wholeMetric d) (halfIncl d) := by
    rw [TimeOrientation.pastBoundary_reverse]; exact zero_mem_futureBoundary_half d hd q₀
  obtain ⟨Ũ, C', D, -, h1, h2, h3, -⟩ := exists_pastBoundaryChartData (X.congr (halfCylTime d).reverse) (hS.isEmbeddedHypersurface.preperfect X.setting_source.two_le_finrank) hS.isMetOnce.reverse hp Filter.univ_mem
  exact ⟨X.congr _, Ũ, C', D, h1, h2, h3⟩

/-! ### An instance of `pastBoundary_eq_empty`: the same half, with its own time orientation -/

/-- `]-∞, 0[` with `a = 1` has no particle horizons: its past is infinite. -/
theorem hasNoHorizon_negLine : HasNoHorizon negLine fun _ ↦ 1 := fun s hs L ↦ by
  have hs : s < 0 := hs
  refine ⟨s - (|L| + 1), show s - (|L| + 1) < 0 by linarith [abs_nonneg L], by linarith [abs_nonneg L], ?_⟩
  simp only [flrwConformalTime, inv_one, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith [le_abs_self L]

/-- **An instance of every hypothesis of `pastBoundary_eq_empty`**: the half `{t < 0}` of `ℝ × S^d`, `d ≥ 2`, extended by the whole cylinder. It has no past boundary point, and the extension is a real one: `(0, q₀)` is a
future boundary point. -/
theorem half_pastBoundary_eq_empty {d : ℕ} (hd : 2 ≤ d) (q₀ : unitSph d) :
    (halfCylTime d).pastBoundary (wholeMetric d) (halfIncl d) = ∅ ∧ ((0 : ℝ), q₀) ∈ (halfCylTime d).futureBoundary (wholeMetric d) (halfIncl d) := by
  have hd1 : 1 ≤ d := by omega
  have X := half_isExtensionOfClass d hd1 q₀
  have hj := isBoundedEmbedding_sphere (V := EuclideanSpace ℝ (Fin (d + 1))) (n := d)
  have hJ : (negLine : Set ℝ).OrdConnected := ordConnected_Iio
  have haC : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) negLine := contDiffOn_const
  have hh : IsCkForm (roundSph d).inner 2 := isCkForm_roundMetric 2
  have hF := joinedWithSpeed_sphere (V := EuclideanSpace ℝ (Fin (d + 1))) hd1
  have hS := flrwTime_isCauchyHypersurface (ha := continuousOn_const) (ha0 := fun _ _ ↦ one_pos) hj hJ haC hh (by rwa [finrank_euclideanSpace_fin]) ⟨-1, by change (-1 : ℝ) < 0; norm_num⟩
  exact ⟨pastBoundary_eq_empty X (hS.isEmbeddedHypersurface.preperfect X.setting_source.two_le_finrank) hS.isMetOnce (flrw_sphere_futureOneConnected haC (fun _ _ ↦ one_pos) hd _)
    (flrwTime_globallyHyperbolic hj hJ haC hh).1 (fun _ _ h _ ↦ flrwTime_iUnion_future hJ Real.pi_pos.le hF hasNoHorizon_negLine hj haC hh h)
    (flrwTime_exists_isCauchySurface_subset_past hJ Real.pi_pos.le hF hasNoHorizon_negLine hj haC hh), zero_mem_futureBoundary_half d hd1 q₀⟩

end WarpedProduct

end Lorentz
