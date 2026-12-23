import Lorentz.BoundaryGraph.Past
import Lorentz.FlrwCausal
import Lorentz.Kruskal

/-!
# An instance: the half `{t < 0}` of the static cylinder `ℝ × S^d`

Programme target T-loc-c0-boundary-graph (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the papers have no ledger. Sources: Sbierski, arXiv 1711.11380, Proposition 2.2, quoted by
the lines of `references/sbierski/text/sbierski2017proof.txt`, and arXiv 2312.07443, Proposition 2.1, `references/sbierski/text/sbierski2023c.txt`.

* `half_isExtensionOfClass`: the cylinder extends its half. `zero_mem_futureBoundary_half`: `(0, q₀)` is a future boundary point.
* **`half_instance`**: the two propositions apply, with `Σ = {t = -1}`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter Function
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace WarpedProduct

/-- `]-∞, 0[`. -/
def negLine : Opens ℝ := ⟨Iio 0, isOpen_Iio⟩

variable (d : ℕ)

private theorem fact_dim : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) := ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_dim

/-- The unit sphere `S^d` of `ℝ^{d+1}`. -/
abbrev unitSph : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- Its round metric. -/
abbrev roundSph := roundMetric (EuclideanSpace ℝ (Fin (d + 1))) d

/-- The half `{t < 0}` of the static cylinder `ℝ × S^d`, `-dt² + γ`, time-oriented by `∂_t`. -/
abbrev halfCylTime : TimeOrientation (flrwMetric negLine (roundSph d) (a := fun _ ↦ 1) continuousOn_const fun _ _ ↦ one_pos) :=
  flrwTime negLine (roundSph d) continuousOn_const fun _ _ ↦ one_pos

/-- The static cylinder `ℝ × S^d` with `-dt² + γ`. -/
abbrev wholeMetric : Metric (ℝ × EuclideanSpace ℝ (Fin d)) (ℝ × unitSph d) := staticMetric (roundSph d)

/-- The inclusion. -/
def halfIncl (x : negLine × unitSph d) : ℝ × unitSph d := Prod.map Subtype.val id x

theorem range_halfIncl : range (halfIncl d) = {x | x.1 < 0} := by
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact y.1.2, fun hx ↦ ⟨(⟨x.1, hx⟩, x.2), rfl⟩⟩

theorem mem_frontier_half (q₀ : unitSph d) : ((0 : ℝ), q₀) ∈ frontier (range (halfIncl d)) := by
  have ho : IsOpen (range (halfIncl d)) := by rw [range_halfIncl]; exact isOpen_lt continuous_fst continuous_const
  rw [ho.frontier_eq, range_halfIncl]
  refine ⟨?_, fun h ↦ lt_irrefl (0 : ℝ) h⟩
  have h2 : Tendsto (fun s : ℝ ↦ (s, q₀)) (𝓝[<] 0) (𝓝 (0, q₀)) := ((by fun_prop : Continuous fun s : ℝ ↦ (s, q₀)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with s hs using hs)

/-- **The half is extended by the whole cylinder**, in the sense of Definition 1.2. -/
theorem half_isExtensionOfClass (hd : 1 ≤ d) (q₀ : unitSph d) : (halfCylTime d).IsExtensionOfClass (wholeMetric d) ⊤ 0 (halfIncl d) := by
  have hiso : (flrwMetric negLine (roundSph d) (a := fun _ ↦ 1) continuousOn_const fun _ _ ↦ one_pos).IsIsometricMap (wholeMetric d) (halfIncl d) :=
    isIsometricMap_prodMap_of_base (lineMetric.restrict_isIsometricMap negLine) (fun _ ↦ rfl) contMDiff_id fun q v w ↦ by rw [mfderiv_id]; rfl
  have hf : 2 ≤ finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) := by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega
  refine ⟨⟨inferInstance, inferInstance, inferInstance, hf⟩, flrwMetric_isCkMetric _ _ (isCkForm_roundMetric _) contDiffOn_const, ⟨inferInstance, inferInstance, inferInstance, hf⟩,
    contMDiff_prodMk (contMDiff_subtype_val.comp contMDiff_fst) contMDiff_snd, IsEmbedding.subtypeVal.prodMap .id, hiso.val_mfderiv, ⟨_, mem_frontier_half d q₀⟩, rfl, staticMetric_isCkMetric (isCkForm_roundMetric _)⟩

/-- **`(0, q₀)` is a future boundary point of the half**, by the observer at rest at `q₀`. -/
theorem zero_mem_futureBoundary_half (hd : 1 ≤ d) (q₀ : unitSph d) : ((0 : ℝ), q₀) ∈ (halfCylTime d).futureBoundary (wholeMetric d) (halfIncl d) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have X := half_isExtensionOfClass d hd q₀
  have hid : lineTime.IsPiecewiseTimelike ∞ (Icc (-1) 0) (fun s : ℝ ↦ s) := by
    have hseg : ∀ x y : ℝ, x < y → lineTime.IsTimelikeSegment ∞ (fun s : ℝ ↦ s) x y := fun x y hxy ↦ by
      refine ⟨contMDiffOn_id, fun t ht ↦ lineTime_isFutureTimelike_iff.2 ?_⟩
      have h1 : (Metric.velocityOn (E := ℝ) (fun s : ℝ ↦ s) (Icc x y) t : ℝ) = derivWithin (fun s : ℝ ↦ s) (Icc x y) t := velocityOn_eq_derivWithin _ _ _
      rw [h1, show derivWithin (fun s : ℝ ↦ s) (Icc x y) t = 1 from (hasDerivWithinAt_id t _).derivWithin (uniqueDiffOn_Icc hxy t ht)]; exact one_pos
    exact ⟨ordConnected_Icc, fun t _ r _ hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r t hrt⟩, fun t _ r _ hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t r hrt⟩⟩
  have h1 : (staticTime (roundSph d)).IsPiecewiseTimelike ∞ (Icc (-1) 0) (fun s : ℝ ↦ (s, q₀)) :=
    (isPiecewiseTimelike_slice_iff (h := roundSph d) (τ := lineTime) q₀ hn).2 hid
  have hT : ∀ {I : Set ℝ}, I ⊆ Icc (-1) 0 → I.OrdConnected → I.Nontrivial → (wholeMetric d).IsPiecewiseTimelikeCurve ∞ I (fun s : ℝ ↦ (s, q₀)) := fun hI ho hne ↦
    (Metric.isPiecewiseTimelikeCurve_iff (staticTime (roundSph d)) hn).2 ⟨hne, .inl (h1.mono hI ho)⟩
  have hne : (Ico (-1 : ℝ) 0).Nontrivial := ⟨-1, by norm_num, -1 / 2, by norm_num, by norm_num⟩
  obtain ⟨γ, hγ, he⟩ := X.isIsometricMap.exists_lift rfl X.isEmbedding.injective hn X.contMDiff (hT Ico_subset_Icc_self ordConnected_Ico hne) fun s hs ↦ by
    rw [range_halfIncl]; exact hs.2
  have hγt : ∀ s ∈ Ico (-1 : ℝ) 0, (γ s).1.1 = s := fun s hs ↦ (congrArg Prod.fst (he hs)).symm
  refine TimeOrientation.mem_futureBoundary_of_isPiecewiseTimelikeCurve (mem_frontier_half d q₀) (hT subset_rfl ordConnected_Icc ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩) rfl
    ((TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨hne, ((Metric.isPiecewiseTimelikeCurve_iff (halfCylTime d) hn).1 hγ).2.resolve_right fun h2 ↦ ?_⟩) he
  have h3 := h2.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) (show (-1 : ℝ) ∈ Ico (-1 : ℝ) 0 by norm_num) (show (-1 / 2 : ℝ) ∈ Ico (-1 : ℝ) 0 by norm_num) (by norm_num)
  rw [TimeOrientation.reverse_lt_iff] at h3
  have h4 := flrwTime_lt_of_lt h3
  rw [hγt _ (by norm_num), hγt _ (by norm_num)] at h4
  norm_num at h4

/-- **An instance of the hypotheses**: the half `{t < 0}` of the cylinder, `Σ = {t = -1}`, the boundary point `(0, q₀)`; a future boundary chart, and a past one for the opposite time orientation. -/
theorem half_instance (hd : 1 ≤ d) (q₀ : unitSph d) :
    (∃ ε₀ > 0, ∃ r > 0, ∀ ε₁ ∈ Ioc 0 r, ∃ f ψ, IsFutureBoundaryChart (d := d) (wholeMetric d) (halfIncl d) (halfCylTime d) {x | x.1.1 = -1} 1 ε₀ ε₁ f ψ (0, q₀)) ∧
      ∃ ε₀ > 0, ∃ r > 0, ∀ ε₁ ∈ Ioc 0 r, ∃ f ψ, IsPastBoundaryChart (d := d) (wholeMetric d) (halfIncl d) (halfCylTime d).reverse {x | x.1.1 = -1} 1 ε₀ ε₁ f ψ (0, q₀) := by
  have X := half_isExtensionOfClass d hd q₀
  have hfr : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 := by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm]
  have hS := flrwTime_isCauchyHypersurface (ha := continuousOn_const) (ha0 := fun _ _ ↦ one_pos) (isBoundedEmbedding_sphere (V := EuclideanSpace ℝ (Fin (d + 1))) (n := d)) (J := negLine) ordConnected_Iio (a := fun _ ↦ 1) contDiffOn_const
    (isCkForm_roundMetric 2) (by rwa [finrank_euclideanSpace_fin]) ⟨-1, by change (-1 : ℝ) < 0; norm_num⟩
  have hSe : range (timeSlice (F := unitSph d) (⟨-1, by change (-1 : ℝ) < 0; norm_num⟩ : negLine)) = {x | x.1.1 = -1} := by
    rw [range_timeSlice]; ext x; exact Subtype.ext_iff
  have hpre := hS.isEmbeddedHypersurface.preperfect X.setting_source.two_le_finrank
  have hmet := hS.isMetOnce
  rw [hSe] at hpre hmet
  have h0 := zero_mem_futureBoundary_half d hd q₀
  obtain ⟨ε₀, h1, r, h2, h3⟩ := exists_isFutureBoundaryChart X hfr hpre hmet h0 one_pos univ_mem
  obtain ⟨ε₀', h1', r', h2', h3'⟩ := exists_isPastBoundaryChart (X.congr (halfCylTime d).reverse) hfr hpre hmet.reverse (by rwa [TimeOrientation.pastBoundary_reverse]) one_pos univ_mem
  refine ⟨⟨ε₀, h1, r, h2, fun ε₁ hε₁ ↦ ?_⟩, ε₀', h1', r', h2', fun ε₁ hε₁ ↦ ?_⟩
  · obtain ⟨f, ψ, h4, -⟩ := h3 ε₁ hε₁; exact ⟨f, ψ, h4⟩
  · obtain ⟨f, ψ, h4, -⟩ := h3' ε₁ hε₁; exact ⟨f, ψ, h4⟩

end WarpedProduct

end Lorentz
