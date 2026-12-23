import Lorentz.MinkowskiInextendible

/-!
# Extensions of extensions, and the end of a timelike curve

Programme target T-loc-schw-c0-inextendible (`programme/roadmap.toml`; layer 3, model `schwarzschild`), part 1: general lemmas on the extensions of Sbierski 1507.00601, Definition 2.15. **No label is
marked.**

* **`TimeOrientation.IsCkExtension.trans`**: an extension of an extension is an extension (`InexSchwarzschild2.tex:809`, `:811`: « `M̃` clearly furnishes a C⁰-extension of `M_ext` »), of the
  class of the outer one.
* **`TimeOrientation.IsCkExtension.exists_lift_end`**: a timelike curve `γ` of `M` over `[-1, 0)` that is at the end in the image of `N`, and whose image in `M'` extends to `[-1, 0]` as a timelike curve, gives
  a timelike curve of `N` over `[-1, 0)` with the same property: the end of `γ`, with the time multiplied by a constant.
* `TimeOrientation.PreservesTimeOrientation.reverse_left`: a map that reverses the time orientation, read from the other side.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| extensions in the sense of Definition 2.15 | ✓ carried; no time orientation of `M'` |
| curves piecewise smooth, Definition 2.1 | ✓ carried, over `[-1, 0)` and `[-1, 0]` as in Theorems 4.10 and 4.11 |

## SCOPE (disclosed)

* `exists_lift_end` is for the intervals of the paper only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' u₀ v v' v₀

section General

variable {E₀ : Type u₀} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {N : Type v₀} [TopologicalSpace N] [ChartedSpace E₀ N] [IsManifold 𝓘(ℝ, E₀) 1 N]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M' : Type v'} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M']
  {gN : Metric E₀ N} {gM : Metric E M} {g' : Metric E' M'} {τ : TimeOrientation gN} {σ : TimeOrientation gM} {k l : ℕ∞} {ψ : N → M} {ι : M → M'}

/-- **An extension of an extension is an extension** (`:809`, « furnishes a `C^0`-extension of `\Mext` »). -/
theorem TimeOrientation.IsCkExtension.trans (h : σ.IsCkExtension g' k ι) (h' : τ.IsCkExtension gM l ψ) : τ.IsCkExtension g' k (ι ∘ ψ) where
  setting_source := h'.setting_source
  connected_source := h'.connected_source
  isCkMetric_source := h'.isCkMetric_source
  setting := h.setting
  connected := h.connected
  contMDiff := h.contMDiff.comp h'.contMDiff
  isEmbedding := h.isEmbedding.comp h'.isEmbedding
  val_mfderiv := (h.isIsometricMap.comp h'.isIsometricMap).val_mfderiv
  range_ne_univ h1 := h.range_ne_univ (univ_subset_iff.1 (h1 ▸ range_comp_subset_range ψ ι))
  finrank_eq := h'.finrank_eq.trans h.finrank_eq
  isCkMetric := h.isCkMetric

/-- **The end of a timelike curve that is eventually in the image of `N`**, with the time changed by a factor to run over `[-1, 0)` again: a timelike curve `δ` of `N`, and `ι ∘ ψ ∘ δ` extends to `[-1, 0]` if `ι ∘ γ`
does. -/
theorem TimeOrientation.IsCkExtension.exists_lift_end (h' : τ.IsCkExtension gM l ψ) {γ : ℝ → M} {γ' : ℝ → M'} (hγ : gM.IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ)
    (hγ' : g'.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ') (he : EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0)) (hr : ∀ᶠ s in 𝓝[<] (0 : ℝ), γ s ∈ range ψ) :
    ∃ q > (0 : ℝ), ∃ δ : ℝ → N, gN.IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) δ ∧ (∀ s ∈ Ico (-1 : ℝ) 0, ψ (δ s) = γ (q * s)) ∧ Tendsto (fun s ↦ q * s) (𝓝[<] 0) (𝓝[<] 0) ∧
      ∃ γ'' : ℝ → M', g'.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ'' ∧ EqOn γ'' (fun s ↦ (ι ∘ ψ) (δ s)) (Ico (-1) 0) := by
  haveI := h'.setting_source.finiteDimensional
  haveI := h'.setting.finiteDimensional
  haveI := h'.setting_source.smooth
  haveI := h'.setting.smooth
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨a, ha, h1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hr
  -- `s₀ = -q`
  obtain ⟨q, hq, hq1, hqa⟩ : ∃ q > (0 : ℝ), q ≤ 1 ∧ a < -q :=
    ⟨min 1 (-a / 2), lt_min one_pos (by linarith [mem_Iio.1 ha]), min_le_left _ _, by have := min_le_right 1 (-a / 2); linarith [mem_Iio.1 ha]⟩
  have h2 : ∀ s ∈ Ico (-1 : ℝ) 0, q * s ∈ Ico (-q) 0 := fun s hs ↦ ⟨by nlinarith [hs.1], mul_neg_of_pos_of_neg hq hs.2⟩
  have hsub : Ico (-q) 0 ⊆ Ico (-1) 0 := Ico_subset_Ico_left (by linarith)
  have h3 : gM.IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) fun s ↦ γ (q * s) := by
    have := (hγ.comp_affine hinf hq 0).mono hinf (J := Ico (-1) 0) (fun s hs ↦ by simpa using hsub (h2 s hs)) ordConnected_Ico ⟨-1, by simp, -1 / 2, by norm_num, by norm_num⟩
    simpa using this
  have h4 : g'.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) fun s ↦ γ' (q * s) := by
    have := (hγ'.comp_affine hinf hq 0).mono hinf (J := Icc (-1) 0) (fun s hs ↦ by
      change q * s + 0 ∈ Icc (-1 : ℝ) 0
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩) ordConnected_Icc ⟨-1, by simp, 0, by simp, by norm_num⟩
    simpa using this
  obtain ⟨δ, h5, h6⟩ := h'.isIsometricMap.exists_lift h'.finrank_eq h'.isEmbedding.injective hinf h'.contMDiff h3 fun s hs ↦ h1 ⟨hqa.trans_le (h2 s hs).1, (h2 s hs).2⟩
  refine ⟨q, hq, δ, h5, fun s hs ↦ (h6 hs).symm, ?_, _, h4, fun s hs ↦ (he (hsub (h2 s hs))).trans (congrArg ι (h6 hs))⟩
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun s hs ↦ mul_neg_of_pos_of_neg hq hs⟩
  have : Tendsto (fun s : ℝ ↦ q * s) (𝓝 0) (𝓝 (q * 0)) := (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

omit [IsManifold 𝓘(ℝ, E₀) 1 N] in
private theorem neg_swap (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E₀ →L[ℝ] E) (a : E) (b : E₀) (h : B (-a) (L b) < 0) : B a (L (-b)) < 0 := by
  rwa [map_neg, map_neg, ← neg_apply, ← map_neg B]

/-- A map that preserves the orientations `τ`, `-σ` preserves `-τ`, `σ`. -/
theorem TimeOrientation.PreservesTimeOrientation.reverse_left (h : τ.PreservesTimeOrientation σ.reverse ψ) : τ.reverse.PreservesTimeOrientation σ ψ :=
  fun x ↦ neg_swap (E₀ := E₀) (E := E) (gM.form (ψ x)) (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) ψ x) (σ.field (ψ x)) (τ.field x) (h x)

end General

end Lorentz
