import Causal.Cone.Step.Cap

/-!
# A function that increases along the cones increases strictly along `≤`

Target `T-cone-step-function`, written by its audit for `T-cone-smooth-cauchy-time`. No label of ETT is certified. Compare the remark of Bernard–Suhr,
arXiv 1512.08410, § 1, that a Lyapounov function without critical point is a temporal function.

`f : M → ℝ` is `C¹` with `df(v) > 0` for every `v` of `C`, at every point.

* `abs_sub_le_of_coneLe`: `df(v) ≥ |dρ(v)|` on `C` over `U` gives `|ρ y - ρ x| ≤ f y - f x` when `x ≤_U y`. So `f` is unbounded along a causal curve where `ρ` is.
* **`lt_of_coneLe_of_incAt`**: `x ≤_U y` and `x ≠ y` give `f x < f y`. On the compact image of a causal curve from `x` to `y`, a multiple of `f` is steep for a bump function `ρ` with
  `ρ x = 1`, `ρ y = 0` (`exists_mul_of_incAt_compact`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {C : ClosedConeField E M} {f ρ : M → ℝ} {U : Set M} {x y : M}

/-- **A function steep for `ρ` controls `ρ` along `≤`.** -/
theorem abs_sub_le_of_coneLe (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ)
    (h : ∀ z ∈ U, ∀ v ∈ coneAt C.carrier z, |dAt ρ ⟨z, v⟩| ≤ dAt f ⟨z, v⟩) (hxy : ConeLe C.withZero U x y) :
    |ρ y - ρ x| ≤ f y - f x := by
  have hdf : ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z := fun z ↦ (hf z).mdifferentiableAt one_ne_zero
  have hdρ : ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ z := fun z ↦ (hρ z).mdifferentiableAt one_ne_zero
  have hρ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 fun z ↦ -ρ z := hρ.neg
  have h1 := le_of_coneLe (C := C) (hf.add hρ) (fun z hz v hv ↦ by
    have := h z hz v hv
    change 0 ≤ dAt (fun z ↦ f z + ρ z) ⟨z, v⟩
    rw [dAt_add (hdf z) (hdρ z)]
    linarith [neg_abs_le (dAt ρ ⟨z, v⟩)]) hxy
  have h2 := le_of_coneLe (C := C) (hf.add hρ') (fun z hz v hv ↦ by
    have := h z hz v hv
    change 0 ≤ dAt (fun z ↦ f z + -ρ z) ⟨z, v⟩
    rw [dAt_add (hdf z) ((hρ' z).mdifferentiableAt one_ne_zero), dAt_neg (hdρ z)]
    linarith [le_abs_self (dAt ρ ⟨z, v⟩)]) hxy
  simp only [Pi.add_apply] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable [FiniteDimensional ℝ E] [T2Space M]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- Two points are separated by a `C¹` function. -/
theorem exists_contMDiff_separating [IsManifold 𝓘(ℝ, E) 1 M] (hxy : x ≠ y) :
    ∃ ρ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ ∧ ρ x = 1 ∧ ρ y = 0 := by
  set e := chartAt E x with he
  have hxs : x ∈ e.source := mem_chart_source E x
  have hq : e x ∈ e.target := e.map_source hxs
  have hN : e.target ∩ e.symm ⁻¹' {y}ᶜ ∈ 𝓝 (e x) := inter_mem (e.open_target.mem_nhds hq)
    ((e.continuousAt_symm hq).preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by
      rw [e.left_inv hxs]; exact hxy)))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  let χ : ContDiffBump (e x) := ⟨r / 2, r, by positivity, by linarith⟩
  have h0 : ∀ q, q ∉ Metric.closedBall (e x) r → χ q = 0 := fun q hq ↦ χ.zero_of_le_dist (not_le.1 fun h ↦ hq h).le
  refine ⟨ofChart x χ, contMDiff_ofChart (isCompact_closedBall _ _) (fun q hq ↦ (hball hq).1) h0 χ.contDiff, ?_, ?_⟩
  · rw [ofChart_of_mem hxs]
    exact χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  · by_cases hys : y ∈ e.source
    · rw [ofChart_of_mem hys]
      exact h0 _ fun h ↦ (hball h).2 (e.left_inv hys)
    · exact ofChart_of_notMem hys

/-- **A `C¹` function which increases along the cones over `U` increases strictly along `≤_U`.** -/
theorem lt_of_coneLe_of_incAt (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f) (h : ∀ z ∈ U, IncAt C f z)
    (hxy : ConeLe C.withZero U x y) (hne : x ≠ y) : f x < f y := by
  obtain ⟨ρ, hρ, h1, h2⟩ := exists_contMDiff_separating (E := E) hne
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := hxy
  have hL : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  have hLU : γ '' Icc a b ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hγ.mem t ht
  obtain ⟨a₀, h0, ha⟩ := exists_mul_of_incAt_compact C hf hρ hL fun z hz ↦ h z (hLU hz)
  have hd : ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z := fun z ↦ (hf z).mdifferentiableAt one_ne_zero
  have h3 := abs_sub_le_of_coneLe (C := C) (U := γ '' Icc a b) (f := fun z ↦ a₀ * f z) (contMDiff_const.mul hf) hρ
    (fun z hz v hv ↦ by rw [dAt_mul_left a₀ (hd z)]; exact ha a₀ le_rfl z hz v hv)
    ⟨γ, a, b, hγ.subarc le_rfl hγ.le le_rfl fun t ht ↦ mem_image_of_mem γ ht, rfl, rfl⟩
  rw [h1, h2] at h3
  norm_num at h3
  nlinarith

end Causal
