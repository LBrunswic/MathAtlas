import Lorentz.FlrwHyperbolicDistance

open Bundle Set Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct
set_option maxSynthPendingDepth 3

namespace Lorentz.WarpedProduct

#print axioms hypDir_hypPolarMap
#print axioms ofReal_mul_enorm_hypDir_le_arcLength
#print axioms lt_norm_of_notMem_Jminus
#print axioms exists_radius
#print axioms flrwHyp_length_gt
#print axioms flrwHyp_length_integral_gt
#print axioms sbierski_prop_3_13
#print axioms noParticleHorizons_of_growth
#print axioms sq_instance
#check @flrwHyp_length_integral_gt
#check @sbierski_prop_3_13

/-- The hypothesis `H` of the assembly (AUDIT-1 of T-loc-c0-chart-two-ends), for `T = t`, from what T-loc-flrw-hyperbolic-tifs has to give (`tifs`). -/
example {d : ℕ} {a : ℝ → ℝ} (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) (hH : NoParticleHorizons a) (hgrow : Tendsto (fun t ↦ a t * Real.exp (flrwConformalTime a t 1)) (𝓝[>] 0) atTop) :
    let N := posLine × EuclideanSpace ℝ (Fin d); let τ := flrwHyp (EuclideanSpace ℝ (Fin d)) ha ha0
    ∀ (_ : ∀ (γ₁ γ₂ : ℝ → N), τ.IsPiecewiseTimelike ∞ (Ioc 0 1) γ₁ → τ.IsPiecewiseTimelike ∞ (Ioc 0 1) γ₂ → (∀ x, ¬ IsPastEnd (Ioc 0 1) γ₁ x) → (∀ x, ¬ IsPastEnd (Ioc 0 1) γ₂ x) →
      (¬ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ₁ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ₂ t}) → (¬ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ₂ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ₁ t}) →
        ∃ ω₁ ω₂, ω₁ ≠ ω₂ ∧ Tendsto (fun s ↦ ‖(γ₁ s).2‖⁻¹ • (γ₁ s).2) (𝓝[>] 0) (𝓝 ω₁) ∧ Tendsto (fun s ↦ ‖(γ₂ s).2‖⁻¹ • (γ₂ s).2) (𝓝[>] 0) (𝓝 ω₂)),
    ∀ (γ₁ γ₂ : ℝ → N) (q : N), τ.IsPiecewiseTimelike ∞ (Ioc 0 1) γ₁ → τ.IsPiecewiseTimelike ∞ (Ioc 0 1) γ₂ → (∀ x, ¬ IsPastEnd (Ioc 0 1) γ₁ x) → (∀ x, ¬ IsPastEnd (Ioc 0 1) γ₂ x) →
      (¬ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ₁ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ₂ t}) → (¬ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ₂ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ₁ t}) →
      ∀ K : ℝ, ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∀ c : ℝ → N, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) ∞ c (Icc 0 1) → (∀ v ∈ Icc (0 : ℝ) 1, (fun x : N ↦ x.1.1) (c v) = t ∧ c v ∉ τ.causality.Jminus ⊤ {q}) →
        c 0 ∈ γ₁ '' Ioc 0 1 → c 1 ∈ γ₂ '' Ioc 0 1 → K < ∫ v in (0 : ℝ)..1, √((flrwMetric posLine (hypMetric (EuclideanSpace ℝ (Fin d))) ha ha0).val (c v)
          (Metric.velocityOn (E := ℝ × EuclideanSpace ℝ (Fin d)) c (Icc 0 1) v) (Metric.velocityOn (E := ℝ × EuclideanSpace ℝ (Fin d)) c (Icc 0 1) v)) := by
  intro N τ tifs γ₁ γ₂ q h1 h2 h3 h4 h5 h6 K
  obtain ⟨ω₁, ω₂, hω, l1, l2⟩ := tifs γ₁ γ₂ h1 h2 h3 h4 h5 h6
  exact flrwHyp_length_integral_gt hH hgrow h1 h2 l1 l2 hω q K

end Lorentz.WarpedProduct
