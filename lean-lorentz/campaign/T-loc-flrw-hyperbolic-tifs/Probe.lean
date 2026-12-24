import Lorentz

/-! Probe of T-loc-flrw-hyperbolic-tifs: axioms of every declaration, with the whole strict library imported; the form of `assembly` (campaign/T-loc-c0-chart-two-ends/AUDIT-1.json). -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  for (c, _) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    unless (`Lorentz.FlrwHyperbolicTifs).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    n := n + 1
    for a in ← liftCoreM (collectAxioms c) do
      unless ok.contains a do logError m!"{c} uses {a}"
  logInfo m!"{n} declarations, axioms among propext, Classical.choice, Quot.sound"

open Set Topology Lorentz Lorentz.WarpedProduct Filter in
open scoped Manifold ContDiff in
/-- The hypothesis `H` of `assembly` from its -distance half `HD`: the hypotheses on `γ₁`, `γ₂` are copied from `H`, with `τ = flrwHyp`, and `K` stands for its conclusion. -/
example {d : ℕ} {a : ℝ → ℝ} (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) (hH : NoParticleHorizons a) (K : (ℝ → posLine × EuclideanSpace ℝ (Fin d)) → (ℝ → posLine × EuclideanSpace ℝ (Fin d)) → Prop)
    (HD : ∀ γ₁ γ₂ ω₁ ω₂, ω₁ ≠ ω₂ → Tendsto (fun s ↦ ‖(γ₁ s).2‖⁻¹ • (γ₁ s).2) (𝓝[>] 0) (𝓝 ω₁) → Tendsto (fun s ↦ ‖(γ₂ s).2‖⁻¹ • (γ₂ s).2) (𝓝[>] 0) (𝓝 ω₂) → K γ₁ γ₂)
    (γ₁ γ₂ : ℝ → posLine × EuclideanSpace ℝ (Fin d)) (h1 : (flrwHyp _ ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ₁) (h2 : (flrwHyp _ ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ₂)
    (h3 : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ₁ x) (h4 : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ₂ x)
    (h5 : ¬ ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp _ ha ha0).causality.Iplus ⊤ {γ₁ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp _ ha ha0).causality.Iplus ⊤ {γ₂ t})
    (h6 : ¬ ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp _ ha ha0).causality.Iplus ⊤ {γ₂ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp _ ha ha0).causality.Iplus ⊤ {γ₁ t}) : K γ₁ γ₂ := by
  obtain ⟨ω₁, ω₂, -, -, hne, k1, k2⟩ := flrwHyp_tif_exists_ne hH h1 h3 h2 h4 h5 h6
  exact HD γ₁ γ₂ ω₁ ω₂ hne k1 k2

#print axioms Lorentz.WarpedProduct.flrwHyp_prop_3_8
#print axioms Lorentz.WarpedProduct.flrwHyp_tif_exists_ne
#print axioms Lorentz.WarpedProduct.nullEndCurve_not_subset
#print axioms Lorentz.WarpedProduct.restCurve_horizon
#check @Lorentz.WarpedProduct.flrwHyp_prop_3_8
