import Lorentz.SliceLevel
open Lorentz Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

/-- The C² case of the target, with the hypersurface: C² metric on a C³ manifold. -/
example {E M K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) 2 M]
    [IsManifold 𝓘(ℝ, E) 3 M] [IsManifold 𝓘(ℝ, E) (((1 : ℕ∞) : ℕ∞ω) + 1) M] [T2Space M]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (hd : finrank ℝ K + 1 = finrank ℝ E)
    {g : Metric E M} (hg : g.IsCkMetric 2) (τ : TimeOrientation g) {U : Opens M} {S : Set M}
    (hG : τ.causality.GloballyHyperbolic) (hSU : S ⊆ U)
    (hS : τ.causality.IsCauchySurface S) (hS' : τ.causality.IsCauchySurfaceOn U S)
    (hK : τ.causality.CompactSlabs ⊤ S) {p : M} (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ τ.causality.Jplus ⊤ S)
    (h310 : τ.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S ⊆ {p})
    {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ (V W : Opens M) (w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x) (q r₀ : M) (c : ℝ),
      closure (V : Set M) ⊆ O ∧ τ.IsSlice 1 S U W V w p q r₀ c ∧
      ∃ R : RegularLevel E M K (((1 : ℕ∞) : ℕ∞ω) + 1),
        range R.val = {r | r ∈ W ∧ r ∈ τ.causality.Iplus ⊤ S ∧ τ.pastTimeSep V w q r = c} ∧
        g.IsSpacelikeHypersurface K R.val := by
  have h1 : (((1 : ℕ∞) : ℕ∞ω) + 1) ≤ 2 := by norm_num [one_add_one_eq_two]
  have h2 : (2 : ℕ∞ω) + 1 ≤ 3 := by norm_num
  obtain ⟨V, W, w, q, r₀, c, h3, h4, -⟩ := TimeOrientation.exists_isSlice (m := 1) one_ne_zero h1 h2 hg hG hSU
    (TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) hS)
    (TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) hS') hK hp hpS h310 hO
  exact ⟨V, W, w, q, r₀, c, h3, h4, h4.exists_regularLevel (m := 1) one_ne_zero h1 h2 hg hd⟩

/-- `∂U` is not empty in the instance. -/
example : ((1 : ℝ), (0 : ℝ)) ∈ frontier (halfSpace ℝ 1 : Set (ℝ × ℝ)) := by
  rw [Lorentz.frontier_halfSpace]; rfl

#print axioms Causal.Causality.IsPastSeparation.exists_level
#print axioms Causal.Causality.IsPastSeparation.diff_subset
#print axioms Metric.IsConvexNormal.exists_level_of_subset_Iplus
#print axioms TimeOrientation.IsSlice.spacelike
#print axioms TimeOrientation.IsSlice.exists_regularLevel
#print axioms TimeOrientation.exists_isSlice_of_causallyConvexIn
#print axioms TimeOrientation.exists_isSlice
#print axioms TimeOrientation.exists_isSlice_past
#print axioms minkowski_halfSpace_hypotheses
#print axioms minkowski_exists_isSlice
