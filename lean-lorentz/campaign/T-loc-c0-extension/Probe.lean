import Lorentz.C0Extension

/-! Probe of T-loc-c0-extension: the printed statements restated with `k : ℕ`, two uses, and the axioms. Not a module of the library. -/

open Set Function Module
open scoped Manifold ContDiff

namespace Lorentz

/-- Lemma 2.17, every definition of the extension unfolded. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M']
    [IsManifold 𝓘(ℝ, E') ∞ M'] [T2Space M'] [SecondCountableTopology M'] [ConnectedSpace M']
    (hE : 2 ≤ finrank ℝ E) (hd : finrank ℝ E = finrank ℝ E') {g : Metric E M} (hg : g.IsCkMetric ∞) (τ : TimeOrientation g) (k : ℕ)
    {g' : Metric E' M'} (hg' : g'.IsCkMetric k) {ι : M → M'} (h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ι) (h2 : Topology.IsEmbedding ι)
    (h3 : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      g'.val (ι x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x w) = g.val x v w) (h4 : range ι ≠ univ) :
    ∃ γ : ℝ → M', g'.IsPiecewiseTimelikeCurve ∞ (Icc 0 1) γ ∧ γ '' Ico 0 1 ⊆ range ι ∧ γ 1 ∈ (range ι)ᶜ :=
  TimeOrientation.IsCkExtension.exists_timelikeCurve_leaving (τ := τ) (k := (k : ℕ∞))
    ⟨⟨‹_›, ‹_›, ‹_›, hE⟩, ‹_›, hg, ⟨‹_›, ‹_›, ‹_›, hd ▸ hE⟩, ‹_›, h1, h2, h3, h4, hd, by exact_mod_cast hg'⟩

/-- The C⁰ case of the bundled lemma. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {g : Metric E M} {τ : TimeOrientation g}
    (h : ∀ X : CkExtension τ 0, ¬ ∃ γ : ℝ → X.carrier, X.metric.IsPiecewiseTimelikeCurve ∞ (Icc 0 1) γ ∧ γ '' Ico 0 1 ⊆ range X.emb ∧
      γ 1 ∈ (range X.emb)ᶜ) : τ.IsCkInextendible 0 := fun ⟨X⟩ ↦ h X X.exists_timelikeCurve_leaving

end Lorentz

#print axioms Lorentz.TimeOrientation.IsCkExtension
#print axioms Lorentz.CkExtension
#print axioms Lorentz.TimeOrientation.IsCkExtendible
#print axioms Lorentz.TimeOrientation.IsCkInextendible
#print axioms Lorentz.TimeOrientation.IsCkExtension.closure_range_diff_nonempty
#print axioms Lorentz.TimeOrientation.IsCkExtension.exists_timelikeCurve_leaving
#print axioms Lorentz.CkExtension.exists_timelikeCurve_leaving
#print axioms Lorentz.Metric.exists_timelikeCurve_leaving_of_isOpen
#print axioms Lorentz.Metric.exists_nhds_timeOrientation
#print axioms Lorentz.Metric.exists_nhds_hasChronalNeighbourEverywhere
#print axioms Lorentz.TimeOrientation.IsCkExtension.isSpacetimeExtension_or_dual
#print axioms Lorentz.TimeOrientation.IsCkInextendible.of_le
#print axioms Lorentz.IsEmbeddedHypersurface
#print axioms Lorentz.TimeOrientation.IsCauchyHypersurface
#print axioms Lorentz.TimeOrientation.HasCauchyHypersurface
#print axioms Lorentz.TimeOrientation.isMetOnce_iff_forall_timelike
#print axioms Lorentz.TimeOrientation.isMetOnce_iff_isTimelikeCauchyOn
#print axioms Lorentz.TimeOrientation.isCauchyHypersurface_iff
#print axioms Lorentz.TimeOrientation.isCauchyHypersurface_of_isCauchySurface
#print axioms Lorentz.TimeOrientation.isCauchySurface_iff
#print axioms Lorentz.TimeOrientation.isCauchyHypersurface_iff_isCauchySurface
#print axioms Lorentz.minkowskiSlab_isCkExtendible
#print axioms Lorentz.kinkMetric_isCkExtension
#print axioms Lorentz.twistedMetric_isCkExtension
#print axioms Lorentz.twistedMetric_exists_leaving
#print axioms Lorentz.graph_isCauchyHypersurface
#print axioms Lorentz.minkowski_hasCauchyHypersurface
#print axioms Lorentz.sbierski_def_2_12_not_ett
