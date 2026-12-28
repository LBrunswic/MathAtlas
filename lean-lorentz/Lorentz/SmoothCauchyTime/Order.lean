import Lorentz.MetricCone.Lipschitz
import Lorentz.GloballyHyperbolic
import Lorentz.NoUGHDFlat.Product
import Causal.Cone.Time.Theorem

/-!
# Global hyperbolicity for the two causal relations of a metric

Programme target `T-loc-c0-smooth-cauchy-time`. No label. `C = τ.causality` is the causality by piecewise C¹ curves, `D = τ.coneCausality` that by
locally Lipschitz curves; they have the same `≪`, and `≤` of `C` is contained in that of `D` (OQ-180 is open).

* `coneCausality_globallyHyperbolic_iff`: `D` is globally hyperbolic if and only if the cone field of the metric is hyperbolic in the sense of
  Bernard and Suhr. For every continuous metric.
* **`causality_eq_coneCausality_of_globallyHyperbolic`: for a locally Lipschitz metric, if `C` is globally hyperbolic then `C = D`**, on every open
  set. So nothing depends on the choice there.
* `globallyHyperbolic_iff_eq_of_coneCausality`: for a locally Lipschitz metric with `D` globally hyperbolic, `C` is if and only if `C = D`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz.TimeOrientation

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} {τ : TimeOrientation g}

/-- **The cones of a metric are hyperbolic if and only if `D` is globally hyperbolic**, for a continuous metric. -/
theorem coneCausality_globallyHyperbolic_iff [T2Space M] : τ.coneCausality.GloballyHyperbolic ↔ τ.conePair.causal.IsHyperbolic := by
  rw [τ.conePair.isHyperbolic_iff τ.conePair_nonempty, and_iff_right τ.conePair_isRegularCone]

/-- If `D` is causal, so is `C`. -/
theorem isCausal_of_coneCausality (h : τ.coneCausality.IsCausal) : τ.causality.IsCausal :=
  fun _ _ h1 h2 ↦ h (le_coneCausality h1) (le_coneCausality h2)

section Lipschitz

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 M] [T2Space M]

/-- **For a locally Lipschitz metric, a closed `≤` of a causal `C` gives `C = D`.** -/
theorem causality_eq_coneCausality_of_isClosed (hg : g.IsLocallyLipschitz) (hc : τ.causality.IsCausal)
    (hcl : IsClosed {z : M × M | τ.causality.le ⊤ z.1 z.2}) : τ.causality = τ.coneCausality := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hSC := (Causal.Causality.stronglyCausal_of_isClosed_le τ.causality_causallyArcConnected hc hcl).stronglyCausalOpen
    τ.causality_tarentin (τ.causality_causallyOpen hg)
  refine causality_eq_of_basis fun x N hN ↦ ?_
  obtain ⟨V, hx, hVN, -, hconv⟩ := hSC x N hN
  refine ⟨V, hx, hVN, fun a b hab ↦ ?_⟩
  -- `a ≤ b` in `M`, because `≤` is closed
  have h1 : τ.causality.le ⊤ a b := by
    have h2 := mem_closure_lt_of_coneCausality_le hg hab
    exact hcl.closure_subset_iff.2 (fun z hz ↦ τ.causality.le_mono le_top (τ.causality.le_of_lt hz)) h2
  -- a causal curve from `a` to `b` does not leave `V`
  obtain ⟨c, hc', rfl, rfl⟩ := (τ.causality_causallyArcConnected ⊤ le_rfl a b).1.1 h1
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ V := fun t ht ↦ hconv _ (τ.coneCausality.le_mem_left hab) _ (τ.coneCausality.le_mem_right hab)
    (Causal.Causality.mem_diamond.2 ⟨hc'.le_of_le le_rfl ht.1 ht.2, hc'.le_of_le ht.1 ht.2 le_rfl⟩)
  exact Causal.Causality.CausalCurveOn.le_of_le (Causal.CurveOn.restrict hc' le_rfl le_rfl le_top hmem) le_rfl zero_le_one le_rfl

/-- **For a locally Lipschitz metric, if `C` is globally hyperbolic then `C = D`**, on every open set. -/
theorem causality_eq_coneCausality_of_globallyHyperbolic (hg : g.IsLocallyLipschitz) (hG : τ.causality.GloballyHyperbolic) :
    τ.causality = τ.coneCausality :=
  causality_eq_coneCausality_of_isClosed hg hG.1 (isClosed_le_of_globallyHyperbolic hG).1

/-- **For a locally Lipschitz metric whose `D` is globally hyperbolic, `C` is globally hyperbolic if and only if `C = D`.** -/
theorem globallyHyperbolic_iff_eq_of_coneCausality (hg : g.IsLocallyLipschitz) (hD : τ.coneCausality.GloballyHyperbolic) :
    τ.causality.GloballyHyperbolic ↔ τ.causality = τ.coneCausality :=
  ⟨causality_eq_coneCausality_of_globallyHyperbolic hg, fun h ↦ h ▸ hD⟩

end Lipschitz

end Lorentz.TimeOrientation
