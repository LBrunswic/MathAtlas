import Lorentz.FlrwCausal
import Causal.FlrwType

/-! `Causal.FlrwType` is at the pin of lean-lorentz but no module of the package imports it, so it is not built there. This probe was compiled against a private `.olean` of it, outside the repository. -/

open Set TopologicalSpace Module
open scoped Manifold ContDiff Lorentz.WarpedProduct

namespace Lorentz.WarpedProduct

universe w u
variable {a : ℝ → ℝ} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)]
  {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t}

/-- The abstract obstruction, in the form for an extension that is at the pin (`Causal.FlrwType`), takes (A) and (B) as they are. The one-connectedness is left as a hypothesis. -/
example (hn : 1 ≤ n) (hH : NoParticleHorizons a) (haC : ContDiffOn ℝ 2 a posLine) {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [Nonempty (posLine × Metric.sphere (0 : V) 1)] {C : Causal.Causality M} {ι : posLine × Metric.sphere (0 : V) 1 → M} (hι : Causal.IsSpacetimeExtension (flrwSphere V n ha ha0).causality C ι)
    (hfoc : (flrwSphere V n ha ha0).causality.FutureOneConnected) (Ũ : Opens M) (p : M) : ¬ C.PastBoundaryChart hι.rangeOpens Ũ p :=
  hι.not_pastBoundaryChart_of_flrwType (flrwSphere V n ha ha0).causality_causallyArcConnected hfoc (flrwSphere_globallyHyperbolic haC).1
    (flrwSphere_condA hn hH haC) (flrwSphere_condB hn hH haC) Ũ p

end Lorentz.WarpedProduct
