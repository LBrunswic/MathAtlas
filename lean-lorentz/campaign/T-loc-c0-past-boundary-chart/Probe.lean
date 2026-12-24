import Lorentz.PastBoundaryChart
import Lorentz.FlrwCausal
import Lorentz.FlrwOneConnected
import Lorentz.ChronalPolygons

open Set TopologicalSpace Module
open scoped Manifold ContDiff Lorentz.WarpedProduct

namespace Lorentz

#print axioms IsNearChart.exists_translate
#print axioms IsNearChart.sub_mem_conePlus_of_lt
#print axioms IsNearChart.exists_segment
#print axioms IsPastBoundaryChart.exists_vertical
#print axioms IsPastBoundaryChart.lt_aboveGraph
#print axioms IsPastBoundaryChart.isCompact_closure_diamond
#print axioms IsPastBoundaryChart.exists_avoiding
#print axioms IsPastBoundaryChart.mem_agreeSet
#print axioms IsPastBoundaryChart.lt_iff
#print axioms IsPastBoundaryChart.notMem_frontier
#print axioms IsPastBoundaryChart.data
#print axioms exists_pastBoundaryChartData
#print axioms pastBoundary_eq_empty
#print axioms WarpedProduct.half_pastBoundaryChartData
#check @exists_pastBoundaryChartData
#check @pastBoundary_eq_empty

universe w

/-- **The fit with T-loc-flrw-c0-inextendible** (Theorem 1.5), a test and not a deliverable of this target: the hypotheses on `N` of `pastBoundary_eq_empty` are theorems of the library for closed FLRW. -/
example {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)] (hn : 2 ≤ n) {a : ℝ → ℝ} (ha : ContinuousOn a WarpedProduct.posLine)
    (ha0 : ∀ t ∈ WarpedProduct.posLine, 0 < a t) (haC : ContDiffOn ℝ 2 a WarpedProduct.posLine) (hH : WarpedProduct.NoParticleHorizons a) :
    (WarpedProduct.flrwSphere V n ha ha0).IsPastCkInextendible 2 0 := by
  intro E' _ _ M _ _ _ gM ι X
  have h1 : 1 ≤ n := by omega
  have hS := WarpedProduct.flrwSphere_isCauchyHypersurface (V := V) (n := n) (ha := ha) (ha0 := ha0) haC h1 ⟨1, show (0 : ℝ) < 1 from one_pos⟩
  haveI := X.setting_source.finiteDimensional
  haveI := X.setting_source.t2
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by rw [(inferInstance : Fact (finrank ℝ V = n + 1)).out]; omega)
  exact pastBoundary_eq_empty X (hS.isEmbeddedHypersurface.preperfect X.setting_source.two_le_finrank) hS.isMetOnce
    (WarpedProduct.flrwTime_futureOneConnected haC (WarpedProduct.isCkForm_roundMetric 2) (WarpedProduct.flrw_sphere_isFutureOneConnected ha ha0 one_ne_zero hn V))
    (WarpedProduct.flrwSphere_globallyHyperbolic haC).1 (WarpedProduct.flrwSphere_condA h1 hH haC) (WarpedProduct.flrwSphere_condB h1 hH haC)

end Lorentz
