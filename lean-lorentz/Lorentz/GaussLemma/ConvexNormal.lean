import Lorentz.GaussLemma.Causal
import Lorentz.ConvexNbhd

/-!
# A convex set is a normal neighbourhood of each of its points

`Metric.IsNormalNbhd g x Φ` is the package's notion at one centre `x`, `Metric.IsConvexNormal g m V w` the
one for a set `V` in which any two points are joined by one geodesic. The second gives the first at every
`x ∈ V`, with `V` radial, so that `IsNormalNbhd.lt_iff` and `le_iff` read the causal relations of `V`. The
converse fails: a normal neighbourhood of `x` need not be convex.

Proposed and proved by the audit of T-lor-gauss-lemma. No label.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable {g : Metric E M}

/-- **A convex set is a normal neighbourhood of each of its points**, with `exp_x⁻¹ = w x` on it. -/
theorem IsConvexNormal.exists_isNormalNbhd {m : ℕ∞ω} (hm : m ≠ 0) {V : Set M} {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x}
    (h : g.IsConvexNormal m V w) {x : M} (hx : x ∈ V) :
    ∃ Φ : OpenPartialHomeomorph E M, g.IsNormalNbhd x Φ ∧ V ⊆ Φ.target ∧ Metric.IsRadial Φ V ∧
      ∀ y ∈ V, Φ.symm y = w x y := by
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.exists_normal x hx
  have hN := Metric.isNormalNbhd_of_starConvex hm h1 h2 h3 h4 h8
  refine ⟨Φ, hN, h5, hN.isRadial_of_expAt h5 fun y hy t ht ↦ ?_, h6⟩
  rw [h6 y hy]
  exact h.exp_smul_mem x hx y hy t ht

end Metric

end Lorentz
