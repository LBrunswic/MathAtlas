import Lorentz.Hypersurface.LevelSet
import Lorentz.TimeSeparation

/-!
# The level sets of the time separation are spacelike hypersurfaces

Target T-lor-hypersurfaces (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`): the bridge with
T-lor-time-separation, for T-loc-vacuum-slice. No label is marked. `V` is convex for the geodesics,
`w x y` the initial velocity from `x` to `y`, and `τ_q = τ.pastTimeSep V w q`.

* `tauLevel`: `{r ≪_V q | τ_q(r) = c}` as a `RegularLevel` of class C².
* `tauLevel_isSpacelikeHypersurface`: it is a spacelike hypersurface.
* `tauLevel_unitNormal`: its future unit normal at `r` is `w(r, q) / τ_q(r)`.

`τ_q` decreases to the future and its gradient is future-directed, so `unitNormal_eq` applies to `τ_q`
itself. Its acausality in `V` is `Metric.IsConvexNormal.isAcausalOn_level`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g` of class C², `M` of class C³, Hausdorff | ✓ carried |
| `E` finite-dimensional | ✓ carried: the manifold structure of a level set |
| `c > 0` | ⚠ weakened: for `c ≤ 0` the level set is empty |

## SCOPE (disclosed)

* That the level set is non-empty is `Metric.IsConvexNormal.exists_level_nonempty`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {g : Metric E M} {τ : TimeOrientation g} {V : Opens M}
  {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} [T2Space M] [g.IsStrong]
  [IsManifold 𝓘(ℝ, E) 3 M] [IsManifold 𝓘(ℝ, E) 2 M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 M] in
/-- The gradient of `τ_q` at `r ≪_V q` is `w(r, q) / τ_q(r)`, future-directed. -/
theorem Metric.IsConvexNormal.hasGradient_pastTimeSep (h : g.IsConvexNormal 1 V w)
    (hg : g.IsCkMetric 2) {q r : M} (hr : τ.causality.lt V r q) :
    g.HasGradient (τ.pastTimeSep V w q) r ((τ.pastTimeSep V w q r)⁻¹ • w r q) := fun v ↦
  (h.mfderiv_pastTimeSep_eq_val one_ne_zero hg hr v).symm

/-- **The level set `{r ≪_V q | τ_q(r) = c}`**, a manifold of class C² for a C² metric. -/
def tauLevel (τ : TimeOrientation g) (hK : finrank ℝ K + 1 = finrank ℝ E) (h : g.IsConvexNormal 1 V w)
    (hg : g.IsCkMetric 2) (q : M) (c : ℝ) : RegularLevel E M K 2 :=
  .ofTimelikeGradient g ⟨{r | τ.causality.lt V r q}, τ.isOpen_setOf_lt V q⟩ (τ.pastTimeSep V w q) c
    two_ne_zero hK (by
      have := h.contMDiffOn_succ_pastTimeSep (τ := τ) one_ne_zero hg (hg.of_le (by norm_num)) (k := 2)
        (by norm_num) q
      rw [one_add_one_eq_two] at this
      exact this)
    fun _ hr _ ↦ ⟨_, (h.isFutureTimelike_gradient one_ne_zero hg hr).1, h.hasGradient_pastTimeSep hg hr⟩

/-- **`{τ_q = c}` is a spacelike hypersurface.** -/
theorem tauLevel_isSpacelikeHypersurface (hK : finrank ℝ K + 1 = finrank ℝ E) (h : g.IsConvexNormal 1 V w)
    (hg : g.IsCkMetric 2) (q : M) (c : ℝ) :
    g.IsSpacelikeHypersurface K (tauLevel τ hK h hg q c).val :=
  RegularLevel.isSpacelikeHypersurface _ g
    fun _ hr _ ↦ ⟨_, (h.isFutureTimelike_gradient one_ne_zero hg hr).1, h.hasGradient_pastTimeSep hg hr⟩

/-- **The future unit normal of `{τ_q = c}` at `r` is `w(r, q) / τ_q(r)`**, the unit initial velocity of the
geodesic to `q`. -/
theorem tauLevel_unitNormal (hK : finrank ℝ K + 1 = finrank ℝ E) (h : g.IsConvexNormal 1 V w)
    (hg : g.IsCkMetric 2) (q : M) (c : ℝ) (p : (tauLevel (K := K) τ hK h hg q c).Carrier) :
    (tauLevel_isSpacelikeHypersurface (τ := τ) hK h hg q c).unitNormal τ p =
      ((τ.pastTimeSep V w q ((tauLevel τ hK h hg q c).val p))⁻¹ • w _ q) := by
  have hr := (tauLevel (K := K) τ hK h hg q c).mem_U p
  refine (RegularLevel.unitNormal_eq _ τ (tauLevel_isSpacelikeHypersurface (τ := τ) hK h hg q c) p
    (h.isFutureTimelike_gradient one_ne_zero hg hr) (h.hasGradient_pastTimeSep hg hr)).trans ?_
  rw [h.val_gradient one_ne_zero hg hr]
  simp

end Lorentz
