import Causal.Flat.CBG
import Causal.Flat.Examples
import Causal.Model.QuasilinearOneSided
import Causal.CompactSlabs

/-!
# Compact slabs under a Cauchy surface: Minkowski space and the flat spacetimes

Programme target `T-abs-compact-slabs`: the instances of `Causal.CompactSlabs`. A model
module: it imports `Causal.Minkowski` and `Causal.Flat.*`, and no ETT-layer module may import it.
**No label is marked.**

* `minkowski_chronalNeighbours`: Minkowski space has chronal neighbours.
* `minkowski_compactSlabs`: every Cauchy surface of `𝐌^{1,d}` has compact slabs;
  `minkowski_compactSlabs_slice`: the slices `{t = s}`, where no hypothesis is left.
* `minkowski_compactSlabs_slab`: the form on an open set, for `W = {|t| < 1}` and `S = {t = 0}`, a
  proper open subset.
* `flat_compactSlabs`: every Cauchy surface of a globally hyperbolic flat spacetime has compact
  slabs; `flat_isCompact_Jplus_inter_Jminus_of_compactSlabs` and
  `flat_isCompact_Jminus_inter_Jplus_of_compactSlabs` recover from it the two statements of
  `Causal.Flat.CBG` (`FlatCompactJplusJminus`, `FlatCompactJminusJplus`), without a causal flow.

## Hypothesis checklist

| `Causal.Flat.CBG` | here |
|---|---|
| `M` flat, Hausdorff, connected, second countable | ✓ carried |
| `M` globally hyperbolic, `S` a Cauchy surface | ✓ carried |
| the chronal causal flow | not used |

## SCOPE (disclosed)

* The flat statements are recovered under new names; those of `Causal.Flat.CBG` are not replaced.
* No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology TopologicalSpace Causality

section Minkowski

variable {d : ℕ}

/-- Minkowski space has chronal neighbours in every open set: it is absolutely minimal and
`Z^± = M` (`AbsolutelyMinimal.chronalNeighbours_iff_Z`). -/
theorem minkowski_chronalNeighbours : (minkowski d).ChronalNeighbours :=
  (AbsolutelyMinimal.chronalNeighbours_iff_Z minkowski_absolutelyMinimal).2
    ⟨minkowski_Zplus, minkowski_Zminus⟩

/-- **Every Cauchy surface of Minkowski space has compact slabs.** -/
theorem minkowski_compactSlabs {S : Set (Minkowski d)} (hS : (minkowski d).IsCauchySurface S) :
    (minkowski d).CompactSlabs ⊤ S :=
  compactSlabs_of_isCauchySurface minkowski_globallyHyperbolic minkowski_causallyArcConnected
    minkowski_pushUp minkowski_chronalNeighbours hS

/-- **Witness** (kb/0011): the slices `{t = s}` of Minkowski space, with no hypothesis left. -/
theorem minkowski_compactSlabs_slice (s : ℝ) :
    (minkowski d).CompactSlabs ⊤ (minkowskiSlice d s) :=
  minkowski_compactSlabs (minkowski_isCauchySurface_slice s)

/-- **Witness of the form on an open set**: the slab `W = {|t| < 1}` of Minkowski space and its
Cauchy surface `{t = 0}`. -/
theorem minkowski_compactSlabs_slab :
    (minkowski d).CompactSlabs (minkowskiSlab d) {p | p.1 = 0} := by
  have hW : minkowskiSlab d = Flat.timeSlab d (-1) 1 :=
    SetLike.coe_injective (Set.ext fun p : Minkowski d => (abs_lt : |p.1| < (1 : ℝ) ↔ _))
  refine compactSlabs_of_isCauchySurfaceOn_of_ladder ?_ minkowski_causallyArcConnected
    minkowski_pushUp minkowski_chronalNeighbours (minkowski_isCauchySurfaceOn_slab d)
  rw [hW]
  exact Flat.globallyHyperbolicOn_timeSlab

end Minkowski

section Flat

open Flat

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [SecondCountableTopology M] [ChartedSpace (Minkowski d) M]
  [HasGroupoid M (gxGroupoid (isom d) (Minkowski d))]

/-- **Every Cauchy surface of a globally hyperbolic flat spacetime has compact slabs**, by the
layer-1 theorem: push-up and `Z^± = M` are read in the charts. -/
theorem flat_compactSlabs (hGH : (flatCausality d M).GloballyHyperbolic) {S : Set M}
    (hS : (flatCausality d M).IsCauchySurface S) : (flatCausality d M).CompactSlabs ⊤ S :=
  compactSlabs_of_isCauchySurface hGH (flatCausality_causallyArcConnected d M)
    (flatCausality_pushUp (N := FlatSpacetime.of (d := d) M))
    ((AbsolutelyMinimal.chronalNeighbours_iff_Z flatCausality_absolutelyMinimal).2
      ⟨eq_univ_of_forall (flatCausality_mem_Zplus (N := FlatSpacetime.of (d := d) M)),
        eq_univ_of_forall (flatCausality_mem_Zminus (N := FlatSpacetime.of (d := d) M))⟩) hS

/-- `Causal.Flat.CBG`'s R1, future form, recovered. -/
theorem flat_isCompact_Jplus_inter_Jminus_of_compactSlabs : CBG.FlatCompactJplusJminus d := by
  intro M _ _ _ _ _ _ hGH S hS p
  rw [inter_comm]
  exact (flat_compactSlabs hGH hS p).1

/-- `Causal.Flat.CBG`'s R1, past form, recovered. -/
theorem flat_isCompact_Jminus_inter_Jplus_of_compactSlabs : CBG.FlatCompactJminusJplus d := by
  intro M _ _ _ _ _ _ hGH S hS p
  rw [inter_comm]
  exact (flat_compactSlabs hGH hS p).2

end Flat

end Causal
