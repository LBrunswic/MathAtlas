import Causal.GerochEngine
import Causal.Splitting

/-!
# `Causality.gh_of_cauchy` on the timelike line and on Minkowski space

Programme target T-abs-geroch-engine: instances of `Causal.GerochEngine`. A model module: it imports
`Causal.Splitting` (Minkowski space), and no ETT-layer module may import it. **No label is marked.**

* `timelikeLine_gh_of_cauchy`: every Cauchy surface of the timelike line gives global hyperbolicity;
  one exists (`timelikeLine_isCauchySurface_zero`).
* `minkowski_gh_of_cauchy`: the same for `𝐌^{1,d}`, every `d`; the slices are Cauchy surfaces
  (`minkowski_isCauchySurface_slice`).

Both spacetimes are known to be globally hyperbolic by a direct proof (`timelikeLine_globallyHyperbolic`,
`minkowski_globallyHyperbolic`): what is checked is that the hypotheses hold together. None of them
is obtained from global hyperbolicity here: local causal closedness comes from the formula for `≤_M`
(`timelikeLine_isClosed_le`, `minkowski_isClosed_le`).

## SCOPE (disclosed)

* `Causal.timelikeLine_locallyCausallyClosed` (`Causal.GerochEngine`) goes through global
  hyperbolicity; `timelikeLine_isClosed_le` does not.
* No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology TopologicalSpace Causality

/-- `≤_M` is closed on the timelike line: it is `≤` on `ℝ`. -/
theorem timelikeLine_isClosed_le : IsClosed {z : ℝ × ℝ | timelikeLine.le ⊤ z.1 z.2} := by
  simp only [timelikeLine_le_top]
  exact isClosed_le continuous_fst continuous_snd

/-- **`gh_of_cauchy` on the timelike line**: its hypotheses hold, for every Cauchy surface. -/
theorem timelikeLine_gh_of_cauchy {S : Set ℝ} (hS : timelikeLine.IsCauchySurface S) :
    timelikeLine.GloballyHyperbolic :=
  gh_of_cauchy timelikeLine_causallyArcConnected timelikeLine_stronglyCausal timelikeLine_Jminus_ne
    (locallyCausallyClosed_of_isClosed_le timelikeLine_isClosed_le)
    timelikeLine_causallyOpen_of_chronalNeighbours timelikeLine_nonemptyChronalCones hS

example : timelikeLine.GloballyHyperbolic :=
  timelikeLine_gh_of_cauchy timelikeLine_isCauchySurface_zero

variable {d : ℕ}

/-- `≤_M` is closed on Minkowski space: `p ≤ q` iff `‖x_q - x_p‖ ≤ t_q - t_p`. -/
theorem minkowski_isClosed_le :
    IsClosed {z : Minkowski d × Minkowski d | (minkowski d).le ⊤ z.1 z.2} := by
  simp only [minkowski_le_top_iff]
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- **`gh_of_cauchy` on Minkowski space**: its hypotheses hold, for every Cauchy surface. -/
theorem minkowski_gh_of_cauchy {S : Set (Minkowski d)} (hS : (minkowski d).IsCauchySurface S) :
    (minkowski d).GloballyHyperbolic := by
  have hN : (minkowski d).ChronalNeighbours :=
    (AbsolutelyMinimal.chronalNeighbours_iff_Z minkowski_absolutelyMinimal).2
      ⟨minkowski_Zplus, minkowski_Zminus⟩
  have hI : (minkowski d).NonemptyChronalCones := fun x =>
    ⟨⟨(x.1 + 1, x.2), Precausality.mem_Iplus_singleton.2 (minkowski_lt_top_iff.2 (by simp))⟩,
      ⟨(x.1 - 1, x.2), Precausality.mem_Iminus_singleton.2 (minkowski_lt_top_iff.2 (by simp))⟩⟩
  exact gh_of_cauchy minkowski_causallyArcConnected minkowski_stronglyCausal
    staticCausality.Jminus_ne_singleton (locallyCausallyClosed_of_isClosed_le minkowski_isClosed_le)
    (minkowski_pushUp.causallyOpen_of_chronalNeighbours hN) hI hS

example : (minkowski d).GloballyHyperbolic :=
  minkowski_gh_of_cauchy (minkowski_isCauchySurface_slice 0)

end Causal
