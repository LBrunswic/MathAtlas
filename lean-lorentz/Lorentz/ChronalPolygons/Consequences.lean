import Lorentz.ChronalPolygons.Polygon
import Lorentz.ExteriorOneConnected
import Lorentz.InteriorOneConnected
import Lorentz.FlrwOneConnected.Theorem
import Lorentz.WarpedProduct

/-!
# ETT's future one-connectedness for Minkowski space, the regions of Schwarzschild, and `-dt² + a(t)² h`

Programme target T-lor-chronal-polygons (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.**

Each statement is `Causal.Causality.FutureOneConnected`, the definition of the ladder's node `future_one_connected`, for the causality of the metric; it follows from the library's `IsFutureOneConnected`.

* `TimeOrientation.futureOneConnected_of_c2`, `futureOneConnected_of_smooth`: the comparison for a C² metric with piecewise C¹ curves, and for a smooth one with piecewise smooth curves.
* `minkowskiTime_futureOneConnected`; **`Schwarzschild.extTime_futureOneConnected`** (Proposition 4.12 of Sbierski 1507.00601), **`Schwarzschild.intTime_futureOneConnected`** (Proposition 6.5),
  `Schwarzschild.intTime_futureOneConnectedOn_below`.
* `WarpedProduct.flrwTime_futureOneConnected`: for `-dt² + a(t)² h`, with Sbierski's notion as the hypothesis `H`; **`WarpedProduct.flrw_sphere_futureOneConnected`**, `flrw_flat_futureOneConnected`: for
  `S^n`, `n ≥ 2`, and for a Euclidean space, `H` proved (`Lorentz.FlrwOneConnected`: Sbierski 2312.07443, Proposition 3.1, `K = 1` and `K = 0`).

## SCOPE (disclosed)

* The scale factor is of class C², as in 2312.07443; `Lorentz.FlrwOneConnected` asks only that it is continuous. `K = -1` is in `Lorentz.FlrwHyperbolicModel.Causal`.
* The marks of Propositions 4.12 and 6.5 are on the statements with Sbierski's curves, not on these.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Function
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

section General

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [T2Space M] {g : Metric E M} {τ : TimeOrientation g}

/-- **The comparison for a C² metric on a C³ manifold**, with the piecewise C¹ timelike curves. -/
theorem TimeOrientation.futureOneConnected_of_c2 [IsManifold 𝓘(ℝ, E) 3 M] (hg : g.IsCkMetric 2) (h : τ.IsFutureOneConnected ((1 : ℕ∞) : ℕ∞ω)) : τ.causality.FutureOneConnected :=
  h.futureOneConnected one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num) hg

/-- **The comparison for a smooth metric**, with the piecewise smooth timelike curves, those of Sbierski 1507.00601. -/
theorem TimeOrientation.futureOneConnected_of_smooth [IsManifold 𝓘(ℝ, E) ∞ M] (hg : g.IsCkMetric ∞) (h : τ.IsFutureOneConnected ∞) : τ.causality.FutureOneConnected :=
  TimeOrientation.IsFutureOneConnected.futureOneConnected (m := ⊤) (by simp) (n := ∞) (k := ∞) (by simp) (by simp) hg h

end General

/-- **Minkowski space** `ℝ × F`, `F` a Euclidean space, is future one-connected in ETT's sense: the ladder's `future_one_connected`. -/
theorem minkowskiTime_futureOneConnected (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : (minkowskiTime F).causality.FutureOneConnected :=
  TimeOrientation.futureOneConnected_of_c2 (minkowski_isCkMetric F 2) (minkowski_isFutureOneConnected (by simp))

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

/-- **The Schwarzschild exterior is future one-connected in ETT's sense** (Proposition 4.12 of Sbierski 1507.00601 for chronal curves), every `d ≥ 3`, `m > 0`. -/
theorem extTime_futureOneConnected : (extTime d m).causality.FutureOneConnected :=
  TimeOrientation.futureOneConnected_of_c2 (extMetric_isCkMetric 2) (exterior_isFutureOneConnected one_ne_zero)

/-- **The Schwarzschild interior is future one-connected in ETT's sense** (Proposition 6.5 for chronal curves). -/
theorem intTime_futureOneConnected : (intTime d m).causality.FutureOneConnected :=
  TimeOrientation.futureOneConnected_of_c2 (intMetric_isCkMetric 2) (interior_isFutureOneConnected one_ne_zero)

/-- **The open sets `{r < r̃}` of the interior** (`:1517`), every `r̃`. -/
theorem intTime_futureOneConnectedOn_below (r' : ℝ) : (intTime d m).causality.FutureOneConnectedOn (interiorBelow d m r') :=
  (interior_below_isFutureOneConnected one_ne_zero r').futureOneConnectedOn one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num) (intMetric_isCkMetric 2)

end Schwarzschild

namespace WarpedProduct

variable {J : Opens ℝ} {a : ℝ → ℝ} {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {F : Type v} [TopologicalSpace F] [ChartedSpace E' F]
  [IsManifold 𝓘(ℝ, E') 1 F] [IsManifold 𝓘(ℝ, E') 3 F] [T2Space F] {n : ℕ∞ω} {h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)}
  {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t}

/-- **`-dt² + a(t)² h` with `a` and `h` of class C²**: future one-connected in ETT's sense if it is in Sbierski's, for the piecewise C¹ timelike curves. -/
theorem flrwTime_futureOneConnected (haC : ContDiffOn ℝ 2 a J) (hh : IsCkForm h.inner 2) (H : (flrwTime J h ha ha0).IsFutureOneConnected ((1 : ℕ∞) : ℕ∞ω)) :
    (flrwTime J h ha ha0).causality.FutureOneConnected :=
  TimeOrientation.futureOneConnected_of_c2 (flrwMetric_isCkMetric ha ha0 hh haC) H

/-- **The FLRW spacetimes over a sphere are future one-connected in ETT's sense**: `J × S^n`, `n ≥ 2`, `J` an open set of times, `-dt² + a(t)² γ`, `a > 0` of class C². It is Proposition 3.1 of Sbierski
2312.07443, `K = 1`, for chronal curves. -/
theorem flrw_sphere_futureOneConnected (haC : ContDiffOn ℝ 2 a J) (ha0 : ∀ t ∈ J, 0 < a t) {d : ℕ} (hd : 2 ≤ d) (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = d + 1)] : (flrwTime J (roundMetric V d) haC.continuousOn ha0).causality.FutureOneConnected :=
  flrwTime_futureOneConnected haC (isCkForm_roundMetric 2) (flrw_sphere_isFutureOneConnected _ _ one_ne_zero hd V)

/-- **The flat FLRW spacetimes are future one-connected in ETT's sense**: `J × V`, `V` a Euclidean space, `-dt² + a(t)² |dx|²`, `a > 0` of class C² (`K = 0`). -/
theorem flrw_flat_futureOneConnected (haC : ContDiffOn ℝ 2 a J) (ha0 : ∀ t ∈ J, 0 < a t) (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    (flrwTime J (riemannianMetricVectorSpace V) haC.continuousOn ha0).causality.FutureOneConnected :=
  flrwTime_futureOneConnected haC ((riemannianMetricVectorSpace V).contMDiff.of_le le_top) (flrw_flat_isFutureOneConnected _ _ one_ne_zero V)

end WarpedProduct

end Lorentz
