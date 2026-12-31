import Causal.Model.Determination
import Causal.Model.Ray
import Causal.Model.PdeNegative.Criterion

/-!
# The horizontal half-line does not dominate `∂ₜu = 0`

Target `T-loc-pde-negative-examples` (`programme/roadmap.toml`), its item 4; layer 3: a model. **No label is marked**: there is no label.

The solutions of `∂ₜu = 0` on `ℝ²` are the functions of `x` alone (`verticalEquation ℝ ℝ`, `Causal.Model.Determination`), and the vertical
half-line dominates it (`Causal.verticalEquation_dominates`). A signal which goes in the direction `(0, 1)` does not: `u + g(x - x(p))`, with
`g` flat, is another solution, equal to `u` for `x < x(p)`.

* `not_determinedByPast_vertical`: for every causality along which `x` increases towards one point `p`, at every solution `u`;
  `not_determinedByFuture_vertical`: the same from `p`.
* **`horizontal_not_dominates_vertical`**: the causality of the half-line of `(0, 1)`.

## Hypothesis checklist

No text. The hypothesis on the causality is asked for the points before `p` in one open set `N` which contains `p`.

## SCOPE (disclosed)

* The solutions of `verticalEquation` have no regularity; the solutions added here are of class `C^∞`.
* By contrast, the horizontal half-lines dominate the equation of heat, since its solutions of class `C^∞` are analytic in `x`:
  `Causal.HeatHorizontal.horizontal_dominates_heat` (`Causal.Model.HeatHorizontal.Dominates`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.PdeNegative

open Set TopologicalSpace Topology Filter Causality

variable {C : Causality (ℝ × ℝ)} {p : ℝ × ℝ} {u : ℝ × ℝ → ℝ}

/-- A solution, and a function of `x`: the sum is a solution. -/
theorem verticalEquation_add (hu : (verticalEquation ℝ ℝ).IsSolution u) (g : ℝ → ℝ) :
    (verticalEquation ℝ ℝ).IsSolution fun z => u z + g z.2 := fun z =>
  (hu z).mono fun _ hs h => congrArg (· + g z.1.2) (hs h)

/-- The common part: `σ = 1` for the past, `σ = -1` for the future. -/
theorem not_determined_vertical_aux {σ : ℝ} (hσ : σ ≠ 0) (N : Opens (ℝ × ℝ)) (hpN : p ∈ N)
    (hC : ∀ y, C.le N y p → y ≠ p → σ * (y.2 - p.2) < 0) (hu : (verticalEquation ℝ ℝ).IsSolution u) :
    ¬ C.DeterminedByPast (verticalEquation ℝ ℝ) u := by
  refine not_determinedByPast_of_nhds (verticalEquation_add hu (flat p.2 σ)) N hpN (fun y hy hne => ?_) fun h => ?_
  · filter_upwards [continuous_snd.continuousAt.eventually (flat_eventuallyEq_zero (hC y hy hne))] with z hz
    rw [hz, add_zero]
  · refine flat_not_eventually_zero hσ (a := p.2) ?_
    have hc : Tendsto (fun x : ℝ => (p.1, x)) (𝓝 p.2) (𝓝 p) := (by fun_prop : Continuous fun x : ℝ => (p.1, x)).tendsto p.2
    filter_upwards [hc.eventually h] with x hx
    simpa using hx

/-- **No causality along which `x` increases towards `p` determines a solution of `∂ₜu = 0` by the past.** -/
theorem not_determinedByPast_vertical (N : Opens (ℝ × ℝ)) (hpN : p ∈ N) (hC : ∀ y, C.le N y p → y ≠ p → y.2 < p.2)
    (hu : (verticalEquation ℝ ℝ).IsSolution u) : ¬ C.DeterminedByPast (verticalEquation ℝ ℝ) u :=
  not_determined_vertical_aux one_ne_zero N hpN (fun y hy hne => by linarith [hC y hy hne]) hu

/-- **Nor by the future.** -/
theorem not_determinedByFuture_vertical (N : Opens (ℝ × ℝ)) (hpN : p ∈ N) (hC : ∀ y, C.le N p y → y ≠ p → p.2 < y.2)
    (hu : (verticalEquation ℝ ℝ).IsSolution u) : ¬ C.DeterminedByFuture (verticalEquation ℝ ℝ) u :=
  not_determined_vertical_aux (C := C.dual) (neg_ne_zero.2 one_ne_zero) N hpN (fun y hy hne => by linarith [hC y hy hne]) hu

/-- The direction `(0, 1)` is not `0`. -/
theorem zero_one_ne_zero : ((0, 1) : ℝ × ℝ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem horizontal_snd_lt {U : Opens (ℝ × ℝ)} {x y : ℝ × ℝ} (h : (rayCausality (0, 1) zero_one_ne_zero).le U x y) (hne : x ≠ y) :
    x.2 < y.2 := by
  obtain ⟨k, hk, h⟩ := rayCausality_sub_mem h
  have h1 : y.1 - x.1 = 0 := by simpa using congrArg Prod.fst h
  have h2 : y.2 - x.2 = k := by simpa using congrArg Prod.snd h
  have h3 : k ≠ 0 := fun h0 => hne (Prod.ext (by linarith) (by linarith))
  have h4 := lt_of_le_of_ne hk h3.symm
  linarith

/-- **The horizontal half-line determines no solution of `∂ₜu = 0`**, by the past or by the future; so it does not dominate the equation. -/
theorem horizontal_not_dominates_vertical (hu : (verticalEquation ℝ ℝ).IsSolution u) :
    ¬ (rayCausality (0, 1) zero_one_ne_zero).DeterminedByPast (verticalEquation ℝ ℝ) u ∧
      ¬ (rayCausality (0, 1) zero_one_ne_zero).DeterminedByFuture (verticalEquation ℝ ℝ) u ∧
      ¬ (rayCausality (0, 1) zero_one_ne_zero).Dominates (verticalEquation ℝ ℝ) u := by
  have h1 := not_determinedByPast_vertical (p := 0) ⊤ trivial (fun y hy hne => horizontal_snd_lt hy hne) hu
  exact ⟨h1, not_determinedByFuture_vertical (p := 0) ⊤ trivial (fun y hy hne => horizontal_snd_lt hy hne.symm) hu, fun h => h1 h.1⟩

end Causal.PdeNegative
