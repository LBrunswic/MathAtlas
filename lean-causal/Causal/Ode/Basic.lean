import Causal.Complete
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

/-!
# Ordinary differential equations with values in a Banach space: definitions

Common to the targets `T-loc-ode-events` and `T-loc-ode-maximal`, for `lectures/ett/14-ode.tex`. No label of `ETT.tex` is marked.

* `Ode.Field E`: an open set `dom` of `ℝ × E` and a map which is continuous on it and locally Lipschitz in the second variable.
* `Ode.Field.IsSolution F I ξ`: on the set `I` (an interval in the statements), `ξ' = F (t, ξ t)`, with the graph in `dom`.

## Hypothesis checklist

| the notes | here |
|---|---|
| `f : Ω → E` | ✓ a map on `ℝ × E`, of which only the values on `dom` are read |
| `Ω` not empty; `E` a separable Banach space | ⚠ weakened: not asked in the definitions |
| locally Lipschitz in `x`, with `L ≥ 0` | ✓ `L : ℝ`, which is the same: one can take `max L 0` |
| a solution is of class `C¹` | ✓ its derivative on `I` is `F (t, ξ t)`, which is continuous |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Ode

open Set TopologicalSpace Topology

/-- The right-hand side of `x' = f(t, x)`: continuous on an open set `dom` of `ℝ × E`, and locally Lipschitz in `x`. -/
structure Field (E : Type*) [NormedAddCommGroup E] where
  /-- the open set `Ω` of the events -/
  dom : Opens (ℝ × E)
  /-- the map `f`; its values off `dom` play no role -/
  toFun : ℝ × E → E
  continuousOn : ContinuousOn toFun dom
  lipschitz : ∀ p ∈ dom, ∃ V ∈ 𝓝 p, V ⊆ (dom : Set (ℝ × E)) ∧ ∃ L : ℝ, ∀ t x y, (t, x) ∈ V → (t, y) ∈ V →
    ‖toFun (t, x) - toFun (t, y)‖ ≤ L * ‖x - y‖

instance (E : Type*) [NormedAddCommGroup E] : CoeFun (Field E) fun _ => ℝ × E → E := ⟨Field.toFun⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ξ` is a solution of `x' = F (t, x)` on `I`: its graph over `I` is in the domain, and the equation holds (one-sided at the ends of
an interval). -/
def Field.IsSolution (F : Field E) (I : Set ℝ) (ξ : ℝ → E) : Prop :=
  ∀ t ∈ I, (t, ξ t) ∈ F.dom ∧ HasDerivWithinAt ξ (F (t, ξ t)) I t

end Causal.Ode
