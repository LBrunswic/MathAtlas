import Lorentz.QuasilinearCones.Energy
import Lorentz.QuasilinearCones.Equation
import Lorentz.QuasilinearCones.Metric
import Lorentz.QuasilinearCones.Examples

/-!
# The causality of the metric is the causality of the equation

Target `T-lor-metric-own-causality` (`programme/roadmap.toml`, DEC-387; layer 3, model `quasilinear`). **No label is marked**: no label of `ETT.tex`. Lecture notes:
`lectures/ett/18-two-causalities.tex`, Theorem `thm:metric-waves`. This module imports the others, and has no declaration.

A field of Lorentzian metrics always has a causality. That this is the causality of the equation is a theorem: for `∑ G^{αβ}(x, u, du) ∂_α ∂_β u = F(x, u, du)`, `u` with values in a space of
finite dimension and the same second order part for all its components, the light cones of the metric with inverse `G(x, u, du)` dominate the equation at `u`.

* `Energy`: the contraction `∑ G^{αβ} T_{αβ}`, and the energy lemma for a second order inequality with values in a vector space.
* `Equation`: the equation; **`WaveSystem.dominates`**, `WaveSystem.dominates_of_contDiffOn_values` (`thm:metric-waves`), `WaveSystem.eventuallyEq_of_mem_domain` (on `D^±(S)`).
* `Metric`: the unknown is the metric itself, **`WaveSystem.metric_dominates`**; the scalar equation (4.61) of ERS, `Quasilinear.dominates`.
* `Examples`: plane waves, with two solutions which are not equal; `(2/t) m` on `{t > 0}`; `u = t`.

## Hypothesis checklist

Each file has its own.

## SCOPE (disclosed)

* On an open set of a vector space of finite dimension, and not on a manifold.
* Uniqueness only: no existence theorem. The reduction of Einstein's equation to this form, by harmonic coordinates, is a remark in `Metric`, and not a theorem.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
