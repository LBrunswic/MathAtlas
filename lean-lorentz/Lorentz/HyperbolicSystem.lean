import Lorentz.HyperbolicSystem.Energy
import Lorentz.HyperbolicSystem.Local
import Lorentz.HyperbolicSystem.System
import Lorentz.HyperbolicSystem.Maxwell
import Lorentz.HyperbolicSystem.Examples

/-!
# Uniqueness across a hypersurface for symmetric hyperbolic systems

Programme target T-lor-hyperbolic-system-uniqueness (`programme/roadmap.toml`). **No label is marked.** Pure analysis, namespace
`SymmetricHyperbolic`; no Lorentzian metric.

* `Energy`: the energy current, its divergence, the vanishing theorem for compact support.
* `Local`: uniqueness for an energy form `A : V → W →L[ℝ] W →L[ℝ] V`, one neighbourhood for all solutions, block-diagonal forms.
* `System`: the usual coefficients: `eventuallyEq_zero_of_norm_le`, `eventuallyEq_of_linear`; with a symmetrizer; coupled with transport
  equations, `eventuallyEq_zero_transport`.
* `Maxwell`: Maxwell-like systems coupled with transport equations, `eventuallyEq_zero_maxwell`; Maxwell's equations in `ℝ × ℝ^ι`.
* `Examples`: uniqueness fails where `A(dφ)` is degenerate; one transport equation; the wave equation as a first order system.

## SCOPE (disclosed)

* Uniqueness only: no existence theorem, no estimate with a right-hand side, no explicit domain of dependence.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
