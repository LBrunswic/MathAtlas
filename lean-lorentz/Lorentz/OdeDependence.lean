import Lorentz.OdeDependence.Names
import Lorentz.OdeDependence.Variational

/-!
# Smooth dependence of the solutions of an ODE on the initial point

The local flow of a `C^n` vector field, `n : ℕ∞`, `n ≠ 0`, on an open subset of a real Banach space
is `C^n` jointly in the time and the initial point: `ContDiffOn.exists_localFlow`, in
`Causal.OdeDependence.Flow` of lean-causal, with the maximal flow; `OdeDependence/Names.lean` keeps its names
without the prefix `Causal`. `OdeDependence/Variational.lean` has the variational equation, the derivative at a
stationary point, and the linear fields. `Causal.OdeDependence.Nemytskii` and `.Volterra` are the two analytic inputs.

## SCOPE (disclosed)

Target T-lor-ode-dependence of `programme/roadmap.toml`: no paper, no label; complete. The pinned
mathlib has a flow Lipschitz in the initial point and no more (`Mathlib/Analysis/ODE/`,
`Mathlib/Geometry/Manifold/IntegralCurve/`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
