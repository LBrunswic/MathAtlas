import Lorentz.Geodesic.Christoffel
import Lorentz.Geodesic.Spray
import Lorentz.Geodesic.Curve
import Lorentz.Geodesic.CausalCharacter
import Lorentz.Geodesic.Conformal

/-!
# Geodesics of a Lorentzian metric

* `Geodesic/Christoffel.lean`: the Christoffel map of a field of bilinear forms on a normed space, by
  the Koszul identity; its symmetry, regularity and change of coordinates.
* `Geodesic/Spray.lean`: the coefficients, the Christoffel map, the spray and the geodesic flow of a
  metric in a chart. The flow is C^{n-1} for a C^n metric.
* `Geodesic/Curve.lean`: `Metric.IsGeodesicOn`; independence of the chart, existence, uniqueness,
  affine reparametrisation.
* `Geodesic/CausalCharacter.lean`: `g(γ', γ')` is constant; causal, timelike and future-directed
  geodesics; Minkowski space.
* `Geodesic/Conformal.lean`: a curved test, the Christoffel map of `e^{2f} η` and a coordinate line
  that is not a geodesic.

## The spray is defined chart by chart

It is a vector field on `e.target ×ˢ univ ⊆ E × E`, not a section of `T(TM)`. The reasons:

* The dependence on the initial data, `ODE.contDiffOn_flow`, is a theorem on open subsets of a normed
  space. Mathlib's integral curves on manifolds have no regularity in the initial point.
* The exponential map is needed near the zero section only, and there one chart is enough: a vector
  `0` is stationary for the spray, so the flow in the chart is defined up to the time `1` on a
  neighbourhood of `(x, 0)` (`Metric.geodesicFlowDomainIn_mem_nhds`). In the chart
  `exp (x, v) = (Metric.geodesicFlowIn e (1, (x, v))).1`, and homogeneity
  (`Metric.geodesicFlowIn_smul`) gives its derivative at `0`.
* What a section of `T(TM)` would give for free, the independence of the chart, is
  `Metric.isGeodesicIn_iff_of_mapsTo`. Global statements go through `Metric.IsGeodesicOn` and
  `Metric.IsGeodesicOn.eqOn`.

## SCOPE (disclosed)

Target T-lor-geodesics of `programme/roadmap.toml`: no paper, no label. The exponential map itself is
T-lor-exp-local-diffeo's.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
