import Lorentz.GaussLemma.Chart
import Lorentz.GaussLemma.ExpDomain
import Lorentz.GaussLemma.Manifold
import Lorentz.GaussLemma.Radial
import Lorentz.GaussLemma.Causal
import Lorentz.GaussLemma.ConvexNormal
import Lorentz.GaussLemma.Examples

/-!
# The Gauss lemma

For a C² Lorentzian metric on a C³ Hausdorff manifold.

* `GaussLemma/Chart.lean`: the first variation formula of the geodesic flow, and the Gauss lemma, in a
  chart: `Metric.first_variation_geodesicFlowIn`, `Metric.gauss_lemma_expIn`.
* `GaussLemma/ExpDomain.lean`: the domain of `exp` is open in `TM` and `exp` is C^m on it:
  `Metric.isOpen_expDomain`, `Metric.contMDiffOn_exp`.
* `GaussLemma/Manifold.lean`: `Metric.gauss_lemma`, on the whole domain of `exp_x`.
* `GaussLemma/Radial.lean`: on a normal neighbourhood, `q ↦ g_x(exp_x⁻¹ q, exp_x⁻¹ q)` has gradient twice the
  radial field: `Metric.IsExpDiffeo.hasMFDerivAt_radialSq`.
* `GaussLemma/Causal.lean`: `x ≪_V y` and `x ≤_V y` read off `exp_x⁻¹ y`: `Metric.IsNormalNbhd.lt_iff`,
  `Metric.IsNormalNbhd.le_iff`.
* `GaussLemma/Examples.lean`: Minkowski space, and `e^{2x} (-dt² + dx²)`.

## SCOPE (disclosed)

Target T-lor-gauss-lemma of `programme/roadmap.toml`: no paper, no label. Not here: the causality of a
convex neighbourhood in both of its points (`Lorentz.ConvexCausality`) and the time separation
(`Lorentz.TimeSeparation`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
