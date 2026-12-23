import Lorentz.Exp.Chart
import Lorentz.Exp.Manifold
import Lorentz.Exp.Causal
import Lorentz.Exp.Isometry
import Lorentz.Exp.Examples

/-!
# The exponential map of a Lorentzian metric near the zero section

* `Exp/Chart.lean`: `Metric.expIn e` in a chart `e`: open domain, class C^{n-1} for a C^n metric,
  derivative at the zero section, the inverse function theorem, and balls uniform in the base point
  (`Metric.exists_uniform_normal_ball`).
* `Exp/Manifold.lean`: `Metric.exp` on the manifold, without a chart in its statement; the relation
  with `expIn`; `exp_x` and `p ↦ (π p, exp p)` are local diffeomorphisms at the zero vectors.
* `Exp/Causal.lean`: `exp` of a timelike or causal future-directed vector gives `≪_U`, `≤_U`.
* `Exp/Isometry.lean`: C² isometric maps with a surjective derivative commute with `exp`.
* `Exp/Examples.lean`: Minkowski space, and `e^{2x} (-dt² + dx²)`.

## SCOPE (disclosed)

Target T-lor-exp-local-diffeo of `programme/roadmap.toml`: no paper, no label. Elsewhere: that the
whole domain of `exp` in `TM` is open and `exp` C^m on it, and the Gauss lemma (`Lorentz.GaussLemma`);
convex neighbourhoods (`Lorentz.ConvexNbhd`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
