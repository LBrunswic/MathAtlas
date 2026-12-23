import Lorentz.TimelikeDiameter.Length
import Lorentz.TimelikeDiameter.Distance
import Lorentz.TimelikeDiameter.Conformal
import Lorentz.TimelikeDiameter.Minkowski
import Lorentz.TimelikeDiameter.Examples

/-!
# The Lorentzian length, distance and timelike diameter of a continuous metric (Sbierski 1507.00601, Def 2.9, Thm 3.1 Step 2.2)

Target T-loc-minkowski-timelike-diameter (`programme/roadmap.toml`; layer 3). Marked: Definition 2.9, in
`TimelikeDiameter.Distance`. The parts:

* `Length`: `Metric.lorentzLength`: it exists, is positive on timelike curves, additive, independent of the parametrisation;
* `Distance`: Definition 2.9, `TimeOrientation.lorentzDist` and `timelikeDiam`, with values in `[0, ∞]`; the reverse triangle
  inequality; open subsets;
* `Conformal`: lengths and distances for `Ω g`; a lower bound of a length by right derivatives;
* `Minkowski`: the straight line is the longest curve, and the only one up to its parameter; `d(p, q)² = -m(q - p, q - p)` for
  `p ≪ q`; Step 2.2: `d(λ(0), λ(s)) → ∞` along a future inextendible timelike curve;
* `Examples`: a curve as in Step 2.2 whose own length is bounded; the slab `{0 < t < a}` has timelike diameter `a`; a smooth
  metric on `ℝ × ℝ` with `d(p, q) = ∞` for two points.

## SCOPE (disclosed)

* Theorem 3.1 is not proved here, nor its Step 2.1 (the homotopy). Step 1.3 (the bound in the chart) is in
  `Lorentz.ChartDiameter`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
