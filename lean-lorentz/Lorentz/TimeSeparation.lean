import Lorentz.TimeSeparation.Basic
import Lorentz.TimeSeparation.Level
import Lorentz.TimeSeparation.Length
import Lorentz.TimeSeparation.Examples

/-!
# The time separation in a convex set

Target T-lor-time-separation. For `V` convex for the geodesics of a C² metric
(`Metric.IsConvexNormal g m V w`), `TimeOrientation.pastTimeSep τ V w q r` is `√(-g(w q r, w q r))` for
`r ≪_V q` and `0` otherwise.

* `TimeSeparation.Basic`: definition, continuity on `V × V`, C^m on `I⁻_V(q)`, the gradient, timelike.
* `TimeSeparation.Level`: strict monotony along `≤_V`, the acausal level sets, the maximum on a compact set;
  the table of the uses in Sbierski's Thm 3.6.
* `TimeSeparation.Length`: the greatest length of the causal arcs, the reversed triangle inequality.
* `TimeSeparation.Examples`: Minkowski space, `e^{2x} (-dt² + dx²)`, `e^{2x²} (-dt² + dx²)`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
