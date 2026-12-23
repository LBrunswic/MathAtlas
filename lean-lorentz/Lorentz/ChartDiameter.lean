import Lorentz.ChartDiameter.Length
import Lorentz.ChartDiameter.Diamond
import Lorentz.ChartDiameter.Isometry
import Lorentz.ChartDiameter.Chart
import Lorentz.ChartDiameter.Examples

/-!
# The timelike diameter of the chart diamond, for a continuous metric (Sbierski 1507.00601, Theorem 3.1, Step 1.3)

Target T-loc-c0-chart-diameter (`programme/roadmap.toml`; layer 3, model C0). No label is marked: it is a step of the proof of
`schwthm:MinkInex`. The parts:

* `Length`: a timelike curve of a near-Minkowskian chart has length at most `√(1 + δ (d + 1))` times its increase of `x₀`;
* `Diamond`: in any time-oriented manifold the timelike diameter of `I⁺(x) ∩ I⁻(y)` is `d(x, y)`;
* `Isometry`: an isometric map preserves lengths and timelike curves; a timelike curve in an open subset;
* `Chart`: Step 1.3 with `C_td = √(39/32) s₀` (`TimeOrientation.step_1_3`, `Metric.exists_chart_step_1_3`), and the bound for
  the timelike curves of `M`, or of a manifold mapped isometrically into `M`, that stay in the chart;
* `Examples`: the metric `-(1 + √|x|) dt² + dx²`, continuous and not C¹, for which the diameter of a diamond is more than `s₀`.

## SCOPE (disclosed)

* Theorem 3.1 is not proved here, nor its Step 2.1 and the confinement of the homotopy in Step 3: see `Lorentz.MinkowskiInextendible`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
