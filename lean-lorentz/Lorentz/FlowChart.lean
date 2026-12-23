import Lorentz.FlowChart.Straighten
import Lorentz.FlowChart.Orbits
import Lorentz.FlowChart.Examples

/-!
# Flow charts of a timelike vector field (Sbierski 1507.00601, Proposition 2.8)

Target T-loc-c0-flow-chart (`programme/roadmap.toml`; layer 3, model C0). Marked: Proposition 2.8, in `FlowChart.Orbits`. The parts:

* `Straighten`: near a point where a vector field of class C^n on a manifold is not zero, it is `∂/∂x₀` in a chart of class C^n onto a box
  `(-Δ, Δ) × (-ε, ε)^d` (`exists_isFlowChart`), and the orbits in such a chart;
* `Orbits`: Proposition 2.8 as printed (`TimeOrientation.sbierski_proposition_2_8`), its form in the class C^n, and the order of choice of
  `Δ` and `ε` (`IsFlowChart.exists_segments`, `IsFlowChart.exists_narrow_connected`);
* `Examples`: the metric `-(1 + √|x|) dt² + dx²` with the fields `±((1 + x²) ∂_t + x ∂_x)`.

## SCOPE (disclosed)

* The regular flow charts of Definition 5.2 of the paper are not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
