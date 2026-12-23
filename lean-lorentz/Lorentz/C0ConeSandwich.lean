import Lorentz.C0ConeSandwich.Extension
import Lorentz.C0ConeSandwich.Chart
import Lorentz.C0ConeSandwich.Cones
import Lorentz.C0ConeSandwich.StronglyCausal
import Lorentz.C0ConeSandwich.Examples

/-!
# The near-Minkowskian chart and the cone sandwich of a continuous metric (Sbierski 1507.00601, Lemma 2.4, Steps 1.1–1.2)

Target T-loc-c0-cone-sandwich (`programme/roadmap.toml`; layer 3, model C0; provides `locally_strongly_causal`). Marked:
Lemma 2.4, in `C0ConeSandwich.Chart`. The parts:

* `Extension`: a curve of class C^n up to the end of its interval extends beyond it; Borel's lemma;
* `Chart`: Lemma 2.4 as printed (`Metric.sbierski_lemma_2_4`), and the chart at a point;
* `Cones`: Step 1.1 with `δ = 7 / (32 (d + 1))`, and `x + C⁺_{5/6} ⊆ I⁺(x) ⊆ x + C⁺_{5/8}` in the box
  (`TimeOrientation.cone_sandwich`);
* `StronglyCausal`: the chart is strongly causal, its small diamonds have compact closure in it, and
  `TimeOrientation.causality_locallyStronglyCausal`; `Metric.exists_chart_steps_1_1_1_2` collects Steps 1.1 and 1.2;
* `Examples`: the metric `-(1 + √|x|) dt² + dx²`, continuous and not locally Lipschitz.

## SCOPE (disclosed)

* No lengths: Step 1.3 and the timelike diameter are in `Lorentz.ChartDiameter`. Push-up is not used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
