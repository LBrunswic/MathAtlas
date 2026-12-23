import Lorentz.RegularFlowCharts.Pull
import Lorentz.RegularFlowCharts.Restrict
import Lorentz.RegularFlowCharts.Cover
import Lorentz.RegularFlowCharts.Assembly
import Lorentz.RegularFlowCharts.Examples

/-!
# Regular flow charts: restriction, isometries, finite covers

Programme target T-lor-regular-flow-charts (`programme/roadmap.toml`; layer 3, model C0). **No label is marked**: the lemmas have no ledger row. Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, the proof of Theorem 4.11, Step 3, `:1922–1991`. Line numbers refer to this file.

| module | what |
|---|---|
| `RegularFlowCharts.Pull` | the pull-back of a chart by an isometric map; charts with timelike lines |
| `RegularFlowCharts.Restrict` | regular flow charts under isometries and under restriction to a causally convex open set |
| `RegularFlowCharts.Cover` | finitely many regular flow charts from one chart and a Cauchy hypersurface |
| `RegularFlowCharts.Assembly` | Step 3 for any spacetime: `spacelikeDiam_lt_top_of_boundaryChart` |
| `RegularFlowCharts.Examples` | an instance in Minkowski space |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
