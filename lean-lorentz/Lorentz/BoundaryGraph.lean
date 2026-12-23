import Lorentz.BoundaryGraph.Examples

/-!
# The boundary of a globally hyperbolic spacetime in a C⁰-extension is locally a Lipschitz graph

Programme target T-loc-c0-boundary-graph (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the papers have no ledger. Sources: Sbierski, arXiv 1711.11380, Proposition 2.2, quoted by
the lines of `references/sbierski/text/sbierski2017proof.txt`, and arXiv 2312.07443, Proposition 2.1, `references/sbierski/text/sbierski2023c.txt`.

* `BoundaryGraph.Extension`: the definitions. `BoundaryGraph.Sweep`: the sweep of Figure 2. `BoundaryGraph.Lift`: curves of the chart in the spacetime. `BoundaryGraph.Graph`: **`Lorentz.exists_isFutureBoundaryChart`**.
  `BoundaryGraph.Past`: **`Lorentz.exists_isPastBoundaryChart`**. `BoundaryGraph.Examples`: an instance.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
