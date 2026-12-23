import Lorentz.C0Curves.Smoothing
import Lorentz.C0Curves.Definitions
import Lorentz.C0Curves.Results
import Lorentz.C0Curves.Examples

/-!
# Sbierski 1507.00601, § 2.1–2.2, for a continuous metric and piecewise smooth timelike curves

Target T-loc-c0-timelike-curves (`programme/roadmap.toml`; layer 3, model C0). Marked: Definitions 2.1 and 2.2 in
`Definitions`; Propositions 2.6 and 2.7, Definitions 2.10, 2.13 and 2.14 in `Results`; Remarks 2.3 and 2.11 in `Examples`.
The parts:

* `Smoothing`: `≪` of a continuous metric is given by the timelike curves that are piecewise of class C^n;
* `Definitions`: Definitions 2.1 and 2.2, and `≪` on every open set;
* `Results`: Propositions 2.6 and 2.7, Definitions 2.10, 2.13 and 2.14 with the sentence after it;
* `Examples`: Remarks 2.3 and 2.11, and tests of the definitions in Minkowski space.

## SCOPE (disclosed)

* Prop 2.8 is in `Lorentz.FlowChart.Orbits`; Def 2.9 is in `Lorentz.TimelikeDiameter.Distance`; Lemma 2.4 is in `Lorentz.C0ConeSandwich.Chart`; Def 2.12 (OQ-114) is in `Lorentz.C0Extension.Cauchy`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
