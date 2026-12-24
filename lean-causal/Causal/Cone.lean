import Causal.Cone.Basic
import Causal.Cone.Curves
import Causal.Cone.Causality
import Causal.Cone.Pullback
import Causal.Cone.Limit
import Causal.Cone.Reparam
import Causal.Cone.Local
import Causal.Cone.Timelike
import Causal.Cone.Chart

/-!
# Cone field causality

Targets `T-cone-causality`, `T-cone-local-closedness`: the layer between the topological spacetimes of ETT and the Lorentzian metrics. A cone
pair (an open cone field inside a closed one, Bernard–Suhr, arXiv 1512.08410, Definition 1.2) on a `C¹` manifold has a
`Causal.Causality`. No Lorentzian metric. No label of ETT is certified.

| module | what |
|---|---|
| `Cone.Basic` | cones, `ClosedConeField`, `OpenConeField`, the closed hull, `ConePair`, time reversal, pullback |
| `Cone.Curves` | locally Lipschitz curves with velocity in a set, `C¹` timelike arcs, their calculus |
| `Cone.Causality` | `ConePair.causality`, causally arc-connected; reversal; monotonicity in the cones |
| `Cone.Pullback` | local diffeomorphisms, open submanifolds |
| `Cone.Limit` | a limit of causal curves is causal (Bernard–Suhr, Lemma 2.12) |
| `Cone.Reparam` | near a regular point: a common Lipschitz constant for the causal curves |
| `Cone.Local` | `≤_U` is closed in `U × U` for a basis of open `U` at every point which is not singular |
| `Cone.Timelike` | open cones nowhere empty: tarentin, `J^±(x) ≠ {x}` |
| `Cone.Chart` | the closed hull and the relations of the curves are computed in a chart |

Elsewhere: `Causal.Model.ConeFieldConstant`, constant cones, among them `Causal.minkowski n` and `Causal.wideMinkowski n`;
`Causal.Model.ConeFieldInterior`, the timelike and the lightlike lines, and `E₀`;
`Causal.Model.ConeFieldClosed`, cones that jump, and a singular field where local closedness fails;
`Causal.Remarks.SingularCone`, the `E_{≥0}`-manifolds, and the Misner cone.

## SCOPE (disclosed)

* At a point whose open cone is empty, as on a BTZ line, the causality of a pair has empty `I^±`. Another chronology for these
  points is an open question to the author (DEC-343 (3)): `Causal.InteriorChronology`, `CausalScaffold.ConeStart`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
