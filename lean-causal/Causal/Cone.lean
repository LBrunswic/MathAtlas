import Causal.Cone.Basic
import Causal.Cone.Curves
import Causal.Cone.Causality
import Causal.Cone.Pullback
import Causal.Cone.Limit
import Causal.Cone.Reparam
import Causal.Cone.Local
import Causal.Cone.Timelike
import Causal.Cone.Chart
import Causal.Cone.Nested
import Causal.Cone.Enlarge.Local
import Causal.Cone.Enlarge.Between
import Causal.Cone.Enlarge.Sequence
import Causal.Cone.Enlarge.Patch
import Causal.Cone.Step.Slope
import Causal.Cone.Step.Cap
import Causal.Cone.Step.FutureSet
import Causal.Cone.Step.Compact
import Causal.Cone.Step.Strict
import Causal.Cone.Hyperbolic
import Causal.Cone.Viability
import Causal.Cone.Time.Proper
import Causal.Cone.Time.Steep
import Causal.Cone.Time.Converse
import Causal.Cone.Time.Cauchy
import Causal.Cone.Time.Theorem
import Causal.Cone.Time.Transfer
import Causal.Cone.Time.Slice
import Causal.Cone.Count.Step
import Causal.Cone.Count.Bound
import Causal.Cone.Count.Limit
import Causal.Cone.Stable.Curves
import Causal.Cone.Stable
import Causal.Cone.Ladder
import Causal.Cone.Order.Stable
import Causal.Cone.Order.Times

/-!
# Cone field causality

Targets `T-cone-causality`, `T-cone-local-closedness`, `T-cone-enlargements`, `T-cone-step-function`, `T-cone-hyperbolic`, `T-cone-limit-enlargements`, `T-cone-hyperbolic-stable`, `T-cone-smooth-cauchy-time`, `T-cone-order-from-times`: the layer between the topological spacetimes of ETT and the Lorentzian metrics. A cone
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
| `Cone.Nested` | closed cones inside those of a wider pair: global hyperbolicity, Cauchy surfaces, inextensible curves |
| `Cone.Enlarge.Local` | near a point, finitely many linear forms separate a closed cone field from an open one around it |
| `Cone.Enlarge.Between` | an open field between a closed and an open one, with its hull (Bernard–Suhr, Lemma 2.8) |
| `Cone.Enlarge.Sequence` | open fields decreasing to a closed one; on a compact set they enter any enlargement (Lemma 2.9) |
| `Cone.Enlarge.Patch` | one enlargement which is the `j`-th off the interior of `K j`, for a compact exhaustion `K` |
| `Cone.Step.Slope` | the sign of `df` on the cones; `df > 0` is an open condition; `df ≥ 0` and `≤` |
| `Cone.Step.Cap` | future sets of an open cone field; the local function |
| `Cone.Step.FutureSet` | a smooth step function at a future set of a wider cone field, strict at a given point near it |
| `Cone.Step.Compact` | the piece of a Cauchy time function: `0` on `K`, strict on `L`, both compact |
| `Cone.Step.Strict` | `df > 0` on the cones: `f` increases strictly along `≤`; `df ≥ |dρ|`: `f` controls `ρ` |
| `Cone.Hyperbolic` | hyperbolic closed cone fields (Bernard–Suhr, § 1.1), compared with global hyperbolicity |
| `Cone.Viability` | closed cones neither empty nor full: a causal curve from every point which is not constant |
| `Cone.Time.Proper` | a proper function of class `C^n` |
| `Cone.Time.Steep` | `IsSteep C ρ T`; a steep function, when an open enlargement has a hyperbolic hull (Bernard–Suhr, Theorem 3) |
| `Cone.Time.Converse` | steep for a proper function: the field is hyperbolic |
| `Cone.Time.Cauchy` | a `C^n` Cauchy time function, whose levels are Cauchy surfaces |
| `Cone.Time.Theorem` | the two last with no enlargement assumed (Bernard–Suhr, Theorem 3) |
| `Cone.Time.Transfer` | the same for any causality with the `≤` of the field on every open set, whatever its `≪` |
| `Cone.Time.Slice` | a chart whose first coordinate is a given function, the other coordinates kept |
| `Cone.Count.Step` | steps of causal curves in chart balls; a limit of steps of closed fields decreasing to `C` is a step of `C` |
| `Cone.Count.Bound` | `C` hyperbolic: the curves of its enlargements in a compact set have boundedly many steps |
| `Cone.Count.Limit` | limits of joined pairs, no closed curve, `J(A, A)` kept, for the enlargements in a compact set |
| `Cone.Stable.Curves` | the longest interval of a curve off a closed set; composition of closed relations through a compact set |
| `Cone.Stable` | hyperbolicity is stable: a hyperbolic enlargement (Bernard–Suhr, Corollary 1.7) |
| `Cone.Ladder` | which of the 23 causality properties of the ladder a cone pair has, and under which condition; matching cones |
| `Cone.Order.Stable` | `J_C ⊆ F_C`, and `J_C = F_C` for a hyperbolic field (Bernard–Suhr, Theorem 3, last sentence) |
| `Cone.Order.Times` | hyperbolic: `x ≤ y` iff `T x ≤ T y` for the smooth functions with `dT ≥ 0`, `dT > 0`, steep, or Cauchy |

Elsewhere: `Causal.Model.ConeFieldConstant`, constant cones, among them `Causal.minkowski n` and `Causal.wideMinkowski n`;
`Causal.Model.ConeFieldInterior`, the timelike and the lightlike lines, and `E₀`;
`Causal.Model.ConeFieldNested`, slow cones in Minkowski space;
`Causal.Model.ConeFieldClosed`, cones that jump, and a singular field where local closedness fails;
`Causal.Model.ConeFieldHyperbolic`, a globally hyperbolic field which is not hyperbolic;
`Causal.Model.ConeFieldTime`, a smooth Cauchy time function for the closed cones of Minkowski space;
`Causal.Model.ConeFieldOrder`, the order of these cones from the smooth Cauchy time functions; the field without vector;
`Causal.Model.ConeFieldLadder`, the counterexamples of `Cone.Ladder`: matching cones without push-up, matching cones not causal;
`Causal.Remarks.SingularCone`, the `E_{≥0}`-manifolds, and the Misner cone;
`Causal.Remarks.SingularSmoothTime`, their smooth Cauchy time functions.

## SCOPE (disclosed)

* At a point whose open cone is empty, as on a BTZ line, the causality of a pair has empty `I^±`. Another chronology for these
  points is an open question to the author (DEC-343 (3)): `Causal.InteriorChronology`, `CausalScaffold.ConeStart`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
