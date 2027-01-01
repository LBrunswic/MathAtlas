import Lorentz.MaxwellGauge.System
import Lorentz.MaxwellGauge.Field
import Lorentz.MaxwellGauge.Gauge
import Lorentz.MaxwellGauge.Examples

/-!
# Maxwell's potential in `ℝ × ℝⁿ` is determined by an initial slice up to gauge, for every `n`

Target `T-lor-maxwell-gauge` (`programme/roadmap.toml`; `programme/pde/QUESTIONS.md`, Q7, « first step »). **No label is marked**: there is no label.
This module imports the others, and has no declaration.

| the target | theorem | file |
|---|---|---|
| (1) `dF = 0`, `d*F = 0` contain a symmetric hyperbolic system | `system`, `systemAt_iff`, `SolvesAt.systemAt` | `System`, `Field` |
| (1) its energy current is in the light cones | `energyCurrent_eq`, **`energyCurrent_mem`** | `System` |
| (1) the light cones dominate the field | **`lightPair_dominates_field`**, `lightPair_dominates_fieldForm` | `Field` |
| (2) the hypothesis of `maxwell_exists_gauge` | **`maxwell_fieldDeterminedByPast`**, `fieldDeterminedByPast` | `Gauge`, `Field` |
| (2) near `D⁺(S)` | **`maxwell_exists_gauge_light`**, `exists_gauge_futureDomain`, `exists_gauge_of_subset_slice`, `exists_gauge_ball` | `Gauge` |
| (2) from a slice, on the whole space | **`maxwell_exists_gauge_of_slice`**, `exists_gauge_of_slice` | `Gauge` |
| (3) a source | the statements with `J` | `Field`, `Gauge` |
| instances | `planeWave_example`, `curvature_eq_planeWave`, `ramp_example` | `Examples` |

## Hypothesis checklist

Each file has its own. Every `n` is allowed. For `n = 0` every two-form is `0`; for `n = 1` the field without source is constant, and the new content is for `n ≥ 2`, or with a source.

## SCOPE (disclosed)

* Uniqueness only: no existence theorem. The potentials are of class `C^∞` in the theorems on the gauge.
* The namespace is `SymmetricHyperbolic.Maxwell`; four general lemmas on constant cones and static causalities are in `Causal.PotentialGauge`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
