import Lorentz.AdmissibleMeasures.Causal
import Lorentz.AdmissibleMeasures.Null
import Lorentz.AdmissibleMeasures.Theorem
import Lorentz.AdmissibleMeasures.Examples

/-!
# Admissible measures on strongly causal Lorentzian manifolds

Programme target T-loc-smooth-admissible-measures (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/orig/ETT.tex`, `prop:mesure_dieckmann_Lorentz`, `:1054–1061`, and
`defi:mesure_dieckmann`, `:1032–1041`. **No label is marked.**

| module | what |
|---|---|
| `AdmissibleMeasures.Causal` | the conditions of the definition from open sets and frontiers |
| `AdmissibleMeasures.Null` | the frontier of an open past set is a null set |
| `AdmissibleMeasures.Theorem` | `TimeOrientation.mesure_dieckmann_Lorentz` |
| `AdmissibleMeasures.Examples` | Minkowski space, and a measure null on the boundaries of the futures of points which is not admissible |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
