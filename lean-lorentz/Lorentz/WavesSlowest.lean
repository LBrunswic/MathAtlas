import Lorentz.WavesSlowest.Order
import Lorentz.WavesSlowest.Goursat
import Lorentz.WavesSlowest.Reduction
import Lorentz.WavesSlowest.Plane
import Lorentz.WavesSlowest.Conformal
import Lorentz.WavesSlowest.Theorems

/-!
# Linear waves: a dominating cone field along which time increases contains the light cones

Target `T-lor-waves-slowest` (`programme/roadmap.toml`). **No label is marked**: no label of `ETT.tex`. R4 of `programme/pde/atlas.toml`. This module imports the others, and has no declaration.

| what | theorem | file | status |
|---|---|---|---|
| R4, step 1: a null covector positive on `C(p)` | `TimeOrientation.exists_isPastNull_pos` | `Order` | every dimension |
| R4, and the equivalence with the energy criterion | `futureCausal_subset_of_dominates_of_hasNullSolutions`, `dominates_linearWaveEquation_iff_of_hasNullSolutions` | `Order` | every `(M, g)`, **conditional** on `HasNullSolutions` |
| the equivalence on surfaces | `linearWaveEquation_tfae_of_finrank_two` | `Theorems` | unconditional, `X` and `a` included |
| the equivalence on spatially flat FLRW spacetimes | `conformalSlab_linearWaveEquation_tfae` | `Theorems` | unconditional, every dimension, `X`, `a` functions of the time |
| the same on Minkowski space | `minkowski_linearWaveEquation_tfae` | `Theorems` | unconditional, every dimension |
| the problem of Goursat, class `C^m` | `Goursat.exists_goursat` | `Goursat` | |
| `□ξ = 0` if `dξ` is null, in dimension two | `boxIn_eq_zero_of_null` | `Plane` | |

## SCOPE (disclosed)

* For a general metric in dimension `1 + n`, `n ≥ 2`, the inclusion is conditional: it uses the local solution of a linear Cauchy problem with variable coefficients, which is not in the library.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
