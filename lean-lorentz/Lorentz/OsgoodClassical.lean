import Lorentz.OsgoodClassical.Modulus
import Lorentz.OsgoodClassical.Mollify
import Lorentz.OsgoodClassical.Energy
import Lorentz.OsgoodClassical.Equation
import Lorentz.OsgoodClassical.Examples
import Lorentz.OsgoodClassical.Uniform
import Lorentz.OsgoodClassical.OneSided

/-!
# Second order hyperbolic operators with coefficients of Osgood modulus, in every dimension, among the solutions of class `C²`

Programme target `T-lor-osgood-classical` (`programme/roadmap.toml`). **No label is marked**: there is no paper and no ledger. This module imports the others, and has no declaration. The proof by
hand, with the constants, is `campaign/T-lor-osgood-classical/HAND.md`.

| the theorem | where |
|---|---|
| `a^{ij}` of modulus `C ω`, `∫₀ ds/ω = ∞`, `|a^{ij} ∂_i ∂_j u| ≤ B (|u| + |du|)`, `u` of class `C²`, `u = 0` for `x^0 < p^0`: `u = 0` near `p` | `eventually_eq_zero_of_coordinates` |
| the same without coordinates, across `{φ = φ(p)}`, `φ` of class `C¹`, `dφ_p` timelike | `eventuallyEq_zero_of_norm_contract_le` |
| one neighbourhood for all the solutions; in coordinates, with complex values and bounded complex lower order coefficients | `exists_nhds_forall_eq_zero`, `exists_nhds_forall_eq_zero_of_coordinates` |
| Cauchy data on the hypersurface only | `eventuallyEq_zero_of_data` |
| the Cauchy problem in a half space, `u` of class `C²` up to the boundary, everything given on one side; on one neighbourhood for all the solutions | `eventually_eq_zero_of_halfSpace`, `exists_nhds_forall_eq_zero_of_halfSpace` |
| `∑ G^{αβ}(x, u, du) ∂_α ∂_β u = F(x, u, du)`: the closed light cones of `G(x, u, du)⁻¹` dominate the equation at `u` | `dominates`, `dominates_of_coefficients` |
| `∑ g^{αβ} ∂_α ∂_β u = F(x, u, du)`, `g` with `Metric.LocallyOsgood` | `metricWave_dominates` |
| `∑ g^{αβ} ∂_α ∂_β u + b(du) + c u = h`, `b` and `c` locally bounded | `linear_dominatesEquation` |
| locally Lipschitz and log-Lipschitz metrics | `metricWave_dominates_of_isLocallyLipschitz`, `metricWave_dominates_of_logLipschitz` |
| instances which are not locally Lipschitz: in every dimension, depending on `t`; on `ℝ²`, depending on `t + x` | `logMetric_dominates`, `exists_nhds_forall_eq_zero_logWave` |

| file | what |
|---|---|
| `Modulus` | `OsgoodAt`, `Metric.LocallyOsgood`; `ω(r) + r` satisfies Osgood's condition if `ω` does |
| `Mollify` | mollification at a variable scale, and the bound of its derivative |
| `Energy` | the energy lemma |
| `Equation` | the equations, and the domination |
| `Examples` | in coordinates; the log-Lipschitz metric |
| `Uniform` | a neighbourhood which does not depend on the solution; Cauchy data on the hypersurface |
| `OneSided` | the Cauchy problem in a half space |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
