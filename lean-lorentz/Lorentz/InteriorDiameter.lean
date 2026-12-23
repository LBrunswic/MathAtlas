import Lorentz.InteriorDiameter.Profile
import Lorentz.InteriorDiameter.Region
import Lorentz.InteriorDiameter.Diameter

/-!
# A globally hyperbolic part of the Schwarzschild interior with infinite spacelike diameter

Programme target T-loc-schw-interior-infinite-diameter (`programme/roadmap.toml`; layer 3, model `schwarzschild`): Step 2 of the proof of Theorem 4.11 of Sbierski, arXiv 1507.00601,
`InexSchwarzschild2.tex:1864–1921`, for every `d ≥ 3`. **No label is marked**: the step has no ledger row.

| module | what |
|---|---|
| `InteriorDiameter.Profile` | the radius as a smooth function of `r^*_int`; a plateau of slope at most 2 |
| `InteriorDiameter.Region` | the set `N`, open, connected, globally hyperbolic; graphs `{r = f(t)}` as Cauchy surfaces, ETT's notion; the functions `f_n` |
| `InteriorDiameter.Diameter` | the graphs as Cauchy hypersurfaces of Definition 2.12, their induced metric, `d(p_n, q_n) = (λ/2) √(2m n^{d-2} - 1)`, `diam_s(N) = ∞` |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
