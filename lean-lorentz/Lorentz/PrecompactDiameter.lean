import Lorentz.PrecompactDiameter.Flow
import Lorentz.PrecompactDiameter.Bound
import Lorentz.PrecompactDiameter.Param
import Lorentz.PrecompactDiameter.Slice
import Lorentz.PrecompactDiameter.Chart
import Lorentz.PrecompactDiameter.Theorem
import Lorentz.PrecompactDiameter.Examples

/-!
# Theorem 5.7 of Sbierski 1507.00601: precompact globally hyperbolic open sets

Programme target T-loc-c0-spacelike-diameter (`programme/roadmap.toml`; layer 3, model C0). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, Theorem 5.7, `:1241–1245`, and its proof, `:1249–1421`. Line numbers refer to this file.
Marked in `PrecompactDiameter.Theorem`.

| module | what |
|---|---|
| `PrecompactDiameter.Flow` | the maximal flow of a field, smooth jointly in time and point |
| `PrecompactDiameter.Bound` | the flow lines leave a precompact globally hyperbolic open set in a locally bounded time |
| `PrecompactDiameter.Param` | the map `χ₂(s, y) = Φ_s(ψ(y))` |
| `PrecompactDiameter.Slice` | the hypotheses |
| `PrecompactDiameter.Chart` | the global chart of `N` |
| `PrecompactDiameter.Theorem` | `sbierski_theorem_5_7` |
| `PrecompactDiameter.Examples` | the double cone of Minkowski space |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
