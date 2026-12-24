import Lorentz.FlrwHyperbolicModel.Examples

/-!
# Hyperbolic space, and the FLRW spacetimes with `K = -1` as parts of a light cone

Programme target T-loc-flrw-hyperbolic-model (`programme/roadmap.toml`; layer 3, model `flrw`). Source: Sbierski, arXiv 2312.07443, (1.1), Proposition 3.1 for `K = -1`, footnote 12. **No label is marked.**

| file | what |
|---|---|
| `FlrwHyperbolicModel.Space` | hyperbolic space `ℍ^d`: `ℝ^d` with the metric of the hyperboloid, read in its global chart |
| `FlrwHyperbolicModel.OneConnected` | Proposition 3.1, `K = -1`, Sbierski's definition, `a` continuous |
| `FlrwHyperbolicModel.Cone` | the conformal diffeomorphism onto a band of the light cone |
| `FlrwHyperbolicModel.Causal` | `≤` and `≪`; globally hyperbolic, Cauchy slices, ETT's one-connectedness |
| `FlrwHyperbolicModel.Geometry` | `dr² + sinh²(r) g_{S^{d-1}}` around any point; the isometries |
| `FlrwHyperbolicModel.Examples` | the statements as printed; `a(t) = t`, `a(t) = t²` |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
