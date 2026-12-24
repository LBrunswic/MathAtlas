import Lorentz.FlrwHyperbolicNull.Examples

/-!
# The null cones of the FLRW spacetimes with `K = -1`

Programme target T-loc-flrw-hyperbolic-null (`programme/roadmap.toml`; layer 3, model `flrw`). Source: Sbierski, arXiv 2312.07443, Proposition 3.11 and (4.10). **No label is marked.**

| file | what |
|---|---|
| `FlrwHyperbolicNull.Open` | `x ≤_U y` and `x ≪ y` give `x ≪_U y` for every open `U`: Minkowski space and `K = -1`; (4.10) up to the facts of the chart |
| `FlrwHyperbolicNull.Geodesic` | a null geodesic does not enter the chronological future of its origin; Proposition 3.11 |
| `FlrwHyperbolicNull.Examples` | an instance with `a(t) = t` |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
