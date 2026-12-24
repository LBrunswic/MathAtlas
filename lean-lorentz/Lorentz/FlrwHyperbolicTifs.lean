import Lorentz.FlrwHyperbolicTifs.Examples

/-!
# The TIFs of the FLRW spacetimes with `K = -1` without particle horizons

Programme target T-loc-flrw-hyperbolic-tifs (`programme/roadmap.toml`; layer 3, model `flrw`). Source: Sbierski, arXiv 2312.07443, Proposition 3.8. **No label is marked.**

| file | what |
|---|---|
| `FlrwHyperbolicTifs.Limit` | a past-inextendible timelike curve has a limit on the light cone of Minkowski space, and its futures cover the future of this limit |
| `FlrwHyperbolicTifs.Prop` | Proposition 3.8, with the converse of c); the form that Theorem 1.6 uses |
| `FlrwHyperbolicTifs.Examples` | curves of both kinds; with particle horizons the Proposition fails |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
