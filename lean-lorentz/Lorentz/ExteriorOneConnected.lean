import Lorentz.ExteriorOneConnected.Examples

/-!
# The Schwarzschild exterior is future one-connected (Sbierski 1507.00601, Proposition 4.12)

Programme target T-loc-schw-exterior-one-connected (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Marked: Proposition 4.12, in
`ExteriorOneConnected.Theorem`.

| file | what |
|---|---|
| `ExteriorOneConnected.Time` | in any time-oriented Lorentzian manifold, a change of time is a timelike homotopy; the inverse of a change of time |
| `ExteriorOneConnected.Radius` | the radius as a function of the tortoise coordinate; `r D^{-1/2}` is convex in it |
| `ExteriorOneConnected.Theorem` | `exterior_isFutureOneConnected`, every `d ≥ 3` and `m > 0` |
| `ExteriorOneConnected.Examples` | a full turn around the black hole is timelike homotopic to rest |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
