import Lorentz.FlrwOneConnected.Examples

/-!
# FLRW spacetimes are future one-connected, `K = 1` and `K = 0`

Programme target T-loc-flrw-one-connected (`programme/roadmap.toml`; layer 3, model `flrw`). Source: Sbierski, arXiv 2312.07443, Proposition 3.1, whose case `K = -1` is in `Lorentz.FlrwHyperbolicModel`. **No label is marked.**

| file | what |
|---|---|
| `Lorentz.CommonClock` | any spacetime: curves with a common clock, homotopies by families that keep the timelike segments |
| `FlrwOneConnected.Theorem` | a flat fibre over any base; `J × S^n`, `n ≥ 2`, and `J × V` with `-dt² + a(t)² h`, `a` continuous |
| `FlrwOneConnected.Examples` | `a(t) = t`: a full turn is timelike homotopic to rest |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
