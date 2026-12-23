import Lorentz.Kruskal.Examples

/-!
# The maximal Schwarzschild spacetime, every `d ≥ 3` and `m > 0`

Programme targets T-loc-schwarzschild-plane and T-loc-schwarzschild-model (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601, § 4.1
(`InexSchwarzschild2.tex:670–752`) and `:800–806`. **No label is marked**: § 4.1 has no ledger row.

| file | what |
|---|---|
| `Kruskal.Radius` | `F̃ : ]0, ∞[ → ]-r₊ e^{(d-2) W(0)/r₊}, ∞[` is a bijection with a smooth inverse; its form for `d = 3` |
| `Kruskal.Maps` | maps between open sets of vector spaces; isometries of warped products over two bases |
| `Kruskal.Plane` | the open set `H`, `r(u, v)`, the metric, smooth across the horizon, the time orientation, `u` and `v` increase |
| `Kruskal.Regions` | the regions I–IV: isometries with the planes of `M_ext` and `M_int`, and their effect on the time orientation |
| `Kruskal.Model` | `M_max = H × S^{d-1}`; it is an extension of `M_ext` by I and by IV, of `M_int` by II and by III |
| `Kruskal.Cases` | the three ends of a future inextendible timelike curve |
| `Kruskal.Examples` | a curve across the horizon for `d = 3` |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
