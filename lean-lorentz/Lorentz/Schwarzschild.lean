import Lorentz.Schwarzschild.Radial
import Lorentz.Schwarzschild.Regions
import Lorentz.Schwarzschild.Coordinates
import Lorentz.Schwarzschild.Isometries
import Lorentz.Schwarzschild.Curves
import Lorentz.Schwarzschild.Spacetime
import Lorentz.Schwarzschild.Joining

/-!
# The Schwarzschild exterior and interior in dimension `d + 1 ≥ 4`

Programme target T-loc-schw-regions (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601, § 4.1 (`InexSchwarzschild2.tex`). **No label is marked**: § 4.1 has no
ledger row.

| module | what |
|---|---|
| `Radial` | `D`, `r₊`, the tortoise coordinate `r^*`, `r^*_int`, `F̃` |
| `Regions` | `M_ext`, `M_int`, their metrics, time orientations and future vectors; the conformal metric `h_ext` |
| `Coordinates` | `v^*`, `u^*`, `v^*_int`, `u^*_int`, `u`, `v`; the metric in these coordinates; what increases along timelike curves |
| `Isometries` | translations and reflections of `t`, rotations; their effect on the time orientation; a rotation that sends `p` to `q` |
| `Curves` | timelike curves by their coordinates; curves and relations at a fixed angle |
| `Spacetime` | the two regions as spacetimes; instances |
| `Joining` | (Sphere), (RadialGeod) and the observer at rest of Proposition 4.14 (which is in `Lorentz.SchwarzschildDivergence`); the half about `t` of Lemma 6.2 |

To use them: `open scoped Lorentz.WarpedProduct Lorentz.Schwarzschild` (the charts of the product; the dimension of the sphere and connectedness).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
