import Lorentz.InteriorReach.SphereDistance
import Lorentz.InteriorReach.Reach
import Lorentz.InteriorReach.Cauchy

/-!
# Lemma 6.2 of Sbierski 1507.00601, and the Cauchy hypersurfaces `{r = r₀}` of the Schwarzschild interior

Programme target T-loc-schw-interior-reach (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Marked: `schwlem:BoundsOnReach`, Lemma 6.2, in `Reach`.

| module | what |
|---|---|
| `SphereDistance` | on `Sⁿ`, the angle of the ends of a curve is at most its length; the distance of the round metric is the angle |
| `Reach` | (BoundTVel), (BoundAngVel), Lemma 6.2 as printed and for `≤`; the angle along `≤` is `< π/(d-2)` |
| `Cauchy` | `M_int` is globally hyperbolic and `{r = r₀}` is a Cauchy hypersurface, in the sense of Definition 2.12 and in ETT's |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
