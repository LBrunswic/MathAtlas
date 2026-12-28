import Lorentz.SmoothGeroch.Flow
import Lorentz.SmoothGeroch.Hypersurface
import Lorentz.SmoothGeroch.Theorem
import Lorentz.SmoothGeroch.Examples

/-!
# Geroch's theorem for Lorentzian manifolds: (i) ⇒ (ii) and the splitting

Programme target T-loc-smooth-geroch-splitting (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/labeled/ETT.tex`, `theo:geroch_mr`, `:1002–1008`.
**No label is marked**: (ii) ⇒ (i) is not here. The Cauchy surfaces here are topological; smooth spacelike ones are in `Lorentz.SmoothCauchyTime`.

| module | what |
|---|---|
| `SmoothGeroch.Flow` | a complete timelike flow, for a continuous metric |
| `SmoothGeroch.Hypersurface` | the splitting along any Cauchy surface; Cauchy surfaces are closed topological hypersurfaces, all homeomorphic |
| `SmoothGeroch.Theorem` | `TimeOrientation.geroch_mr_i_imp_ii`: global hyperbolicity gives a Cauchy time function, a Cauchy surface, and `M ≅ Σ × ℝ` for every Cauchy surface `Σ` |
| `SmoothGeroch.Examples` | Minkowski space, and a closed FLRW spacetime |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
