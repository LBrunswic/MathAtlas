import Lorentz.SmoothCauchyCausal.Detour
import Lorentz.SmoothCauchyCausal.Theorem
import Lorentz.SmoothCauchyCausal.Circle
import Lorentz.SmoothCauchyCausal.Examples

/-!
# A Lorentzian manifold of dimension at least 2 with a Cauchy surface is causal

Programme target T-loc-smooth-cauchy-causal (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/labeled/ETT.tex`, `theo:geroch_mr`, `:1002–1008`, one step of (ii) ⇒ (i).
**No label is marked.**

| module | what |
|---|---|
| `SmoothCauchyCausal.Detour` | a chronal detour around every point, for a continuous metric in dimension at least 2 |
| `SmoothCauchyCausal.Theorem` | `TimeOrientation.isCausal_of_isCauchySurface`; `TimeOrientation.splitting_of_isCauchySurface`: `M ≅ S × ℝ` from a Cauchy surface alone |
| `SmoothCauchyCausal.Circle` | `(ℝ/ℤ, -dt²)`, of dimension 1: `{0}` is a Cauchy surface, the points of the image being counted, and the spacetime is not causal |
| `SmoothCauchyCausal.Examples` | `(ℝ/ℤ × F, -dt² + h)` has no Cauchy surface when `dim F ≥ 1`; Minkowski space |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
