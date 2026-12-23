import Lorentz.SchwarzschildDivergence.Stretch
import Lorentz.SchwarzschildDivergence.Cases
import Lorentz.SchwarzschildDivergence.Theorem
import Lorentz.SchwarzschildDivergence.Examples

/-!
# The Lorentzian distance diverges along the timelike curves of the Schwarzschild exterior with `v^* → ∞`

Programme target T-loc-schw-exterior-divergence (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601, Proposition 4.14 (`schwprop:LengthToInfty`,
`InexSchwarzschild2.tex:1000–1074`), marked in `SchwarzschildDivergence.Theorem`.

| module | what |
|---|---|
| `Stretch` | `(t, r, θ) ↦ (l t + μ, r, θ)`; the curve that replaces (TDist) |
| `Cases` | Case 1, `r → ∞`; Case 2, `r < R` at points arbitrarily near the end; for any interval and starting point |
| `Theorem` | Proposition 4.14; from every point, over `[0, ∞)` and `[-1, 0)` |
| `Examples` | a curve for each case |

The lengths and distances for `Ω g`, on any manifold, are in `Lorentz.TimelikeDiameter.Conformal`; (Sphere) and (RadialGeod) of the proof in `Lorentz.Schwarzschild.Joining`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
