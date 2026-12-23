import Lorentz.ExteriorInextendible.Theorem
import Lorentz.ExteriorInextendible.Eddington
import Lorentz.ExteriorInextendible.Examples

/-!
# Theorem 4.10 of Sbierski 1507.00601: the Schwarzschild exterior and the end `v^* → ∞`

Programme target T-loc-schw-exterior-inextendible (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601, Theorem 4.10 (`schwthm:Exterior`,
`InexSchwarzschild2.tex:785–788`, `:1077–1079`), marked in `ExteriorInextendible.Theorem`.

| module | what |
|---|---|
| `Theorem` | no C⁰-extension of `M_ext` in which a timelike curve with `v^* → ∞` extends as a timelike curve |
| `Eddington` | the metric in the coordinates `(v^*, r)` on `r > 0`: a smooth extension of `M_ext` |
| `Examples` | curves with `v^* → ∞`, towards `r = r₊`, at rest, towards `r = ∞`; a curve with `v^*` bounded that extends |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
