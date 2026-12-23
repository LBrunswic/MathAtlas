import Lorentz.InteriorCompact.Orientation
import Lorentz.InteriorCompact.Separation
import Lorentz.InteriorCompact.Chart

/-!
# Steps 1.1 to 1.3 of Sbierski 1507.00601, Theorem 4.11

Programme target T-loc-schw-interior-compact (`programme/roadmap.toml`; layer 3, model `schwarzschild`). **No label is marked.**

Theorem 4.11 is proved by contradiction. The set-up `InteriorExit`, a C⁰-extension of `M_int` with a timelike curve that leaves it at `r = 0`, is what the theorem says does not exist, and every statement on an
`ExitChart` of `Chart` assumes it: these are steps of that proof, not facts on an existing object. The statements of `Orientation` and `Separation` do not depend on it.

| module | what |
|---|---|
| `Orientation` | a time orientation of `N` compared, through an isometric map, with one of an open set of `M` |
| `Separation` | Step 1.3: the set `K` separates, and its closure is compact in `M_int` |
| `Chart` | Steps 1.1, 1.2: the set-up; the chart that avoids `S_aux`; (PastPreserving), (FuturePastPreserving), (FuturePastPreserving2) |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
