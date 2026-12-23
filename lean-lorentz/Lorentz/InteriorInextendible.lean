import Lorentz.InteriorInextendible.Region
import Lorentz.InteriorInextendible.Theorem

/-!
# Theorem 4.11 of Sbierski 1507.00601

Programme target T-loc-schw-interior-spacelike-diameter (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`; line numbers refer to it. Marked in
`InteriorInextendible.Theorem`.

| module | what |
|---|---|
| `InteriorInextendible.Region` | the set `N` of Step 2: convex traces, rotations |
| `InteriorInextendible.Theorem` | Step 3 and the conclusion: `sbierski_theorem_4_11` |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
