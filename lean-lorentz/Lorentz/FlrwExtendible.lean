import Lorentz.FlrwExtendible.Criterion

/-!
# Milne-like spacetimes are past `C⁰`-extendible, and the criterion for `K = -1`

Programme target T-loc-flrw-milne-extendible (`programme/roadmap.toml`; layer 3, model `flrw`). Source: Galloway and Ling, quoted by Sbierski, arXiv 2312.07443, (1.7). **No label is marked.**

| file | what |
|---|---|
| `FlrwExtendible.Curve` | an isometric map and one timelike curve show that a spacetime is past extendible |
| `FlrwExtendible.Scale` | a smooth scale factor near a given one |
| `FlrwExtendible.Cone` | the extension, for a continuous scale factor |
| `FlrwExtendible.Criterion` | inextendible if and only if the limit is `∞`; instances |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
