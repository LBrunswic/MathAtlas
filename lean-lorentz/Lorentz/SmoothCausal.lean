import Lorentz.SmoothCausal.Corresponding
import Lorentz.SmoothCausal.Examples
import Lorentz.SmoothCausal.Immersion
import Lorentz.SmoothCausal.SmoothCurves
import Lorentz.SmoothCausal.TimelikeSlice

/-!
# The causal ladder of the smooth metrics, assembled

Target T-loc-smooth-causal-ladder (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). Marked: Proposition 3.7,
Lemmas 3.9 and 3.11 of Sbierski 1309.7591 in `SmoothCausal.Corresponding`, Lemma 3.3 in
`SmoothCausal.Immersion`.

| module | what |
|---|---|
| `TimelikeSlabs` | the slabs under a Cauchy surface of the timelike curves are compact |
| `Facts` | the facts A2 of `Causal.CBG.Geometry` and A4 of `Causal.CBG.GermGeometry` with an empty singular set; the `K`-calculus; the spacelike slice without `CompactSlabs` |
| `Corresponding` | Sbierski's Prop 3.7, Lemmas 3.9 and 3.11 |
| `Immersion` | Sbierski's Lemma 3.3 |
| `SmoothCurves` | piecewise C¹ and piecewise smooth curves give the same `≤` and `≪` |
| `TimelikeSlice` | the enlargement of Thm 3.6 for the Cauchy surfaces of the timelike curves |
| `Examples` | a surface with a null piece in the Minkowski plane |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
