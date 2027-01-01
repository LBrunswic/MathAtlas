import Lorentz.Osgood.Modulus
import Lorentz.Osgood.Chord
import Lorentz.Osgood.PushUp
import Lorentz.Osgood.Bubble
import Lorentz.Osgood.Equivalence
import Lorentz.Osgood.ExpSmall

/-!
# Osgood's condition and causal bubbles

Programme target `T-lor-osgood-bubble` (`programme/roadmap.toml`; layer 3, model `C0`; provides `push_up`, `causally_plain`). Statement by hand:
`programme/pde/atlas.toml`, result R5. **No label is marked.** Between the two endpoints of `lectures/ett/03-constructions.tex`: `thm:lipschitz`
(`Lorentz.LipschitzPushUp`) is `ω(s) = s`, and `ex:bubble` (`Lorentz.CausalBubble`) is `ω(s) = s^a`, `a < 1`.

| module | what |
|---|---|
| `Osgood.Modulus` | moduli of continuity, `∫₀ ds/ω = ∞`, **Osgood's lemma** `Osgood.solutions_tendsto`; `s^a`, `s log (1/s)` |
| `Osgood.Chord` | a Lipschitz curve timelike with a margin, for a continuous field of forms on an open set of `E`, is followed by a timelike polygon |
| `Osgood.PushUp` | **Osgood along one timelike direction ⇒ push-up and causal plainness** (`coneCausality_pushUp_of_osgood`, `coneCausality_causallyPlain_of_osgood`) |
| `Osgood.Bubble` | **`∫₀ ds/ω < ∞` ⇒ a metric on `ℝ²` with a causal bubble** (`OsgoodBubble.isCausalBubble`), for each modulus `ω`; it has the modulus `C ω` when `ω` is concave |
| `Osgood.Equivalence` | **`osgood_tfae`**: for `ω` concave the two halves are an equivalence; instances |
| `Osgood.ExpSmall` | a stronger condition, `liminf ω(ε) exp(T ω(ε)/ε) = 0`; `s log(1/s) log log(1/s)`, which satisfies Osgood's and not this one; the concave modulus `chainModulus ω` (T-lor-waves-log-lipschitz) |

## Hypothesis checklist

| R5 by hand | here |
|---|---|
| `g` continuous, Lorentzian, time-oriented | ✓ carried |
| a chart, a constant vector `T` timelike in it | ✓ carried, near each point: any chart of the C¹ maximal atlas; `T` timelike at the point, so near it |
| `\|g_{y+sT} − g_y\| ≤ C ω(\|s\|)` locally | ✓ carried; `C` and `ω` may depend on the point |
| `ω` continuous and increasing, `ω(0) = 0`, `ω > 0` after | ⚠ weakened: nondecreasing |
| `∫₀ ds/ω = ∞` | ✓ `Osgood`: `1/ω` is not integrable on `]0, 1]`; equal to `∫⁻ = ∞` and to `∫_η^1 → ∞` |
| « `ω` concave » in the second half | ✓ used only for the modulus of the metric, `\|ω(\|s\|) − ω(\|t\|)\| ≤ ω(\|s − t\|)`; the bubble exists for each modulus |
| finite dimension | ✓ carried, for the first half |
| Hausdorff, second countable | ⚠ weakened: not used |

## SCOPE (disclosed)

* **Which `≤`** (OQ-180, open). The main statements are for `τ.coneCausality`, the locally Lipschitz causal curves. They hold for `τ.causality`, the piecewise C¹
  ones, too. That the two are equal is not claimed.
* The conclusion is about all the open sets `U` and all the subsets `A`, as in ETT's definition: more than « locally `J⁺(p)` is in the closure of `I⁺(p)` » of R5,
  which is `mem_closure_Iplus_of_osgood`.
* Clauses 2–4 of `osgood_tfae` quantify over the manifolds of the universe `Type`; the implication from Osgood's condition (`Osgood.PushUp`) is for all universes.
* `Metric.HasLocalModulus` is read in the preferred charts, as `Metric.IsLocallyLipschitz` is. On a C¹ manifold it may depend on them. `Metric.HasTimeModulusAt` asks one
  chart near each point.
* The bubble is given at the origin only. For `ω(s) = s^a`, `Lorentz.CausalBubble` says at which points there is one.
* For a modulus which is not concave, the equivalence is not claimed: the metric of `Osgood.Bubble` has a bubble, but its modulus may be larger than `C ω`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
