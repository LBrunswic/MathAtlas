import Lorentz.CausalBubble.Theorems

/-!
# Causal bubbles of a Hölder metric: Chruściel and Grant, Example 1.11

Programme target `T-loc-c0-causal-bubble` (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked.** Cited:
`rem:pas_plat` (i) (`ETT.tex:293`) and `rem:K_neq_I` (`ETT.tex:872–875`), which cite the source for bubbles below Lipschitz regularity.
Source: P. T. Chruściel, J. D. E. Grant, *On Lorentzian causality with continuous metrics*, arXiv 1110.0400, Example 1.11 and Theorem 1.20.

The plane `(u, x)` with `g = -(du + (1 - |u|^λ) dx)² + dx²`, time-oriented by `∂_u`; `a` is the exponent `λ`. Below `0 < a < 1` unless said.

| file | what |
|---|---|
| `CausalBubble.Metric` | `holderMetric`, `holderTime` for `a > 0`; `det g = -1`; Hölder of exponent `a` and no larger one; smooth off the axis `u = 0`; Lipschitz for `a ≥ 1` |
| `CausalBubble.Curves` | the bifurcating solutions of `u' = |u|^a`, and the function `wave = u|u|^{-a}/(1-a) - x`, along curves of the cones |
| `CausalBubble.Relations` | `wave` increases along `≪`; push-up off the axis; the isometry `(u, x) ↦ (-u, -x)`; the spacetime is causal |
| `CausalBubble.Theorems` | the bubble, plainness, `I⁺(0)`, `J⁺(0)`, `K^±` |

## What is proved

* `isCausalBubble`: for `u(p) ≤ 0`, `{u > 0, wave < wave p}` is a causal bubble of `J⁺(p)` (`Causal.Causality.IsCausalBubble`). At the
  origin it is `{x > 0, 0 < u < ((1 - a) x)^{1/(1-a)}}` (`bubble_zero`), the one of the source. `J⁺(p)` has a bubble if and only if
  `u(p) ≤ 0` (`exists_isCausalBubble_iff`). Past form: `isCausalBubble_past`.
* (1.22): for `x ≥ 0`, `J⁺(0)` is `u ≥ 0` (`mem_Jplus_zero_iff`) and `I⁺(0)` is `u > ((1 - a) x)^{1/(1-a)}` (`mem_Iplus_zero_iff`).
* `causallyPlain_iff`, `pushUp_iff`: for `a > 0`, the spacetime is causally plain (`defi:causalement_plat`), and has push-up
  (`defi:pushup`: in every open set `x ≤ y ≪ z` or `x ≪ y ≤ z` gives `x ≪ z`), **if and only if `a ≥ 1`**. The first is Theorem 1.20 (i) and,
  for `a ≥ 1`, a case of (ii). At the origin `0 ≤ q ≪ r` and not `0 ≪ r` for two points of the bubble (`pushUp_fails`).
* `Kplus_eq_Iplus_iff`: **`K⁺(p) = I⁺(p)` if and only if `u(p) ≥ 0`**. `Kminus_eq_Iminus_iff`: `K⁻(p) = I⁻(p)` if and only if `u(p) ≤ 0`.

## The sentence of `rem:K_neq_I`

> Causal plainness cannot be dropped from Proposition \ref{prop:tarentin_fort_K}. If $B$ is a causal bubble of $J^+(p)$ --- […], as occurs below
> Lipschitz regularity […] --- then $B$ meets $K^+(p)$ while $B\cap I^+(p)=\emptyset$, so $K^+(p)\neq I^+(p)$. (`ETT.tex:872–875`)

* **The first sentence is true, and this spacetime shows it** (`causallyPlain_cannot_be_dropped`): the other hypotheses of the proposition hold
  at every point, and at every `p` **strictly below** the axis the bubble is contained in `K⁺(p)`, so `K⁺(p) ≠ I⁺(p)`. There the mechanism
  of the remark is the right one: the bubble of `p` moves continuously with `p`. The proposition is printed for `K⁻` and `p ∈ Z⁻`:
  `K⁻(p) ≠ I⁻(p)` at every `p` strictly above the axis.
* **The implication is false in general, also here** (`bubble_at_origin`): at the origin, the point of the source, no causal bubble of `J⁺(0)`
  meets `K⁺(0)`, and `K⁺(0) = I⁺(0)`. A point just above the axis does not reach the bubble. The same at each point of the axis.
  The implication was already refuted by a causality that is not that of a metric (`Causal.not_bubbleKplusNeAsPrinted`).
* **What is true**: a bubble `B` of `J⁺(p)` meets `K⁺(p)` if and only if a non-empty open part of `B` is in `J⁺(pₙ)` for all large `n`, for one
  sequence `pₙ → p` with `p` in the interior of each `J⁻(pₙ)` (`Causal.Causality.inter_Kplus_nonempty_iff`); then `K⁺(p) ≠ I⁺(p)`.

## Hypothesis checklist

| source | here |
|---|---|
| `λ > 0`; bubbles for `λ ∈ (0, 1)` | ✓ `0 < a`; `a < 1` where used |
| `g ∈ C^{0,λ}(ℝ²)`, `λ ∈ (0, 1]` | ✓ locally: `Metric.IsLocallyHolder` |
| `C^∞(ℝ² ∖ {u = 0})` | ✓ `holderMetric_restrict_isCkMetric` |
| `C^{1,λ-1}` for `λ ∈ (1, 2)`, `C²` for `λ ≥ 2`, the scalar curvature (1.23), Example 1.13 | ✗ not stated |
| causal and timelike curves locally Lipschitz | ⚠ piecewise C¹, the curves of the package |

## SCOPE (disclosed)

* **The curves** (OQ-180, open). `≤` and `≪` are those of piecewise C¹ curves. The `J⁺` of the source, by locally Lipschitz causal curves,
  contains this one, so the bubble is in it. That no locally Lipschitz timelike curve goes from the origin to the bubble is stated by the
  source, after (1.22), and not proved here (by hand the same function `wave` shows it). For `0 < a < 1` the `≤` of locally Lipschitz causal
  curves is the one here, on every open set (`CausalBubble.causality_eq_coneCausality`, `Lorentz.MetricCone`), so the bubble, the failure of
  push-up and `K^±` do not depend on the choice. `≪` is by C¹ timelike curves in both.
* `bubble a p` is one causal bubble of `J⁺(p)`; it is not claimed to contain the others.
* `I⁺(0)` and `J⁺(0)` are computed for `x ≥ 0` only. `K⁺(p) = I⁺(p)` has no such restriction.
* The source's « causally bubbling » (Definition 1.16) is local and by other curves; the notions here are ETT's.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
