# adams2017joint — Joint coboundaries

Terry Adams, Joseph Rosenblatt
2017 (conference volume per OpenAlex) · arXiv:1701.03546 · `pdf/adams2017joint.pdf`

**Tier: T2** — published, complete arguments for the statements used; partly expository ("well-known" facts proved or referenced).
**Relevance: 3** — Q12 (b), adversarial: **for any single ergodic map, some bounded mean-zero f has no integrable transfer function.** This is the counterexample planned as item (6) of the exact-steering target, in greater generality.
**Read:** §6, §8.3, §9 (Prop. 9.1, Remarks 9.2–9.9); the rest skimmed.

## Summary
Studies when a given function is a coboundary f = h − h∘τ for some or several ergodic maps τ, with transfer functions h in given spaces, and constructs functions that are not coboundaries.

## Key points
- [V] **Prop. 9.1**: for τ ergodic, the generic f ∈ L^r, 1 ≤ r ≤ ∞, is not a τ-coboundary, even with a measurable transfer function.
- [V] **Remark 9.8**: an explicit bounded mean-zero function that is not a τ-coboundary with an integrable transfer function, for **every** ergodic τ.
- [V] §8.3: on the circle there are bounded mean-zero functions that are not coboundaries for any rotation.
- [P] Prop. 6.1 (dual): for a fixed f ≠ 0, the maps τ for which f is not a coboundary with transfer in L¹ are a dense G_δ.
- [D] **Consequence for flows.** With the two moves τ^{±1}, an integrable edge flow (J₊, J₋) with divergence φ gives φ = j − j∘τ⁻¹, j = J₊ − J₋∘τ ∈ L¹. So exact flows of finite mean length fail for some bounded φ, for every ergodic τ, whatever the weights.

## Verified quotes
> "The generic function f ∈ Lr (X), 1 ≤ r ≤ ∞ is not a τ -coboundary with a measurable transfer function." — §9, Prop. 9.1

> "Then the argument above gives an explicit, non-category construction, of a bounded mean-zero function which" — §9, Remark 9.8

> "This shows that on the circle T there are mean-zero bounded functions that are not coboundaries with respect to any rotation." — §8.3

> "It is well-known that if we fix τ , then the coboundaries are a set of first category." — §9

## Methods and evidence
- Non-atomic standard probability space; Baire category, Rokhlin towers, Fourier series.

## Limitations and caveats
- One map (or commuting maps), not general amenable families. For Prop. 9.1 at r = ∞ the paper means mean-zero functions; the sentence says "generic function f ∈ L^r" [P].

## Contradictions and tensions
- The companion adams2022existence (arXiv:1902.09045, archived, not read in full) treats the converse, choosing τ for f.

## Open questions
- Several maps at once, amenable: which families admit integrable solutions of Σ_i(h_i − h_i∘τ_i) = f for all bounded f?

## Leads for next round
- cited: Rozhdestvenskii; Schmidt; Kornfeld 1999; Lind 1978 (products of coboundaries)
