# jungers2017feedback — On Feedback Stabilization of Linear Switched Systems via Switching Signal Control

Raphaël M. Jungers, Paolo Mason
SIAM Journal on Control and Optimization 2017 · arXiv:1601.08141 (archived text: v2, 27 Aug 2016) · `pdf/jungers2017feedback.pdf`

**Tier: T2** — peer-reviewed (SICON), complete proofs, numerical part labelled as such.
**Relevance: 2** — Q12 (d): **state-dependent choice between two matrices of determinant ±1 can drive every point of ℝ² to 0.** The nearest published fact to the planned sink.
**Read:** §1, §2 (definitions, Example 1, checked on the page image of p. 5), §5 opening.

## Summary
Which switched linear systems x ↦ A_σ x can be driven to zero when the switching may depend on the state? The paper compares open-loop and feedback stabilizability, proves undecidability, and studies an example of Stanford and Urbano.

## Key points
- [V] **Example 1**: two planar matrices with every product of determinant 1, so the joint spectral subradius is 1 (no fixed sequence contracts); if the choice depends on x(t), every trajectory can be sent to 0: |A₂A₁ⁿx| < 0.9|x| for some n ≤ 3 [P]. A₁ is the rotation by π/4 [P].
- [V] First observed, to their knowledge, by Stanford and Urbano (1994).
- [P] Proposition 10: with the rotation by π/2 instead, the system is not stabilizable outside the axes.
- [D] **Distance to the programme's sink**: here the choice is deterministic; there the weights are ≥ 1/21, a random walk with a floor, on SL₂(ℤ) moves. The determinant-one obstruction (area is preserved) is lifted in the same way, by state dependence.

## Verified quotes
> "If one is allowed to tune the switching sequence depending on the value of x(t), the situation is different" — §2, Example 1

> "it is easy to obtain the estimate" — §2, Example 1

> "= 1 independently on the switching sequence" — §2, Example 1

> "Stanford and Urbano [40] are the first ones to observe that" — §2

> "Is it possible to design a switching signal giving rise to an asymptotically stable behaviour" — §1

## Methods and evidence
- Finite sets of matrices, discrete time; continuous time in §6.

## Limitations and caveats
- No probability, no integer matrices, no invariant measures.

## Contradictions and tensions
- No conflict with round 4: fixed weights on 𝕋² are a different regime ([[bekka2015spectral]]).

## Open questions
- The randomized version with a floor on the weights: not found in any source.

## Leads for next round
- cited: Stanford & Urbano 1994 (stanford1994some, in the KB, unread: no open copy)
- term: feedback stabilizability; joint spectral subradius
