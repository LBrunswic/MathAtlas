# campbell2024generative — Generative Flows on Discrete State-Spaces: Enabling Multimodal Flows with Applications to Protein Co-Design

Andrew Campbell, Jason Yim, Regina Barzilay, Tom Rainforth, Tommi Jaakkola
ICML 2024 · arXiv:2402.04997 · `pdf/campbell2024generative.pdf`

**Tier: T1** — peer-reviewed (ICML 2024), widely used; its rate is rederived and generalized by shaul2025flow (`replicated`).
**Relevance: 2** — Q12 (a): the positive-part rate, and the freedom to add a detailed-balance rate. Precedent for item (4) of the exact-steering target.
**Read:** §3.1–§3.2 and Appendix B.2 (statements).

## Summary
Continuous-time Markov chains generated from conditional paths. The rate R* is a ReLU of differences of time derivatives divided by the current mass; any rate in detailed balance with the path can be added without changing the marginals.

## Key points
- [P] R*_t(x, j) = ReLU(∂_t p(j) − ∂_t p(x))/(S·p(x)) (§3.2): a potential-difference flux on the complete graph, the potential being −∂_t p.
- [V] The ReLU is "inspired by Zhang et al. (2023)".
- [V] **Adding a detailed-balance rate leaves the flow unchanged (Prop. 3.3)**, for every η ≥ 0. [D] This is the discrete-time circulation η w_i added to J_i to make every weight positive.

## Verified quotes
> "The ReLU ensures off-diagonal elements of" — §3.2

> "are positive and is inspired by Zhang et al. (2023)." — §3.2

> "has no overall effect on the probability flow and can be added on to" — §3.2

> "Then we have Rtη generates pt|1 (xt |x1 ), ∀η ∈ R≥0 ." — §3.2, Prop. 3.3

## Methods and evidence
- Continuous-time chains on finite token spaces; experiments on text and proteins (not read).

## Limitations and caveats
- Complete graph, continuous time: no moves, no stopping.

## Contradictions and tensions
- [[shaul2025flow]] notes that the resulting flux is not "safe" for zero-mass states.

## Open questions
- —

## Leads for next round
- cited: Zhang et al. 2023 (the ReLU rate's origin, by their account; unread)
