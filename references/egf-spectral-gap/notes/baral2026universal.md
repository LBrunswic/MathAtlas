# baral2026universal — Universal Connection Schedules for Reconfigurable Networking

Shaleen Baral, Robert Kleinberg, Sylvan Martin, Henry Rogers, Tegan Wilson, Ruogu Zhang (Cornell; Northeastern)
SODA 2026 (as stated on p. 1) · arXiv:2511.08556 (v1, 11 Nov 2025) · `pdf/baral2026universal.pdf`

**Tier: T2** — accepted at SODA 2026 by its own first page; the part used here is a definition and an informal corollary.
**Relevance: 2** — Q13, two heads: forward walk and time-reversed walk joined on the **overlap** of their laws, by averages of permutations.
**Read:** abstract, Definitions 6–12, Lemma 1 (statement), §7.2.

## Summary
Oblivious routing by a forward « spraying » process from the source and a time-reversed one from the destination, joined at an intermediate node. When the two laws are only close to uniform, the paths are matched on the minimum of the two and the result is normalised. §7.2 states the case of a static network, where both processes are h-step random walks.

## Key points
- [V] The backward distribution is formed « in a time-reversed process » (Def. 11).
- [P] **VLB with leakage (Def. 12).** Send min(D(c), E(c)) through each intermediate c, then normalise. [D] The two laws are close and need not be equal; the leftover is treated by scaling, not by a second round.
- [V] Static networks: the forward and backward distributions « are exactly the Markov chain that represents taking a random walk on a static network » (§7.2).
- [V] **Corollary 5 (informal)**: with a mixing time h, paths of length 2h.
- [V] The transition matrix of a phase is « an average of Λh permutation matrices » (§7.2): the EGF averaging operator on a finite space, moves given one way.

## Verified quotes
> "We also define the backwards routing distribution E formed by h-hop packet spraying in a" — §3, Def. 11

> "time-reversed process." — §3, Def. 11

> "In fact, the resulting forward and backwards routing distributions from applying the VLB with" — §7.2

> "Leakage framework to static networks are exactly the Markov chain that represents taking a random" — §7.2

> "oblivious routing" — §7.2, Cor. 5

> "which uses paths of length 2h and guarantees maximum congestion no" — §7.2, Cor. 5

> "average of Λh permutation matrices, each representing the permutation of connections for each" — §7.2

## Methods and evidence
- Finite networks; theory. The corollary is called informal by the authors.

## Limitations and caveats
- Routing between pairs of nodes; no densities, no measure space, no stationary policy.

## Contradictions and tensions
- Cites [[schapira2017oblivious]] and says that it concatenates the paths differently.

## Open questions
- A version of the leakage step iterated on the residual instead of normalised.

## Leads for next round
- term: VLB with leakage
- cited: Amir et al. 2022 (oblivious reconfigurable networks)
