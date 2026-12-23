# sinclair1992improved — Improved Bounds for Mixing Rates of Markov Chains and Multicommodity Flow

Alistair Sinclair (University of Edinburgh)
Combinatorics, Probability & Computing 1 (1992) 351–370 · doi:10.1017/S0963548300000390 (archived text: the author's copy) · `pdf/sinclair1992improved.pdf`

**Tier: T1** — peer-reviewed, a standard reference of the mixing-time literature; Theorem 8 and its proof read in full.
**Relevance: 3** — Q13, two heads: a flow between all pairs of states carried by the walk itself, exact by conditioning, of length twice the mixing time.
**Read:** §1, §3 (Theorem 8, Lemma 7, remarks). The applications were not read.

## Summary
Mixing of a reversible chain is compared with the least congestion of a multicommodity flow. Theorem 8, the converse direction, builds the flow from the chain: x to y along the paths of length t = 2τ of the chain started at x, conditioned to end at y.

## Key points
- [V] **Theorem 8.** « We show how to construct a flow f » ; the choice of paths « is determined by the t-step evolution of the Markov chain itself, starting at x ».
- [P] f(p) = π(x)π(y)prob(p)/P^t(x,y) for p from x to y of length t = 2τ (eq. (11)). This is a bridge: exact end points by conditioning.
- [P] Lemma 7: P^t(x,y) ≥ π(y)/8 for t ≥ 2τ, by splitting at time τ and **reversing the second half**, π(y)P^τ(y,z) = π(z)P^τ(z,y).
- [D] So « τ steps from the source, τ reversed steps into the target » is implicit in Lemma 7, for reversible chains.
- [D] A bridge multiplies the two ends (an h-transform in time), while the two-head flow adds two separate legs.

## Verified quotes
> "t = 2 . For a given state x , the choice of paths used to carry" — §3, proof of Thm 8

> "is determined by the t -step evolution of the Markov chain itself, starting" — §3, proof of Thm 8

> "denote the probability that the Markov chain, starting in state x , makes" — §3, proof of Thm 8

> "traverses the oriented edge e within t steps." — §3, proof of Thm 8

> "which follows from reversibility." — §3, proof of Lemma 7

> "thus, under fairly general conditions, a Markov chain is rapidly mixing if and only" — p. 1, abstract

## Methods and evidence
- Finite reversible chains; proofs.

## Limitations and caveats
- Finite and reversible. The mixing time is from the worst state, so it is infinite for EGF.
- Ligatures and Greek letters are lost in the extraction (« flow » reads « ow »).

## Contradictions and tensions
- Same principle as [[schapira2017oblivious]].

## Open questions
- —

## Leads for next round
- cited: Leighton–Rao 1988; Fill (relative pointwise distance)
