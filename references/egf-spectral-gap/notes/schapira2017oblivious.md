# schapira2017oblivious — Oblivious Routing via Random Walks

Michael Schapira, Gal Shahaf (Hebrew University of Jerusalem)
arXiv 2017 · arXiv:1712.02076 (v1, 6 Dec 2017) · `pdf/schapira2017oblivious.pdf`

**Tier: T3** — preprint with complete proofs of the part used here (Lemmas 2.1–2.3, short and re-checked by the reader); no published version was looked up successfully.
**Relevance: 3** — Q13, two heads: **the two-leg routing with its transition operators written out, exact between two points, of 2k steps**, on finite connected undirected graphs (O(log n) on regular expanders only).
**Read:** §1, §2 (Algorithm 1, Lemmas 2.1–2.4), §5. §3–§4 (unsplittable flows) and the appendices skimmed.

## Summary
Traffic from i is spread by k steps of the random walk, then gathered at j by k operators that invert, one by one, the steps of a random walk started at j. The second phase is the time reversal of a walk from the target. The length is 2k, k = log(2/π_min)/log(1/λ̄): O(log n) on regular expanders, not on every graph. The routing is a unit flow from i to j.

## Key points
- [V] **The idea.** « disperse the traffic from the source uniformly across the network and then regather the traffic at the destination »; the second phase applies « stochastic operators … to "invert" each step of a random walk that starts at the destination » (§1).
- [V] **The two phases (§2).** The first applies k random walk operations; the second « is dominated by an "inverse" of a random walk that begins in j ».
- [P] **The operator (Algorithm 1, line 14).** M^(k+s) = row-norm[(e_j A^(k−s) ∗ A)ᵀ]: from x to y with probability proportional to A(y,x)·(e_jA^(k−s))(y). With m_t the law of the walk from j, this is A(y,x) m_(k−s)(y)/m_(k−s+1)(x), the time reversal of that walk.
- [D] **Same two legs as the two-head flow, not the same flow.** The operators of the second leg are applied to the law v^(k) actually reached (Algorithm 1, lines 15–16), not to m_k = e_jA^k. If v^(k) were m_k the edge counts would sum to A(y,x)Σ_t m_t(y), and the total to w_i(U(x) + V(Φ_i x)) for a symmetric walk. The two-head flow adds the reversed walk itself, so its two legs do not meet; here they do, which gives exactness. The published r_ij is a net (antisymmetric) flow.
- [P] **Exact for one target point (Lemmas 2.2–2.3).** The traffic at time k is at most 3 e_jA^k entrywise, so the final law is at most 3e_j, hence e_j. The flow r_ij is a unit flow from i to j.
- [D] The domination argument gives exactness for a point target only. For two laws on a finite graph, mix the r_ij over any coupling: exact, length at most 2k.
- [P] k = log_λ̄(π_min/2), λ̄ the second eigenvalue: k = O(log n) on regular expanders (Algorithm 1, line 8). [D] On a cycle this k is of order n² log n.
- [V] The O(log n) **stated** in the paper is an approximation ratio for the congestion, on expanders (after Theorem 1.4), not a length.
- [V] **Directed graphs are left open**: « Can our approach be extended to directed graphs? » (§5).
- [V] They trace random walks in routing to Broder et al. and the two-phase principle to Valiant.

## Verified quotes
> "Our algorithms rely on diffusing traffic via iterative applications of the random" — p. 1, abstract

> "algorithms first disperse the traffic from the source uniformly across the network and then regather" — §1

> "all flow eventually reach the destination. To accomplish this, a series of stochastic operators is" — §1

> "applied to “invert” each step of a random walk that starts at the destination." — §1

> "The first phase of this scheme, where 1 ≤ s ≤ k, is starting at vertex i and applying k random" — §2

> "“inverse” of a random walk that begins in j." — §2

> "First, it implies that rij is a unit-flow from i to j." — §2

> "are right stochastic, hence the sum of entries" — §2, proof of Lemma 2.3

> "Can our approach be extended to directed graphs?" — §5

> "scheme, previously applied to hypercubes, and other highly-structured graphs, to general graphs." — §1

> "We consider undirected" — §1

> "In terms of performance, our algorithm matches the state-of-the-art for expander graphs, yielding an O(log n) approximation." — §1

## Methods and evidence
- Finite undirected capacitated graphs; worst case over demands; the object is congestion. Theory only.

## Limitations and caveats
- The operators depend on the time s and on the pair (i, j): not one Markov policy. The merging into a stationary policy is not in the paper.
- The bound uses the entrywise closeness of e_iA^k and π, an L^∞ statement. On a non-atomic space it fails for atomic kernels.
- Undirected graphs, so every move has its inverse.

## Contradictions and tensions
- Agrees with [[sinclair1992improved]] and [[baral2026universal]]: same principle, three implementations of the join (domination, conditioning, overlap).
- [[kelner2010electric]] and [[schild2018localization]] reach O(log n) on expanders by the potential flow.

## Open questions
- A stationary (memoryless) version of the routing, and its hitting time.

## Leads for next round
- term: Valiant load balancing; dispersion and gathering
- cited: Broder, Frieze, Upfal 1999 (path selection on expanders by random walks); Valiant–Brebner 1981; Räcke 2008
