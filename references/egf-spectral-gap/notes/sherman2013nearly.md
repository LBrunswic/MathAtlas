# sherman2013nearly — Nearly Maximum Flows in Nearly Linear Time

Jonah Sherman (UC Berkeley)
FOCS 2013 (as indexed) · arXiv:1304.2077 (v1, 7 Apr 2013, a preliminary draft) · `pdf/sherman2013nearly.pdf`

**Tier: T2** — conference paper widely used since; only the reduction to residual demands is used here.
**Relevance: 2** — Q13, exactness of two heads: the iteration on the residual is a known device of flow algorithms.
**Read:** abstract, §1, §2 to the proof of Theorem 1.2.

## Summary
Approximate maximum flow in undirected graphs. An approximate routing of a demand leaves a residual demand, which is routed in turn; the residual decreases geometrically.

## Key points
- [V] « repeatedly invoke AlmostRoute on the remaining residual, until the congestion required to route it is extremely small » (§2).
- [P] b_i = b_{i−1} − Bf_{i−1}, output Σf_i; the last residual goes through a maximal spanning tree, which makes the finite flow exact.
- [P] §1.2 describes Spielman–Teng in the same way: residual flow routed recursively, potentials added.
- [P] The setting is approximate maximum flow on finite undirected capacitated graphs.
- [D] The two-head iteration is this scheme with « T steps from each side » as approximate router. On a measure space there is no spanning tree, and exactness comes from the convergence of the series in L².

## Verified quotes
> "repeatedly invoke AlmostRoute" — §2

> "on the remaining residual, until the congestion required to route it is extremely small compared to the congestion required to route b." — §2

> "flow that may have some residual excess and deficits, while taking steps to minimize a potential function" — p. 1, abstract

## Methods and evidence
- Finite undirected graphs; algorithmic.

## Limitations and caveats
- Congestion, not length; no Markov policy.

## Contradictions and tensions
- —

## Open questions
- —

## Leads for next round
- cited: Spielman–Teng 2004; Christiano et al.
