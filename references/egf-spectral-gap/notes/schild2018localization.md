# schild2018localization — Localization of Electrical Flows

Aaron Schild, Satish Rao, Nikhil Srivastava (UC Berkeley)
SODA 2018 (per OpenAlex: SIAM proceedings volume) · arXiv:1708.01632 (archived text: v1, 4 Aug 2017) · `pdf/schild2018localization.pdf`

**Tier: T2** — peer-reviewed proceedings, complete proofs; claims proportionate.
**Relevance: 3** — Q12 (a): mean length of an electrical flow = its ℓ¹ norm; how much longer than the shortest path it can be.
**Read:** §1 in full (main statements, the three examples, applications); proofs not checked.

## Summary
For any graph, the electrical flow between the endpoints of a random edge travels O(log² n) on average, because the spectral norm of |Π|, the entrywise absolute value of the transfer impedance matrix, is O(log² n).

## Key points
- [V] **The ℓ¹ norm of a unit circulation-free flow is the average distance traveled** (§1).
- [V] Electrical flows minimize ℓ², while distance is an ℓ¹ quantity (§1): the reason for a Cauchy–Schwarz step.
- [P] **Worst case is bad:** a graph with Δ(u, v) = (√m + 1)/2, the electrical flow being √m/2 times longer than the shortest path (Ex. 1.1; the root is lost in extraction, [P]).
- [V] On a constant-degree expander Δ(u, v) is uniformly bounded, up to O(log n), by ‖L⁺‖_{1→1} and the mixing time (Ex. 1.2).
- [V] Expansion is not necessary: the two-dimensional grid also has Δ = O(log n) (Ex. 1.3).

## Verified quotes
> "Recall that the ℓ1 norm of a unit circulation-free flow is the average distance traveled by the flow," — §1

> "whereas electrical flows minimize the ℓ2 norm (energy)" — §1

> "The first example shows that in general ∆(u, v) can be quite large for the worst-case edge in a graph." — §1.1

> "On the other hand, ∆(u, v) is uniformly bounded for every edge in an expander." — §1.1

> "We remark that bounds similar to (and somewhat more general than) the above were shown in the papers [LN09, KM11] using different techniques." — §1.1

> "Finally, we note that there are highly non-expanding graphs for which ∆(u, v) is also uniformly bounded, which means that expansion does not tell the whole story." — §1.1

> "this question asks when/whether electrical flows in a graph travel a greater distance than shortest paths, and by how much" — §1

## Methods and evidence
- Finite unweighted graphs; proofs in the text.

## Limitations and caveats
- Point-to-point demands between neighbours, not densities. No probabilistic sampling of a target law.

## Contradictions and tensions
- Confirms [[kelner2010electric]] and tempers it: expansion is sufficient, not necessary, for short electrical paths.

## Open questions
- A version for demands in L² on a general state space: not in the paper.

## Leads for next round
- cited: Lawler–Narayanan 2009 [LN09]
- term: transfer impedance matrix
- follow-up: gurelgurevich2026tight (arXiv:2605.24130, found this round, unread)
