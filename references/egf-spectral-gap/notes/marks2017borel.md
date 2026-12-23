# marks2017borel — Borel circle squaring

Andrew S. Marks, Spencer T. Unger
Annals of Mathematics 2017 · arXiv:1612.05833 (archived text: v2, 12 Jun 2017) · `pdf/marks2017borel.pdf`

**Tier: T1** — Annals of Mathematics; the flow method is reused and refined by later circle-squaring papers (`replicated`).
**Relevance: 2** — Q12 (b): bounded exact flows on the torus **without any spectral gap**, for special densities.
**Read:** §1–§4 (statements and Lemma 4.2), §6–§7 where the flow is applied; the rounding and the tiling were skimmed.

## Summary
Tarski's circle can be squared with Borel pieces. The key step is an explicit bounded real-valued Borel flow from 1_A to 1_B on the graph of a ℤ^d action on 𝕋^k by translations, whose convergence rests on Laczkovich's discrepancy estimate.

## Key points
- [P] **f-flow**: a real-valued flow with prescribed divergence f on a locally finite graph (§3).
- [V] **Lemma 4.2**: if the sums of f over dyadic cubes of the orbits are ≤ Φ(2ⁿ) with ΣΦ(2ⁿ)/2^{n(d−1)} < ∞, an explicit bounded f-flow exists.
- [V] **Lemma 2.1 (Laczkovich)**: for sets of small boundary and almost every translation vectors, with d large enough, the discrepancy is ≤ M N^{−1−ε}.
- [D] Hence on 𝕋^k, with translations only (no gap, amenable), some pairs of densities do have a bounded exact flow: **a gap is sufficient, not necessary, for a given pair**.

## Verified quotes
> "A key idea in our proof is to use flows in infinite graphs as an intermediate step towards constructing equidecompositions." — §1

> "in Section 4 we give an explicit and simple construction of a bounded “Borel flow” between A and B." — §1

> "Then for almost every u ∈ (Tk )d , there is an" — §2, Lemma 2.1

> "is finite. Then ψ is an f -flow bounded by c." — §4, Lemma 4.2

## Methods and evidence
- ℤ^d actions by translations on 𝕋^k; d > 2k/(k − Δ(∂A)).

## Limitations and caveats
- Indicators with small boundary; the number of translations must be large.

## Contradictions and tensions
- With [[adams2017joint]]: for one translation (d = 1) some bounded densities have no integrable flow.

## Open questions
- —

## Leads for next round
- term: f-flow; discrepancy
- cited: Laczkovich 1992
