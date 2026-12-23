# maksimov2026your — Your GFlowNet Secretly Learns an Optimal Transport Plan

Ian Maksimov, Nikita Morozov, Denis Belomestny, Sergey Samsonov
ICML 2026 SPIGM workshop (arXiv comment) · arXiv:2606.06272 (archived text: v1, 4 Jun 2026) · `pdf/maksimov2026your.pdf`

**Tier: T3** — workshop paper, complete proofs of a short linear-programming statement; the same group as morozov2025revisiting.
**Relevance: 3** — Q12 (c): **the least expected length over all policies is a Kantorovich cost with graph distance.** Settles the open question of the round-5 note on morozov2025revisiting.
**Read:** §1–§3.2, §5, statements of Appendix A; experiments skimmed.

## Summary
With the source law fixed, the minimum-flow non-acyclic GFlowNet is a linear program in the edge flows, equal to the Kantorovich problem with shortest-path cost and to Beckmann's problem on the graph. The optimal policy samples an optimal coupling.

## Key points
- [V] **Thm 3.2**: GFlow⋆ = OT⋆, and the optimal flow induces an optimal coupling. The value omits the constant 1: E[n_τ] = 1 + Σ F(s → s′) [P].
- [V] **Beckmann is named**: the problem is "equivalent to the discrete graph-based formulation of the Beckmann problem (Beckmann, 1952; Essid & Solomon, 2018)".
- [P] E[n_τ] is the normalized total flow, after [[morozov2025revisiting]].
- [P] Dual and complementary slackness: optimal flow lives on edges where the potential drops by exactly 1 (Thm 3.3).
- [D] Item (7) of the exact-steering target, « the least outflow over ALL EGF policies is a transport distance along the moves », is this theorem on finite graphs, and [[lovasz2021flows]] Thm 4.12 is the measurable minimum-cost duality.
- [P] No upper bound in terms of a gap; Ergodic Generative Flows is cited, as imitation learning.

## Verified quotes
> "We show that fixing the initial flow distribution in a minimum-flow GFlowNet reduces its objective to a Kantorovich OT problem with graph-induced shortest path costs." — p. 1, abstract

> "which is also equivalent to the discrete graph-based formulation of the Beckmann problem (Beckmann, 1952; Essid & Solomon, 2018)." — §1

> "Under Assumption 3.1, the reduced primal problem (11) is equivalent to the OT Kantorovich problem (8) between L on U and R on X" — §3.2, Thm 3.2

> "where S is a finite state space" — §2.1

> "graph optimal transport with shortest-path ground costs has a classical min-cost-flow formulation (Essid & Solomon, 2018)" — §3

## Methods and evidence
- Finite graphs; hypergrids compared with exact OT solvers.

## Limitations and caveats
- Workshop paper; finite state space (Assumption 3.1).

## Contradictions and tensions
- Extends [[morozov2026learning]] from one source state to a source law.
- Agrees with [[lovasz2021flows]].

## Open questions
- The measurable version with a gap: open.

## Leads for next round
- cited: Essid & Solomon 2018, quadratically regularized OT on graphs (unread); Beckmann 1952
