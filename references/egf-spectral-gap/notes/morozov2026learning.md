# morozov2026learning — Learning Shortest Paths with Generative Flow Networks

Nikita Morozov, Ian Maksimov, Daniil Tiapkin, Sergey Samsonov
arXiv preprint · arXiv:2603.01786 · `pdf/morozov2026learning.pdf`

**Tier: T3** — `preprint_only`, code released, complete proofs; builds on a peer-reviewed theory (morozov2025revisiting).
**Relevance: 3** — Q12 (c): least E[n_τ] from one source state; minimizers are outside the class P_B > 0.
**Read:** §1–§3.2 (Lemmas 3.2–3.3, Thm 3.4), start of §3.3; experiments not read.

## Summary
A non-acyclic GFlowNet minimizes its expected trajectory length iff it moves only along shortest paths. The authors use this to solve pathfinding on Cayley graphs.

## Key points
- [V] **Thm 3.4**: minimal expected length iff zero probability on every trajectory that is not a shortest path from s₀ to its end.
- [P] **Lemma 3.2–3.3**: E[n_τ] ≥ Σ_x P_B(x|s_f) ℓ(x), attained.
- [V] **The minimizers violate P_B > 0**, so any fixed positive backward policy, the uniform one included, is not length-optimal when some edge is on no shortest path.
- [P] Weighted edges: the same with expected total weight (§3.2).

## Verified quotes
> "minimization of expected trajectory length is equivalent to assigning zero probability to all trajectories that are not shortest paths from s0 to a terminal state." — §3.1, Thm 3.4

> "The true minimizers are therefore excluded by the assumption PB (s | s′ ) > 0 in prior theory (Morozov et al., 2025)" — §1

> "where S is a finite state space" — §2.1

> "However, the structural implications of minimizing this quantity have not been fully analyzed in" — §1

## Methods and evidence
- Finite graphs; permutation puzzles and Rubik's cubes. Code: github.com/GreatDrake/gfn-pathfinding.

## Limitations and caveats
- Finite graphs, one initial state.

## Contradictions and tensions
- Refines [[morozov2025revisiting]] (P_B > 0 is restrictive for the minimum). Generalized by [[maksimov2026your]].

## Open questions
- —

## Leads for next round
- term: flow-regularized trajectory balance
