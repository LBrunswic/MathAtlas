# shaul2025flow — Flow Matching with General Discrete Paths: A Kinetic-Optimal Perspective

Neta Shaul, Itai Gat, Marton Havasi, Daniel Severo, Anuroop Sriram, Peter Holderrieth, Brian Karrer, Yaron Lipman, Ricky T. Q. Chen
ICLR 2025 · arXiv:2412.03487 · `pdf/shaul2025flow.pdf`

**Tier: T2** — peer-reviewed (ICLR 2025), derivations in full in Appendix B, large experiments; the formula used here is a short convex-duality computation.
**Relevance: 3** — Q12 (a): **the same flux formula, conductance × (potential difference)⁺ with the potential solving a graph Laplacian equation, in a published generative model** (continuous time).
**Read:** §4–§4.1, Appendix B.1 (Prop. B.1); the experiments were not read.

## Summary
Discrete flow matching with arbitrary probability paths. For a path p_t the authors choose the velocity of least kinetic energy among those that generate it. For symmetric weights the optimal flux is a positive part of a gradient whose potential solves a discrete Poisson equation.

## Key points
- [V] Continuity equation ṗ_t + div j_t = 0, with the divergence "total outgoing flux minus the total incoming flux" (§4).
- [V] **(21)–(22):** f_t solves a linear equation "of Laplacian form", and j*(x, z) = ρ(x, z)[f_t(x) − f_t(z)]₊, unique (Prop. B.1). [D] With ρ = w_i along Φ_i and the sign reversed this is J_i = w_i(u − u∘Φ_i)⁺, as a time-t flux instead of a stationary one.
- [V] Velocity from flux: divide by p_t (§4, (16)). [D] EGF divides by the total outflow instead, since time is integrated out.
- [V] With τ_t = 1 it recovers the positive-part rate of [[campbell2024generative]].
- [P] No length or jump-count bound, no spectral gap; finite state space.

## Verified quotes
> "The linear equation in (21) is of Laplacian form, and many properties (including closed-form solutions) are known in many cases" — §4.1

> "where [s]+ = max {s, 0} is the ReLU operator." — §4.1

> "The divergence operator then measures the total outgoing flux minus the total incoming flux" — §4

> "Equation 21 is a linear system of equations with |T | equations and |T | variables, that has the form of a discrete Poisson equation" — §App. B.1

> "which upon converting to velocity via (16) recovers the velocity proposed in Campbell et al. (2024) for positive paths" — §4.1

> "Given a non-negative safe flux jt that satisfies the Continuity Equation, the velocity defined in equation 16 satisfies the Rate Conditions and generates the pt probability path." — §4, Prop. 4.1

## Methods and evidence
- Convex problem in (p_t, j_t); Laplacian solvers cited (Vishnoi 2012).

## Limitations and caveats
- Continuous time with a prescribed path p_t, and in practice a fully connected token space: no graph of moves, no stopping time.

## Contradictions and tensions
- Same formula as [[kolesov2026electric]], which cites discrete flow matching but not this paper.

## Open questions
- Relation between ∫ kinetic energy dt and the length of the time-integrated flow: not in the paper.

## Leads for next round
- term: kinetic-optimal flux; discrete Poisson equation
- cited: Peyré et al. 2019; Vishnoi 2012
