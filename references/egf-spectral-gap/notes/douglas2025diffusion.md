# douglas2025diffusion — Diffusion Models for Cayley Graphs

Michael R. Douglas, Kit Fraser-Taliente
arXiv 2025, header of Adv. Theor. Math. Phys. 2025 · arXiv:2503.05558 (v1, 7 Mar 2025) · `pdf/douglas2025diffusion.pdf`

**Tier: T3** — journal header, formulas elementary and checked; the experiments are not used here.
**Relevance: 3** — Q13: random walk on the graph of a group action as the forward process, its Bayes reversal as sampler; SL₂(ℤ_p) and SL₂(ℤ) with generators T, U are examples.
**Read:** §1–§3, §4 to eq. (4.2). §5 skimmed.

## Summary
Path finding in the graph of a group action is cast as a discrete diffusion model. The forward process is the uniform random walk from the goal set; the backward process is its reversal by Bayes, learned through a score p_{t−1}(y)/p_t(x).

## Key points
- [V] « We propose to unify the data generation process and the search process as the forwards and backwards random walks of a diffusion model » (§1.3).
- [P] Backward kernel q̃_{t−1|t}(y, x) = q(x|y) p_{t−1}(y)/p_t(x) (eqs. (3.2)–(3.3)): the one-head weights w_iV(Φ_i x)/PV(x) with V replaced by one term Pᵗf₁.
- [V] It is « a time-inhomogeneous Markov process » (§3): the time is kept.
- [V] The stationary law of the forward walk « is uniform over the graph », and reversal concentrates it on the goal.
- [V] Undirected graphs or inverses are required: « general directed graphs are not allowed » (footnote 7).
- [V] With the true score the goal is reached at time 0, if the start is within distance T.

## Verified quotes
> "We propose to unify the data generation process and the search process as the forwards and backwards random walks of a diffusion model." — §1.3

> "This defines a time-inhomogeneous Markov process with the transition" — §3

> "Such a process has a stationary distribution which is uniform over the graph." — §3

> "However general directed graphs are not allowed, as in this case the inverse for the forward diffusion does not take the form Eq. (3.2)." — §2, footnote 7

> "following the reverse diffusive process would guarantee reaching the goal state x0 at time 0" — §3

> "last move at which was applied to reach gt ." — §1.2, on Takano

## Methods and evidence
- Rubik's cube and SL₂(ℤ_p), beam search.

## Limitations and caveats
- Goal sets rather than laws; no gap, no bound on the length; finite graphs.
- Their restriction to undirected graphs is of modelling: the reversal of the inverse walk uses forward moves only [D].

## Contradictions and tensions
- Builds on [[takano2023self]].

## Open questions
- —

## Leads for next round
- term: reversed score
- cited: Lou, Meng, Ermon 2024 (score entropy)
