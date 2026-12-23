# doring2019skorokhod — On Skorokhod Embeddings and Poisson Equations

Leif Döring, Lukas Gonon, David J. Prömel, Oleg Reichmann
Annals of Applied Probability 29(4) (2019) · arXiv:1703.05673 (v3, 31 Jul 2019) · `pdf/doring2019skorokhod.pdf`

**Tier: T2** — peer-reviewed, complete proofs for Lévy processes; the general Markov case is a sketch by the authors.
**Relevance: 2** — Q13 (b), exactness: finite-mean stopping of a **fixed** process between two densities is equivalent to a non-negative integrable solution of a Poisson equation.
**Read:** §1 (Theorem 1.1, Remarks 1.3–1.4, §1.2).

## Summary
Given a Markov process and densities h₀, h₁, a finite-mean stopping time carrying h₀ to h₁ exists when the Poisson equation A*H = h₁ − h₀ has a non-negative integrable solution H, and then E τ = ∫H. Proved for Lévy processes under smoothness.

## Key points
- [V] The abstract states necessary and sufficient conditions « in terms of the Poisson equation A*H = h₁ − h₀ » and « a fairly explicit construction of the stopping time ».
- [P] Theorem 1.1 (iii): E τ = ∫H.
- [V] Rost 1971 is cited for general Markov processes and randomised stopping times (after Remark 1.2).
- [D] In EGF terms H is the outflow density of a constant-weight policy, V = 0: U − P*U = φ, U ≥ 0. An L² gap does not give U bounded below, so this is the case that can fail; the second head is what removes the sign condition.

## Verified quotes
> "then we propose necessary and suﬃcient conditions for the existence of an embedding in terms of the Poisson equation" — p. 1, abstract

> "explicit construction of the stopping time using the solution of the Poisson equation." — p. 1, abstract

> "we study the question of deciding if a ﬁnite mean solution to the SEP can exist" — p. 1, abstract

> "The main finding of this article reveals a direct connection between the Skorokhod embedding problem and the existence and positivity/integrability of solutions to the Poisson equation" — §1, Remark 1.3

## Methods and evidence
- Lévy processes on ℝ.

## Limitations and caveats
- Fixed process, natural filtration; no spectral gap; the general Markov case is « believed ».

## Contradictions and tensions
- Agrees with [[lovasz1995exact]], [[beveridge2010exit]] and [[rost1971markoff]] on the role of the conservation equation.

## Open questions
- A recurrent, probability-preserving version with a gap.

## Leads for next round
- cited: Bertoin–Le Jan 1992; Falkner–Fitzsimmons 1991
- term: Skorokhod embedding for Markov processes
