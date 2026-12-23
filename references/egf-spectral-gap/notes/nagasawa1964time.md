# nagasawa1964time — Time Reversions of Markov Processes

Masao Nagasawa
Nagoya Mathematical Journal (1964), pp. 177–204 · doi:10.1017/S0027763000011405 · `pdf/nagasawa1964time.pdf`

**Tier: T1** — peer-reviewed, the source of the reversal theorem that carries its name; the OCR of the formulas is poor.
**Relevance: 2** — Q13, one head: when the reversal of a homogeneous chain is again homogeneous, and why a fixed horizon is not such a case.
**Read:** Introduction, §2 (definitions), statements of Theorems 3.5, 3.10, 3.11. Proofs not checked.

## Summary
The reversal of a Markov process from a suitable random time (last exit from a set, killing time) is a homogeneous Markov process, with the transition of the adjoint with respect to a Green measure of the initial law. In general the reversal from a constant time is not homogeneous.

## Key points
- [V] The reversal from a constant time « is, in general, temporally inhomogeneous » (Introduction).
- [V] From the last exit time (Hunt) and from a killing time (Ikeda, Nagasawa, Sato) the reversal is homogeneous.
- [V] Theorem 3.5: the reversed process from an « almost L-time » has the homogeneous Markov property.
- [P] Theorem 3.11: the reversed process is a superharmonic transform of the dual process.
- [D] **For the one head.** With a geometric horizon, V_q = Σ q^t Pᵗf₁, the time-reversed killed inverse walk is itself the Markov chain w_iV_q(Φ_i x)/PV_q(x) stopped with probability f₁/V_q: the « collapse » is then an identity of processes. With the sharp cut at T used in `SourceHead.lean` the reversal depends on the time and only the visit counts agree.

## Verified quotes
> "Recently Hunt [2] proved for Markov chains that if the time reversion is" — p. 177

> "performed from the last exit time from a subset, then the reversed process has temporally homogeneous Markov property." — p. 177

> "(where T is a positive constant) is, in general, temporally inhomogeneous." — p. 177

> "The purpose of this paper is to prove that the reversed processes from appropriate random times" — p. 177

## Methods and evidence
- General Markov processes on locally compact spaces.

## Limitations and caveats
- No generation, no gap, no length.

## Contradictions and tensions
- [[christensen2026beyond]] uses this reversal for generation, with an exponential lifetime.
- The finite form is [[beveridge2010exit]] (reverse chain) and [[levin2008markov]] §17.6 (h-transform).

## Open questions
- —

## Leads for next round
- cited: Hunt 1960 (Markoff chains and Martin boundaries)
- cited: Chung–Walsh 1969 (chung1969reverse, not opened: no accessible copy)
