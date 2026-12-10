# lovasz1995exact — Exact Mixing in an Unknown Markov Chain

László Lovász, Peter Winkler
The Electronic Journal of Combinatorics 2 (1995), #R15 · doi:10.37236/1209 · `pdf/lovasz1995exact.pdf` (journal version, 12 pp.)

**Tier: T2** — peer-reviewed (EJC), complete short proofs, authors who founded the stopping-rule theory. The authors' own closing remark says Propp–Wilson's coupling-from-the-past later gave a faster rule.
**Relevance: 1** — **This is not the Lovász–Winkler paper the guiding lead needs.** It does not contain the conservation equation, exit frequencies, halting states, the access-time formula or the filling rule; those are in Lovász–Winkler, "Efficient stopping rules for Markov chains" (STOC '95), their Surveys-in-Combinatorics paper (both cited by [[beveridge2010exit]], refs [10]–[11]) and Aldous–Lovász–Winkler (this paper's ref. [5]), none of which is in the KB. It bears on Q9 only marginally: stopping rules reach π exactly, T_mix is defined via optimal stopping rules, a cover-time lower bound for chain-oblivious rules (V5, a different regime), and Lemma 3's Cesàro minorization (finite-state only).
**Read:** full text (12 pp.).

## Summary
The paper gives a stopping rule that, observing only the trajectory of an unknown irreducible n-state chain, stops it at a state distributed exactly according to π. The rule rests on the Markov chain tree theorem: π_j is proportional to the total weight of j-rooted in-trees (Lemma 1). It builds a random "first exit" assignment and stops at its root j when the assignment is a tree. To make trees likely, it replaces M by the Cesàro average N = (1/t)Σ_{k≤t} Mᵏ. N is entrywise close to π once t ≫ nh (Lemma 3), and for an i.i.d. process the probability that a random assignment is a tree is exactly 1/n (Lemma 2). Doubling t up to the unknown maximal hitting time h gives expected time < 6n²h² = O(h⁴) (Thm 1). Any rule that is exact for every n-state chain must visit all states, so the cover time is a lower bound (Prop. 1). The rule can be derandomised using the chain's own randomness (von Neumann's trick) unless the chain is deterministic.

## Key points
- [V] Main result: a simple stopping rule stops an unknown irreducible n-state chain at a state whose law is exactly π; its expected time is polynomial in the maximal mean hitting time h = max_{i,j} E_i T_j (abstract; Thm 1).
- [V] Theorem 1: stopping rule Θ uses an expected number of steps polynomial in h and stops at j with probability exactly π_j. The remark after it gives O(n²h²) = O(h⁴); the proof gives < 6n²h². [D] n²h² ⩽ h⁴ up to constants because h ⩾ n − 1: 1/π_min ⩾ n and E_j T_j⁺ = 1/π_j ⩽ 1 + h (§4).
- [V] With the mixing-time results of [5], the bound improves to O(hT_mix n log n) = O(h³ log n) (§4, Remark).
- [V] T_mix is defined via stopping rules: [5] (Aldous–Lovász–Winkler) constructs rules reaching any target distribution in both the minimum expected and the minimum maximum number of steps, with "formulas and bounds" for the number of steps T_mix of an optimal rule from the worst state (§1).
- [V] Proposition 1 (lower bound for chain-oblivious rules): a rule that decides from the pattern of visited states and is exact for every n-state chain never stops before visiting all states; so the cover time lower-bounds its expected time. The same holds if one only asks that the stopping probability at each state be at most a constant times its stationary probability (§2).
- [V] Mixing in an unknown chain cannot be achieved in time less than h (§1).
- [V] Lemma 1 (Markov chain tree theorem): π_j = w(Υ_j)/Σ_i w(Υ_i), where w(Υ_j) is the total weight of j-rooted trees; attributed to Freidlin–Wentzell [15] and Tutte's matrix-tree theorem (§3).
- [V] Lemma 2: for i.i.d. X₁, …, X_n and a uniformly random root j, Pr(A_j ∈ Υ_j) = 1/n, independent of the law of the X_i (§3).
- [P] Lemma 3: if Z is uniform on {1, …, t}, then Pr(v_Z = j) ⩾ (1 − h/t)π_j for every start and every j. This is a Cesàro-averaged **pointwise minorization** of N = (1/t)Σ_{k≤t} Mᵏ by π, with deficit h/t (formula garbled; statement sentence quoted) (§4).
- [V] Why Cesàro and not Mᵗ: Mᵗ suffices for reversible chains, but in general the "mixing time" may be exponentially larger than both n and h. Example: a near-deterministic cycle with h ≈ n stays near-deterministic for t < 2ⁿ (§4).
- [V] The naive tree rule can take time exponential in n even without small transition probabilities (simple walk on the n-cycle: more than 2ⁿ steps versus n²/4 hitting time) (§3).
- [V] Derandomisation uses von Neumann's trick on the chain's own transitions; it is impossible if the chain has no random transitions: "we cannot reach a random state in a deterministic process without outside randomization" (§5).
- [V] Closing remark: Propp–Wilson's coupling from the past gives an exact rule in expected time a constant times the expected cover time, "thus best possible" (§5, Remark).

## Verified quotes
> "We give a simple stopping rule which will stop an unknown, irreducible n-state Markov chain at a state whose probability distribution is exactly the stationary distribution of the chain." — p. 1, abstract

> "The expected stopping time of the rule is bounded by a polynomial in the maximum mean hitting time of the chain." — p. 1, abstract

> "in [5] a construction is given for intelligent stopping rules that achieve any target distribution in both the minimum expected ... number of steps and the minimum maximum number of steps." — §1

> "Several formulas and bounds are given for the number of steps Tmix required by an optimal stopping rule (starting from the worst state)." — §1

> "The expected stopping time of the randomized rule is bounded by a polynomial (namely, 6h4 ) in the maximum hitting time of the chain." — §1

> "which is typically polylogarithmic in h." — §1

> "we will show that mixing in an unknown Markov chain cannot be achieved in time less than h." — §1

> "In fact, we show that the cover time is a lower bound on the expected number of steps." — §2

> "Then it never stops without visiting all nodes." — §2, Prop. 1

> "The same argument holds if we assume only that the probability of stopping at any state is at most some constant times its stationary probability." — §2

> "Lemma 1 already provides a stopping rule, described below, that attains the stationary distribution." — §3

> "Unfortunately it may be the case that Pr(Aj is a tree) is exponentially small in n, even when the Markov chain has no small positive transition probabilities." — §3

> "Then Pr(Aj ∈ Υj ) = 1/n." — §3, Lemma 2

> "An obvious candidate for N is M t, for t some polynomial in n and the maximum hitting time h, and in fact this choice will suffice for reversible Markov chains. In general, however, “mixing time” may be exponentially larger than both n and h." — §4

> "Instead we take N to be an average of the matrices M k for k between 1 and some sufficiently large bound t." — §4

> "Let Z be chosen uniformly from {1, . . . , t}. Then for every state j," — §4, Lemma 3

> "Theorem 1 Stopping Rule Θ runs in expected number of steps polynomial in h, and stops at state j with probability exactly πj ." — §4

> "Remark. The proof below gives that the expected number of steps is O(n2 h2 ) = O(h4 )." — §4

> "Using the bounds mentioned after Lemma 3 we get the tighter bound O(hTmix n log n) = O(h2 n log n) = O(h3 log n) by the same argument." — §4

> "we have that the expected total number of steps is less than" — §4, proof of Thm 1

> "(3nht0 /2) < 6n2 h2 ." — §4, proof of Thm 1

> "our stopping rule takes more than 2n steps on average while the maximum expected time to hit a given state is only n2 /4." — §3

> "h is only about n but the state of the chain t steps after being at state j is j + t (mod n) with high probability for fixed t < 2n ." — §4

> "(Otherwise there is no hope, as we cannot reach a random state in a deterministic process without outside randomization.)" — §5

> "Their stopping rule runs in expected time bounded by a constant times the expected cover time (thus best possible)" — §5, Remark

## Methods and evidence
- Data / setting: irreducible finite chains with unknown transition matrix and unknown initial law; rules see only the state sequence (and coin flips).
- Baselines: Aldous's ε-approximate rule for unknown chains [3]; Asmussen–Glynn–Thorisson's exact algorithm [7] (complex, apparently super-polynomial); Aldous–Lovász–Winkler [5] (optimal rules for known chains, T_mix).
- Evaluation: proofs only; worked examples (n-cycle; near-deterministic cycle; two-state chain).
- Artifacts: none.

## Limitations and caveats
- **Wrong target for the guiding lead.** The access-time / exit-frequency / filling-rule theory is in [5] (Aldous–Lovász–Winkler, "Fast mixing in a Markov chain", then in preparation) and in Lovász–Winkler STOC '95 and Surveys in Combinatorics 1995, none of which is this paper. This paper uses optimal rules only through T_mix in a remark.
- The polynomial bound is in h, the **maximal hitting time between states**. It is infinite for EGF (atomic kernels on a non-atomic space never hit a given point), so none of the quantitative statements transfer. Lemma 3's minorization needs finite hitting times, so it is a finite-state Doeblin-type statement unavailable to EGF.
- The "unknown chain" regime (rule ignorant of M) is not EGF's: the EGF sampler knows f_out and f_term. Proposition 1's cover-time lower bound is a lower bound for **oblivious** rules, not for optimal rules with known M, so it does not bear on V5 for EGF.
- Abstract versus body: the abstract claims expected time polynomial in h, and Thm 1 proves < 6n²h² = O(h⁴). The abstract's "can be made deterministic unless the chain itself has no random transitions" is accurate, but §5 adds that the deterministic rule may lose polynomiality in h (it is polynomial in h and r). The abstract does not claim polynomiality for it. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(ix) Q9 trajectory length.**
  - Exact stationarity by stopping rules (not by fixed-time running) is possible on every finite irreducible chain, in time polynomial in h.
  - Cesàro averaging rather than powers: N = (1/t)Σ Mᵏ satisfies N ⩾ (1 − h/t)π entrywise ([P], Lemma 3), with the warning that Mᵗ itself can need exponential time for non-reversible chains ([V], §4). This parallels the KB's finding that a one-sided gap gives Cesàro rather than power convergence ([[chatterjee2025spectral]], [[dyer2006markov]]). It needs finiteness (hitting times) and does not survive for atomic kernels on a non-atomic space.
  - No Green-operator, exit-frequency or norm bounds, no L² or L^∞ statement.
  - **V5**: the lower bounds here (cover time, h) are for rules that do not know the chain. For EGF the relevant lower bound is the exact access time of [[beveridge2010exit]]/[[choi2018hitting]].
- **(x) Q10 sample complexity.** Nothing. (Aldous's [3] ε-approximate rule for unknown chains, "polynomial in 1/ε and linear in h", is cited only.)
- **(xi) Q11 / Lean.**
  - Lemma 2 (1/n tree probability; a multinomial identity) and Lemma 1 (Markov chain tree theorem) are finite combinatorics provable from Mathlib (`Finset`, `Matrix`, `SimpleGraph` trees). Not useful for EGF.
  - V1–V5 silent, except the derandomisation remark: EGF's chain has random transitions (the choice of map), so randomised stopping is available. EGF's sampler indeed randomises its stop (probability f_term/(f_term + f_out)).

## Contradictions and tensions
- [[levin2008markov]] — its Ch. 24 (mixing and hitting parameters through stationary stopping times, halting states) and Thm 6.19 (Cesàro mixing bounded by the mean of a stationary time, no reversibility) contain the stopping-rule theory this paper alludes to through T_mix, and the same Cesàro-versus-power point as Lemma 3 and §4 here.
- [[beveridge2010exit]] — same research programme. That paper (and its refs [10]–[13]) holds the stopping-rule theory this paper only alludes to through T_mix. No disagreement.
- [[choi2018hitting]] — Choi's "mixing time" H(µ, π) is the T_mix-type quantity of [5]/[12]; consistent.
- [[chatterjee2025spectral]], [[dyer2006markov]] — consistent. The warning that Mᵗ may need time exponential in n and h for non-reversible chains while Cesàro averages work in time ~ nh matches the KB's Cesàro-versus-power distinction for one-sided gaps.
- [[rost1971markoff]] — no link drawn by the authors. Both are "fill the target" constructions, but this one is combinatorial (trees), not potential-theoretic.

## Open questions
- None for EGF beyond locating the right Lovász–Winkler papers (Leads).

## Leads for next round
- term: Markov chain tree theorem; exact sampling; coupling from the past; stopping rule for an unknown chain; cover time; Cesàro mixing.
- cited: [5] Aldous, Lovász & Winkler, "Fast mixing in a Markov chain" (in preparation 1995; probably the paper published as "Mixing times for uniformly ergodic Markov chains", SPA 71 (1997) 165–185, [[beveridge2010exit]] ref. [2]: same authors, the reader's identification, unverified) — **optimal stopping rules for any target, T_mix, and uniformly ergodic general-state chains**; [7] Asmussen, Glynn & Thorisson 1992, ACM TOMACS 2, 130–157 (stationarity detection); [3] Aldous 1993 preprint (ε-approximate stationarity for unknown chains); [15] Freidlin & Wentzell 1970 (random-tree lemma); Propp & Wilson, "How to get an exact sample from a generic Markov chain" (coupling from the past, per the closing Remark).
- not cited here but needed: Lovász & Winkler, "Efficient stopping rules for Markov chains", STOC '95, 76–82; Lovász & Winkler, "Mixing of random walks and other diffusions on a graph", Surveys in Combinatorics 1995.
- author: L. Lovász; P. Winkler; D. Aldous; J. Propp; D. Wilson.
