# dolgopyat2019invariant — Invariant measure for random walks on ergodic environments on a strip

Dmitry Dolgopyat, Ilya Goldsheid
The Annals of Probability 47(4) (2019) 2494–2528 (volume/pages as cited in [[czudek2025simple]] ref. [8]) · doi:10.1214/18-aop1313 · `pdf/dolgopyat2019invariant.pdf` — **the archived PDF is the authors' preprint from https://www.math.umd.edu/~dolgop/InvarMesRWREShort.pdf (file INvarMesRWREshort.tex, dated September 19, 2018); the Ann. Probab. version was not compared.**

**Tier: T2** — peer-reviewed (Ann. Probab.), complete proofs. Its one-dimensional (m = 1) consequences agree with the independent results of [[conze2000marches]] (density formula; uniquely ergodic drift case) and with Alili 1999 / Kaloshin–Sinai 2000 as credited in Remark 6.7 (consensus). The general-strip results are not reproduced elsewhere in this KB, and the preprint, not the journal text, was read.
**Relevance: 3** — Q5: necessary and sufficient conditions for an absolutely continuous invariant measure of the environment chain for Γ = ℤ with bounded-range jumps (strip of width m), with explicit density formulas; answers Sinai's 1999 questions. Q7: ellipticity as the only positivity hypothesis. Q8: the invariant density equation is F2.
**Read:** full text (preprint, 33 pp.; Section 4's deterministic classification and Appendices A–B read for structure only)

## Summary
The paper studies the environment viewed from the particle for a random walk on the strip ℤ × {1,…,m} with jumps to neighbouring layers, in an ergodic stationary environment (Ω, P, T). The environment chain is a Markov chain on Ω × {1,…,m}. Its absolutely continuous invariant measures correspond to non-negative, integrable, stationary solutions of the invariant density equation (1.1)/(2.9). That equation is the fixed-point equation of the transfer operator.
The authors first classify all positive sub-exponentially growing ("tempered") solutions of the deterministic equation along one orbit. Key facts: a first integral c, at most 3 independent positive solutions, and a unique tempered one in the stationary setting.
They then derive the necessary and sufficient conditions:
- in the transient case (Lyapunov exponent λ⁺ < 0), an invariant density exists iff Σₙ E‖αₙ⋯α₀‖ < ∞, and it is then given by an explicit series (Thm 5.4);
- in the recurrent case (λ⁺ = 0), it exists iff a multiplicative homological equation has a non-negative integrable solution (Thm 5.5).

Applications answer Sinai's 1999 questions. For m = 1 the walk x ↦ Tx with probability p(x), x ↦ T⁻¹x with probability 1 − p(x) has an invariant density in the symmetric case iff the homological equation (6.4) is solvable. In the non-symmetric case it has one iff (6.5) holds, with density (6.6). For uniquely ergodic T and continuous weights the non-symmetric case **always** has a **continuous** density (§6.2.3). Jumps T^i x with |i| ≤ m reduce to a strip of width m.

## Key points
- [V] Kozlov's classical facts (§1.1): if the environment is stationary ergodic and the environment chain has an invariant measure absolutely continuous with respect to the environment measure, then (a) it is unique, (b) the two measures are mutually absolutely continuous, (c) the stationary environment chain is ergodic. Ref. [22] Kozlov 1985, with [5], [34]. This is F3 plus "a.c. ⇒ equivalent".
- [V] Sinai's open problems ([33], §6), quoted verbatim (§1.1). T is a measure-preserving automorphism and x jumps to Tx with probability p(x), to T⁻¹x with probability 1 − p(x): does this chain have an invariant measure equivalent to µ? Sinai expected "no" for Anosov transitive diffeomorphisms, and asked for an extension to jumps Tⁱx, |i| ≤ i₀. Per the authors, Kaloshin–Sinai [17], [18] answered the first question "to a large extent".
- [V] Remark 1.1(d): earlier constructions ([33] = Sinai 1999, [11]) built the invariant density from a solvable homological equation. Here the converse holds: without it the invariant density "simply does not exist". For a Diophantine quasi-periodic shift on a torus the equation can be solved for a smooth enough generating function (as in [1, 33, 11]) (§1.2).
- [V] Invariant density equation (1.1): ρ(ω) = ρ(Tω)Q(Tω) + ρ(ω)R(ω) + ρ(T⁻¹ω)P(T⁻¹ω), with P, Q, R non-negative m×m matrices and P + Q + R stochastic. Its derivation needs the stationarity of the environment (Remark 2.5). With m = 1, R = 0, ρ ≡ 1 this reads 1 = q∘T + p∘T⁻¹: **F2** (§1.2, Lemma 2.3).
- [V] Remark 2.4: Ω̄ is compact, so the environment chain has at least one invariant probability, but it may be singular with respect to P. In the transient case an absolutely continuous invariant measure exists iff the walk has positive speed (Thm 6.12) (§2.2).
- [V] Condition C: C1, T ergodic; C2, ellipticity, i.e. ‖R^{k₀}‖ ≤ 1 − ε and ((I − R)⁻¹P)(i,j) ≥ ε, ((I − R)⁻¹Q)(i,j) ≥ ε (2.6) (§2.1). For m = 1: ε ≤ p ≤ 1 − ε (Cor. 6.5).
- [V] The deterministic equation (1.3) has the first integral c = πₙPₙ1 − πₙ₊₁Qₙ₊₁1 and at most 3 linearly independent positive solutions (§1.2, Lemma 4.6). For a stationary solution c is a.s. constant (Lemma 5.3). sign(c) = −sign(λ⁺) (Lemma 5.2(b)).
- [V] Theorem 5.4 (transient, λ⁺ < 0): the chain has an invariant density iff Σₙ E‖αₙαₙ₋₁⋯α₀‖ < ∞ (5.3). The density is unique and equals c(h̄₀ + h̄₁α₀ + h̄₂α₁α₀ + …) (5.4), with c⁻¹ the expectation of the same series against 1 (5.5) (§5.2).
- [V] Theorem 5.5 (recurrent, λ⁺ = 0): an invariant density exists iff λ̃(ω) = β̃(ω)/β̃(Tω) for a non-negative β̃ with E β̃ < ∞ (5.6). It is then ρ = Z⁻¹ β̃(Tω) l(ω) (5.8) (§5.2).
- [V] Corollary 6.5 (m = 1, symmetric/recurrent case, ε ≤ p ≤ 1 − ε, λ⁺ = 0): the invariant measure has a density w.r.t. µ iff there is β̃ ≥ 0 with q(Tx)/p(x) = β̃(x)/β̃(Tx) and ∫β̃ dµ < ∞ (6.4). Remark 6.6: this is equivalent to Sinai's homological equation [33, eq. (2)] p/(1 − p) = h/(h∘T⁻¹) (§6.2.1).
- [V] §6.2.2 (m = 1, non-symmetric, ∫ln(p/(1 − p)) dµ > 0): an invariant density exists iff ∫ p⁻¹ Σₙ Πₖ₌₁ⁿ (1 − p(Tᵏx))/p(Tᵏx) dµ < ∞ (6.5), and then ρ(x) = c p(x)⁻¹ Σₙ Πₖ₌₁ⁿ (1 − p(Tᵏx))/p(Tᵏx) (6.6). Remark 6.7 credits the "if" direction to Alili [1, Thm 3.1] and, independently, Kaloshin–Sinai [17]. If (6.5) diverges there is no a.c. invariant measure. [P] The displayed formulas (6.5)/(6.6) are garbled in the extraction; their structure was read from the text and matches [[conze2000marches]] Thm 3.1.
- [V] §6.2.3: if M is a compact metric space, T is uniquely ergodic, the triple (P, Q, R) is continuous and elliptic, and the walk is transient (λ⁺ < 0), then the series (5.1) converges uniformly. So the environment chain **always** has an invariant density, and it is **continuous**. Irrational rotations of 𝕋^d as in Sinai [33] are a special case (§6.2.3).
- [V] Sinai's general question (jumps x → Tⁱx, |i| ≤ m, with probabilities p(x, i)) is answered by reduction to a walk on ℝ, hence on a strip of width m (§6.2).
- [V] Theorem 6.12: if the environment chain has an invariant density, the speed of the walk exists a.s. and equals the constant c of (5.5) (§6.4).

## Verified quotes
> "Environment viewed from the particle is a powerful method of analyzing random walks (RW) in random environment (RE)." — p. 1, Abstract

> "imsart-generic ver. 2014/10/16 file: INvarMesRWREshort.tex date: September 19, 2018" — p. 1, footer

> "(a) the absolutely continuous measure is unique;" — §1.1

> "(b) this invariant measure and the measure on the space of environments are absolutely continuous with respect to each other;" — §1.1

> "(c) the stationary MC on the set of environments whose initial distribution is the said invariant measure is ergodic" — §1.1

> "Let T be a measure preserving automorphism acting on a measure space (M, M, µ) and p < 1 be a positive µ-a.e. on M . Consider a Markov chain where a point x ∈ M jumps to T x with probability p(x) and to T −1 x with probability 1 − p(x). Problem: does this MC have an invariant measure equivalent to µ? We believe that in the case of T with strong mixing properties like Anosov transitive diffeomorphisms the answer is negative." — §1.1, quoting Sinai [33] §6

> "It would be interesting to extend the results of this paper to Markov chains where a point can jump from x to T i x, |i| ≤ i0 ." — §1.1, quoting Sinai [33] §6

> "The first of these questions was, to a large extent, answered by Kaloshin and Sinai in [17] and [18]." — §1.1

> "ρ(ω) = ρ(T ω)Q(T ω) + ρ(ω)R(ω) + ρ(T −1 ω)P (T −1 ω)," — §1.2, (1.1)

> "Equation (1.3) admits the first integral c = πn Pn 1 − πn+1 Qn+1 1." — §1.2

> "Equation (1.3) has at most 3 linearly independent positive solutions." — §1.2

> "(d) The results from [33] and [11], which use the solvability of the homological equation for constructing the invariant density, do now get an important final touch: in the absence of this condition the invariant density simply does not exist." — §1.2, Remark 1.1

> "this sequence is generated by a diophantine quasi-periodic shift on a torus then it can be verified for a smooth enough generating function" — §1.2, Remark 1.1(d)

> "In particular, we prove that if T is a uniquely ergodic transformation of a compact metric space then the invariant density always exists in the non-symmetry case." — §1.3

> "There is an ε > 0 and a positive integer number k0 < ∞ such that for any" — §2.1, Condition C2

> "has at least one invariant probability measure which, however, may be singular with respect to the measure P." — §2.2, Remark 2.4

> "Namely, we need the stationarity of the environment to derive (2.9) and (2.10)." — §2.2, Remark 2.5

> "(b) sign(c) = −sign(λ+ )." — §5.1, Lemma 5.2

> "Suppose that condition C is satisfied and that λ+ < 0 (so that ξ is transient to the right)." — §5.2, Thm 5.4

> "has the invariant density if and only if" — §5.2, Thm 5.4(i)

> "Suppose that λ+ = 0 (so that ξ is recurrent)." — §5.2, Thm 5.5

> "for P-a.a. ω and E(β̃) < ∞." — §5.2, Thm 5.5, (5.6)

> "This model is obtained from the above model on M̄ by setting m = 1." — §6.2

> "This walk transforms into a walk on R with jumps of length ≤ m in exactly the same way as above." — §6.2

> "Consider the Markov chain on M with p satisfying strong ellipticity condition: there is ε > 0 such that ε ≤ p ≤ 1 − ε. Suppose also that λ+ = 0. Then the invariant measure of the Markov chain on M has a density with respect to µ if and only if there exists a non-negative function" — §6.2.1, Cor. 6.5

> "This equation and (6.4) are equivalent in the sense that whenever one of them has a solution so does the other." — §6.2.1, Remark 6.6

> "By Theorem 5.4 the invariant density now exists if and only if" — §6.2.2

> "The fact that the finiteness of the expectation (6.5) implies the existence of the invariant density of the form (6.6) (the if direction of this statement) was first proved in [1, Theorem 3.1] and later (and independently) in [17]." — §6.2.2, Remark 6.7

> "In other words, if the expectation (6.5) is infinite then the walk on the space of environments does not have an absolutely continuous invariant measure." — §6.2.2, Remark 6.7

> "The random walks on a d-dimensional torus generated by irrational rotations (as in [33]) are a very particular case of the walks on compact metric spaces generated by uniquely ergodic automorphisms." — §6.2.3

> "This uniform convergence together with Remark 3.3 imply that also the series in (5.1) converges uniformly in x and hence ρ(x) is a continuous function of x and in particular is integrable." — §6.2.3

> "case the MC on ... generated by a uniquely ergodic automorphism T always has an invariant density. Moreover, this density is continuous." — §6.2.3

> "[33] Ya. G. Sinai: Simple random walks on tori. J. Statist. Phys. 94 (3/4) (1999) 695–708." — p. 33, references

> "[17] V. Kaloshin, Ya. Sinai: Nonsymmetric Random Walks along orbits of Ergodic Automorphisms. Publ. AMS Transl. Ser. 2, Vol. 198 (2000) 8 pp." — p. 32, references

## Methods and evidence
- Data / setting: an ergodic automorphism T of (Ω, P) and the environment ω ↦ (P(ω), Q(ω), R(ω)) with values in elliptic triples of m×m matrices. The walk lives on the strip ℤ × {1,…,m}, and the environment chain on Ω × {1,…,m}. The m = 1 case is the nearest-neighbour walk, i.e. EGF's two-map operator with Φ₁ = T, Φ₂ = T⁻¹. Finite-range jumps Tⁱ, |i| ≤ m, reduce to a strip.
- Method: deterministic analysis of the invariant density equation along one orbit, with transfer-matrix products (ζₙ, Aₙ, αₙ), Lyapunov exponents and the first integral c. Stationarity is then imposed, plus integrability. Recurrence/transience comes from Bolthausen–Goldsheid. **No Doeblin, Harris or total-variation argument**: like the brief's atomic kernels, everything is orbitwise.
- Baselines / evaluation: n/a (pure mathematics).
- Artifacts: none.

## Limitations and caveats
- Γ = ℤ only (one automorphism T; bounded-range jumps along its orbit). Several independent maps (Γ = ℤ^k or non-abelian) are outside the strip reduction, so EGF's SL₂(ℤ) and S² families are not covered.
- No L² gap, no rates of convergence. The results are existence/non-existence of an integrable density, plus the speed.
- In the recurrent (symmetric) case existence hinges on a homological equation. Solving it requires arithmetic (Diophantine) conditions and smoothness, which the paper does not treat; it cites [1, 33, 11]. In the transient case the integrability condition (5.3) is not explicit outside the uniquely ergodic case.
- The density's lower/upper bounds are not stated. In §6.2.3 continuity on a compact space gives boundedness above. A positive lower bound comes from ε Σ ≤ ρ in the proof of Thm 5.4 (reader's reading of the inequality before (5.3); not stated as a result).
- The paper does not cite [[conze2000marches]], which already had the m = 1 transient density formula with both directions, and the uniquely ergodic existence result (Thm 3.6 there).
- Abstract vs. theorems: the abstract's "necessary and sufficient conditions ... in both the transient and the recurrent regimes" matches Thms 5.4–5.5. No overclaim found.

## Relevance to the questions
- **(v) Q5 invariant measures.** For P_α with Φ₁ = T, Φ₂ = T⁻¹, or finite-range Φ = Tⁱ, all ellipses below are (|i| ≤ m) with T λ-preserving and ergodic:
  - an invariant probability always exists on a compact space, possibly singular (Rem. 2.4);
  - an absolutely continuous one exists iff (5.3) in the transient (drift) regime, or iff the multiplicative homological equation (5.6)/(6.4) has an integrable non-negative solution in the recurrent (centred) regime;
  - it is then unique, equivalent to λ, and ergodic (Kozlov, §1.1);
  - density formulas: (5.4), and for m = 1 the series (6.6): dλ̂/dλ = c p⁻¹ Σₙ Πₖ₌₁ⁿ (q/p)(Tᵏx); in the recurrent case ρ = β̃∘T/Z for m = 1 (l ≡ 1 by Rem. 3.2);
  - for uniquely ergodic T with continuous elliptic weights and a drift, the density exists and is continuous (§6.2.3).

  The hypotheses: ergodicity of T plus ellipticity. There is no contraction on average, no expansion, and no smoothness, except where the homological equation is solved.
- **(vi) Q6 gaps.** Nothing: no L² gap, spectral radius, norm or comparison statement.
- **(vii) Q7 ergodicity / mixing without a gap.**
  - Ellipticity (ε ≤ p ≤ 1 − ε, i.e. α bounded below) plus ergodicity of T is all that is assumed. It does **not** give an a.c. invariant measure in the centred case (Rem. 1.1(d)). Ergodicity of the stationary chain follows once the density exists (Kozlov (c)).
  - Continuity of the weights matters only in §6.2.3, with unique ergodicity.
  - A softmax head on a compact space is continuous and elliptic, so §6.2.3 applies whenever ∫log(α₁/α₂) dλ ≠ 0 and the single map T is uniquely ergodic (e.g. a minimal rotation). There λ̂ ~ λ with a continuous density.
  - The method is built for isometries (rotations) and for automorphisms.
- **(viii) Q8 / Lean.**
  - Definitions:
    - the environment chain as `ProbabilityTheory.Kernel` on Ω × Fin m;
    - the invariant density equation (2.9) as a fixed point of the transfer operator on `Lp`/`withDensity` densities.
  - Provable from Mathlib:
    - F2 in the form (1.1) with ρ ≡ 1 (`Measure.map`, `lintegral_map`, measure-preserving T);
    - Lemma 2.3 (density ⇔ (2.9) + normalisation) for m = 1 by the same computation;
    - the m = 1 algebra of Remark 3.2 / §6.2.2 (the density series solves (2.9)), given summability.
  - Carry as named cited Props:
    - Thm 5.4 / §6.2.2 for m = 1: T ergodic λ-preserving, ε ≤ p ≤ 1 − ε, ∫log(p/q) dλ > 0; conclusion: ∃ λ̂ ≪ λ P-invariant ⇔ (6.5), and then dλ̂/dλ = (6.6);
    - Cor. 6.5: λ⁺ = 0; conclusion: λ̂ ≪ λ ⇔ ∃ β̃ ≥ 0 integrable with q(Tx)/p(x) = β̃(x)/β̃(Tx);
    - §6.2.3: X compact metric, T uniquely ergodic homeomorphism, p continuous with ε ≤ p ≤ 1 − ε, λ⁺ < 0; conclusion: a continuous invariant density exists.
  - F-status:
    - **F2 confirmed** [V] ((1.1), derivation uses stationarity, Rem. 2.5);
    - **F3 confirmed** in the a.c. case [V] (Kozlov (a)–(c));
    - **F6 confirmed** in the recurrent case [V] (Rem. 1.1(d): ellipticity, i.e. a lower bound, does not give a density without the homological equation), and **sharpened** in the transient case (drift + unique ergodicity ⇒ continuous density);
    - F1, F4 and F5: silent.

## Contradictions and tensions
- [[conze2000marches]]: full agreement on the m = 1 case. Thm 3.1 there has the same density series, the same drift/coboundary dichotomy, both directions, and predates the papers DG credit in Remark 6.7. Thm 3.6(1) there is DG §6.2.3 without the continuity. DG do not cite it (priority tension only).
- [[czudek2025simple]] cites this paper ([8]) among the quasi-periodic works. Its non-uniqueness example lives in the recurrent (symmetric) regime, where DG's Cor. 6.5 already says an a.c. measure needs the homological equation. Consistent.
- [[conze2013ergodicity]]'s Open Question 3 (state-dependent weights) is answered here for Γ = ℤ and bounded jumps, not for the non-abelian Γ of interest there.
- [[kontoyiannis2011geometric]], [[roberts1997geometric]]: no overlap. DG's methods avoid TV/Harris entirely, consistent with the brief's warning about atomic kernels.
- Round-4 IFS notes [[barnsley1988invariant]], [[szarek2003invariant]], [[diaconis1999iterated]] need contraction on average for uniqueness. DG need none: ergodicity of T plus ellipticity, and existence of an a.c. measure decided by drift/integrability or a homological equation. Complementary. Agrees with [[bahsoun2005position]] on F2.

## Open questions
- Extensions beyond Γ = ℤ: is there an analogue of the strip classification for ℤ^k or non-amenable Γ? The paper says nothing. [[czudek2025simple]] works with ℤ acting on 𝕋^d, not with ℤ^k.
- Quantitative bounds on the density (m, M with mλ ≤ λ̂ ≤ Mλ) in the uniquely ergodic transient case would feed F5. They are implicit in the uniform convergence of (5.1) but not stated.

## Leads for next round
- term: "invariant density equation", "environment viewed from the particle", "tempered solution", "first integral", "random walk on a strip", "homological equation" + "quasi-periodic environment", "positive speed ⇔ invariant density".
- cited: [17] Kaloshin–Sinai, "Nonsymmetric random walks along orbits of ergodic automorphisms", AMS Transl. 198 (2000). [18] Kaloshin–Sinai, "Simple random walks along orbits of Anosov diffeomorphisms", Proc. Steklov 228 (2000) (answers Sinai's Anosov question). [33] Sinai 1999 (sinai1999simple, no open copy). [1] Alili 1999 (alili1999asymptotic, candidate). [7] Brémont 2009, finite-range RWRE on ℤ and the invariant measure equation. [11] Dolgopyat–Goldsheid 2018, CLT for recurrent walks on a strip in bounded potential (dolgopyat2018central, candidate). [22] Kozlov 1985 (kozlov1985method, candidate). [31] Sabot 2013, "Random Dirichlet environment viewed from the particle" (an a.c. invariant measure of the environment chain for walks on ℤ^d in high dimension: Γ = ℤ^d, i.e. several commuting moves). [29] Rassoul-Agha 2003 (mixing environments, ℤ^d).
- author: I. Goldsheid; D. Dolgopyat; J. Brémont; C. Sabot (environment seen from the particle in ℤ^d).
