# gouezel2013numerical — A numerical lower bound for the spectral radius of random walks on surface groups

Sébastien Gouëzel
Combinatorics, Probability and Computing 24 (2015) 838–856 (arXiv 2013) · doi:10.1017/s0963548314000819 · arXiv:1310.4265 (v2, 6 June 2014, read) · `pdf/gouezel2013numerical.pdf`

**Tier: T2** — peer-reviewed (CPC 2015). The method is fully proved: Theorem 1.4, plus its geometric reading in Theorem 2.1. It is reused as a baseline by [[pardo2018cone]] (its "Theorem 4.5 (Gouëzel)"), and its account of Nagnibeda's upper bound agrees with Pardo's Remark 4.4. Not T1: the printed numbers come from floating-point computations on matrices of up to 8,999,902 types, with no interval arithmetic or code released, and nobody has reproduced them.
**Relevance: 2** — Q3: the lower-bound side of ‖λ_Γ(μ)‖, an explicit test-function (Rayleigh) certificate, which is an UPPER bound on any gap. The paper also describes the complementary Nagnibeda/Gabber upper bound and its intrinsic limit. Q1: ρ = ‖Q‖ only because Q is symmetric. Q4: the Lean-friendly half of a two-sided certificate. No EGF family is treated.
**Read:** full text (arXiv v2, 18 pp., all sections).

## Summary
The paper bounds from below the spectral radius ρ of the simple random walk on a group with a finite symmetric generating set. ρ is also the norm of the convolution operator Q on ℓ²(Γ), so any test function u gives ρ ≥ ⟨Qu, u⟩/⟨u, u⟩. Maximising over functions supported in a ball converges, but balls grow exponentially. Instead the paper uses a "type system": a finite labelling of group elements with a successor-count matrix M (e.g. Cannon's cone types for hyperbolic groups). It takes test functions that decay exponentially with the word length and are constant on (sphere, type) classes. The optimal such function reduces to the top eigenvalue λ of a finite real symmetric nonnegative matrix M″ (Theorem 1.4). §2 shows that the bound equals the exact spectral radius ρ_Y of a quasi-transitive walk on ℤ × T. This mirrors Nagnibeda's upper bound, which equals the radius ρ_X of a walk on the tree of geodesics. Refined type systems (suffix types, essential types) give, for the genus-2 surface group, ρ ≥ 0.662772 against Nagnibeda's ρ ≤ 0.662816.

## Key points
- [V] Setting: Γ countable, S a finite symmetric generating set, simple random walk with ρ = lim P(X_2n = e)^{1/2n}; ρ = 1 iff Γ is amenable. Comparison with the free group gives ρ ≥ √(2|S| − 1)/|S| (radical lost in the extraction), with equality iff the Cayley graph is a tree [Kes59] (§1).
- [V] ρ is the spectral radius of the Markov operator Q on ℓ²(Γ), convolution by the uniform measure on S, "It is also the norm of this operator, since it is symmetric" (§1, citing Woess Cor. 10.2).
- [V] The lower-bound principle: "it is sufficient to exhibit one function u" with ‖Qu‖/‖u‖ large. In the proof, ρ ≥ ⟨Qu_α, u_α⟩/⟨u_α, u_α⟩ (§1; proof of Thm 1.4).
- [V] Naive method: maximise the Rayleigh quotient over u supported in a ball B_n. This gives lower bounds ρ_n → ρ and works in any finitely presented group with solvable word problem, but |B_n| grows exponentially and most of the mass of good test functions sits near infinity (§1).
- [V] Definition 1.2: (T, t, M) is a type system if, for all but finitely many x of type j, the number of successors of x of type i is M_ij. Definition 1.3: it is Perron–Frobenius if some power of M is positive (§1).
- [V] Theorem 1.4 hypotheses: (Γ, S) with S finite symmetric, Cayley graph without odd cycles, and a Perron–Frobenius type system. [P] Conclusion, read through the garbled display: ρ ≥ 2e^{−v/2}λ/|S|. Here e^v and A are the Perron eigenvalue and eigenvector of M̃_ij = M_ij/p_i (p_i = number of predecessors of type i), M′ = D^{−1/2}MD^{1/2} with D = diag(A), and λ = max_{|q|=1}⟨M′q, q⟩ (§1).
- [V] Remark 1.5: λ is the largest eigenvalue of the symmetric matrix M″ = (M′ + M′*)/2, "easy to compute using standard algorithms" (§1).
- [V] M″ is real, symmetric, nonnegative and Perron–Frobenius. The power-iteration quotients ‖M″ⁿv‖/‖M″ⁿ⁻¹v‖ are non-decreasing (Woess Cor. 10.2), so any iterate is a lower bound on λ (§3.2).
- [V] Theorem 2.1: the walk on Y = ℤ × T with transitions (2.1) has spectral radius ρ_Y = 2e^{−v/2}λ/|S|, "Hence, the result of Theorem 1.4 reads ρΓ ⩾ ρY" (§2). The proof uses Woess Prop. 8.20 / Thm 8.23: the convex function c ↦ ρ(e^c P⁺ + e^{−c}P⁻) has minimum ρ_Y.
- [V] Nagnibeda's upper bound comes from "a spectral lemma of Gabber" and a minimax formula. It equals the spectral radius ρ_X of a walk on the tree of geodesics, so ρ_Γ ≤ ρ_X with ρ_X algebraic [NW02]. It does not depend on the type system, so refined type systems "can not improve" it (§1 after Remark 1.5; §2).
- [P] The paper does not state Gabber's lemma or the potential format of the certificate. The format is written out, with proof, in [[pardo2018cone]] Lemma 4.1: a positive L with L(g, s)L(gs, s̄) = 1 and (1/|S|)Σ_s L(g, s) ≤ δ for every g gives ρ ≤ δ. [P] Reader's standard reformulation: for a symmetric nonnegative kernel Q, a positive φ with Qφ ≤ δφ pointwise gives ‖Q‖ ≤ δ (Schur test; take L(g, s) = φ(gs)/φ(g)).
- [V] Genus 2 baselines (§1): the free-group bound ρ ≥ 0.661437; Bartholdi ρ ≥ 0.662421 (his printed 0.662418, corrected by a multiprecision re-run); Nagnibeda ρ ≤ 0.662816; a "Non-rigorous" extrapolation ρ = 0.662812…
- [V] Genus 2, this paper (§3):
  - Cannon's 4 canonical types: ρ ≥ 0.662477, with e^v = 6.979835… and λ = 7.000902….
  - Suffix types, k = 5: 148 types, ρ ≥ 0.662694.
  - Weighted suffix types, k = 6: 109 types, ρ ≥ 0.662697.
  - Weighted suffix types, k = 25: 2,774,629 types, ρ ≥ 0.662757 (Prop. 3.3).
  - Essential types, weights (1, 2, 3, 4, 1, 2, 4), k = 25: 8,999,902 types, ρ ≥ 0.662772 (Theorem 1.1).
- [V] Headline: ρ_Nag − ρ_Bar ∼ 4·10⁻⁴ while ρ_Nag − ρ ∼ 4·10⁻⁵, the "order of magnitude" improvement of the abstract (§1).
- [V] Genus 3: ρ ≥ 0.5527735593 (7,307,293 types) against Bartholdi's 0.5527735401 and Nagnibeda's ρ ≤ 0.552792. Genus 4: ρ ≥ 0.48412292068 (4,120,495 types), which Bartholdi's 0.48412292074 already beats (Theorem 3.5 and after).
- [V] The author does not expect the bounds to converge to the true ρ as the truncation threshold grows; that would likely need full cone types, which are impractical (§3.3).
- [V] Rigour of the 0.662812 extrapolation: making it rigorous "seems completely out of reach" (footnote 2).
- [P] Rigour of the printed bounds: the paper does not say whether A, e^v and λ were computed in exact, interval or floating-point arithmetic. It reports only a 12 GB personal computer. Theorem 1.4 uses the exact Perron data (A, e^v) of M̃ through the asymptotics s_n(i) ∼ c′A_i e^{nv}. A certified version would have to control the error in A and v; a finitely supported u (the naive ball method) would avoid the issue (reader).

## Verified quotes
> "We propose an algorithm to get a bound from below for this spectral radius in Cayley graphs with finitely many cone types (including for instance hyperbolic groups)."

> "Moreover equality holds if and only if the Cayley graph of Γ is a tree [Kes59]."

> "Since there are 4 generators in Γ2 , the above trivial bound obtained by comparison to the free group gives ρ ⩾ 0.661437."

> "Theorem 1.1. In the surface group Γ2 , one has ρ ⩾ 0.662772."

> "giving ρ ⩾ ρBar = 0.662421."

> "Bartholdi claims that ρ ⩾ 0.662418, but implementing his algorithm in multiprecision one gets in fact the better bound ρ ⩾ 0.662421."

> "The best known upper bound for ρ in Γ2 is ρ ⩽ ρNag = 0.662816, due to Nagnibeda [Nag97]."

> "suggest that ρ = 0.662812 . . . , so the upper bound is still sharper than our lower bound"

> "indeed, ρNag − ρBar ∼ 4.10−4 while our estimate ρ from Theorem 1.1 satisfies ρNag − ρ ∼ 4.10−5 ."

> "ρ is also the spectral radius of the Markov operator Q on ℓ2 (Γ) corresponding to the random walk"

> "It is also the norm of this operator, since it is symmetric."

> "Nagnibeda gets the above upper bound by using a lemma of Gabber about norms of convolution operators on graphs and the precise geometry of Γ2 ."

> "To bound from below the norm of the convolution operator Q, it is sufficient to exhibit one function u (which ought to be close to an hypothetic eigenfunction for the element ρ of the spectrum of Q) for which kQuk / kuk is large."

> "take a very large ball Bn in the Cayley graph, and compute the function u supported in this ball such that kQuk / kuk is largest. This gives a lower bound ρn on ρ, and ρn converges to ρ when n tends to infinity."

> "On the other hand, it can be implemented in any finitely presented group for which the word problem is solvable"

> "To make this rigorous, one would need to know that an asymptotic expansion of qn exists, with explicit bounds on the ak and on the o(1/nK ) term. This seems completely out of reach."

> "We say that (T, t, M ) is a type system for (Γ, S) if, for all i and j in T , for all but finitely many x ∈ Γ with t(x) = j, one has"

> "A type system (T, t, M ) is Perron-Frobenius if the matrix M is PerronFrobenius, i.e., some power M n has only positive entries."

> "Let (Γ, S) be a countable group with a finite symmetric generating set, whose Cayley graph has no cycle of odd length. Let (T, t, M ) be a Perron-Frobenius type system for (Γ, S)."

> "Define λ = maxhM ′ q, qi."

> "We have ρ ⩾ hQuα , uα i/huα , uα i."

> "it also follows that λ is the maximal eigenvalue of M ′′ , i.e., its spectral radius. Hence, it is easy to compute using standard algorithms."

> "this upper bound, computed using a type system, has a purely geometric interpretation (it is the spectral radius of a random walk on the tree of geodesics of the group), which does not depend on the choice of the type system."

> "In particular, the refined type system we use to prove Theorem 1.1 can not improve the upper bound of Nagnibeda."

> "By applying a spectral lemma of Gabber, she gets an upper bound ρ (given by a minimax formula, complicated to estimate in general) for the spectral radius ρΓ of the simple random walk on (Γ, S)."

> "Hence, ρΓ ⩽ ρX , the interest of this formula being that ρX can be easily computed (it is algebraic as the tree X has finitely many cone types, see [NW02])."

> "Note however that this bound does not come from a direct argument using the projection πX : X → Γ, but rather from two separate computations in X and in Γ."

> "the random walk on Y has spectral radius ρY = 2e−v/2 λ/ |S|."

> "Hence, the result of Theorem 1.4 reads ρΓ ⩾ ρY , and ρY is easy to compute."

> "The dominating eigenvalue of this matrix is ev = 6.979835 . . . (this is also the growth of the group)"

> "with dominating eigenvalue λ = 7.000902 . . . ."

> "This is already slightly better than Bartholdi's estimate ρ ⩾ 0.662421, but much weaker than the estimate ρ ⩾ 0.662772 that we claimed in Theorem 1.1"

> "For instance, in Γ2 , for k = 5, the matrix size is 148, and we get ρ ⩾ 0.662694."

> "one gets a matrix with size 109 and an estimate ρ ⩾ 0.662697"

> "one obtains a type system where the matrix is of size 2, 774, 629, and the following estimate on the spectral radius."

> "Proposition 3.3. In Γ2 , one has ρ ⩾ 0.662757."

> "This matrix is real, symmetric, with nonnegative coefficients, and it is Perron-Frobenius (i.e., it has one single maximal eigenvalue)."

> "this sequence is non-decreasing, see for instance [Woe00, Corollary 10.2]). Hence, one can readily estimate λ from below, by starting from a fixed vector v and iterating M ′′ ."

> "In genus 2, taking the weights w = (1, 2, 3, 4, 1, 2, 4) and the threshold k = 25, we obtain a matrix of size 8, 999, 902. The corresponding bound on the spectral radius is ρ ⩾ 0.662772, proving Theorem 1.1."

> "Those bounds were obtained on a personal computer with a memory of 12GB"

> "but it is unlikely that those estimates converge to the true spectral radius when k tends to infinity"

> "we get a matrix of size 7, 307, 293 and the estimate ρ ⩾ 0.5527735593."

> "we get a matrix of size 4, 120, 495 and the estimate ρ ⩾ 0.48412292068."

> "in genus 3, he gets ρ ⩾ 0.5527735401, which is just slightly worse than our estimate"

> "In genus 4, he gets ρ ⩾ 0.48412292074, which is already better than our estimate"

> "In genus 3, the upper bound of Nagnibeda [Nag97] is ρ ⩽ 0.552792"

## Methods and evidence
- Data / setting: simple random walks on Cayley graphs without odd cycles that admit a finite Perron–Frobenius type system. The application is the surface groups Γ_g with the standard presentation, g = 2, 3, 4 (Cannon's canonical types, suffix types, essential types).
- Baselines: the free-group (Kesten) bound; Bartholdi's cactus-tree bound [Bar04], re-run by the author in multiprecision; Nagnibeda's upper bound [Nag97]; a non-rigorous extrapolation from exact cogrowth counts up to n = 24.
- Evaluation: a monotone sequence of lower bounds as the type system is refined. Matrix sizes and bounds are reported for every refinement. There are no error bars, and the arithmetic used is not stated.
- Artifacts: none. The canonical-type computation (a 4 × 4 matrix, ρ ≥ 0.662477) is printed in full and re-checkable. The others need the type enumeration (sparse matrices of up to 8,999,902 rows).

## Limitations and caveats
- Only simple random walks (uniform on a symmetric S) on Cayley graphs without odd cycles. A weighted symmetric measure is outside Theorem 1.4 as stated. That includes the pushforward ½δ_r + ¼δ_u + ¼δ_ū of EGF's four torus moves to PSL₂(ℤ) (see [[pardo2018cone]]). The proof's quadratic-form computation looks adaptable to weights (reader's guess, unverified).
- The printed bounds are numerical. Nothing says they were computed in interval or exact arithmetic, and Theorem 1.4 uses the exact Perron data of M̃. As printed they are not certified in the sense of [[kaluba2018certifying]] (see Key points).
- The author concedes that the bounds probably do not converge to ρ as the threshold grows (§3.3), and that in high genus Bartholdi's path counting does better (Theorem 3.5 and after).
- The upper-bound side (Nagnibeda) is described, not stated. The certificate format must be taken from [[pardo2018cone]] Lemma 4.1 or from [Nag97]/[Nag04].
- Abstract vs body: the abstract's "improves by an order of magnitude" matches the body's 4·10⁻⁴ → 4·10⁻⁵ distance to Nagnibeda's bound. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(i) Notion.** ρ is defined as the return-probability exponent lim P(X_2n = e)^{1/2n}. The paper identifies it with the spectral radius of Q on ℓ²(Γ) and, "since it is symmetric", with ‖Q‖ (Woess Cor. 10.2). The Rayleigh lower bound ρ ≥ ⟨Qu, u⟩/‖u‖² uses the symmetry. For a non-symmetric P, a test function bounds only the numerical radius, hence ‖P‖, from below, and never r(P) (reader). So for EGF's non-self-adjoint families (correction C-30) a lower bound of this kind says nothing about r(P|L²₀); it bounds ‖P‖ only. No implication between gap notions is proved.
- **(ii) Constants.**
  - Surface groups only: Γ₂ has 0.662772 ≤ ρ ≤ 0.662816, the upper end being Nagnibeda's ([V], both quoted). Γ₃ has ρ ≥ 0.5527735593 and ρ ≤ 0.552792. Γ₄ has ρ ≥ 0.48412292068.
  - None concerns an EGF family. The method's EGF-relevant instance is [[pardo2018cone]]'s 0.976336 < ρ(PSL₂(ℤ), {r, u}), obtained with Theorem 1.4 (Pardo's "Theorem 4.5 (Gouëzel)") and 303 suffix types.
  - All lower bounds here are upper bounds on the gap 1 − ρ, never lower bounds.
- **(iii) Computation.** Two sides, precisely:
  - **Lower bound on ‖λ_Γ(μ)‖ (this paper) = upper bound on the gap.** Certificate: an explicit u ∈ ℓ²(Γ) and the inequality ρ ≥ ⟨Qu, u⟩/⟨u, u⟩. With a type system this reduces to the top eigenvalue of a finite symmetric nonnegative matrix M″, bounded from below by monotone power iteration. The certificate is sound in exact arithmetic for any finitely supported u, or for the type-system u when the Perron data are exact. The printed numbers are floating point.
  - **Upper bound on ‖λ_Γ(μ)‖ (Nagnibeda) = lower bound on the gap.** Gabber's lemma with a cone-type potential gives ρ ≤ ρ_X, where ρ_X is the exact algebraic radius of a walk on the tree of geodesics. The format (from [[pardo2018cone]], not from this paper) is a positive edge weight L with L(g, s)L(gs, s⁻¹) = 1 and average ≤ δ, i.e. a Schur-test potential. Its intrinsic limit is ρ_X, independent of the type system.
  - **Sandwich.** ρ_Y ≤ ρ_Γ ≤ ρ_X. Both ends are spectral radii of walks on finite-type structures (ℤ × T, and a tree with finitely many cone types), computable from finite matrices. This is the paper's main conceptual point for a two-sided estimator.
  - For EGF on 𝕋² without translations, ‖P|L²₀‖ = ‖λ_Γ(μ)‖ ([[bekka2016spectral]] Ex. 9.4). So a lower bound of this kind transfers to the torus as an upper bound on EGF's gap. With translations, ‖P‖ can only be smaller (Prop. 19 in [[bekka2015spectral]]), so it does not transfer (reader).
- **(iv) Lean.**
  - **Provable from Mathlib, cheap.**
    - The Rayleigh lower bound: for f ≠ 0, ‖T‖ ≥ |⟨Tf, f⟩|/‖f‖² (inner-product-space basics). For self-adjoint T, sup spec T ≥ ⟨Tf, f⟩/‖f‖² (`Mathlib/Analysis/InnerProductSpace/Rayleigh.lean`).
    - For EGF, the certificate is a finite trigonometric polynomial f ∈ L²₀(𝕋^d) or a finite combination of spherical harmonics, with ⟨Pf, f⟩ computed exactly. With rational translations the phases are roots of unity. This certifies an upper bound on any gap notion, and is the lean-egf "upper side" target. Żuk's vector in [[kassabov2005kazhdan]] is the d ≥ 3 instance.
  - **Provable, moderate.** Monotonicity of power-iteration quotients for a symmetric nonnegative matrix (Cauchy–Schwarz). Exact rational iterates then give certified lower bounds on a top eigenvalue.
  - **Not a good Lean target.** Theorem 1.4 itself (infinite type-system asymptotics) and the 9-million-type enumeration. If ever needed, carry it as a named cited Prop `Gouezel15.thm_1_4`:
    - Hypotheses: Γ a group, S a finite symmetric generating set, the Cayley graph has no odd cycle, (T, t, M) a Perron–Frobenius type system.
    - Conclusion: ‖λ_Γ(unif_S)‖ ≥ 2e^{−v/2}λ_max(M″)/|S|.
  - EGF does not need it. Lower bounds on norms are sanity checks on the estimator, not part of C-30.

## Contradictions and tensions
- [[pardo2018cone]]: **confirmed.**
  - Pardo's "Theorem 4.5 (Gouëzel)" is Theorem 1.4 here. Pardo's hypothesis "without relators of odd length" and Gouëzel's "no cycle of odd length" coincide for Cayley graphs (reader).
  - Pardo's Remark 4.4 (Nagnibeda's bounds equal the radius on the tree of geodesics, so no type function improves them) is the statement made here after Remark 1.5, citing [Nag04].
  - Pardo's lower bounds were computed "numerically", like Gouëzel's. That note's "lower bounds uncertified" applies here too.
- [[bekka2016spectral]]: that note records that the survey cites Gouëzel's numerical lower bound as one route to ‖λ_Γ(μ)‖ for non-free Γ. **Precision:** this route gives only the lower side of ‖λ_Γ(μ)‖. It can never certify a gap. The gap side is Nagnibeda's Gabber-lemma certificate, as used in [[pardo2018cone]]. Not a contradiction, but the two sides must not be conflated in the Lean plan.
- [[kassabov2005kazhdan]] (Żuk's vector) and [[parzanchevski2017super]] (the covering lower bound W ≥ 1/(2√|S|)) use the same principle: an explicit vector bounds the norm from below and the gap from above. Consistent.
- [[shalom2000explicit]] / [[gamburd1999spectra]]: the Kesten free-group floor √(2|S| − 1)/|S| (normalised 2√(k − 1)/k), with equality iff the Cayley graph is a tree, is restated here (§1). Consistent.

## Open questions
- Can Theorem 1.4 be run in certified arithmetic (interval enclosures of A and e^v, then of λ_max(M″)), or is a finitely supported u, exactly computable, good enough for the sanity-check role EGF needs?
- Does Theorem 1.4 extend to weighted symmetric measures? EGF's ½δ_r + ¼δ_u + ¼δ_ū on PSL₂(ℤ) would then get a lower bound matching the upper bound 0.98248 of the [[pardo2018cone]] chain.
- How far is Nagnibeda's ρ_X from the true ρ for PSL₂(ℤ) with {r, u}? Pardo's interval has width 3·10⁻⁴; for Γ₂ the gap ρ_X − ρ is only about 4·10⁻⁶ (0.662816 vs 0.662812, the latter non-rigorous).

## Leads for next round
- cited: [Nag97] T. Nagnibeda, "An upper bound for the spectral radius of a random walk on surface groups", Zap. Nauchn. Sem. POMI 240 (1997) 154–165 (the Gabber-lemma certificate; English translation in J. Math. Sci. 96 (1999) per the [[pardo2018cone]] note); [Nag04] Nagnibeda, "Random walks, spectral radii, and Ramanujan graphs" (de Gruyter 2004), the tree-of-geodesics interpretation; [NW02] Nagnibeda–Woess, "Random walks on trees with finitely many cone types", J. Theoret. Probab. 15 (2002), where ρ_X is algebraic; [Bar04] Bartholdi, cactus trees; [Woe00] Woess, *Random walks on infinite graphs and groups*: Cor. 10.2 (ρ = ‖Q‖; monotone power iteration) and Prop. 8.20 / Thm 8.23 (quasi-transitive walks); [GL13] Gouëzel–Lalley, local limit p_n ∼ Cρ^{2n}/n^{3/2} on cocompact Fuchsian groups; [ERW12] Elder–Rechnitzer–Wong, cogrowth of Thompson's F (the finite-ball method).
- term: "cone types" (Cannon), "type system", "tree of geodesics", "cogrowth", "Gabber's lemma", "quasi-transitive random walk", "Collatz–Wielandt bound" (reader's term for the finite-dimensional Schur test), "Kesten's criterion".
- author: T. Nagnibeda; W. Woess; L. Bartholdi; S. Lalley; A. Pardo.
- formal: a Lean lemma "explicit test function ⇒ lower bound on ‖P‖ / upper bound on the gap" for trigonometric-polynomial test functions on 𝕋^d. Paired with the Schur-test upper bound (the [[pardo2018cone]] note), it gives a two-sided estimator interface.
