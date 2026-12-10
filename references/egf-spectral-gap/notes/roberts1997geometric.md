# roberts1997geometric — Geometric Ergodicity and Hybrid Markov Chains

Gareth O. Roberts, Jeffrey S. Rosenthal
Electronic Communications in Probability 2 (1997), no. 2, 13–25 (volume and pages as cited in [[kontoyiannis2011geometric]] ref. [19]) · doi:10.1214/ecp.v2-981 · `pdf/roberts1997geometric.pdf` — **the archived file is the authors' preprint** (probability.ca/jeff/ftpdir/hybrid.pdf, dated "August 1, 1996; revised, April 11, 1997"), not the ECP typeset version; the two were not compared.

**Tier: T1** — peer-reviewed (ECP), heavily cited (370), and Proposition 1 and Theorem 2 are standard results reused as building blocks (e.g. by kontoyiannis2011geometric, refs [19]); caveat: read the authors' revised preprint, not the journal text.
**Relevance: 2** — Q1: the cleanest account of which L²/TV equivalences need reversibility (self-adjointness), plus a norm-based "averaging inherits the gap" lemma. It contains no group actions and no constants for EGF families.
**Read:** full text (authors' preprint, 19 pp.)

## Summary
The paper reviews and connects notions of geometric ergodicity for φ-irreducible aperiodic chains on general state spaces. Proposition 1: total-variation geometric ergodicity, V-uniform ergodicity and "some power of P has V-norm < 1" are equivalent (the last restated as a spectral radius < 1 via Gelfand's formula). Theorem 2: for **reversible** P (self-adjoint on L²(π)), four L² notions coincide: L²-geometric ergodicity, an L² spectral gap stated as a one-step norm bound on mean-zero measures, TV convergence from L² initial laws, and TV convergence with constant ½‖µ − π‖₂. The proof shows that only one implication needs the spectral theorem. Proposition 1 implies Theorem 2; the converse is left open. Corollary 3 derives a functional CLT for reversible chains with a gap. Section 3 shows that random-scan "hybrid" samplers (averages of operators) inherit N-geometric ergodicity for π-contracting norms N, such as L²(π), and gives a counterexample when the components are only geometrically ergodic.

## Key points
- [V] Proposition 1 (φ-irreducible, aperiodic, countably generated): π-a.e. TV-geometric ergodicity ⇔ V-uniform ergodicity (V may be taken with π(V^j) < ∞) ⇔ ∃n ‖Pⁿ − Π‖_{L^∞_V} < 1 ⇔ ∃n ‖Pⁿ|L^∞_{V,0}‖ < 1 (§2).
- [V] Remark 1 to Prop. 1: by the spectral radius formula r(T) = inf‖Tⁿ‖^{1/n}, "some power has norm < 1" is the same as "spectral radius < 1". This needs no self-adjointness (§2).
- [V] Theorem 2 (P reversible, so self-adjoint on L²(π)): the following are equivalent: (i) L²(π)-geometric ergodicity with a per-µ constant C_µ; (ii) an L²(π) "spectral gap", i.e. ‖µP‖ ≤ ρ‖µ‖ for every mean-zero signed µ ∈ L²(π), a **one-step norm** bound; (iii) TV-geometric convergence from every L² initial law; (iv) (iii) with C_µ = ½‖µ − π‖_{L²(π)}. The same ρ works throughout, and all four are implied by Prop. 1 (§2).
- [V] Remark to Thm 2: by self-adjointness, (ii) ⇔ ‖P|π⊥‖ ≤ ρ ⇔ spectral radius ≤ ρ (Conway, Prop. VIII.1.11(e)) (§2).
- [V] Which steps use reversibility. (ii) ⇒ (i) and (iv) ⇒ (iii) are immediate. (i) ⇒ (iii) and (ii) ⇒ (iv) follow from Cauchy–Schwarz, ‖µ‖_var = ½‖µ‖_{L¹} ≤ ½‖µ‖_{L²}. Only (iii) ⇒ (ii) uses the spectral measure E(·) of the self-adjoint P (§2, proof of Thm 2). [P] "only" is the reader's audit of the proof.
- [P] Prop. 1 ⇒ Thm 2(iii) is proved by the triangle inequality and Cauchy–Schwarz with V ∈ L²(π). The argument never uses reversibility (§2, "Relation to Proposition 1"; reader's audit).
- [V] The converse (Thm 2 ⇒ Prop. 1) is open in general. The conditions coincide for most reversible chains met in practice, e.g. when point masses are in L²(π) or P(x,·) = (1 − a_x)δ_x + a_xν_x with ν_x ∈ L² (§2, Remarks).
- [P] Corollary 3: for reversible P with spectral radius ρ < 1 on L²₀, the asymptotic variance satisfies σ_g² ≤ (1+ρ)/(1−ρ)·π(g²), and the functional CLT holds. The formula is read from a garbled extraction; [V] that the FCLT used "applies only to a reversible Markov process with a spectral gap" (§2).
- [V] N-geometric ergodicity: πP = π and ‖P^m|M₀‖_N < 1 for some m. All L^p(π) norms are π-contracting (‖P‖_N ≤ 1 for every π-invariant P) (§3).
- [V] Proposition 5: DUGS N-geometrically ergodic with N π-contracting ⇒ RSGS N-geometrically ergodic. The converse is false: DUGS may be periodic when RSGS is geometrically ergodic (§3).
- [V] Theorem 6: if DUGS or RSGS is N-geometrically ergodic (N π-contracting) and Q_iⁿ → P_i in N-norm, the random-scan hybrid P_C = (1/k)ΣQ_i is N-geometrically ergodic. Mechanism: expanding (P_C)^{Nm} gives one word of N-norm ρ < 1, and every other word has norm ≤ 1. The resulting bound ‖(P_C)^{Nm}|M₀‖ ≤ k^{−Nm}(k^{Nm} − 1 + ρ) is [P] from a garbled display (§3).
- [V] Proposition 4 (counterexample): a hybrid of components each geometrically ergodic on its fibre, with a geometrically ergodic RSGS, can fail to be geometrically ergodic. The example is a random-walk Metropolis whose acceptance probability tends to 0 (§3).

## Verified quotes
> "(August 1, 1996; revised, April 11, 1997.)" — p.1

> "We then turn to L2 theory, and discuss (Theorem 2) a number of equivalences of geometric ergodicity of reversible Markov chains, on L1 and L2 ." — §1

> "The essence of our analysis is the spectral theorem (e.g. Rudin, 1991; Reed and Simon, 1972; Conway, 1985) for bounded self-adjoint operators on a Hilbert space." — §1

> "We further show that the conditions of Proposition 1 imply the conditions of Theorem 2. We are unable to establish the converse in complete generality, however we do note that the two sets of conditions are equivalent for most chains which arise in practice." — §1

> "The following are equivalent, for a φirreducible, aperiodic Markov chain" — §2, Prop. 1

> "By the spectral radius formula (e.g. Rudin, 1991, Theorem 10.13), r(T ) = inf kT n k1/n , ... so that the displayed equations in (iii) and (iv) above can be restated as r(P − Π) < 1" — §2, Remarks to Prop. 1

> "Let P be a Markov operator on a state space X , reversible with respect ... to the probability measure π (so that P is self-adjoint on L2 (π)). Then the following are equivalent, and furthermore are all implied by any of the equivalent conditions of Proposition 1." — §2, Thm 2

> "(i) P is L2 (π)-geometrically ergodic, i.e. there is ρ < 1 such that for each probability measure µ ∈ L2 (π), there is Cµ < ∞ with" — §2, Thm 2

> "(ii) P has an L2 (π) spectral gap, i.e. there is ρ < 1 such that for each signed measure µ ∈ L2 (π) with µ(X ) = 0," — §2, Thm 2

> "(iv) P L2 (π) is geometrically ergodic, with Cµ = 12 kµ − πkL2 (π) , i.e. there is ρ < 1 such" — §2, Thm 2 (the "12" is ½)

> "We may use the same value of ρ in each of these four equivalent conditions." — §2

> "Also note that, by self-adjointness, in condition (ii) above it is equivalent to say that kP π⊥ kL2 (π) ≤ ρ < 1 or that the spectral radius satisfies r(P ) ≤ ρ < 1 (cf. Conway, 1985, Proposition VIII.1.11(e)); we make use of this below." — §2

> "These follow from the Cauchy-Schwarz inequality, ... since kµkvar = 12 kµkL1 (π) ≤ 12 kµkL2 (π) ." — §2, proof of Thm 2

> "Let E(·) be the spectral measure corresponding to P acting on L2 (π)" — §2, proof of (iii) ⇒ (ii)

> "For most reversible chains which arise, the conditions of Proposition 1 and Theorem 2 are actually equivalent." — §2, Remarks

> "However, we do not know if these conditions are equivalent in complete generality." — §2, Remarks

> "On the other hand, if the Markov operator P has spectral radius ρ < 1, as in condition (ii) of Theorem 2, then it is easily seen (cf. Geyer, 1992, Section 3.5) that for π(g 2 ) < ∞," — §2

> "We note that the Markov Functional Central Limit Theorem used above applies only to a reversible Markov process with a spectral gap." — §2, Remark after Cor. 3

> "It is well known (see e.g. Baxter and Rosenthal, 1995, Lemma 1) that we always have kP kLp (π) ≤ 1." — §2

> "Say P is N -geometrically ergodic if πP = π ... and there is a positive integer m with kP m M0 kN < 1." — §3

> "Thus, the Lp (π) norms are all π-contracting" — §3

> "If DUGS is N -geometrically ergodic, where N is π-contracting, then RSGS is also N -geometrically ergodic." — §3, Prop. 5

> "We note that, in general, the converse to this last result is false. For example, even if RSGS is geometrically ergodic, DUGS may be periodic." — §3

> "Then the random-scan hybrid sampler PC = k1 (Q1 + . . . + Qk ) is N -geometrically ergodic." — §3, Thm 6

> "and recalling that kQ∗ kN ≤ 1 where Q∗ is any product of Qi ’s" — §3, proof of Thm 6

> "In particular, this result shows that if a hybrid sampler is constructed out of chains which are L2 (π)-geometrically ergodic, and if RSGS is L2 (π)-geometrically ergodic, then the resulting hybrid sampler will also be L2 (π)-geometrically ergodic." — §3

> "Then it is still possible that the hybrid sampler PC = 12 (Q1 + Q2 ) fails to be geometrically ergodic on X ." — §3, Prop. 4

## Methods and evidence
- Data / setting: φ-irreducible aperiodic chains on countably generated general state spaces (Prop. 1); reversible Markov operators on L²(π) with no irreducibility assumed (Thm 2); hybrid MCMC samplers (§3).
- Baselines: Meyn & Tweedie 1993; Nummelin & Tweedie 1978; Jain & Jamison 1967; the spectral theorem (Rudin, Reed–Simon, Conway); Geyer 1992; Chan & Geyer 1994; Kipnis & Varadhan 1986.
- Evaluation: proofs only. One explicit counterexample (Prop. 4: Gaussian target with random-walk Metropolis components whose proposal variance grows like 1 + y²).
- Artifacts: none.

## Limitations and caveats
- Version: authors' revised preprint (April 1997), as instructed. The ECP version was not compared.
- Theorem 2 is **reversible-only**, and the authors state that the spectral theorem for self-adjoint operators is "the essence" of the analysis. Without reversibility, a one-step L² norm bound ((ii)) is strictly stronger than spectral radius < 1. A reader's example: X = [0,1]² with Lebesgue measure and P f(x,y) = ∫ f(y,z) dz. Then P preserves Lebesgue measure, ‖P|L²₀‖ = 1 (take f(x,y) = g(x)), and P² = 0 on L²₀. So the norm and spectral-radius notions can differ maximally.
- Prop. 1 assumes φ-irreducibility and TV convergence from point masses. As for [[kontoyiannis2011geometric]], this is vacuous for EGF families of finitely many deterministic maps: Pⁿ(x,·) is atomic and λ is non-atomic, so the TV distance is 1. Theorem 2 assumes no irreducibility and works with L² initial laws, so its non-reversible-safe half does apply to EGF.
- The hybrid-sampler mechanism (Thm 6) needs some word in the components with norm < 1 on M₀. For EGF, each component is the Koopman operator of a measure-preserving invertible map, an isometry of L²₀, so **every word has norm exactly 1** and Thm 6 gives nothing. It applies only if components are themselves averaging operators with a gap.
- The abstract says hybrid chains inherit geometric ergodicity "under certain conditions". Thm 6 delivers N-geometric ergodicity for π-contracting N (e.g. L²), and TV only under the extra condition of Remark 1. Since the abstract hedges, `claims_exceed_evidence = false`.

## Relevance to the questions
- **(i) Notion.** Notions used: TV-geometric ergodicity; V-uniform ergodicity; "∃n: ‖Pⁿ|L^∞_{V,0}‖ < 1" ⇔ r < 1 (Gelfand); L²(π)-geometric ergodicity (per-vector constant); the L²(π) "spectral gap" as the **one-step norm** ‖P|L²₀‖ ≤ ρ < 1; spectral radius on π⊥. Implications without reversibility: (ii) norm < 1 ⇒ (i) ⇒ (iii) TV from L² laws, (ii) ⇒ (iv), and Prop. 1 ⇒ (iii). Only with reversibility: (iii) ⇒ (ii), and norm = spectral radius. A reader's addition, not in the paper: for any bounded P, (i) with a uniform ρ ⇒ sup_n ρ⁻ⁿ‖Pⁿf‖ < ∞ for each f ⇒ (Banach–Steinhaus) sup_n ρ⁻ⁿ‖Pⁿ|L²₀‖ < ∞ ⇒ r(P|L²₀) ≤ ρ. So (i) ⇔ r(P|L²₀) < 1 for every chain, and reversibility is needed only to upgrade r < 1 to the one-step norm bound (ii) and to get (iii) ⇒ (ii). The paper does not touch one-sided Rayleigh bounds, numerical range, almost-invariant vectors or Kazhdan constants.
- **(ii) Constants.** No family-specific constants. Generic: TV prefactor ½‖µ − π‖₂ (Thm 2(iv)); asymptotic variance ≤ (1+ρ)/(1−ρ)·π(g²) (Cor. 3, [P]); hybrid loss ‖(P_C)^{Nm}|M₀‖ ≤ 1 − k^{−Nm}(1 − ρ) ([P], Thm 6 proof).
- **(iii) Computation.** None. Theorem 6 is a *certification pattern*: exhibit one word with norm ρ < 1 on M₀ and conclude a norm bound for the average with an explicit loss. That certifies an upper bound on ‖P^m|L²₀‖, hence a lower bound on the gap. As noted above, it is inert for pure Koopman families.
- **(iv) Lean.** *Provable from Mathlib:* (a) ∃n ‖Pⁿ|L²₀‖ < 1 ⇔ r(P|L²₀) < 1, via `spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius` (`Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean`) on the complexified operator; (b) the self-adjoint case ‖P|L²₀‖ = r via `ContinuousLinearMap.spectralRadius_eq_nnnorm` (`Mathlib/Analysis/InnerProductSpace/Rayleigh.lean`), which covers symmetric EGF families; (c) the reversibility-free TV bound ‖λ_n − λ‖_TV ≤ ½‖(P*)ⁿ(h − 1)‖₂ ≤ ½‖P*ⁿ|L²₀‖·‖h − 1‖₂, where h is the initial density and λ_n the law after n steps. In EGF, densities move by the transfer operator P* f = Σα_i f∘Φ_i⁻¹, and ‖P*ⁿ|L²₀‖ = ‖Pⁿ|L²₀‖. This needs L¹ ≤ L² on a probability space (Mathlib `eLpNorm` monotonicity in the exponent) and gives "the generated distribution converges in TV from any L² initial density" for any EGF family with ‖P^m|L²₀‖ < 1. (d) Theorem 6's averaging lemma, by the operator-norm triangle inequality. *Not worth carrying:* Prop. 1 (TV from points, inapplicable) and Thm 2's (iii) ⇒ (ii) (the self-adjoint case is already covered by (b)).

## Contradictions and tensions
- **Terminology.** RR's "L²(π) spectral gap" is a one-step norm bound. In [[kontoyiannis2011geometric]] and [[conze2013ergodicity]] the same phrase or "(SG)" means spectral radius < 1 on L²₀. In [[chatterjee2025spectral]] it means the singular value of I − P. They coincide only for self-adjoint P, and Chatterjee's equals 1 − λ₂ rather than the absolute gap even then.
- EGF-relevant instances where RR's norm condition (ii) fails but the spectral radius is < 1 (so (i) holds): the {S, T} family on T² in [[bekka2015spectral]] (reviewer's computation, ‖P‖ = 1) and the non-normal rotation family in [[parzanchevski2017super]] §5.1 (‖P‖ = 1, r = 1/√k). Consistent with RR's restriction of norm = spectral radius to self-adjoint P.
- **Cross-paper inference with [[kontoyiannis2011geometric]].** The geometrically ergodic chain without an L² gap (KM Thm 1.4) satisfies RR's Theorem 2(iii), via RR's reversibility-free argument from Prop. 1 with V ∈ L². It fails (ii) and, by the Banach–Steinhaus remark above, also (i). This confirms that RR's (iii) ⇒ (ii) needs reversibility. Neither paper states this; it is the reader's combination.
- [[montenegro2006mathematical]], [[paulin2012concentration]] (round 5) **source the reversibility-free TV bound** of this note's item (iv)(c): Mihail's identity and Montenegro–Tetali (2.11) give Var(kₙ) ≤ (1 − λ_{PP*})ⁿ Var(k₀) from any initial density, with 1 − λ_{PP*} = ‖P|L²₀‖² (their Remarks 2.17, 2.19), and Paulin's proof of (3.10) cites Fill 1991 Thm 2.7 for TV ≤ ½‖Pᵏ|L²₀‖^{⌊n/k⌋}‖dq/dπ − 1‖₂. Consistent with RR's Theorem 2 (ii) ⇒ (iii).

## Open questions
- For non-reversible P, is (iii) (TV from L² laws) ⇒ r(P|L²₀) < 1 true under extra structure, e.g. P normal (EGF translation families) or P = π(µ) with π unitary? The paper does not address this.
- A Theorem 6-type inheritance for Koopman averages that uses a *spectral* hypothesis on a word (r < 1), not a norm hypothesis. Isometric components rule out the norm route.

## Leads for next round
- term: L²(π)-geometric ergodicity; N-geometric ergodicity; π-contracting norm; random-scan hybrid sampler; hyper-small set; solidarity of geometric rates; "normal" Markov operators (CLT for normal chains).
- cited: Roberts & Tweedie 2001 (J. Appl. Probab. 38A; L² ⇔ L¹ geometric convergence for reversible chains; listed as [20] in [[kontoyiannis2011geometric]]); Baxter & Rosenthal 1995, Stat. Prob. Lett. 22:333–338 (L^p contraction, Lemma 1; Theorem 1(b) norm ⇒ TV); Nummelin & Tweedie 1978, Ann. Prob. 6 (geometric ergodicity and R-positivity); Kipnis & Varadhan 1986, CMP 104 (CLT for reversible processes); **Derriennic & Lin 1996, CRAS 323 ("chaînes réversibles ou normales"), a lead for normal operators such as EGF translation families**; Geyer 1992, Stat. Sci.; Chan & Geyer 1994, Ann. Stat.; Conway 1985, Prop. VIII.1.11(e) (norm = spectral radius for normal operators).
- author: G. O. Roberts; J. S. Rosenthal; R. L. Tweedie; C. Geyer.
