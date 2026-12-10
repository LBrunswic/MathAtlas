# fan2018hoeffding — Hoeffding's lemma for Markov Chains and its applications to statistical learning

Jianqing Fan, Bai Jiang, Qiang Sun
arXiv preprint 2018; published as *Hoeffding's Inequality for General Markov Chains and Its Applications to Statistical Learning*, J. Mach. Learn. Res. 22 (2021), no. 139, 1–35 · arXiv:1802.00211 · `pdf/fan2018hoeffding.pdf`. **The archived file is arXiv v4 (17 Jul 2018)**, titled "Hoeffding's lemma for general Markov chains and its applications to statistical learning". It is **not** the JMLR version. The JMLR PDF (jmlr.org/papers/volume22/19-479/19-479.pdf) was read in part, in a web-fetched copy that is not archived in the KB (see Key points).

**Tier: T2** — peer-reviewed in JMLR 2021, a recognised venue (publication confirmed on jmlr.org). Proofs read and checked in outline. The sharpness example is explicit. Caveats: the archived text is the preprint, whose numbering and some justifications differ from JMLR, and the result is not yet independently reproduced in this KB.
**Relevance: 3** — Q10, row 7. It gives Hoeffding for general-state, non-reversible chains under the **absolute (norm) L² gap**, which is exactly EGF's ‖P|L²₀‖ ≤ 1 − 23/2640, from an L^p initial density including L^∞ (EGF's f_init ≤ M). Theorem 2.2 needs only the one-sided **right gap**, which is lean-egf's `HasBGSpectralGap` constant. Q11: the conclusion is literally Mathlib's `HasSubgaussianMGF`.
**Read:** full text of arXiv v4: §§1–5, §6.4, App. A, App. B.2; the other applications in §6 skimmed. JMLR version: abstract, §1–2, §5.1 and the proof of the right-gap lemma only (web copy).

## Summary
The paper proves a Markov-chain Hoeffding lemma. For a stationary chain on a standard Borel space with invariant π and absolute spectral gap 1 − λ, where λ = ‖P|L²₀(π)‖, any sum Σ f_i(X_i) of bounded functions f_i ∈ [a_i, b_i] is sub-Gaussian with variance proxy α(λ)·Σ(b_i − a_i)²/4, α(λ) = (1 + λ)/(1 − λ). Reversibility and countability are not assumed. The proof bounds the MGF, written as a product of operators E^{tf/2}PE^{tf/2} on L²(π), by the same quantity for the "León–Perron" chain λI + (1 − λ)Π. That chain is in turn reduced to an explicit two-state chain, using León–Perron's extremality theorem and Weyl's theorem on the essential spectrum. For a single function f, α(λ) improves to α(max{λ_r, 0}), where λ_r is the top of the spectrum of the additive reversibilization (P + P*)/2, i.e. a one-sided gap. Non-stationary starts with dν/dπ ∈ L^p cost a prefactor ‖dν/dπ‖_p and a factor q = p/(p − 1) in the variance proxy. An MCMC bound with burn-in combines both gaps. α(λ) is shown to be the best possible coefficient, and boundedness cannot be relaxed to sub-Gaussianity.

## Key points
- [V] Version read: arXiv v4 of 17 Jul 2018, title "Hoeffding's lemma for general Markov chains and its applications to statistical learning" (header).
- [P] The JMLR 2021 version, read in a web-fetched copy of the JMLR PDF (not archived; §1–2, §5.1 and the right-gap lemma's proof only), differs as follows. It has a new title and was "Submitted 6/19; Revised 3/21; Published 8/21". Theorems are renumbered: v4 Thm 2.1 → JMLR Thm 1, v4 Thm 2.2 → JMLR Thm 3 (its proof is labelled "Theorem 2"), v4 Thm 6.2 → JMLR Thm 12. The general non-stationary Theorem 2.3 is folded into the MCMC Theorem 12. Footnote 3 says Paulin "corrected his proof and updated his paper on arXiv" after reading an earlier version. The right-gap step now cites the Berger–Pearcy power inequality for the numerical radius instead of Gustafson–Rao's lemma for normal operators. The constants of Thms 1, 3 and 12 agree with v4 Thms 2.1, 2.2 and 6.2. Anything else in the JMLR text is [S].
- [V] Absolute spectral gap: 1 − λ with λ = ‖P|L²₀(π)‖ = |||P − Π|||_π, a **norm** notion. Also λ(P) = λ(P*) ≥ λ((P + P*)/2) (§1.2, Def. 3.6).
- [V] Right spectral gap: 1 − λ_r, where λ_r is the rightmost point of the spectrum of R = (P + P*)/2 on L²₀(π). Equivalently λ_r = sup⟨Rh, h⟩ over unit mean-zero h, and λ_r ≤ λ (§1.2, §3.4, Def. 3.7). [D] For real h, ⟨Rh, h⟩ = ⟨Ph, h⟩, so λ_r is exactly the constant of lean-egf's one-sided `HasBGSpectralGap` (∀ f ∈ L²₀ real, ⟨Pf, f⟩ ≤ c‖f‖²).
- [V] Theorem 2.1 (stationary; time-dependent f_i: X → [a_i, b_i]; absolute gap 1 − λ > 0). [P] for the formulas, whose displays are garbled: E_π exp(t Σ(f_i(X_i) − π(f_i))) ≤ exp((t²/2)·α(λ)·Σ(b_i − a_i)²/4) for all t ∈ ℝ, and P_π(|Σf_i(X_i) − Σπ(f_i)| > ε) ≤ 2 exp(−α(λ)⁻¹ε²/(2Σ(b_i − a_i)²/4)) (§2, (2.1)–(2.2)).
- [V] Sharpness: α(λ) is the smallest coefficient for which Theorem 2.1 holds. For the León–Perron chain P(x, B) = λ1_B(x) + (1 − λ)π(B) and a Rademacher f, Geyer 1992 Thm 2.1 gives lim Var(n^{−1/2}Σf(X_i)) = α(λ) (§2, after Thm 2.1).
- [V] Theorem 2.2 (stationary; a single f: X → [a, b]; right gap 1 − λ_r > 0): the same bounds with α(λ_r ∨ 0) and n(b − a)²/4. [P] for the display (§2.1, (2.3)–(2.4)). "the condition λr < 1 in the former is weaker than the condition λ < 1".
- [P] Proof of Thm 2.2 (§5): E_π e^{tΣf} = ⟨e^{tf/2}, (E P E)^{n−1}e^{tf/2}⟩ is bounded by a power of the numerical radius of E P E (E = multiplication by e^{tf/2}), and ⟨EPEh, h⟩ = ⟨ERE h, h⟩ ≤ λ_r‖(I − Π)Eh‖² + π(Eh)². Reversibility is never used.
- [D] Reader's audit of the power step (w(Tⁿ⁻¹) ≤ w(T)ⁿ⁻¹, with w the numerical radius). v4 justifies it by Gustafson–Rao's Lemma 5.1, stated for normal operators, which does not cover the non-normal EPE. JMLR cites the Berger–Pearcy power inequality, which holds for every operator on a *complex* Hilbert space. The paper works on a *real* L²(π) (footnote 3), where the real power inequality fails: rotation by π/2 on ℝ² has real numerical radius 0 and square −I. The step survives because EPE preserves non-negativity, so its real and complex numerical radii, and those of its powers, are attained on h ≥ 0. Theorem 2.2 therefore stands, but a formal proof must pass through the complexification or argue directly from positivity.
- [V] Theorem 2.3 (non-stationary; ν ≪ π with dν/dπ ∈ L^p(π), p ∈ (1, ∞], q = p/(p − 1); absolute gap): the variance proxy is q times the stationary one. [P] for the display: E_ν exp(tΣ(f_i(X_i) − π(f_i))) ≤ ‖dν/dπ‖_{π,p}·exp((t²/2)·qα(λ)·Σ(b_i − a_i)²/4), with tail 2‖dν/dπ‖_{π,p}exp(−q⁻¹α(λ)⁻¹ε²/(2Σ(b_i − a_i)²/4)). The proof (App. A.1) is a change of measure at X₁ plus Hölder. For p = ∞, q = 1 and the exponent is the stationary one (§2.2).
- [V] Theorem 6.2 (MCMC with burn-in n₀; uses both gaps). [P] for the display: E_ν exp(t(Σ_{i=n₀+1}^{n₀+n} f(X_i) − nπ(f))) ≤ C_p(ν, n₀)·exp((t²/2)·qα(λ_r ∨ 0)·n(b − a)²/4), and P_ν(|n⁻¹Σf(X_i) − π(f)| > ε) ≤ 2C_p(ν, n₀)exp(−q⁻¹α(λ_r ∨ 0)⁻¹nε²/(2(b − a)²/4)). Here C_p(ν, n₀) = 1 + 2^{2/p}λ^{2n₀/q}‖dν/dπ − 1‖_{π,p} for p ∈ (1, 2); 1 + λ^{n₀}‖dν/dπ − 1‖_π for p = 2; 1 + 2^{2/q}λ^{2n₀/p}‖dν/dπ − 1‖_{π,p} for p ∈ (2, ∞); and ‖dν/dπ‖_{π,∞} for p = ∞ (§6.4). C_p bounds ‖d(νP^{n₀})/dπ‖_{π,p}, via Rudolf 2012 Lemma 3.16 and Prop. 3.17 [[rudolf2012explicit]] (App. B.2).
- [P] At p = ∞ the proof of Thm 6.2 uses only the L^∞ contraction ‖(P*)^{n₀}h‖_∞ ≤ ‖h‖_∞, so C_∞ does **not** decay with n₀ and the absolute gap λ is not used there (App. B.2).
- [V] Theorem 2.4: boundedness cannot be weakened to sub-Gaussianity. The León–Perron chain with N(0, 1) marginal admits no finite coefficient (§2.3, App. A.2).
- [V] Time-inhomogeneous chains with a uniform absolute gap still satisfy (2.1)–(2.2). The proof is only sketched ("A refinement of the proof of Theorem 2.1 shows") (§2.4).
- [V] Spectral radius: λ∞(P) = lim |||P^k − Π|||^{1/k} ≤ λ(P), with equality for reversible chains. For non-reversible chains λ(P) > λ∞(P) is possible, and 1 − λ∞ > 0 implies geometric ergodicity but not conversely (citing Kontoyiannis–Meyn Thm 1.4) (§3.3).
- [V] Theorem A.1 (only λ∞ < 1 assumed). Split the chain into k interleaved subchains driven by P^k with |||P^k − Π||| < 1, apply Thm 2.1 to each, and recombine by Jensen. [P] for the display: the variance proxy is k·α(λ_k^k)·k·max_j Σ_{i∈I_j}(b_i − a_i)²/4. The authors note that kα(λ_k^k) exceeds α(λ_k) (App. A.3).
- [D] Under a power contraction ‖P^{N₀}|L²₀‖ ≤ c, Thm A.1 with k = N₀ gives a variance proxy ≈ N₀·α(c)·n(b − a)²/4. That is a factor N₀ worse than the one-step case, which needs N₀ = 1.
- [V] The state space is assumed standard Borel (§3, footnote 2).
- [V] The paper claims that the general-state-space proofs of Lezaud 1998a Thm 1.1 and Paulin 2015 Thms 3.3–3.4 are incomplete (§1.3). Paulin's v5 concedes and corrects this ([[paulin2012concentration]]).
- [V] Minorization/drift-based Hoeffding inequalities (Glynn–Ormoneit 2002; Douc et al. 2011; Adamczak–Bednorz 2015) are the alternative route, with "less explicit and often suboptimal constants" (§1.3).
- [D] 𝕋² instance, with λ ≤ c = 1 − 23/2640 = 2617/2640: α(c) = (1 + c)/(1 − c) = 5257/23 ≈ 228.57.
  - Stationary chain, f ∈ [a, b]: P(|n⁻¹Σf(X_i) − λ(f)| > ε) ≤ 2exp(−2nε²/(α(c)(b − a)²)), so n ≥ (α(c)/2)(b − a)²log(2/δ)/ε² ≈ 114.28·(b − a)²log(2/δ)/ε² suffices. For f ∈ [0, 1], ε = 0.01, δ = 0.05 this is n ≈ 4.22 × 10⁶.
  - From a density ‖dν/dλ‖_∞ ≤ M (Thm 6.2, p = ∞): replace log(2/δ) by log(2M/δ). There is no burn-in benefit at p = ∞.

## Verified quotes
> "arXiv:1802.00211v4 [math.ST] 17 Jul 2018"

> "HOEFFDING’S LEMMA FOR GENERAL MARKOV CHAINS AND ITS APPLICATIONS TO STATISTICAL LEARNING"

> "We extend Hoeffding’s lemma to general-state-space and not necessarily reversible Markov chains."

> "Let {Xi }i≥1 be a stationary Markov chain with invariant measure π and absolute spectral gap 1 − λ ∈ [0, 1], where λ is defined as the operator norm of the transition kernel acting on mean zero and square-integrable functions with respect to π."

> "This bound differs from the classical Hoeffding’s lemma by a multiplicative coefficient of (1 + λ)/(1 − λ), and simplifies to the latter when λ = 0."

> "Our results assume none of countable state space, reversibility and time-homogeneity of Markov chains and cover time-dependent functions with various ranges."

> "Let λ ∈ [0, 1] be the operator norm of P acting on L02 (π). We refer to 1 − λ as the absolute spectral gap of the Markov chain."

> "We let λr ∈ [−1, +1] denote the rightmost value of the spectrum of (P + P ∗ )/2 acting on L02 (π), and refer to 1 − λr as the right spectral gap of the Markov chain."

> "Theorem 2.1. Let {Xi }i≥1 be a Markov chain with invariant measure π and absolute spectral gap 1 − λ >"

> "The multiplicative coefficient α(λ) = (1 + λ)/(1 − λ) in Theorem 2.1 is strictly increasing with λ."

> "We also find that α(λ) is the smallest multiplicative coefficient for Theorem 2.1 to hold."

> "Theorem 2.2. Let {Xi }i≥1 be a Markov chain with invariant measure π and right spectral gap 1 − λr > 0 (see Definition 3.7). Then for any bounded function f : X → [a, b] and any t ∈ R,"

> "Also, the condition λr < 1 in the former is weaker than the condition λ < 1 in the latter."

> "From (3.2), Lemma 5.1, and the fact that operator E tf /2 P E tf /2 preserves nonnegativity, it follows that"

> "Here we consider this real Hilbert space instead of the complex Hilbert space, as the former is adequate for our proofs."

> "Suppose the initial measure ν is absolutely continuous with respect to the invariant measure π and its density, denoted by dν/dπ, has a finite p-moment for some p ∈ (1, ∞]"

> "The sub-Gaussian variance proxy for the non-stationary Markov chains is q = p/(p−1) ≥ 1 times that for the stationary Markov chains."

> "If dν/dπ is essentially bounded by some absolute constant then p = ∞, q = 1, kdν/dπkπ,∞ < ∞ obtaining the same exponent rate in the Hoeffding-type bound with the stationary case."

> "Changing measure from ν to π and applying Hölder’s inequality yields"

> "Theorem 6.2. Let {Xi }i≥1 be a Markov chain with invariant measure π, absolute spectral gap 1 − λ and right spectral gap 1 − λr ."

> "Here Cp (ν, n0 ) upper bounds kd(νP n0 )/dπkπ,p and converges to 1 as n0 → ∞."

> "It remains to show kd(νP n0 )/dπkπ,p ≤ Cp (ν, n0 ). For p ∈ (1, ∞), by (Rudolf, 2012, Lemma 3.16 and Proposition 3.17) and the fact that λ(P ) = λ(P ∗ ),"

> "Surprisingly, the assumption on the boundedness of functions in Theorems 2.1 and 2.2 cannot be relaxed to sub-Gaussian functions."

> "If time-inhomogeneous transition kernels admit a uniform absolute spectral gap 1 − λ, i.e. λi ≤ λ for all i ≥ 1, then we have (2.1) and (2.2)."

> "It is elementary that λ(I) = 1, λ(Π ) = 0, λ(P ) = λ(P ∗ ) ≥ λ((P + P ∗ )/2), and λ(Pbc ) = c."

> "For non-reversible Markov chains, it is possible that λ(P ) > λ∞ (P ). Thereafter, the condition 1 − λ(P ) > 0 implies that 1 − λ∞ (P ) > 0, and the latter further implies geometric ergodicity but not vice versa"

> "Under the weaker condition 1 − λ∞ (P ) > 0, Theorem A.1 in the appendix give a similar Hoeffding-type inequality to Theorem 2.1."

> "The idea is to break down {Xi }ni=1 into k groups {Xi : i ∈ Ij }"

> "but the term kα(λkk ) is larger than α(λk ) (Geyer, 1992, Theorem 3.3)."

> "Throughout the paper, we assume the state space X equipped with a sigma-algebra B is standard Borel"

> "we confirm that the proofs of (Lezaud, 1998a, Theorem 1.1) and (Paulin, 2015, Theorems 3.3 and 3.4) in general state spaces are incomplete."

> "Other exponential concentration inequalities for the sum of n functions exploit the minorization and drift conditions"

> "Lemma 4.6, taken from León and Perron (2004), asserts that the two-state Markov chain {Ybi }i≥1 is the extremal case of Markov chains with absolute spectral gap 1 − λ."

> "we adopted a simple and clear approach invoking Weyl (1909)’s theorem on essential spectrum, whereas he utilized an analytic argument."

> "A sharp concentration inequality is needed to determine how long the Markov chain should run in order to control the approximation error."

## Methods and evidence
- Data / setting: Markov chains on a standard Borel space with an invariant probability π. Their transition operators are viewed as operators on the real Hilbert space L²(π). Stationary start for Thms 2.1–2.2; L^p initial densities for Thms 2.3 and 6.2.
- Baselines: classical Hoeffding (independent case); León–Perron 2004 (finite, reversible, sharp); Miasojedow 2014 (general state space, coefficient looser than León–Perron's); Lezaud 1998; Paulin 2015; Chung et al. 2012.
- Evaluation: proofs only. The sharpness of α(λ) is shown by an explicit chain (Geyer's asymptotic-variance formula). The impossibility for unbounded f is shown by an explicit construction (Thm 2.4). Six applications are derived as corollaries (linear regression, lasso, sparse covariance, MCMC, respondent-driven sampling, Markovian bandits); no simulations were examined.
- Artifacts: none.

## Limitations and caveats
- Thms 2.1 and 2.2 assume a **stationary** start. The non-stationary versions pay ‖dν/dπ‖_p and a factor q in the variance proxy (q = 2 for an L² density), and burn-in helps only for p < ∞.
- Hoeffding-type (range-based): the bound ignores the variance of f, so for low-variance f a Bernstein bound ([[paulin2012concentration]] Thm 3.11) is better.
- The right-gap sharpening (Thm 2.2, Thm 6.2) covers only a single time-independent f, not time-dependent f_i.
- Additive functionals Σf_i(X_i) of **one** chain only. EGF's Algorithm 1 weights each state by a product p_t of state-dependent continuation probabilities and stops at a random time. Such path functionals are not of the form f_i(X_i), and killed (sub-Markov) chains are not covered.
- The power-inequality step of Thm 2.2 is mis-cited in v4 (a lemma for normal operators) and is stated on a real Hilbert space where the power inequality fails in general. It is valid here only through positivity (reader's [D] audit above). JMLR's Berger–Pearcy citation fixes the reference but not the real/complex point.
- Time-inhomogeneous extension: proof sketched, not given.
- Abstract vs theorems: the abstract's headline (stationary chain, absolute gap, variance proxy (1 + λ)/(1 − λ)·Σ(b_i − a_i)²/4, no countability or reversibility) matches Thm 2.1 exactly. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(ix) Q9 trajectory length.** Little.
  - No Green/Poisson operator, stopping rules or access times.
  - Mixing enters only through C_p(ν, n₀) ≥ ‖d(νP^{n₀})/dπ‖_p, the L^p density at time n₀, borrowed from Rudolf. It decays for p < ∞ and is merely bounded by ‖dν/dπ‖_∞ for p = ∞. This is consistent with "no L²-to-L^∞ smoothing" for EGF (see [[rudolf2012explicit]] (ix)).
  - [V] norm gap ⇒ spectral-radius gap ⇒ geometric ergodicity, not conversely.
  - The method needs no minorization, irreducibility, finiteness or reversibility; only an invariant π and an L² gap. It therefore survives atomic kernels on non-atomic λ.
- **(x) Q10 sample complexity.** The core contribution. Hypothesis check for EGF:
  - invariant π = λ ✓;
  - general (standard Borel) state space ✓ (𝕋² is Polish);
  - non-reversible ✓;
  - absolute gap = EGF's **norm** gap ✓, with λ ≤ 2617/2640;
  - right gap: λ_r ≤ λ, and it is exactly the one-sided constant lean-egf already has ✓;
  - no minorization or irreducibility needed ✓;
  - stationarity: Thms 2.1–2.2 ✗ as stated, but Thm 2.3/6.2 at p = ∞ covers f_init ≤ M with prefactor M and no change in the exponent ✓.
  - [D] Consequence: **concentration of ergodic averages from a bounded initial density needs only the one-sided gap λ_r < 1** (Thm 6.2 at p = ∞; no λ is used there): P_ν(|n⁻¹Σf(X_i) − λ(f)| > ε) ≤ 2M·exp(−2nε²/(α(λ_r ∨ 0)(b − a)²)). The 𝕋² numbers are in Key points: α ≤ 5257/23 ≈ 228.57, so n ≈ 114.3·(b − a)²log(2M/δ)/ε².
  - Variance inflation: the Hoeffding proxy α(λ)·n(b − a)²/4 is consistent with Rudolf's MSE factor (1 + β)/(1 − β) (≈ 228.6, [D]).
  - Truncation, path buffers, importance weights, cross-entropy, GFlowNets: nothing. For v2's 2B **i.i.d.** paths, ordinary i.i.d. Hoeffding applies to the bounded path functional and no Markov concentration is needed (agrees with [[lei2026stable]] (x)). Fan's bound matters only for averages along one long path.
- **(xi) Q11 / Lean.**
  - The conclusion of Thms 2.1/2.2 is exactly `ProbabilityTheory.HasSubgaussianMGF (Σ_i (f_i(X_i) − π f_i)) (α·Σ(b_i − a_i)²/4) ℙ_π` (Mathlib/Probability/Moments/SubGaussian.lean at the pin fabf563a). `HasSubgaussianMGF.measure_ge_le` then gives the tail, and Mathlib already has the i.i.d. Hoeffding `measure_sum_ge_le_of_iIndepFun`, Hoeffding's lemma `hasSubgaussianMGF_of_mem_Icc`, and Azuma–Hoeffding `measure_sum_ge_le_of_hasCondSubgaussianMGF`.
  - The proof needs León–Perron's extremality theorem, Weyl's essential-spectrum theorem and a two-state norm computation, none of which is in Mathlib.
  - **Carry Thm 2.1 / Thm 6.2 (p = ∞) as a named cited Prop.** Hypotheses: π-invariant kernel, ‖P|L²₀(π)‖ ≤ λ < 1 (or ⟨Pf, f⟩ ≤ λ_r‖f‖² on real L²₀ for a single f), f measurable into [a, b], initial law ν with dν/dπ ≤ M. Conclusion: E_ν exp(t(Σ_{i≤n}f(X_i) − nπf)) ≤ M·exp(t²α(λ)n(b − a)²/8).
  - The non-stationary transfer (App. A.1 at p = ∞: E_ν Y ≤ ‖dν/dπ‖_∞E_π Y for Y ≥ 0) is a few lines from Mathlib (`withDensity`, `lintegral_mono`).
  - V1 silent (only via Rudolf's lemmas). V2 silent. V3: the 𝕋² numbers above, [D]. V4 silent. V5: the sharpness of α(λ) shows that the 1/(1 − λ) factor in **sample complexity** cannot be improved from an absolute-gap hypothesis alone. That concerns sample size, not E τ.

## Contradictions and tensions
- [[paulin2012concentration]]: Fan et al. state that Paulin 2015's general-state-space Bernstein proofs (Thms 3.3–3.4) are incomplete. Paulin's arXiv v5 (the archived text) concedes this, cites Fan–Jiang–Sun 2018, and corrects them; the reversible Bernstein now needs n even. The tension is resolved in v5, not in the EJP version.
- **Terminology.** Fan's "absolute spectral gap" is the **norm** 1 − ‖P|L²₀‖. Paulin's γ* = 1 − sup{|z| : z ∈ spec, z ≠ 1} is a **spectral-radius** notion, as is Kontoyiannis–Meyn's gap [[kontoyiannis2011geometric]]. Rudolf's "(absolute) L² spectral gap" is the norm, like Fan's [[rudolf2012explicit]]. They agree only for reversible (or normal) P.
- [[rudolf2012explicit]]: Fan's C_p(ν, n₀) is Rudolf's Lemma 3.16 / Prop. 3.17; consistent.
- [[roberts1997geometric]]: Fan cites RR Thm 2.1 for λ∞ = λ under reversibility, consistent with RR. RR's one-step "L² spectral gap" is Fan's absolute gap.
- [[kontoyiannis2011geometric]]: Fan cites KM Thm 1.4 (geometric ergodicity without an L² gap). Fan's Thm A.1 covers KM's spectral-radius gap at the cost of a factor k. Consistent.
- [[chatterjee2025spectral]]: both say that one-sided information controls ergodic averages. Chatterjee: stationary L² error ≤ √(4τ/n) with τ the inverse singular-value gap, finite chains, and the reader's γ ≥ γ_A = 1 − λ_r. Fan: exponential tails with α(λ_r ∨ 0) on general spaces. No conflict.
- [[karayel2025derandomization]]: the Isabelle expander-walk Chernoff bound is a formal precedent for the finite, regular (reversible) special case only.
- [[rudolf2018perturbation]]: its Wasserstein/V-uniform hypotheses are pointwise (TV from points) and fail for EGF. Fan's L² route is the one that applies; no conflict.

## Open questions
- Does a Hoeffding/Bernstein bound hold for the **killed** EGF chain (continue with probability f_out/(f_term + f_out), stop otherwise), i.e. for Σ_{t<τ} g(X_t) with random horizon, in terms of the L² gap?
- Can the right-gap coefficient α(λ_r ∨ 0) be obtained for time-dependent f_i (weighted path sums)?
- At p = 2 the factor q = 2 doubles the variance proxy. Is there an L²-start bound with burn-in whose exponent tends to the stationary one?

## Leads for next round
- term: León–Perron operator; additive reversiblization; right spectral gap; numerical radius power inequality (Berger 1965; Pearcy 1966); sub-Gaussian variance proxy; time-discounted rewards; respondent-driven sampling.
- cited: León & Perron 2004 (Ann. Appl. Probab.; sharp Hoeffding, finite reversible); Miasojedow 2014 (Hoeffding's inequalities for geometrically ergodic Markov chains on general state space, Stat. Probab. Lett.); Lezaud 1998a (Chernoff-type bound for finite Markov chains, Ann. Appl. Probab.) and Lezaud 2001 (Chernoff and Berry–Esséen inequalities for Markov processes, ESAIM P&S 5); Chung, Lam, Liu, Mitzenmacher 2012 (Chernoff–Hoeffding for finite non-reversible chains); Gillman 1993; Dinwoodie 1995; Glynn & Ormoneit 2002; Douc et al. 2011; Adamczak & Bednorz 2015; Geyer 1992 (Thms 2.1, 3.3); Kontoyiannis & Meyn 2012; Negrea & Rosenthal 2017 (approximate kernels); Gustafson & Rao 1997 (numerical range); Jiang, Sun & Fan 2018, "Bernstein's inequality for general Markov chains" (named in [[paulin2012concentration]] §1, not in this text).
- author: Bai Jiang; Qiang Sun; Błażej Miasojedow.
