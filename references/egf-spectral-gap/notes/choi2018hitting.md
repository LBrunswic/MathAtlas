# choi2018hitting — Hitting time, access time and optimal transport on graphs

Michael C. H. Choi
arXiv preprint 2018 (v1, 20 Jul 2018; math.PR) · arXiv:1807.07721 · `pdf/choi2018hitting.pdf`

**Tier: T3** — unreviewed preprint (`preprint_only`), single author with a record in Markov-chain theory, short complete proofs. Every result is a direct computation from one cited formula (Lovász–Winkler's access-time formula), which [[beveridge2010exit]] states in the same form (`consensus`). No citations of it in the KB metadata.
**Relevance: 2** — Q9 / guiding lead: it states the access time as an inf over stopping times of the mean transport time, the hitting-time formula H(µ, ν) = max_j Σ_i (µ_i − ν_i) E_i[τ_j], and closed forms on several chains. The **complete-graph formula H(µ, ν) = n max_j (ν_j − µ_j)** is the cleanest exhibit that the exact access time is a sup-norm quantity even under the best possible spectral gap. Its "optimal transport" is stopping-time transport, not Monge–Kantorovich.
**Read:** full text (arXiv v1, 12 pp.).

## Summary
For a finite ergodic chain and two laws µ, ν, Choi calls the minimal mean of a stopping time T with X₀ ∼ µ and X_T ∼ ν the "optimal transport time" H(µ, ν). This is Lovász–Winkler's access time; ν = π gives their stopping-rule "mixing" time. Every result rests on Lovász–Winkler's formula H(µ, ν) = max_j Σ_i (µ_i − ν_i) E_i[τ_j]. With it, H is a divergence (non-negative, zero iff µ = ν, triangle inequality, asymmetric), bounded by the maximal mean hitting time (Thm 2.1). Closed forms or bounds follow on symmetric birth–death chains (moments of µ, ν; O(n²/p)), the winning streak (generating functions; up to 2ⁿ), the hypercube ((1 + o(1))n, n = 2^d), connected graphs (n(n − 1)²), the path (n²), the complete graph (n max_j (ν_j − µ_j)) and the star. For walks with symmetric hitting times, H(π, ν) and H(µ, π) are written with t_av = Σ_{i≥2} 1/(1 − λ_i).

## Key points
- [V] Setting: a discrete-time ergodic Markov chain on a finite state space; µ and ν need not have a common support (§1).
- [V] Definition 1.1: H(µ, ν) := inf_{T∈Γ} E[T], with Γ the stopping times of X that transport µ to ν. Choi calls it the optimal transport time, and it is Lovász–Winkler's access time. For ν = π it is the Lovász–Winkler 1998 "mixing" time, "not to be confused with the classical total-variation mixing time". For µ = δ_i, ν = δ_j it is E_i[τ_j] (§1).
- [V] Theorem 1.1, quoted from Lovász–Winkler 1995 Thm 5.2: H(µ, ν) = max_j Σ_i (µ_i − ν_i) E_i[τ_j], "a generalized notion of mean hitting time" (§1).
- [V] H is not a metric but a divergence: H ⩾ 0, H = 0 iff µ = ν, triangle inequality H(µ, ν) ⩽ H(µ, ρ) + H(ρ, ν), asymmetric in general (§1).
- [V] Theorem 2.1: H(µ, ν) ⩽ max_{i,j} E_i[τ_j] for every µ, ν, "independent of µ or ν" (§2.1).
- [V] Theorem 2.3, winning streak on {1, …, n}: H(µ, ν) = max_j (E_ν[2^Z 1{Z ⩽ j}] − E_µ[2^Z 1{Z ⩽ j}]). It is at most 2ⁿ, and that order is attained (µ = δ₁, ν half on n). Superscripts are lost in extraction; "2n" in the quotes is 2ⁿ ([P] for the exponent) (§2.3).
- [V] Corollary 2.1, hypercube: H(µ, ν) ⩽ (1 + o(1))n with n = 2^d (§2.4).
- [V] Corollary 2.2, connected graphs: H(µ, ν) ⩽ n(n − 1)² = O(n³), via Lawler's hitting-time bound (§2.5).
- [V] Proposition 2.1, walks with symmetric hitting times (E_i[τ_j] = E_j[τ_i]): H(π, ν) = t_av − min_j Σ_i ν_i E_i[τ_j] ⩽ t_av, and H(µ, π) = max_j Σ_i µ_i E_i[τ_j] − t_av. [P] t_av = Σ_{i,j} π_iπ_j E_i[τ_j] = Σ_{i≥2} 1/(1 − λ_i) (display garbled; this is the eigentime identity), "a connection with the eigenvalues" (§2.5).
- [V] Theorem 2.4, n-path: H(µ, ν) = E_ν[Z²] − E_µ[Z²] + 2n max_j (E_µ(Z − j)⁺ − E_ν(Z − j)⁺), ⩽ n², attained at µ = δ₀, ν = δ_n (§2.6).
- [V] **Theorem 2.5, complete graph** on {0, …, n} (E_i[τ_j] = n): H(µ, ν) = n max_j (ν_j − µ_j), with n(ν_j − µ_j)⁺ ⩽ H(µ, ν) ⩽ n‖µ − ν‖_TV ⩽ n. Among Dirac starts the best is the mode of ν (§2.7).
- [V] Theorem 2.6, n-star: H(µ, ν) = ν₀ − µ₀ + 2n (max_{j≥1}(ν_j − µ_j))⁺, ⩽ 2n + 1 (§2.8).
- [V] Abstract headline: complete graphs are a good choice since H grows linearly in n; the winning streak shows exponential dependence. Thms 2.5 and 2.3 support exactly this (abstract; §2.3, §2.7).
- [P] "Optimal transport" here means minimal mean stopping time (Skorokhod-embedding type, §1 cites Obłój 2004 and Mörters–Redl 2016). The paper states **no** relation to Monge–Kantorovich costs, Wasserstein distances or couplings (whole paper).
- [D] **Green form.** With the fundamental matrix Z and the standard identity E_i[τ_j] = (Z_jj − Z_ij)/π_j (Aldous–Fill; not in this paper), Σ_i (µ_i − ν_i)E_i[τ_j] = ((ν − µ)Z)_j/π_j. So H(µ, ν) = max_j ((ν − µ)Z)_j/π_j: the sup over states of the π-density of the Green operator applied to ν − µ. Same as the derivation in [[beveridge2010exit]] from the halting-state criterion.
- [D] **The sup-norm is intrinsic, even with the best gap.** On the complete graph (eigenvalue −1/n on 1⊥, the best possible gap), π_j = 1/(n + 1) and Thm 2.5 reads H(µ, ν) = (n/(n + 1)) · max_j (dν/dπ − dµ/dπ)(j), an L^∞ quantity of the density difference. For µ = π and ν = δ_j, H = n²/(n + 1) while ‖dν/dπ − 1‖_{L²(π)} = √n. So no bound H ⩽ C‖dν/dπ − dµ/dπ‖_{L²(π)} holds uniformly in n.
- [D] **Continuum analogue.** For i.i.d. resampling from λ (P = Π, ‖P|L²₀‖ = 0), the conservation equation σ + xΠ = τ + x forces x = σ − τ + x(S)λ. So the minimal mean is ess sup (f_ν − f_µ)⁺, the rejection-sampling constant, and it is **infinite for an unbounded L² target density**.

## Verified quotes
> "Note that µ and ν need not have a common support" — §1

> "Suppose that we are given a discrete-time ergodic Markov chain X = (Xn )n∈N on a ﬁnite state space X" — §1

> "H(µ, ν) := inf E[T ]." — §1, Def. 1.1

> "In the literature, H(µ, ν) is known as the access time from µ to ν of X Lovász and Winkler (1995)." — §1

> "example, when ν = π, this is known as the “mixing” time of X in Lovász and Winkler (1998)" — §1

> "(This is not to be confused with the classical total-variation mixing time of X)." — §1

> "the usual convention of inf ∅ = 0 applies" — §1

> "Theorem 1.1 (Theorem 5.2 of Lovász and Winkler (1995))." — §1

> "H(µ, ν) = max ... (µi − νi )Ei [τj ]." — §1, Thm 1.1

> "In view of Theorem 1.1, H(µ, ν) can be interpreted as a generalized notion of mean hitting time." — §1

> "Note that H(µ, ν) is not a metric on the space of probability measures, yet it deﬁnes a statistical divergence" — §1

> "It is also trivial from Theorem 1.1 that the triangle inequality H(µ, ν) ⩽ H(µ, ρ) + H(ρ, ν) holds" — §1

> "A closely related problem is the Skorohod embedding problem, where the underlying process is a Brownian motion instead of a ﬁnite Markov chain that we consider." — §1

> "H(µ, ν) ⩽ max Ei [τj ]." — §2.1, Thm 2.1

> "Interestingly, this upper bound is independent of µ or ν, and depends on the choice of Markov chain through the maximal mean hitting time." — §2.1

> "H(µ, ν) = max EZ∼ν 2Z 1{Z⩽j} − EZ∼µ 2Z 1{Z⩽j} ." — §2.3, Thm 2.3

> "⩽ H(µ, ν) ⩽ 2n = O (2n ) ." — §2.3, eq. (2.10)

> "It exhibits exponential dependence on n in the worst case." — §1

> "H(µ, ν) ⩽ (1 + o(1))n," — §2.4, Cor. 2.1

> "H(µ, ν) ⩽ n(n − 1)2 = O(n3 )," — §2.5, Cor. 2.2

> "Suppose that X is a random walk on connected graph G = (V, E) with stationary distribution π and symmetric hitting time, i.e. for all i, j ∈ V , Ei [τj ] = Ej [τi ]." — §2.5, Prop. 2.1

> "H(π, ν) = tav − min" — §2.5, eq. (2.13)

> "and 1 = λ1 > λ2 ⩾ . . . ⩾ λn are the eigenvalues of the transition matrix P of the random walk." — §2.5, Prop. 2.1

> "In addition, the results in Proposition 2.1 demonstrate a connection with the eigenvalues of the underlying random walk." — §2.5

> "H(µ, ν) = EZ∼ν [Z 2 ] − EZ∼µ [Z 2 ] + 2n max (EZ∼µ (Z − j)+ − EZ∼ν (Z − j)+ ) ." — §2.6, Thm 2.4

> "When µ = δ0 and ν = δn , the upper bound in (2.17) is trivally attained as H(δ0 , δn ) = H(0, n) = E0 [τn ] = n2 ." — §2.6

> "Ei [τj ] = n." — §2.7

> "H(µ, ν) = n max (νj − µj )." — §2.7, Thm 2.5

> "n(νj − µj )+ ⩽ H(µ, ν) ⩽ n||µ − ν||T V ⩽ n = O(n)." — §2.7, eq. (2.19)

> "⩽ H(µ, ν) ⩽ (2n + 1)||µ − ν||T V ⩽ 2n + 1 = O(n)." — §2.8, eq. (2.22)

> "Among various Markov chains that we study in this paper, Table 1 seems to suggest that random walk on complete graphs and on the n-star are more suitable for such transport as the complexity of H(µ, ν) is at most O(n)." — §1

> "random walks on complete graphs is a good choice for transport as H(µ, ν) grows linearly in n, the size of the state space, while that of the winning streak Markov chain exhibits exponential dependence in n." — p. 1, abstract

## Methods and evidence
- Data / setting: finite ergodic chains; special families (birth–death, winning streak, hypercube, connected graphs, path, complete graph, star).
- Baselines: Lovász–Winkler 1995 (STOC, Thm 5.2) for the access-time formula; Lovász–Winkler 1998 (forget time); hitting-time formulas from Aldous–Fill, Lawler 1986, Palacios 1994, Chen–Zhang 2008, Levin–Peres–Wilmer 2009.
- Evaluation: proofs only; one explicit example per extremal claim (winning streak; binomial target on the path).
- Artifacts: none.

## Limitations and caveats
- Everything rests on the cited Lovász–Winkler formula (Thm 1.1); the paper adds closed-form evaluations, not new theory. The existence and structure of optimal rules (halting states, exit frequencies) are not discussed.
- Finite state spaces only; the formula needs E_i[τ_j] < ∞ for all i, j, which fails for EGF's atomic kernels on a non-atomic space (points are not hit).
- Slip: "the usual convention of inf ∅ = 0" should be inf ∅ = ∞ (or the hitting time τ_j := inf{n ⩾ 0 : X_n = j} is meant to be 0 when X₀ = j). It does not affect the results.
- Prop. 2.1's t_av = Σ 1/(1 − λ_i) uses real eigenvalues (random walks on undirected graphs are reversible); not valid as written for non-reversible chains.
- "Optimal transport" is a name, not a link to optimal-transport theory; the reader found no Wasserstein or coupling statement.
- The abstract's headline (complete graph linear in n, winning streak exponential) matches Thms 2.5 and 2.3 with their examples. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(ix) Q9 trajectory length.**
  - Exact minimal mean stopping time (access time) H(µ, ν) = max_j Σ_i (µ_i − ν_i)E_i[τ_j] (`[V]`, cited). Equivalently `[D]`, the sup of the π-density of the Green operator applied to ν − µ: an **L^∞ quantity**, as the guiding lead conjectured.
  - The complete graph shows that even the best spectral gap does not make H an L² quantity (`[D]` above). Its continuum analogue, P = Π, gives min E τ = ess sup(f_ν − f_µ)⁺, the rejection constant, so exact flow matching needs an L^∞ bound on the target-minus-initial density **in addition to** the gap.
  - Compare V2: E τ ⩽ M(T + 1) + 1 with M ⩾ ‖f_term‖_∞. The factor M is necessary up to constants (take P = Π, f_init = 1: min exact E τ = ess sup(f_term − 1)⁺) [D]. What a slow chain adds is the Green factor (T + 1 ~ N₀ log(1/ε)/(1 − c) in V2).
  - Assumptions: finite state, ergodic (irreducible); no reversibility for Thm 1.1 and 2.1–2.6; reversibility for Prop. 2.1's eigenvalue form. Not directly applicable to atomic kernels on a non-atomic space (hitting times of points are infinite); only the [D] Green form transfers.
  - **V5**: lower bounds n(ν_j − µ_j)⁺ ⩽ H (complete graph), (E_ν 2^Z − E_µ 2^Z)⁺ ⩽ H (winning streak), and the moment bounds on the path. For exact rules the right order is "sup of density difference × Green factor", not log(1/ε)/gap.
- **(x) Q10 sample complexity.** Nothing.
- **(xi) Q11 / Lean.**
  - Finite-state Thm 1.1 is LP duality plus the halting-state argument (see [[beveridge2010exit]]): provable with Mathlib's `Matrix` and `Finset` sums, with no probability library if stopping rules are represented by their exit frequencies.
  - For EGF the useful Lean fact is the P = Π computation `[D]`: flow matching with π = λ-resampling ⇒ F_out = F_init − F_term + F_out(S)λ, hence F_out(S) ⩾ ess sup(f_term − f_init). A one-line lower bound in `MeasureTheory` (`essSup`, `withDensity`) that pins V5's M-dependence.
  - V1, V3, V4: silent. V2: the exact counterpart is sup-norm (above). V5: partial, `[D]`.

## Contradictions and tensions
- [[korolev2026stop]] — agreement: its minimal mean trajectory length n*_Q = sup_s (max{π, p₀} − u)/π_Q is a sup over states of a Green-type density ratio, the continuous-state analogue of Thm 1.1 / Thm 2.5 here.
- [[levin2008markov]] — Ch. 24 (halting states, optimal stationary times, Example 24.15 on the triangle) is the textbook form of the access-time theory Choi cites from Lovász–Winkler; consistent.
- [[beveridge2010exit]] — agreement on the access-time formula: their (1.16), H(σ, τ) = max_j (H(σ, j) − H(τ, j)), is Choi's Thm 1.1. The attributions differ: Choi cites Lovász–Winkler STOC '95 Thm 5.2, Beveridge–Lovász cite the Surveys-in-Combinatorics paper. The complete-graph hitting times agree (n − 1 on K_n there, n on n + 1 vertices here).
- [[roberts1997geometric]] — not a contradiction but the key tension for EGF. Roberts–Rosenthal bound the **approximate** problem in L²: TV ⩽ ½‖µ − π‖₂ρⁿ from an L² law. Choi's (Lovász–Winkler's) **exact** stopping problem is governed by a sup-norm (Thm 2.5 [D]). An L² gap therefore controls V1/V2-type ε-approximate sampling, not exact flow matching.
- [[rost1971markoff]] — Choi names Skorokhod embedding (Obłój 2004; Mörters–Redl 2016) as the continuous relative; Rost's filling scheme is the general-state existence theory and is not cited.
- [[chatterjee2025spectral]] — Prop. 2.1's t_av = Σ 1/(1 − λ_i) is a reversible eigentime identity. Chatterjee's note records Hermon's relaxation-time-as-hitting-time results for the non-reversible case (lead below).

## Open questions
- Is there a bound H(µ, ν) ⩽ C · t_rel · log(‖dν/dπ‖_∞) · … in terms of a spectral gap and the sup of the target density, for non-reversible chains? Not in this paper. The [D] Green form suggests H ⩽ ‖G‖_{L^∞→L^∞} · ‖dν/dπ − dµ/dπ‖_∞, and the question is how ‖G‖_{L^∞} relates to the L² gap.

## Leads for next round
- term: access time; optimal transport time (stopping-time sense); Skorokhod embedding for Markov chains; eigentime identity; random target lemma; symmetric hitting times.
- cited: Lovász & Winkler 1995, "Efficient stopping rules for Markov chains", STOC '95, 76–82 (**Thm 5.2 = the access-time formula; not yet in the KB**); Lovász & Winkler 1998, "Reversal of Markov chains and the forget time", CPC 7; Mörters & Redl 2016, "Skorokhod embeddings for two-sided Markov chains", PTRF 165, 483–508; Obłój 2004, "The Skorokhod embedding problem and its offspring", Probab. Surveys 1, 321–390; Lawler 1986, Discrete Math. 61 (hitting-time bound n(n − 1)²); Aldous & Fill (fundamental-matrix hitting-time identity).
- author: M. C. H. Choi; L. Lovász; P. Winkler; J. Obłój.
