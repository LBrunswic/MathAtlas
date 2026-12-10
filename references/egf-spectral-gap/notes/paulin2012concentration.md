# paulin2012concentration — Concentration inequalities for Markov chains by Marton couplings and spectral methods

Daniel Paulin
Electronic Journal of Probability 20 (2015) · doi:10.1214/ejp.v20-4039 · arXiv:1212.2015 · `pdf/paulin2012concentration.pdf`. **The archived file is arXiv v5 (13 Nov 2018)**, a post-publication version that corrects the general-state-space Bernstein proofs of the published EJP text. The EJP typeset version was not read.

**Tier: T2** — peer-reviewed (EJP) and heavily cited (402). The pseudo-spectral gap is used and surveyed by others ([[chatterjee2025spectral]] §1.9; [[fan2018hoeffding]]). Not T1: the published general-state Bernstein proofs were incomplete, a critique by Fan–Jiang–Sun that the author concedes, and the correction exists only in the unrefereed arXiv v5 read here. The variance bounds, Props 3.15–3.16 and the Green-operator bound are elementary and were checked.
**Relevance: 3** — Q10 (row 6): variance and Bernstein bounds for **non-reversible**, general-state chains through γ_ps, and a non-stationary start through N_q = ‖dq/dπ‖₂². Q9: the L² Green-operator bound ‖(I − (P − π))⁻¹‖ ≤ 2/γ_ps, and TV decay from an L² initial law, which sources V1.
**Read:** arXiv v5: §1, §3 (all), §4, and the §5.2 proofs of Props 3.3–3.4, 3.15–3.16, Thms 3.5, 3.7, 3.11 and Lemma 5.2. §2 (Marton couplings) statements only.

## Summary
Two techniques give two families of concentration inequalities for Markov chains. (1) Marton couplings give a McDiarmid bounded-differences inequality with constants proportional to the TV mixing time τ(ε). This is finite only for uniformly ergodic chains. (2) Spectral methods after Lezaud give variance and Bernstein bounds for sums Σf(X_i). For reversible chains these are in terms of the spectral gap γ or the absolute gap γ*. For non-reversible chains Paulin introduces the **pseudo-spectral gap** γ_ps = max_k γ((P*)^kP^k)/k, which generalises Fill's multiplicative reversibilization (k = 1), and proves the same bounds with γ_ps in place of γ. Non-stationary starts are handled by a Cauchy–Schwarz change of measure costing N_q^{1/2} and a square root of the probability, or by a burn-in plus a TV term. Version 5 repairs the general-state proofs: the reversible Bernstein now needs n even, and the non-reversible one holds for all n.

## Key points
- [V] Version and correction: v5 (13 Nov 2018). Earlier versions and the published EJP paper based the general-state Bernstein proofs on Lezaud 1998b's argument, which is "unfortunately incomplete, as pointed out by" Fan–Jiang–Sun 2018 and Jiang–Sun–Fan 2018. v5 presents a correction (§1).
- [V] Assumption 3.1 for all of §3: time-homogeneous, φ-irreducible, aperiodic, Polish Ω, unique stationary π (§3).
- [P] Reader's audit: the proofs of Thms 3.7 and 3.11 and Props 3.15–3.16 use only L²(π) operator facts. I found no use there of φ-irreducibility, aperiodicity or uniqueness of π. Lemma 5.2's non-reversible half is stated for "a stationary Markov chain with Polish state space" without them (§5.2).
- [V] Notions (§3.1):
  - spectral gap γ (reversible): 1 − sup(spec \ {1});
  - **absolute spectral gap** γ* = 1 − sup{|z| : z ∈ S₂, z ≠ 1}, defined for non-reversible chains too, i.e. a **spectral-radius** notion;
  - both are set to 0 if eigenvalue 1 is not simple.
- [V] Pseudo-spectral gap γ_ps := max_{k≥1} γ((P*)^kP^k)/k (3.3), where γ((P*)^kP^k) is the spectral gap of the self-adjoint (P*)^kP^k. It generalises Fill's γ(P*P) and can be positive when γ(P*P) = 0 (Remark 3.2).
- [V] In the proof of Thm 3.7: k_ps γ_ps = γ((P*)^{k_ps}P^{k_ps}) = 1 − ‖(P* − π)^k(P − π)^k‖_{2,π}, and [P] ‖(P − π)^{|j−i|}‖ ≤ ‖(P − π)^k‖^{⌈|j−i|/k⌉} = ‖(P* − π)^k(P − π)^k‖^{⌈|j−i|/k⌉/2} (§5.2).
- [D] **Power-contraction lower bound (not stated in the paper).** Since (P − π)^k = P^k − π and ‖T*T‖ = ‖T‖², γ((P*)^kP^k) = 1 − ‖P^k − π‖²_{2,π} = 1 − ‖P^k|L²₀‖² whenever this is > 0; the "eigenvalue 1 simple" clause holds because ‖P^k|L²₀‖ < 1. Hence ‖P^{N₀}|L²₀‖ ≤ c < 1 ⇒ **γ_ps ≥ (1 − c²)/N₀**.
- [V] N_q := E_π[(dq/dπ)²] = ‖dq/dπ‖₂² (3.4), the χ²-distance plus 1; N_q = 1/π(x) for a point mass.
- [V] Prop 3.3 (reversible). For uniformly ergodic chains γ* ≥ 1/(1 + τ(ε)/log(1/ε)). For any initial law, d_TV(qPⁿ, π) ≤ ½(1 − γ*)ⁿ√(N_q − 1) (3.6). [P] On finite spaces, t_mix(ε) ≤ (2log(1/(2ε)) + log(1/π_min))/(2γ*) (3.7) (§3.1).
- [V] Prop 3.4 (non-reversible). For uniformly ergodic chains γ_ps ≥ (1 − ε)/τ(ε), so γ_ps ≥ 1/(2t_mix) (3.9). For any initial law, d_TV(qPⁿ, π) ≤ ½(1 − γ_ps)^{(n − 1/γ_ps)/2}√(N_q − 1) (3.10).
- [V] The proof of (3.10) applies Fill 1991 Thm 2.7 to M = (P*)^kP^k: d_TV(qPⁿ, π) ≤ ½(1 − γ((P*)^kP^k))^{⌊n/k⌋/2}√(N_q − 1) for **every** k, then chooses k optimally (§5.2).
- [V] Thm 3.5 (reversible, stationary): Var_π[Σf(X_i)] ≤ 2nV_f/γ (3.14) and |Var − nσ²_as| ≤ 4V_f/γ² (3.15). Time-dependent sums satisfy Var ≤ (2/γ*)ΣVar(f_i) (3.16). Remark 3.6 shows with a periodic 2-state chain that γ* cannot be replaced by γ for time-dependent sums (§3.2). [P] for the displays.
- [V] Thm 3.7 (non-reversible, stationary, γ_ps > 0). [P] for the displays: Var_π[Σf(X_i)] ≤ 4nV_f/γ_ps (3.18); |Var − nσ²_as| ≤ 16V_f/γ_ps² (3.19); time-dependent sums Var ≤ (4/γ_ps)ΣVar(f_i) (3.20) (§3.2).
- [V] **Green-operator bound** (proof of (3.19)): ‖(I − (P − π))⁻¹‖_{2,π} ≤ 2/γ_ps. [P] via Σ_i‖(P − π)^i‖ ≤ kΣ_i‖(P − π)^k‖^i = k/(1 − √(1 − γ((P*)^kP^k))) ≤ 2k/γ((P*)^kP^k) (§5.2).
- [V] Thm 3.9 (reversible Bernstein, |f − E_πf| ≤ C, "n is even, or Ω is finite"). [P] for the displays: P_π(|S − ES| ≥ t) ≤ 2exp(−t²/(2n(σ²_as + 0.8V_f) + 10tC/γ)) (3.20) and ≤ 2exp(−t²γ/(4nV_f + 10tC)) (3.21). Time-dependent sums: 2exp(−t²(2γ* − γ*²)/(8V_{S′} + 20tC)) (3.22). Odd n via (3.23)–(3.24) with (t − C)₊. The n-even restriction is the v5 change (§3.2).
- [V] Thm 3.11 (**non-reversible Bernstein**, stationary, every n): P_π(|S − ES| ≥ t) ≤ 2exp(−t²γ_ps/(8(n + 1/γ_ps)V_f + 20tC)) (3.25); [P] the exponent's numerator t²γ_ps is read from a garbled display. Time-dependent sums (3.26) carry 20tC·M/k_ps. Proof: Janson's trick splits the chain into k_ps interleaved P^{k_ps}-chains, then Lemma 5.2 (non-reversible half, all n) and the perturbation bound (5.7) are applied to the self-adjoint (P*)^kP^k (§3.2, §5.2).
- [V] Prop 3.15 (non-stationary; any homogeneous chain with stationary π, **no gap needed**): P_q(g(X₁..X_n) ≥ t) ≤ N_q^{1/2}·[P_π(g ≥ t)]^{1/2} (3.27). With burn-in t₀: the same with N_{qP^{t₀}} (3.28), and P_q(h(X_{t₀+1}..X_n) ≥ t) ≤ P_π(h(X_{t₀+1}..X_n) ≥ t) + d_TV(qP^{t₀}, π) (3.29). Proof: change of measure and Cauchy–Schwarz (§3.3, §5.2).
- [V] Prop 3.16: N_{qP^{t₀}} ≤ 1 + (N_q − 1)(1 − γ*)^{2t₀} for reversible chains (3.30) and ≤ 1 + (N_q − 1)(1 − γ_ps)^{2(t₀ − 1/γ_ps)} for non-reversible ones (3.31). Uniformly ergodic chains: d_TV ≤ 2^{−⌊n/t_mix⌋} (3.32) (§3.3).
- [V] Prop 3.17: truncation for unbounded summands, by a coupling argument. Remark 3.18 points to a counterexample (Paulin 2014): unbounded summands cannot have independent-type concentration (§3.3).
- [V] McDiarmid (Cor. 2.11) is in terms of τ(ε) / t_mix, which is finite iff the chain is uniformly ergodic (§1.1, §2).
- [V] Literature (§4): regeneration/minorisation approaches (Glynn–Ormoneit 2002; Douc et al. 2011; Adamczak–Bednorz 2012) cover non-geometrically-ergodic chains, with less explicit constants.
- [D] 𝕋² instance, N₀ = 1, c = 1 − 23/2640 = 2617/2640:
  - γ_ps ≥ 1 − c² = 120911/6969600 ≈ 0.017348, so 1/γ_ps ≤ 57.64;
  - variance factor 4/γ_ps ≤ 230.57 per unit nV_f, against the direct (1 + c)/(1 − c) = 228.57;
  - Green bound 2/γ_ps ≤ 115.28, against the direct Σ‖P₀ⁿ‖ ≤ 1/(1 − c) = 2640/23 ≈ 114.78;
  - Bernstein: P_λ(|S − ES| ≥ t) ≤ 2exp(−0.017348·t²/(8(n + 57.64)V_f + 20tC));
  - for a density ≤ M, N_q ≤ M (∫h² ≤ M∫h), so the non-stationary version is √M·[2exp(…)]^{1/2}.

## Verified quotes
> "arXiv:1212.2015v5 [math.PR] 13 Nov 2018"

> "In the case of non-reversible chains, we introduce a new quantity called the “pseudo spectral gap”, and show that it plays a similar role for non-reversible chains as the spectral gap plays for reversible chains."

> "Note that in the previous versions of this manuscript, and also in the published version Paulin (2015), the proofs of Bernstein’s inequalities for Markov chains on general state spaces were based on the same argument as Theorems 1.1 and 1.5 on pages 100-101 of Lezaud (1998b). This argument is unfortunately incomplete, as pointed out by the papers Fan, Jiang and Sun (2018) and Jiang, Sun and Fan (2018). Here we present a correction."

> "is a time homogenous, φ-irreducible, aperiodic Markov chain. We assume that its state space is a Polish space Ω, and that it has a Markov kernel P (x, dy) with unique stationary distribution π."

> "More generally, let X1 , . . . Xn be a stationary Markov chain with Polish state space Ω, and stationary distribution π (we do not assume"

> "For both reversible, and non-reversible chains, we define the absolute spectral gap as"

> "We define a new quantity, called the pseudo spectral gap of P , as"

> "where γ((P ∗ )k P k ) denotes the spectral gap of the self-adjoint operator (P ∗ )k P k ."

> "In these examples, the spectral gap of the multiplicative reversiblization is 0, but the pseudo spectral gap is positive."

> "Let kps be the smallest positive integer such that kps γps = γ (P ∗ )kps P kps ="

> "If q is localized on x, that is, q(x) = 1, then Nq = 1/π(x)."

> "Proposition 3.4 (Relation between mixing time and pseudo spectral gap). For uniformly ergodic chains"

> "(1 − γps )(n−1/γps )/2 · Nq − 1"

> "Now using Theorem 2.7 of Fill (1991) with M = (P ∗ )k P k , we obtain"

> "(1 − γ((P ∗ )k P k ))bn/kc/2 · Nq − 1."

> "Finally, we choose the k such that γ((P ∗ )k P k ) = kγps , then"

> "Theorem 3.7 (Variance bound for non-reversible chains). Let X1 , . . . , Xn be a stationary Markov chain with pseudo spectral gap γps > 0."

> "For empirical sums, the bound depends on the spectral gap, while for more general sums, on the absolute spectral gap."

> "Optimizing in k gives k(I − (P − π))−1 k2,π ≤ 2/γps , and (3.19) follows."

> "Suppose that n is even, or Ω is finite."

> "The only difference with the way this theorem was stated in the previous arXiv version and in Paulin (2015) is the assumption that n is even in general state spaces in (3.20) and (3.21)."

> "Theorem 3.11 (Bernstein inequality for non-reversible chains). Let X1 , . . . , Xn be a stationary Markov chain with pseudo spectral gap γps ."

> "8(n + 1/γps )Vf + 20tC"

> "Our first two propositions in this section generalise these bounds to the non-stationary case, when X1 ∼ q for some distribution q"

> "Pq (g(X1 , . . . , Xn ) ≥ t) ≤ Nq1/2 · [Pπ (g(X1 , . . . , Xn ) ≥ t)]"

> "Pq (h(Xt0 +1 , . . . , Xn ) ≥ t) ≤ Pπ (h(Xt0 +1 , . . . , Xn ) ≥ t)+dTV qP t0 , π ."

> "and then applying Cauchy-Schwartz inequality."

> "NqP t0 ≤ 1 + (Nq − 1) · (1 − γ ∗ )2t0 ,"

> "NqP t0 ≤ 1 + (Nq − 1) · (1 − γps )2(t0 −1/γps ) ."

> "(or equivalently, tmix is finite) is equivalent to the uniform ergodicity of the chain"

> "The second popular approach in the literature is by regeneration-type minorisation conditions, see Glynn and Ormoneit (2002) and Douc et al. (2011) for Hoeffding-type inequalities"

## Methods and evidence
- Data / setting: time-homogeneous chains on Polish spaces with a stationary π. Operators act on the complex L²(π). Stationary start in Thms 3.5–3.11; non-stationary starts via Props 3.15–3.16.
- Baselines: Lezaud 1998a (Chernoff/Bernstein, finite); Gillman 1998; León–Perron 2004; Marton 1996–2003, Samson 2000, Chazottes et al. 2007, Kontorovich–Ramanan 2008 (McDiarmid-type); Glynn–Ormoneit 2002, Douc et al. 2011, Adamczak–Bednorz 2012 (regeneration).
- Evaluation: proofs only. Examples: hypothesis testing for coin tossing, where γ_ps > 0 but γ(P*P) = 0; a vineyard model with time-discounted sums; TV distance of the empirical measure.
- Artifacts: none.

## Limitations and caveats
- **Version.** The published EJP proofs of the general-state Bernstein bounds are incomplete by the author's own account. Only v5's corrected statements (reversible Bernstein: n even or Ω finite) should be cited, and v5 is unrefereed.
- **Assumption 3.1** (φ-irreducible, aperiodic, unique π) is formally false for EGF. The kernels are atomic on non-atomic λ, so there is no φ-irreducibility. For linear maps with zero translation, δ₀ is a second invariant law. The reader's audit finds the spectral proofs do not use these hypotheses, so they are removable for §3's L² results. This is [P], not stated by the author.
- All mixing-time relations (Props 3.3–3.4 lower bounds on γ*, γ_ps; t_mix upper bounds; (3.32)) and the McDiarmid inequality need **uniform ergodicity** or finite Ω. For EGF, d_TV(Pⁿ(x, ·), λ) = 1 for all x and n, so τ(ε) = ∞ and these are vacuous. γ_ps must instead be bounded from the norm, as in the [D] above.
- The non-stationary transfer (3.27) costs a **square root of the tail** (the exponent is halved) and a factor N_q^{1/2}. For a bounded density, Fan's Hölder at p = ∞ ([[fan2018hoeffding]] Thm 2.3) costs only ‖dν/dπ‖_∞ and keeps the exponent.
- For a norm-gap chain, the detour through γ_ps loses a little against direct bounds: 4/γ_ps vs (1 + c)/(1 − c), and (1 − γ_ps)^{(n − 1/γ_ps)/2} vs cⁿ (≈ 1.66× at the 𝕋² constant, [D]).
- Abstract vs theorems: the abstract's claims (McDiarmid with mixing-time constants; variance/Bernstein bounds; γ_ps plays the role of γ) match §2–3 of v5. `claims_exceed_evidence = false` for v5. For the published version the general-state Bernstein claim was not proved at publication.

## Relevance to the questions
- **(ix) Q9 trajectory length.**
  - (a) **Green / Poisson in L²**: ‖(I − (P − π))⁻¹‖_{2,π} ≤ Σ_i‖(P − π)^i‖ ≤ k/(1 − ‖P^k − π‖) ≤ 2k/γ((P*)^kP^k). The middle form is GFNBounds' B̂ ≤ N₀/(1 − c) (V3: 2640/23 at N₀ = 1). [P], proof of (3.19). The bound is in L² only; nothing on L^∞ or weighted norms.
  - (b) **Mixing from an L² initial law, non-reversible**: (3.10) and its proof line d_TV(qPⁿ, π) ≤ ½(1 − γ((P*)^kP^k))^{⌊n/k⌋/2}√(N_q − 1) = ½‖P^k|L²₀‖^{⌊n/k⌋}‖dq/dπ − 1‖₂ ([D] with the identity above). At k = N₀ this is **V1** (for probability initial laws; the general mean-zero φ is the same computation). It is published, via Fill 1991 Thm 2.7 ([V] quote).
  - (c) Gap notions: γ_ps relates to the singular values of P^k, i.e. ‖P^k|L²₀‖, and is controlled by a norm/power contraction ([D] above). It is not controlled by a one-sided Rayleigh bound alone.
  - No stopping rules, exit frequencies or access times. Points are excluded as initial laws on non-atomic spaces (N_q = 1/π(x) = ∞).
  - The method needs no minorization or finiteness for (a)–(b) and survives atomic kernels. Irreducibility is assumed but, per the audit, not used.
- **(x) Q10 sample complexity.**
  - Bernstein (3.25) and variance (3.18) for **non-reversible, general-state** chains through γ_ps. EGF instance in Key points: 1/γ_ps ≤ 57.64 and 4/γ_ps ≤ 230.57. Hypotheses: stationary start (Thms 3.7, 3.11); non-stationary via (3.27)/(3.28) with N_q ≤ M for f_init ≤ M, or via (3.29) with a TV burn-in term; the gap is γ_ps, bounded below by (1 − c²)/N₀ ([D]).
  - Being Bernstein-type, it uses V_f = Var_π f rather than the range, which is better than [[fan2018hoeffding]] for low-variance f, at the cost of a subexponential 20tC term.
  - Truncation of unbounded summands (Prop 3.17), not of time. Nothing on path buffers, importance weights, cross-entropy or GFlowNets.
- **(xi) Q11 / Lean.**
  - Provable from Mathlib:
    - the definition of γ_ps and the [D] lower bound γ_ps ≥ (1 − ‖P^{N₀}|L²₀‖²)/N₀ (C*-identity `ContinuousLinearMap.norm_adjoint_comp_self`, on the Hilbert space L²₀);
    - the variance bound (3.18), from the covariance identity and geometric sums;
    - Prop 3.15 (change of measure plus Cauchy–Schwarz, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`);
    - the Neumann-series Green bound (`NormedRing.inverse_one_sub`, `summable_geometric_of_lt_one`), which is the GFNBounds `lem_sigma_mixing` argument.
  - The Bernstein bound (3.25) needs Kato-type resolvent perturbation ((5.7), Lemma 5.3). **Carry it as a named cited Prop**, hypotheses: stationary chain, Polish Ω, γ_ps > 0, |f − π f| ≤ C; conclusion: (3.25).
  - V1 confirmed ([D] from the (3.10) proof line, [V] quote). V3: Green/B̂ form confirmed ([P]). V2 and V4 silent.
  - V5: (3.5) rearranges to τ(ε) ≥ log(1/ε)(1/γ* − 1) ([D]): for reversible uniformly ergodic chains, the mixing time is at least relaxation time × log(1/ε). This is the order of V2, but the hypothesis fails for EGF.

## Contradictions and tensions
- [[fan2018hoeffding]]:
  - (a) Fan et al. call Paulin 2015's general-state proofs incomplete. v5 agrees and corrects them (n even for reversible Bernstein), and JMLR's footnote 3 acknowledges the correction. Resolved in v5.
  - (b) **Terminology clash**: Paulin's "absolute spectral gap" γ* is spectral-radius-based, Fan's is norm-based. They coincide for reversible P only.
  - (c) For EGF's norm gap the coefficients nearly agree: Fan's Hoeffding factor α(c) = 228.57 on (b − a)²/4, Paulin's 4/γ_ps ≤ 230.57 on V_f.
- [[rudolf2012explicit]]: Rudolf's non-reversible MSE 2‖f‖²/(n(1 − β)) and Paulin's 4nV_f/γ_ps agree in order. With γ_ps ≥ (1 − β)(1 + β), 4/γ_ps ≤ 4/((1 − β)(1 + β)) ≈ 2/(1 − β) as β → 1 ([D]).
- [[chatterjee2025spectral]] surveys γ_ps (§1.9) with γ ≥ ½γ_ps for its singular-value gap; consistent.
- [[kontoyiannis2011geometric]]: KM's "L² spectral gap" is Paulin's γ* (spectral radius) under the same ψ-irreducibility/aperiodicity assumptions. Paulin does not use γ* for non-reversible bounds, because it does not control norms, which is KM's point too. Consistent.
- [[roberts1997geometric]]: (3.6) is RR Thm 2(iv)'s TV bound ½‖µ − π‖₂ρⁿ for reversible chains. (3.10) is its non-reversible substitute.
- [[karayel2025derandomization]]: the formal Chernoff bound for expander walks is the finite, reversible special case. No formal γ_ps exists anywhere in the KB.
- [[beveridge2010exit]] (finite chains): 1/(1 − λ₂) ≤ T_reset. Same direction as (3.5)/(3.7), relaxation time ≲ mixing-type times; no conflict.

## Open questions
- Is there a Bernstein inequality stated directly in the norm gap λ = ‖P|L²₀‖ for non-reversible general-state chains, without γ_ps? (Lead: Jiang–Sun–Fan 2018.)
- Can (3.27)'s square-root loss be avoided for bounded initial densities in a Bernstein-type bound? Hölder with p = ∞, as in Fan, suggests yes.
- Are Assumption 3.1's φ-irreducibility and uniqueness used anywhere in §3 beyond the mixing-time relations?

## Leads for next round
- term: pseudo spectral gap; multiplicative reversiblization; Marton coupling; asymptotic variance σ²_as; Janson's trick (Janson 2004); χ² initial distance N_q; time-discounted sums.
- cited: Lezaud 1998a (Chernoff-type bound for finite Markov chains, AAP 8) and 1998b (thesis, pp. 100–101, the incomplete argument); Fill 1991 (eigenvalue bounds for non-reversible chains, Thm 2.7 and (2.11) p. 68); Jiang, Sun & Fan 2018 (Bernstein for general Markov chains); Gyori & Paulin 2014 (MCMC error bounds via these inequalities); Paulin 2013 (Glauber dynamics with systematic scan, Curie–Weiss); Paulin 2014 (continuous time; counterexample for unbounded sums); Janson 2004; Marton 2003; Chazottes et al. 2007; Kontorovich & Ramanan 2008; Glynn & Ormoneit 2002; Douc et al. 2011; Adamczak & Bednorz 2012; Roberts & Rosenthal 2004; Ollivier 2009 (Prop. 30).
- author: Daniel Paulin; Pascal Lezaud; Katalin Marton.
