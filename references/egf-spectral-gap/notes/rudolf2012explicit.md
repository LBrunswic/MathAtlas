# rudolf2012explicit — Explicit error bounds for Markov chain Monte Carlo

Daniel Rudolf
Dissertationes Mathematicae 485 (2012) · doi:10.4064/dm485-0-1 · arXiv:1108.3201 · `pdf/rudolf2012explicit.pdf`. **The archived file is arXiv v2 (16 Nov 2013)**; it was not compared with the typeset DM version.

**Tier: T1** — a peer-reviewed monograph (Dissertationes Math.), 107 citations. Its L^p interpolation (Lemma 3.16, Prop. 3.17) is used as a building block by [[fan2018hoeffding]] (App. B.2), and its MSE bounds are a standard explicit reference. The non-reversible results are elementary (Cauchy–Schwarz, Hölder, Riesz–Thorin). The reader re-derived Prop. 3.28 and the r = 2 case of Lemma 3.30.
**Relevance: 3** — Q10 (row 9): an explicit MSE bound with burn-in under the **norm** L² gap, **without reversibility**, from an L² initial density, for bounded f (p = ∞). Q9 (row 4): L² gap ⇒ L^p decay by interpolation for p < ∞, and an L^∞ identity showing that EGF can have **no** L^∞ rate.
**Read:** §1, §3.1–3.3 and §3.5 in full; §2 (finite state spaces) and §4 (log-concave and convex-body applications) skimmed.

## Summary
The monograph proves non-asymptotic mean-square-error bounds for the MCMC estimator S_{n,n₀}(f) = n⁻¹Σ_{j=1}^n f(X_{j+n₀}) of π(f) on general state spaces. Two regimes are treated. (i) Reversible, L¹-exponentially convergent (equivalently π-a.e. uniformly ergodic) chains get bounds in ‖f‖₂, with exact asymptotics (1 + Λ)/(1 − Λ). (ii) Chains with an **L² spectral gap** β = ‖P|L²₀‖ < 1, not necessarily reversible, get bounds in ‖f‖_p for p > 2. In both, an exact decomposition separates the stationary error e_π(S_n, f)² from a bias term driven by dν/dπ − 1. Hölder and Riesz–Thorin interpolation make that term decay like β^{n₀}. An explicit burn-in recipe n₀ ≈ log(C_ν)/log(1/β) yields MSE ≤ 2/(n(1 − β)) + 2/(n²(1 − β)²). Section 3.1 relates the convergence notions: the L² gap, L^p-exponential convergence, uniform ergodicity, and the identity ‖Pⁿ − S‖_{L^∞→L^∞} = 2 ess sup TV.

## Key points
- [V] Version: arXiv v2, 16 Nov 2013 (header).
- [V] Def. 3.10: the "(absolute) L²-spectral gap" is 1 − β with β = ‖P‖_{L²₀→L²₀} < 1, a **norm** notion. For reversible P, β = max{Λ, |λ|} with Λ, λ the extremes of spec(P|L²₀) (§3.1).
- [V] Prop. 3.12: an L² gap gives L²-geometric ergodicity, ‖νPⁿ − π‖₂ ≤ βⁿ‖ν − π‖₂, with no reversibility. Prop. 3.13: under reversibility the two are equivalent (citing Roberts–Rosenthal 1997) (§3.1).
- [V] Lemma 3.16: ‖Pⁿ‖_{L²₀→L²₀} = ‖Pⁿ − S‖_{L²→L²} ≤ βⁿ, with equality βⁿ when P is normal. For p ∈ [1, ∞], ‖Pⁿ‖_{L^p₀} ≤ ‖Pⁿ − S‖_{Lp→Lp} ≤ 2‖Pⁿ‖_{L^p₀} (§3.1).
- [V] Prop. 3.17: an L² gap implies L^p-exponential convergence for all p ∈ (1, ∞), by Riesz–Thorin between L² (norm βⁿ) and L¹ or L^∞ (norm ≤ 2). [P] for the display (3.7): ‖Pⁿ − S‖_{Lp→Lp} ≤ 2^{2/p}β^{2n(p−1)/p} for p ∈ (1, 2), and ≤ 2^{2(p−1)/p}β^{2n/p} for p ∈ [2, ∞) (§3.1).
- [V] Corollary 3.15: L^p-exponential convergence with (α, M) gives ‖νPⁿ − π‖_q ≤ M‖ν − π‖_q αⁿ, through ((Pⁿ)* − S)(dν/dπ − 1) (§3.1).
- [V] Prop. 3.19: if P is **normal** and L¹- or L^∞-exponentially convergent with (α, M), then β ≤ √α (§3.1).
- [V] Prop. 3.23: ‖Pⁿ − S‖_{L∞→L∞} = 2 ess sup_x ‖Kⁿ(x, ·) − π‖_tv. So π-a.e. uniform ergodicity with (α, M) ⇔ L^∞-exponential convergence with (α, 2M) (§3.1).
- [V] Prop. 3.24 (reversible): L¹-exponential ⇔ L^∞-exponential ⇔ π-a.e. uniform ergodicity, and each gives β ≤ α. An L² gap does not imply uniform ergodicity (citing Mengersen–Tweedie 1996). Figure 2 marks which implications need reversibility (§3.1).
- [V] Prop. 3.26 / Cor. 3.27 (reversible, stationary start; Λ < 1 suffices, an absolute gap is not needed). [P] for the formulas: e_π(S_n, f)² = n⁻²⟨W(n, P)g, g⟩, with W(n, α) = (n(1 − α²) − 2α(1 − αⁿ))/(1 − α)² and g = f − S(f). Also sup_{‖f‖₂≤1} e_π(S_n, f)² = (1 + Λ)/(n(1 − Λ)) − 2Λ(1 − Λⁿ)/(n²(1 − Λ)²) ≤ 2/(n(1 − Λ)) (§3.2).
- [V] Prop. 3.28 (**not reversible**, stationary start, L² gap): e_π(S_n, f)² ≤ 2‖f‖₂²/(n(1 − β)), proved by Cauchy–Schwarz on ⟨g, P^{i−j}g⟩. [P] for the display (3.16) (§3.2).
- [D] The proof actually gives e_π(S_n, f)² ≤ W(n, β)n⁻²‖g‖₂² ≤ ((1 + β)/(n(1 − β)))·Var_π(f), since W(n, β) ≤ n(1 + β)/(1 − β). This is the **variance inflation factor (1 + β)/(1 − β)**.
- [V] Prop. 3.29: an exact decomposition for any initial ν with dν/dπ ∈ L^{r/(r−1)} and f ∈ L^{2r}, r ∈ [1, 2]. [P] for the display (3.17): e_ν(S_{n,n₀}, f)² = e_π(S_n, f)² + n⁻²Σ_j L_{j+n₀}(g²) + 2n⁻²Σ_{j<k} L_{j+n₀}(gP^{k−j}g), where L_i(h) = ⟨(P^i − S)h, dν/dπ − 1⟩ (§3.2).
- [V] Lemma 3.30: |L_k(h)| ≤ 2^{2/r}β^{2k(r−1)/r}‖dν/dπ − 1‖_{r/(r−1)}‖h‖_r for r ∈ (1, 2]. For r = 2 the direct bound β^k‖dν/dπ − 1‖₂‖h‖₂ "is by a factor of two better" (§3.2).
- [V] Theorem 3.41 (**L² gap, no reversibility**; p ∈ (2, ∞], f ∈ L^p, ν ∈ M_{max{2, p/(p−2)}}). [P] for the display: e_ν(S_{n,n₀}, f)² ≤ e_π(S_n, f)² + (64p‖f‖_p²/(n²(p − 2)(1 − β)²))·B, where B = β^{2n₀(p−2)/p}‖dν/dπ − 1‖_{p/(p−2)} for p ∈ (2, 4) and B = β^{n₀}‖dν/dπ − 1‖₂ for p ∈ [4, ∞]. Here e_π(S_n, f)² ≤ 2‖f‖_p²/(n(1 − Λ)) if K is reversible and 2‖f‖_p²/(n(1 − β)) otherwise, and lim n·e_ν² = lim n·e_π² (§3.2). At p = ∞ the factor 64p/(p − 2) is read as its limit 64. Lemma 3.40's V(β, n, p) ≤ 64p/((p − 2)(1 − β)²) is stated for p ∈ (2, ∞].
- [V] §3.5: "positive semi-definiteness and reversibility is not needed in Theorem 3.41". An L² gap suffices.
- [V] Remark 3.42: replacing L¹-exponential convergence by an L² gap costs a bound in ‖f‖_p with p > 2. The bound blows up as p → 2, and the initial-law term vanishes for a stationary start.
- [V] Theorem 3.45(ii) (burn-in, L² gap): let n₀(p) be the smallest integer ≥ (1/log(β⁻¹))·{(p/(2(p − 2)))·log((32p/(p − 2))‖dν/dπ − 1‖_{p/(p−2)}) for p ∈ (2, 4); log(64‖dν/dπ − 1‖₂) for p ∈ [4, ∞]}. Then sup_{‖f‖_p≤1} e_ν(S_{n,n₀(p)}, f)² ≤ 2/(n(1 − β)) + 2/(n²(1 − β)²). [P] for the display. Also log(β⁻¹) ≥ 1 − β (§3.3).
- [V] Thm 3.34 / 3.45(i) (reversible, L¹-exponentially convergent with (α, M), ν ∈ M_∞). [P] for the display: e_ν² ≤ 2‖f‖₂²/(n(1 − Λ)) + 2M‖dν/dπ − 1‖_∞α^{n₀}‖f‖₂²/(n²(1 − α)²), and with n₀ = ⌈log(M‖dν/dπ − 1‖_∞)/log(α⁻¹)⌉ the bound is 2/(n(1 − α)) + 2/(n²(1 − α)²). Remark 3.33: for a normal non-reversible P, substitute √α (§3.2–3.3).
- [V] Cor. 3.37 / Remark 3.38 (reversible, L¹-exponential): lim_n n·sup_{‖f‖₂≤1} e_ν² = (1 + Λ)/(1 − Λ), with matching lower and upper bounds. The factor (1 + Λ)/(1 − Λ) is attained (§3.2).
- [V] §3.5 situates the results: the Lovász–Simonovits conductance bound e_π² ≤ 4‖f‖₂²/(φ²n) (reversible, positive semi-definite); Belloni–Chernozhukov's warm-start TV bound; Łatuszyński–Niemiro (V-uniform ergodicity); Joulin–Ollivier (Ricci curvature, 1 − β ≥ κ). Exponential (Hoeffding/Chernoff) inequalities are said to be better than MSE + Chebyshev for confidence estimates.
- [D] **No L^∞ (or L¹) rate for EGF.** For EGF, Kⁿ(x, ·) is finitely supported and λ is non-atomic, so ‖Kⁿ(x, ·) − λ‖_tv = 1 for every x. Prop. 3.23 then gives ‖Pⁿ − S‖_{L∞→L∞} = 2 for every n. The transfer operator L has kernel Σαᵢδ_{Φᵢ⁻¹x}, also atomic, so ‖Lⁿ − S‖_{L∞→L∞} = 2 too. By L¹–L^∞ duality, ‖Pⁿ − S‖_{L¹→L¹} = 2. EGF is therefore neither L¹- nor L^∞-exponentially convergent, and Thm 3.34 / 3.45(i) cannot apply.
- [D] 𝕋² instance, β ≤ c = 2617/2640:
  - 2/(1 − c) = 5280/23 ≈ 229.57 (Rudolf's constant); (1 + c)/(1 − c) = 5257/23 ≈ 228.57 (sharpened);
  - 2/(1 − c)² ≈ 26 350; 64/(1 − c)² ≈ 843 203; log(1/c) ≈ 0.0087503;
  - with ‖f‖_∞ ≤ 1 and ‖dν/dλ‖_∞ ≤ M, so ‖dν/dλ − 1‖₂ ≤ √(M − 1): burn-in n₀ = ⌈log(64√(M − 1))/log(1/c)⌉ = 476 (M = 2), 539 (M = 4), 631 (M = 16);
  - then MSE ≤ 229.57/n + 26 350/n², so RMSE ≤ ε needs n ≈ 229.6/ε² (≈ 2.30 × 10⁶ at ε = 0.01);
  - L^p decay of the transfer operator, e.g. ‖Lⁿ − S‖_{L⁴→L⁴} ≤ 2^{3/2}c^{n/2}.

## Verified quotes
> "arXiv:1108.3201v2 [math.PR] 16 Nov 2013"

> "If there exists an L2 -spectral gap, which is a weaker convergence property than uniform ergodicity, then we show an upper error bound with respect to kf kp for p > 2."

> "We provide and justify a recipe how to choose the burn-in period."

> "Then there exists an (absolute) L2 -spectral gap, if"

> "where the L2 -spectral gap is given by 1 − β."

> "An L2 -spectral gap implies L2 -geometric ergodicity."

> "Note that if P is a normal operator, i.e. P P ∗ = P ∗ P , then kP n kL0 →L0 = β n ,"

> "In a general setting it follows that an L2 -spectral gap implies Lp -exponential convergence for all p ∈ (1, ∞)."

> "The existence of an L2 -spectral gap, 1−β > 0, implies Lp -exponential convergence."

> "We apply Proposition A.4 (Interpolation Theorem of Riesz-Thorin)"

> "By an interpolation argument we get that L∞ -exponential convergence or L1 -exponential convergence imply an L2 -spectral gap if the Markov operator is normal."

> "Uniform ergodicity is closely related to L∞ -exponential convergence."

> "kP n − SkL∞ →L∞ = 2 ess sup kK n (x, ·) − πktv"

> "It is known that there are transition kernels where the Markov operators have an L2 spectral gap and the transition kernels are not uniformly ergodic, see [MT96]."

> "A solid line represents the implication without any assumption of reversibility. A dashed line represents the implication under the assumption of reversibility."

> "Corollary 3.27. Let (Xn )n∈N be a Markov chain with transition kernel K and initial distribution π, let K be reversible with respect to π and suppose that Λ < 1. Then"

> "Note that Proposition 3.26 holds already if Λ < 1. Hence an L2 -spectral gap is not necessary."

> "If the transition kernel K is not reversible but one has an L2 -spectral gap, then the following error bound can be shown."

> "Let f ∈ L2 and assume that there exists an L2 -spectral gap 1 − β > 0. Then"

> "For i, j ∈ N with j ≤ i we have by the Cauchy-Schwarz inequality (CS) that"

> "The error of a Markov chain Monte Carlo method with stationary initial distribution is related to the error with not necessarily stationary initial distribution."

> "This is by a factor ... of two better than (3.18), but not essentially different."

> "Note that it is not assumed that the Markov chain is reversible with respect to π."

> "Suppose that the Markov operator has an L2 -spectral gap, i.e. 1−β > 0."

> "64p kf kp"

> "Lemma 3.40. Let p ∈ (2, ∞] and 1 − β > 0. For all n ∈ N we obtain"

> "The estimate of eπ (Sn , f )2 follows by Proposition 3.28 and for a reversible transition kernel by Corollary 3.27."

> "The condition of the L1 -exponential convergence could be substituted by the existence of an L2 -spectral gap by paying the price of considering error bounds in terms of Lp -norms of the integrand for p ∈ (2, ∞]. If p converges to 2, then the bound goes to infinity."

> "(ii) Suppose that we have a Markov chain with Markov operator P which has an L2 spectral gap 1 − β > 0."

> "Claim (ii) is an application of Theorem 3.41."

> "and log(β −1 ) ≥ 1 − β. This can be used to"

> "Note that positive semi-definiteness and reversibility is not needed in Theorem 3.41. It is enough that there exists an L2 -spectral gap, i.e. 1 − β > 0."

> "Note that in Lemma 3.31 reversibility of K was essentially used to apply Proposition 3.24."

> "Let K be reversible with respect to π and L1 -exponentially convergent with (α, M ). Let f ∈ L2 and assume that the probability measure ν ∈ M∞ ."

> "However, exponential inequalities such as Hoeffding or Chernoff bounds for Markov chain Monte Carlo are better, see"

> "In this setting it is not assumed that the Markov chain is reversible with respect to π, we require hat π is the stationary distribution."

## Methods and evidence
- Data / setting: a general measurable state space with a stationary π. The Markov operator acts on L^p(π). The MSE e_ν(S_{n,n₀}, f) uses burn-in n₀ and initial law ν with dν/dπ in L^q.
- Baselines: Lovász–Simonovits 1993; Mathé 1999/2004; Rudolf 2009; Belloni–Chernozhukov 2009; Łatuszyński–Niemiro 2011; Joulin–Ollivier 2010; Aldous 1987; Niemiro–Pokarowski 2009.
- Evaluation: proofs. On finite state spaces (§2.4, §3.4), examples with all eigenpairs known compare the bounds with the exact error. In §3.3 a Maple optimisation of the burn-in (Table 1: C = 10³⁰, β ∈ {0.9, 0.99, 0.999}) confirms the n₀ recipe. §4 applies the bounds to the Metropolis ball walk (log-concave densities) and to hit-and-run (convex bodies).
- Artifacts: none.

## Limitations and caveats
- In the L²-gap regime the bound is in ‖f‖_p with p > 2, and fails as p → 2. For p = 2 with a non-stationary start, the monograph needs L¹-exponential convergence plus reversibility, which EGF lacks. For EGF's **bounded** f (p = ∞) this costs nothing.
- The constants of Thm 3.41 (64p/(p − 2), the factor 2 in 2/(n(1 − β))) are not sharp. The reader's r = 2 re-derivation ([D], (xi) below) gives (1 + β)/(1 − β) and a bias constant (1 + β)β^{n₀+1}‖g‖_∞‖g‖₂.
- Mean-square error only. Confidence bounds via Chebyshev scale like 1/δ, against log(1/δ) for Hoeffding ([[fan2018hoeffding]]); the author concedes this in §3.5.
- One chain, additive functionals of fixed f. No killed/stopped chains, no random horizon, no time-dependent weights.
- The exact asymptotics and lower bounds (Cor. 3.27, 3.37) need reversibility. For symmetric (inverse-closed, equal-weight) EGF families, P is self-adjoint and the stationary formula applies with Λ.
- Abstract vs theorems: "If there exists an L2-spectral gap … an upper error bound with respect to ‖f‖_p for p > 2" matches Thm 3.41. "For uniformly ergodic and reversible Markov chains … a lower and an upper error bound with respect to ‖f‖₂" matches Thm 3.34 and Remark 3.38. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(ix) Q9 trajectory length.**
  - (a) **V1.** Prop. 3.12 (‖νPⁿ − π‖₂ ≤ βⁿ‖ν − π‖₂, any chain) with Lemma 3.21 (‖ν − µ‖_tv = ½‖ν − µ‖₁ ≤ ½‖ν − µ‖₂) gives V1 at N₀ = 1. Applied to P^{N₀}, it gives the general V1, TV ≤ ½‖φ‖₂c^{⌊n/N₀⌋} ([D]; the L¹ ≤ L² step is Cauchy–Schwarz on a probability space).
  - (b) **Row 4(a), confirmed:** an L² gap gives L^p decay for every p ∈ (1, ∞), ‖Pⁿ − S‖_{Lp→Lp} ≤ 2^{2(p−1)/p}β^{2n/p} for p ≥ 2 (Prop. 3.17, [P] constants). It applies to the transfer operator L as well, since L is the Markov operator of the λ-invariant reversed kernel.
  - (c) **Row 4(b), confirmed** ([D] via Prop. 3.23 + atomic kernels): ‖Pⁿ − S‖_{L∞→L∞} = ‖Lⁿ − S‖_{L∞→L∞} = 2 for all n, so **no L^∞ rate exists for EGF**. In particular the Neumann series Σₙ(Lⁿ − S) does not converge in L^∞ operator norm. Any L^∞ lower bound on the Green function Gφ (exact flow matching, the round's guiding lead) must use the structure of φ, not an operator bound. This supports the `[D]` lead that an L² gap cannot give the non-negative exact outflow. Prop. 3.19 (normal P: L^∞-exponential ⇒ L² gap) is a converse that is vacuous for EGF.
  - (d) The burn-in n₀ ≈ log(64‖dν/dπ − 1‖₂)/log(1/β) is an explicit time to forget an L² initial law.
  - Nothing on stopping rules, exit frequencies or access times. The method needs no minorization, irreducibility, finiteness or reversibility for Prop. 3.12, Prop. 3.17, Prop. 3.28, Prop. 3.29, Lemma 3.30 and Thm 3.41, so it survives atomic kernels on non-atomic λ.
- **(x) Q10 sample complexity.**
  - Hypothesis check for EGF:
    - invariant π = λ ✓;
    - norm gap β ≤ 2617/2640 ✓ (exactly Def. 3.10's notion);
    - non-reversible ✓ (Thm 3.41, "otherwise" branch);
    - general state space ✓;
    - f bounded ⇒ p = ∞ ✓;
    - initial density ≤ M ⇒ ν ∈ M₂ with ‖dν/dλ − 1‖₂ ≤ √(M − 1) ✓ (for p ≥ 4 only L² is needed);
    - L¹/L^∞-exponential convergence ✗, so the ‖f‖₂ regime is unavailable.
  - Exact statement and 𝕋² numbers are in Key points: MSE ≤ 229.57/n + 26 350/n² after n₀ = 476–631 burn-in steps, and a variance inflation factor (1 + c)/(1 − c) ≈ 228.6.
  - Truncation, path buffers, importance weights, cross-entropy, GFlowNets: nothing. For v2's 2B **i.i.d.** paths the MSE is just Var(path functional)/(2B); Rudolf matters for the variance of a **single path's** average, which is what bounds the variance of the path functional.
  - Lower bound: Cor. 3.27/3.37 show that the factor (1 + Λ)/(1 − Λ) is attained (reversible), so Θ(1/((1 − Λ)ε²)) samples are necessary in the worst case over ‖f‖₂ ≤ 1. This is a V5-type sharpness statement for sample complexity, not for E τ.
- **(xi) Q11 / Lean.** This is **the bound to carry first.** Thm 3.41 at p = ∞ needs only L² operator norms, Cauchy–Schwarz and geometric sums. The p ∈ [4, ∞] branch uses r = 2 in Lemma 3.30, so **no Riesz–Thorin**, which is absent from Mathlib at fabf563a (grep for Riesz–Thorin/Marcinkiewicz finds nothing).
  - Statement for Lean, hypotheses: (S, λ) a probability space; K a Markov kernel with λK = λ; β := ‖P|L²₀(λ)‖ < 1; f bounded measurable, g = f − λ(f); X a chain with X₀ ∼ ν, where dν/dλ ∈ L²(λ).
  - Conclusion: E_ν|n⁻¹Σ_{j=1}^n f(X_{j+n₀}) − λ(f)|² ≤ ((1 + β)/(n(1 − β)))‖g‖₂² + ((1 + β)β^{n₀+1}/(n²(1 − β)²))‖g‖_∞‖g‖₂‖dν/dλ − 1‖₂. This is the [D] sharpening of Thm 3.41, via Prop. 3.29 and Lemma 3.30's r = 2 remark, and is ≤ Rudolf's 2/(n(1 − β)) + 64β^{n₀}‖dν/dλ − 1‖₂/(n²(1 − β)²) for ‖f‖_∞ ≤ 1 up to the ‖g‖ ≤ 2‖f‖ conversion.
  - Mathlib pieces:
    - `MeasureTheory.Lp` and the L² inner product;
    - operator norm on the closed subspace L²₀;
    - `real_inner_le_norm`;
    - the covariance identity (Lemma 3.25): `ProbabilityTheory.Kernel.traj` (Mathlib/Probability/Kernel/IonescuTulcea/Traj.lean), or, for EGF, a finite sum over words of the maps Φᵢ;
    - Chebyshev `ProbabilityTheory.meas_ge_le_variance_div_sq` for the tail.
  - V1 confirmed for N₀ = 1 ([D] from Prop. 3.12 + Lemma 3.21). V3: the 𝕋² numbers above. V2 and V4 silent. V5: MSE sharpness only.

## Contradictions and tensions
- [[fan2018hoeffding]] uses Lemma 3.16 / Prop. 3.17 for its burn-in constant C_p; consistent. Fan's exponential tail has the same (1 + β)/(1 − β) factor as the sharpened MSE.
- [[paulin2012concentration]]: the same order of variance bound (4/γ_ps ≤ 4/((1 − β)(1 + β)), [D]). Terminology: Rudolf's "(absolute) L²-spectral gap" is the **norm**; Paulin's γ* is spectral-radius-based.
- [[roberts1997geometric]]: Prop. 3.13 is RR Thm 2.1 (reversible). Prop. 3.12 is RR's reversibility-free direction (ii) ⇒ (i). Consistent.
- [[kontoyiannis2011geometric]]: KM's L^V_∞ gap ⇔ geometric ergodicity is the weighted analogue of Prop. 3.23 (V ≡ 1: L^∞ ⇔ uniform ergodicity). Both are pointwise-TV notions that fail for EGF; no conflict.
- [[rudolf2018perturbation]] (same author) works with Wasserstein/V-uniform (pointwise) ergodicity, which fails for EGF in TV. The present monograph's L² regime is the one that applies; no conflict.
- [[chatterjee2025spectral]]: the stationary ergodic-average bound Δₙ ≤ √(4τ/n) (finite chains, singular-value gap γ ≥ 1 − β) gives MSE ≤ 4/(n(1 − β)). That is twice Rudolf's 2/(n(1 − β)) and about twice the sharpened (1 + β)/(n(1 − β)) ([D]); consistent.
- [[karayel2025derandomization]]: formal (Isabelle) concentration exists only for finite expander walks. No formal MCMC MSE bound is in the KB.
- [[lei2026stable]]: agrees that the i.i.d.-path estimate is a plain empirical mean; Rudolf adds the within-path correlation factor.

## Open questions
- An MSE bound for the **killed** chain Σ_{t<τ} g(X_t) (EGF sampler) in terms of β and the killing rate.
- Can Lemma 3.39's bias constant 64 be replaced by the r = 2 constant (1 + β)‖g‖_∞‖g‖₂, as the reader's derivation suggests, for all p ≥ 4?
- For p = 2 (f ∈ L² only) and an L² initial density under only an L² gap: is any non-asymptotic MSE bound possible? Rudolf's route needs L¹ control of g², which EGF lacks.

## Leads for next round
- term: (absolute) L²-spectral gap; L^p-exponential convergence; π-a.e. uniform ergodicity; L²-geometric ergodicity; warm start (R-warm); burn-in recipe; W(n, α) error function; lazy version; conductance / Cheeger; median trick.
- cited: [LS93] Lovász & Simonovits 1993 (Random Struct. Alg., Thm 1.9); [BC09] Belloni & Chernozhukov 2009 (Ann. Statist. 37, 2011–2055); [ŁN11] Łatuszyński & Niemiro 2011 (rigorous confidence bounds for MCMC under a geometric drift condition); [ŁMN09] Łatuszyński, Miasojedow & Niemiro (nonasymptotic bounds, regenerative MCMC); [NP09] Niemiro & Pokarowski 2009 (fixed precision MCMC via median of averages); [JO10] Joulin & Ollivier 2010 (curvature, concentration, error estimates); [Oll09] Ollivier 2009 (Ricci curvature, JFA 256, Prop. 30); [Mat99], [Mat04] Mathé (asymptotic error, V-uniformly ergodic, non-reversible); [Bax05] Baxendale 2005 (AAP 15, computable rates); [MT96] Mengersen & Tweedie 1996 (Hastings–Metropolis rates); [GO02] Glynn & Ormoneit 2002; [Lez01] Lezaud 2001; [Mia10] Miasojedow 2010 (thesis); [Krü98] Krüger 1998; [RR97a] Roberts & Rosenthal 1997; [RT01] Roberts & Tweedie 2001; [Che05] Chen 2005; [BL76] Bergh & Löfström (interpolation spaces).
- author: Daniel Rudolf; Krzysztof Łatuszyński; Wojciech Niemiro; Błażej Miasojedow; Peter Mathé.
