# zhang2026ai4slt — AI4SLT: Empirical Processes in Lean 4 for Formal Statistical Learning Theory

Yuanhe Zhang, Jason D. Lee, Fanghui Liu
ICML 2026 (PMLR v306, per the KB record) · arXiv:2602.02285 (text read: arXiv v2, 10 Jun 2026) · `pdf/zhang2026ai4slt.pdf`

**Tier: T2**. Peer-reviewed at ICML 2026 (`peer_review`). The Lean library is public (`artifacts`, a GitHub URL; not inspected by the reader) and is claimed to compile with no `sorry` and no axiom. The formal statements are printed, with their hypotheses, for the main theorems. What keeps it from T1: nobody has reproduced it, and its "first" claims are contested by the KB record of [[sonoda2025lean]], whose ITP 2026 abstract also announces a Dudley-type entropy-integral bound in Lean 4.
**Relevance: 2**. It bears on Q11 only. It is the largest Lean 4 library of concentration and empirical-process tools: Efron–Stein, Gaussian Poincaré, Gaussian log-Sobolev, Gaussian Lipschitz concentration, sub-Gaussian processes, covering numbers, Dudley, and the localized least-squares bound. Everything is for **independent** (mostly Gaussian) data. It has nothing on Markov or dependent data, nothing on Hoeffding or Bernstein for sums, and it does not state the Mathlib version. Q9: nothing. Q10: only indirectly (uniform-deviation tools for a model class).
**Read:** full text: §§1–6 and Appendices A–E; Appendix F (task specifications) skimmed.

## Summary
The paper presents a Lean 4 library (~30,000 lines, >1000 theorems/lemmas) that formalizes the localized empirical-process route to excess-risk bounds in statistical learning theory. Concentration starts from Efron–Stein (independent coordinates, distinct laws). It goes through the Gaussian Poincaré inequality (obtained from Rademacher sums and a CLT limit), the Bernoulli and Gaussian log-Sobolev inequalities with tensorization (entropy subadditivity), and density arguments (C_c^∞ dense in W^{1,2}(γ), Lipschitz mollification). It ends at the Gaussian Lipschitz concentration P(|f(X) − Ef(X)| ≥ t) ≤ 2exp(−t²/(2L²)), proved by the Herbst argument. Capacity control: covering numbers and ε-nets, metric entropy, an own definition of a sub-Gaussian process (an MGF bound on increments), and Dudley's entropy integral E sup X_t ≤ 12√2 σ ∫₀^D √(log N(ε)) dε by dyadic chaining with recursive projection. Applications: Wainwright's master error bound for least squares (Thm 13.5), the localized Gaussian complexity via Dudley, linear regression at rate σ²r/n, and ℓ₁-constrained regression via Maurey's empirical method. About half the paper is on the human–AI workflow with Claude Code (Opus 4.5): about 500 hours, task specifications, and the finding that the most dangerous failure is a successful proof of a misformalized statement.

## Key points
- [V] Scale: about 30,000 lines of Lean 4, more than 1000 theorems/lemmas, about 500 hours of supervised development, "compiled without sorry or axiom" (§1, App. A).
- [V] Release: code at github.com/YuanheZ/lean-stat-learning-theory (Abstract). [P] The paper does **not** state the Lean or Mathlib version or commit. A grep for "Mathlib", "version" and "toolchain" finds only two mentions of Mathlib's infrastructure and of its Fatou lemma (§1, §5.2).
- [V] Claimed novelty: "All the contents in the graph have not been implemented in Lean 4 before" (Fig. 2). The paper presents itself as the first formalization of Dudley's entropy integral for sub-Gaussian processes in Lean 4 and of the complete Gaussian toolbox "in any theorem prover" (§1). [C: vs sonoda2025lean] The Dudley priority claim is contested (see Contradictions).
- [V] Prior work as stated: Sonoda et al. (2025) formalize Rademacher-complexity generalization bounds, "including basic tools such as McDiarmid's inequality and Hoeffding's lemma", but control the empirical process over the whole class, "leading to loose rates and limited applications" (§2.2). The paper cites arXiv:2503.19605, Sonoda, Kasaura, Mizuno, Tsukamoto, Onda (References).
- [V] Sub-Gaussian process, own definition: `IsSubGaussianProcess µ X σ` iff for all s, t and all l, µ[exp(l(X s − X t))] ≤ exp(l²σ²dist(s,t)²/2) (§3.2). [P] The paper does not say whether it is linked to Mathlib's `ProbabilityTheory.HasSubgaussianMGF`. It never names that declaration.
- [V] Dudley (Thm 3.8, `dudley`): the hypotheses are a pseudo-metric space, s totally bounded with diameter ≤ D, a normalized sub-Gaussian process with integrable exponential moments of increments, continuous sample paths, and a finite entropy integral. The conclusion is E sup_{t∈s} X_t ≤ (12√2)σ·entropyIntegral s D (§3.2). [P] The proof goes in three stages: finite nets with recursive projection (a dyadic sum R_{K+1}), Fatou with a shift function to a countable dense sequence, then path continuity (App. B).
- [V] Gaussian Lipschitz concentration (Thm 3.7, `gaussian_lipschitz_concentration`): for an L-Lipschitz f on Euclidean ℝⁿ under the standard Gaussian, P(|f − ∫f| ≥ t) ≤ 2exp(−t²/(2L²)) (§3.1).
- [V] Efron–Stein (`efronStein`) for f ∈ L²(µs) over a product of possibly **distinct** laws µᵢ. This is built on a "transfer lemma": resampling one coordinate with a fresh independent sample preserves the joint law (§3.1).
- [V] The localized Gaussian complexity bound has constant 24√2/√n, and the master error bound P(‖f̂ − f*‖²ₙ ≤ 16tδ*) ≥ 1 − exp(−ntδ*/(2σ²)) (§4, App. C). [V] The authors list the integrability, boundedness and non-emptiness hypotheses (`hint_u`, `hint_δ`, `hint_pos`, `hint_neg`, `hne`) as "typically missed in standard textbook treatments" (App. C.3).
- [V] Workflow finding: "the most dangerous failure mode … is not a failed proof but a successful proof of a false statement". The authors caught three such misformalizations (§5.3). Claude Opus 4.5 handles about 300 new lines of Lean per turn before quality degrades (App. E.1). [V] Mathlib's Fatou lemma demands non-negative integrands, which forced a shift trick for entropy lower-semicontinuity (§5.2).
- [P] **Dependent data: nothing.** Every probabilistic statement is over product measures of independent coordinates (Efron–Stein, subadditivity, `stdGaussianPi`) or a sub-Gaussian process given abstractly. There are no Markov chains, martingales (beyond Fatou/limit arguments), mixing or stopping times (whole paper; grep for "Markov", "martingale", "stopping").
- [P] **Hoeffding, Bernstein, McDiarmid, Rademacher complexity: not formalized here.** McDiarmid and Hoeffding's lemma are attributed to Sonoda et al.; Rademacher sums appear only inside the Gaussian Poincaré proof (§2.2, §3.1).

## Verified quotes
> "We present the first comprehensive Lean 4 formalization of statistical learning theory (SLT) grounded in empirical process theory." — §Abstract

> "The code is provided in https://github.com/YuanheZ/lean-stat-learning-theory." — §Abstract

> "The scale of our contribution is substantial: the project comprises approximately 30,000 lines of Lean 4 code." — §1

> "Our formalization library contains more than 1000 theorems/lemmas." — §A

> "The entire process totals ∼500 hours of supervised development, with all formalizations compiled without sorry or axiom." — §1

> "Humans analyze Mathlib’s infrastructure, design proof strategies, and decompose complex theorems into manageable lemmas" — §1

> "Figure 2. The dependency graph of our formalizations. All the contents in the graph have not been implemented in Lean 4 before." — §2

> "The most close to our work is conducted by Sonoda et al. (2025) on generalization bounds via Rademacher complexity, but limited to simple settings, see the discussion in Section 2.2." — §1

> "Recent work by Sonoda et al. (2025) formalizes generalization bounds via Rademacher complexity, including basic tools such as McDiarmid’s inequality and Hoeffding’s lemma. However, their analysis controls the empirical process over the entire function class, leading to loose rates and limited applications." — §2.2

> "def IsSubGaussianProcess (µ : Measure Ω) (X : A → Ω → R) (σ : R) : Prop := ∀ s t : A, ∀ l : R, µ[fun ω => exp (l * (X s ω - X t ω))] ≤ exp (lˆ2 * σˆ2 * (dist s t)ˆ2 / 2)" — §3.2

> "Let {Xt }t∈s be a normalized sub-Gaussian process with parameter σ > 0, which has integrable exponential-moment for increments and continuous sample paths on s, assume that the entropy integral is finite." — §3.2, Thm 3.8

> "(12 * Real.sqrt 2) * σ * entropyIntegral s D" — §3.2, `dudley`

> "We build dudley totally from scratch. We start with ϵ-nets:" — §3.2

> "Let X = (X1 , ... , Xn ) be a vector of n independent standard Gaussian random variables and f : Rn → R be a L-Lipschitz function." — §3.1, Thm 3.7

> "2 * exp (-tˆ2 / (2 * (L : R)ˆ2))" — §3.1, `gaussian_lipschitz_concentration`

> "theorem efronStein (f : (Fin n → Ω) → R) (hf : MemLp f 2 µs ) :" — §3.1

> "resampling one coordinate with a fresh independent sample preserves the joint distribution." — §3.1

> "LocalGaussianComplexity n H δ x ≤ (24 * Real.sqrt 2) / Real.sqrt n * entropyIntegral" — §C.2

> "≤ 16 * t * δ_star}).toReal ≥ 1 - exp (-n * t * δ_star / (2 * M.σˆ2))" — §C.1

> "The hypotheses hint_u, hint_δ , hint_pos, hint_neg, and hne are typically missed in standard textbook treatments but act as essential roles to make the statement hold rigorously." — §C.3

> "The most dangerous failure mode we encountered is not a failed proof but a successful proof of a false statement: a Lean term that type-checks against a misformalized goal." — §5.3

> "In our library we caught three such cases that had survived multiple rounds of AI’s self-judgment" — §5.3

> "The agent fails because Mathlib’s Fatou demands nonnegative integrands, while t log t goes negative on (0, 1)." — §5.2

> "Empirically, Claude Opus 4.5 handles up to ∼300 lines of newly authored Lean per turn before output quality degrades." — §E.1

## Methods and evidence
- Data / setting: Lean 4 formalization; textbook sources Boucheron–Lugosi–Massart (2013), Wainwright (2019), Vershynin (2018), Raskutti–Wainwright–Yu (2011). Table 2 maps each key declaration to its textbook source.
- Baselines: none (a formalization paper). The comparison is with Sonoda et al. (2025) only.
- Evaluation: compilation without `sorry` or axioms is claimed. Table 1 breaks declarations down by human-intervention level (approximate percentages, not quoted here because the extracted table is scrambled). There is no independent audit.
- Artifacts: github.com/YuanheZ/lean-stat-learning-theory (not inspected; no network in this round).

## Limitations and caveats
- [P] Independent data only. No Markov chains, martingales or mixing, so the library does not reach Q10's Markov-chain concentration.
- [P] The concentration is Gaussian-specific (LSI, Lipschitz concentration) plus a sub-Gaussian-increment *hypothesis*. Bounded-difference or Hoeffding-type inequalities for sums are not part of it.
- [P] No Mathlib or Lean pin is stated. The relation between `IsSubGaussianProcess` and Mathlib's `HasSubgaussianMGF` is not stated, and the existential constants C₁, C₂ in `linear_minimax_rate_rank` are not explicit.
- Abstract versus body: the abstract's "first comprehensive Lean 4 formalization" and "Dudley's entropy integral theorem for sub-Gaussian processes" match the body. The priority claim is contested by [[sonoda2025lean]]'s published abstract ([S], unread). I did not set `claims_exceed_evidence`, because the paper's own content matches its abstract.

## Relevance to the questions
- **(ix) Q9 trajectory length.** Nothing.
- **(x) Q10 sample complexity.** No Markov-chain concentration and nothing on paths, truncation or GFlowNets. [D] Two indirect uses.
  - Estimating v2's KL-weakFM loss from 2B **i.i.d.** paths is a mean of i.i.d. bounded variables (bounded by t_max·‖δf_init‖_∞ if weights are bounded). It needs Hoeffding, which this library does not provide but Mathlib does (see (xi)).
  - The statistical error of the cross-entropy term −E_κ log f̂_term, uniformly over a parametric model class, is an empirical-process supremum. The covering-number and Dudley infrastructure here is the reusable part. It would still need symmetrization (Rademacher), which is in Sonoda et al. and not here, because AI4SLT's Dudley takes sub-Gaussian increments as a hypothesis.
- **(xi) Q11 / Lean.**
  - What is formalized: Efron–Stein, Gaussian Poincaré, the Han inequality, entropy duality and subadditivity, Bernoulli and Gaussian LSI, the Lipschitz CGF bound, Gaussian Lipschitz concentration, the finite-max bound for sub-Gaussians, covering numbers (ℓ₂-ball (1 + 2R/ε)^d, ℓ₁-hull via Maurey), Dudley, the local Gaussian complexity bound, the master error bound, and linear and ℓ₁ regression rates (App. A, Table 2).
  - Not formalized: Hoeffding or Bernstein sums, McDiarmid, Rademacher complexity, Markov chains, stopping times.
  - Mathlib version: not stated. Reused Mathlib parts named in the paper: Fatou (`lintegral` vs real integral), `MemLp`, `eLpNorm`, `fderiv`, `Measure`.
  - [D] **Local check of lean-egf's Mathlib pin `fabf563a`** (not in the paper). `Mathlib/Probability/Moments/SubGaussian.lean` already has `ProbabilityTheory.HasSubgaussianMGF` (structure, l. 606); Hoeffding's lemma `hasSubgaussianMGF_of_mem_Icc` (l. 860); Hoeffding for independent sums `measure_sum_ge_le_of_iIndepFun` (l. 780); and **Azuma–Hoeffding** `measure_sum_ge_le_of_hasCondSubgaussianMGF` (l. 932). `Mathlib/Topology/MetricSpace/CoveringNumbers.lean` exists at the pin. So the i.i.d. path-average bound of (x) needs only Mathlib. The Markov route would go through Azuma–Hoeffding applied to a Poisson-equation martingale decomposition of the path functional. That needs a bounded (L^∞) Poisson solution, which an L² gap does not give for EGF (see [[korolev2026stop]] (ix)).
  - V1–V5: silent.

## Contradictions and tensions
- [C: vs sonoda2025lean] AI4SLT claims the first Lean 4 formalization of Dudley's entropy integral and describes Sonoda et al. as limited to Rademacher complexity with McDiarmid and Hoeffding's lemma. The KB record of [[sonoda2025lean]] (ITP 2026, LIPIcs 382, art. 8; the same arXiv:2503.19605 that AI4SLT cites) has an abstract that also announces "a Dudley-type entropy integral bound based on covering numbers and a chaining construction" ([S], from the KB abstract; sonoda2025lean is unread). Either the Dudley part was added to Sonoda's later version, or the two results differ in scope (general sub-Gaussian processes versus a Rademacher-complexity chaining bound). To be settled when sonoda2025lean is read.
- [[degenne2025markov]] documents Mathlib's kernel-relative `HasSubgaussianMGF` and its kernel API. AI4SLT does not mention it and defines its own sub-Gaussian-process predicate. Both are Lean 4 on Mathlib; no reuse is visible from the paper.
- [[karayel2025derandomization]] (Isabelle) formalizes a Chernoff bound for **expander walks**, i.e. for dependent (Markov) samples. AI4SLT has only independent data. For Q11 the only machine-checked Markov-chain concentration in the KB is still Karayel's, in Isabelle, for finite regular graphs.
- [[jeong2026formalizing]] is another large Claude-Code-assisted Lean 4 formalization (75,740 lines, pinned Mathlib). Both report agent-assisted development. Jeong pins Lean and Mathlib versions and audits axioms per theorem; AI4SLT states neither pin.
- [[lei2026stable]]: its finite-sample certificate uses only an order-statistic tolerance bound, which needs no part of AI4SLT.

## Open questions
- Which Mathlib commit does the repository build against, and does `IsSubGaussianProcess` connect to `HasSubgaussianMGF`? A repository check is needed; not possible without network.
- Has anyone formalized a Markov-chain Hoeffding or Bernstein inequality in Lean 4 (Paulin's or Fan–Jiang–Sun's), or the Poisson-equation martingale decomposition?
- Does Zhang (2025), "Towards formalizing reinforcement learning theory", formalize Markov-chain or stochastic-approximation concentration in Lean?

## Leads for next round
- term: "IsSubGaussianProcess", "Dudley entropy integral" Lean; "Efron–Stein" Lean; "Gaussian log-Sobolev" formalization; "Herbst argument"; "covering number" Mathlib; "Maurey's empirical method".
- cited: Sonoda, Kasaura, Mizuno, Tsukamoto, Onda 2025, arXiv:2503.19605 (KB sonoda2025lean, unread: Rademacher, McDiarmid, Hoeffding's lemma, and per its ITP abstract a Dudley-type bound). Zhang, S. 2025, "Towards formalizing reinforcement learning theory", arXiv:2511.03618 (possible Lean Markov/MDP concentration, a Q11 lead). Li et al. 2024, 2025a,b (Lean formalization of optimization). Boucheron–Lugosi–Massart 2013; Wainwright 2019; Vershynin 2018.
- author: Fanghui Liu (SJTU/Warwick) and Yuanhe Zhang; Sho Sonoda (RIKEN AIP).
