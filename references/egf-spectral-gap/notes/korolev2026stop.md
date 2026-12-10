# korolev2026stop — Stop the Sampler! Classifier-Based Adaptive Stopping for Sampling Kernels

Kirill Korolev, Nikita Morozov, Stepan Pavlenko, Esmeralda S. Whitammer, Sergey Samsonov
NeurIPS 2026 (per the camera-ready footer of arXiv v3, 7 Dec 2026; the KB index lists only arXiv) · arXiv:2606.16073 · `pdf/korolev2026stop.pdf`

**Tier: T2**. The venue is NeurIPS 2026 according to the paper's own camera-ready footer and its NeurIPS checklist (`peer_review`); no index confirms it. Code is released (`artifacts`, GitHub URL, not inspected). The reader re-derived the main theorem (Theorem 3.6 / Corollary 3.7) from its proof in §E.4, and it is correct as stated. Experiments use 3 runs. One caveat that does not move the tier: the theorem's hypothesis (uniform geometric ergodicity from every initial law) is not satisfied by the ULA kernel on ℝᵈ that the paper calls its "natural test case" ([D]; see Limitations).
**Relevance: 3**. It bears on Q9, the round's guiding lead. For a fixed kernel with a state-dependent stopping classifier, Theorem 3.6 and Corollary 3.7 make three statements. The flow (occupation measure) solving exact flow matching is "Green operator applied to (p₀ − πQ), plus n_Q times the stationary law". Its mean length is exactly n_Q. The minimum is the **sup-type quantity** n*_Q = sup_s (max{π, p₀} − u)/π_Q. It also bears on V5 and on EGF's sampler, which stops with probability f_term/(f_term + f_out).
**Read:** full text, §§1–5 and Appendices A, B.1–B.8, D and E (all proofs). The checklist was skimmed.

## Summary
The paper turns MCMC into a sampler with a learned stopping rule. It starts at s ∼ p₀, at each state stops with probability d_F(s), and otherwise moves by a kernel q_F on ℝᵈ. This is cast as a **non-acyclic continuous GFlowNet**, whose finite-absorption assumption is replaced by finite expected length (Assumption 3.1). The flow is defined as the occupation measure F = Z Σₙ P_Fⁿ(s₀, ·). It satisfies flow matching (Prop. 3.3), and the mean trajectory length equals F(S)/F({s₀}) exactly (Prop. 3.5). This sharpens the inequality of Brunswic et al. [8]. Detailed balance forces d_F = r/f and d_B = Zp₀/f. Theorem 3.6 then works with a **fixed** kernel Q_F, uniformly geometrically ergodic with stationary law π_Q. It characterises all detailed-balance solutions. V = F/Z solves the measure-valued Poisson equation V(I − Q_F) = p₀ − πQ_F, so V = U + n_Q π_Q with U = Σₙ (p₀Q_Fⁿ − πQ_Fⁿ⁺¹). The classifiers are valid iff n_Q ≥ n*_Q = sup_s (max{π(s), p₀(s)} − u(s))/π_Q(s). Corollary 3.7 gives E[n_τ] = n_Q, minimised exactly at n*_Q. A fixed (even biased) kernel can thus be de-biased by stopping alone, at a mean cost of at least n*_Q steps. Training uses prefix trajectory balance on rollouts truncated at N_max with the classifier disabled, plus a flow regulariser ρ·r/d_F, and a multilevel (annealed) extension. Experiments (GMM9, Funnel, ManyWell, Digits, Sonar) report mean lengths of about 20–100 steps, against 10³–10⁴ for ULA.

## Key points
- [V] Assumption 3.1 asks only E[n_τ] < ∞. This is weaker than the "finitely absorbing" condition of Lahlou et al. [22], which imposes a uniform deterministic bound on the trajectory length (§2.1, §3.1).
- [V] Background (eq. 7): Brunswic et al. [8] showed that the expected trajectory length is controlled by the total flow through non-terminal states, E[n_τ] ≤ F(S)/F({s₀}). Morozov et al. [28] proved equality in discrete spaces when F is the occupancy measure of the backward process (§2.2).
- [V] Definition 3.2 / Prop. 3.3: the occupation measure F(A) = F({s₀}) Σ_{n≥0} P_Fⁿ(s₀, A) satisfies flow matching. F(A)/F({s₀}) is the expected number of visits to A (§3.1, proof in §E.2 by Tonelli and Chapman–Kolmogorov).
- [V] Prop. 3.5: E_{τ∼P}[n_τ] = F(S)/F({s₀}), an **equality** for the occupation-measure flow ("the bound becomes tight") (§3.1, proof §E.3).
- [V] Detailed balance at source and sink gives f(s) = r(s)/d_F(s) = Z p₀(s)/d_B(s), hence d_F = (π/p₀) d_B (eq. 12, §E.1). [P] So the optimal forward classifier is d_F = r/f: the terminal reward density over the total visit density. [D] In EGF notation this is f_term/(f_term + f_out), EGF's stopping rule, because the visit density f is the sum of exits by moving (f_out) and exits by stopping (f_term).
- [V] Theorem 3.6 hypotheses: Q_F has a transition density q_F, full support on ℝᵈ, and is **uniformly geometrically ergodic**: it has a unique stationary π_Q, and ‖νQ_Fⁿ − π_Q‖_TV ≤ Cρⁿ for all n and **every** probability ν (§3.2, eq. 13).
- [V] Theorem 3.6 is an "if and only if" characterisation of detailed-balance solutions (f, q_F, d_F, q_B, d_B). [P] Its content (eq. 14–16, garbled in extraction, read from the proof in §E.4) has three parts. (1) F(A) = Z(U(A) + n_Q π_Q(A)) with U = Σ_{n≥0}(p₀Q_Fⁿ − πQ_Fⁿ⁺¹). (2) n_Q ≥ n*_Q := sup_s (max{π(s), p₀(s)} − u(s))/π_Q(s). (3) d_F = r/f, d_B = Zp₀/f, and q_B(s|s′) = (f(s) − r(s))q_F(s′|s)/(f(s′) − Zp₀(s′)).
- [V] The proof's key step is the measure-valued **Poisson equation** V(I − Q_F) = p₀ − πQ_F for V = F/Z (§E.4, eq. 69). U solves it because the series converges absolutely in TV by (13). Any other solution differs by an invariant measure, which by uniqueness is a multiple of π_Q.
- [V] Validity of the classifiers is equivalent to the **pointwise lower bound** u + n_Q π_Q ≥ max{π, p₀} on all of ℝᵈ (§E.4, eq. 78). This is an L^∞-type condition on the Green-operator term.
- [V] Corollary 3.7: n_Q equals the mean trajectory length E[n_τ], and the total flow F(S) is minimised iff n_Q = n*_Q (§3.2). The proof uses U(S) = 0 and the fact that ∫f is affine and strictly increasing in n_Q (§E.4).
- [V] Consequence as stated: a fixed, even biased, kernel Q_F can be de-biased by a classifier, but "doing so requires at least n*_Q steps on average, given that this quantity is finite" (§3.2). Under detailed balance with Assumption 3.1, n_Q and n*_Q are finite (§E.4).
- [V] When Q_F leaves the target invariant (π_Q = π), U = Σₙ (p₀Q_Fⁿ − π), the "accumulated discrepancy" between the chain at step n and the target (§3.2, §D).
- [V] Termination in practice: if inf_s d_F(s) = p > 0, then E[n_τ] ≤ 1/p. The implementation imposes d_F ≥ ε = 10⁻⁵, so E[n_τ] ≤ 10⁵ (§B.1).
- [V] Training **truncates**: rollouts have fixed length N_max with the classifier disabled, and N_max is chosen from the number of ULA steps needed to reach a stationary regime (monitored in Wasserstein distance). There is no analysis of the truncation bias (§3.3, §B.3).
- [V] Reported mean lengths (Table 1, 3 runs). GMM9 (d = 2): ULA w/ clf 101.702 and ULA w/ clf & corr 29.591, against 10⁴ for ULA and 5307.304 for ULA with the Geweke stop. [P] The other columns are on the order of 20–80 steps against 5 × 10²–2 × 10³ for ULA. The ULA lengths are chosen settings, not measured stopping times (§4, Table 1).
- [V] Prefix-TB has a number of balance constraints linear in the training length; SubTB is quadratic and about 75% slower in wall-clock time (§B.7).

## Verified quotes
> "We theoretically establish the connection between optimal classifiers and the target density via detailed balance conditions" — §Abstract

> "It was shown that the expected trajectory length is controlled by the total flow through non-terminal states, yielding the bound" — §2.2

> "E 𝜏∼𝑃 [𝑛 𝜏 ] ≤ 𝐹 (S)/𝐹 ({𝑠0 })." — §2.2, eq. 7

> "Subsequently, [28] refined this result in discrete spaces by showing that, when 𝐹 corresponds to the occupancy measure induced by the backward process, the inequality becomes an equality." — §2.2

> "Assumption 3.1. Let 𝑃 be the trajectory distribution induced by the forward kernel 𝑃𝐹 , then we assume E 𝜏∼𝑃 [𝑛 𝜏 ] < ∞." — §3.1

> "is weaker than the finite-absorption condition of [22], which imposes a uniform deterministic bound on trajectory length." — §3.1

> "Intuitively, for a measurable set 𝐴 ⊆ R𝑑 , the ratio 𝐹 ( 𝐴)/𝐹 ({𝑠0 }) is the expected number of visits to 𝐴 along a complete trajectory generated by the forward kernel 𝑃𝐹 ." — §3.1

> "In contrast to [8], where the flow is arbitrary and yields only an upper bound on the expected trajectory length, our flow is defined as the occupancy measure induced by 𝑃𝐹 , and the bound becomes tight." — §3.1

> "Then the expected trajectory length is a constant multiple of the total flow:" — §3.1, Prop. 3.5

> "E 𝜏∼𝑃 [𝑛 𝜏 ] = 𝐹 (S)/𝐹 ({𝑠0 })." — §3.1, eq. 11

> "Assume that 𝑄 𝐹 has full support on R𝑑 and is uniformly geometrically ergodic. That is, 𝑄 𝐹 admits a unique stationary measure 𝜋𝑄 , and there exist constants 𝐶 < ∞ and 𝜌 ∈ (0, 1) such that" — §3.2

> "for all 𝑛 ∈ N and any probability measure 𝜈, where ∥ · ∥ TV denotes the total variation norm." — §3.2

> "is a solution to detailed balance conditions (5) if and only if the following two statements hold:" — §3.2, Thm 3.6

> "The constant 𝑛𝑄 from Theorem 3.6 coincides with the mean trajectory length E 𝜏∼𝑃 [𝑛 𝜏 ]. The total flow 𝐹 (S) is minimized if and only if 𝑛𝑄 = 𝑛∗𝑄 ." — §3.2, Cor. 3.7

> "This result shows that, once the forward kernel 𝑄 𝐹 is fixed, we can potentially de-bias it to obtain samples from a target distribution 𝜋(𝑥) using a classifier. However, doing so requires at least 𝑛∗𝑄 steps on average, given that this quantity is finite." — §3.2

> "Dividing the above equation by 𝑍, we obtain the Poisson equation:" — §E.4

> "𝑉 (𝐼 − 𝑄 𝐹 ) = 𝑝 0 − 𝜋𝑄 𝐹 ." — §E.4, eq. 69

> "where the series converges absolutely in total variation using (70) and a triangular inequality." — §E.4

> "By the assumption that 𝑄 𝐹 admits a unique stationary measure 𝜋𝑄 , it follows that 𝑉 − 𝑈 lies in the one-dimensional subspace spanned by 𝜋𝑄 ." — §E.4

> "Thus, in order for both classifiers to define valid probabilities, it is necessary and sufficient that 𝑢(𝑠) + 𝑛𝑄 𝜋𝑄 (𝑠) ≥ max{𝜋(𝑠), 𝑝 0 (𝑠)}," — §E.4, eq. 78

> "If the detailed balance conditions are satisfied and Assumption 3.1 holds, it follows that 𝑛𝑄 and 𝑛∗𝑄 are finite." — §E.4

> "Since 𝜋𝑄 is a probability density, this quantity is affine and strictly increasing in 𝑛𝑄 . Therefore, the minimum is attained at the smallest admissible value of 𝑛𝑄 = 𝑛∗𝑄 ." — §E.4, proof of Cor. 3.7

> "Provided that 𝑝 = inf 𝑠∈R𝑑 𝑑 𝐹 (𝑠) > 0, we have E 𝜏∼𝑃 [𝑛 𝜏 ] ≤ E[𝜉] = 1/𝑝 < ∞, where 𝜉 ∼ Geom( 𝑝). We impose a lower-bound for a classifier 𝑑 𝐹 (𝑠) ≥ 𝜀 for any 𝑠 ∈ R𝑑 , where 𝜀 = 10−5 ." — §B.1

> "This issue motivates us to disable classifiers during trajectory collection and instead sample trajectories of a fixed length 𝑁max . We choose 𝑁max based on the number of iterations required for ULA with the same step-size 𝛾 to reach a stationary regime, monitored via the Wasserstein metric." — §B.3

> "101.702±0.853 29.591±0.345" — §4, Table 1

> "104 104 5307.304±29.689" — §4, Table 1

> "21.842±0.330 36.337±0.421" — §4, Table 1

> "79.123±4.203 75.383±2.918" — §4, Table 1

> "5 × 102 103 406.579±0.662" — §4, Table 1

> "1.5 × 103 2 × 103 1468.161±8.509" — §4, Table 1

> "Mean±std over three runs." — §4, Table 1

> "In this experiment, its reported wall-clock time is approximately 75% higher than that of Prefix-TB." — §B.7

## Methods and evidence
- Data / setting: a general-state-space GFlowNet on S̄ = {s₀} ∪ ℝᵈ ∪ {s_f} with reference measure λ + δ_{s₀} + δ_{s_f}. Forward kernel p_F = (q_F, d_F), backward p_B = (q_B, d_B). Targets: GMM9 (d = 2, 40), Funnel (d = 2), ManyWell (d = 40), Digits (d = 196, NICE flow), Sonar posterior (d = 61).
- Baselines: ULA, ULA with Gelman–Rubin or Geweke stopping, and the diffusion samplers PIS and DDS, matched in steps to the learned mean length.
- Evaluation: Sinkhorn distance, MMD, ELBO/EUBO and E[n_τ]; mean ± std over 3 runs; ablation of DB, SubTB and Prefix-TB (§B.7).
- Artifacts: github.com/kkorolev1/stop-the-sampler (not inspected).

## Limitations and caveats
- Conceded: extra learned components make optimisation harder; exploration and regularisation must be balanced (§5). The trade-off between quality and length is governed by γ and ρ (§4).
- [D] **Hypothesis versus test case.** (13) asks sup_ν ‖νQⁿ − π_Q‖_TV ≤ Cρⁿ, i.e. uniform ergodicity (Doeblin). ULA on ℝᵈ, whose Gaussian increments are centred at s + γ∇log r(s), is not uniformly ergodic. Started at δ_x with |x| → ∞, it stays far from π_Q for any fixed n. Yet §4 calls ULA "a natural test case for Theorem 3.6". The proof uses (13) only twice: to make U converge for the given p₀ and π, and to make the invariant measure unique. So the result plausibly extends to V-geometrically ergodic kernels with p₀, π integrating V, but the paper does not say so.
- [D] **Redundancy in n*_Q.** From the Poisson equation, V − p₀ = (V − π)Q_F. So u + n_Qπ_Q ≥ π already implies ≥ p₀ (Q_F is positive), and n*_Q = ess sup (π − u)/π_Q. The max{π, p₀} in (15) changes nothing.
- [D] **Theorem 3.6 covers every exact Markovian-stopping sampler on top of Q_F, not only trained ones.** Take any (q_F, d_F) with P_T = π and E n_τ < ∞. The occupation measure F satisfies flow and reward matching (Prop. 3.3). d_B := Zp₀/f and q_B from (80) then satisfy detailed balance. So n*_Q is a lower bound on E[n_τ] over all state-dependent stopping rules from p₀ to π for the chain Q_F.
- [P] No rate: the paper never bounds n*_Q in terms of C, ρ, a gap or a mixing time. (13) is used only for convergence.
- [P] Training truncates at N_max with the classifier off; the effect of truncation on the learned stopping rule is not analysed. Training cost is not included in the length comparison with ULA.
- Abstract versus body: "significantly reduces average trajectory lengths" matches Table 1, where the ULA lengths are settings rather than stopping times. "Improving mode coverage and mixing" holds mainly for the model with a learned kernel correction. The authors themselves say the classifier alone gives "generally limited" improvement. `claims_exceed_evidence = false` (mild).

## Relevance to the questions
- **(ix) Q9 trajectory length.**
  - [V]/[P] This paper states the round's guiding structural observation in the continuous GFlowNet language. Exact matching from p₀ to π by stopping a fixed chain Q is a **measure Poisson equation** V(I − Q) = p₀ − πQ. Its solutions are V = U + n π_Q with U the Green-type series Σₙ(p₀Qⁿ − πQⁿ⁺¹). The mean length is E[n_τ] = n. The minimum n*_Q is a **supremum** of a density ratio (eq. 78–79). This is an L^∞ condition on the Green term, not an L² one.
  - [D] **Translation to EGF.** With F_init = p₀, F_term = π and Q = π_EGF preserving λ (so π_Q = λ), EGF's outflow is F_out = V − π. The equation F_out(I − Q) = F_init − F_term is Korolev's (69) rewritten. Since L^{N+1}π → 1, u − π = Gφ − 1 with Gφ = Σₙ Lⁿ(f_init − f_term). Hence n*_Q = 1 + ess sup(−Gφ), and the minimal mean number of visited states is 1 + ‖(Gφ)⁻‖_∞. Equivalently, the minimal F_out(S) is ‖(Gφ)⁻‖_∞, which matches EGF's E τ = F_out(S)/F_init(S) + 1 at equality.
  - [D] An L² gap makes Gφ converge in L² (Σ‖L₀ⁿ‖ ≤ N₀/(1 − c)), but it gives **no** bound on ‖(Gφ)⁻‖_∞, because deterministic moves do not smooth. So exact flow matching for EGF may need an infinite mean length even with bounded f_init, f_term. This confirms the reason for the ε-truncated `tvMass_construction`.
  - Which assumptions it needs: (13) is Doeblin/uniform ergodicity, plus transition densities and full support. All three fail for EGF's atomic kernels (‖δ_xPⁿ − λ‖_TV = 1; see [[roberts1997geometric]], [[rudolf2018perturbation]]). [D] The proof survives in the absolutely continuous class under an L² gap. U converges in L²(λ). An invariant signed measure with L¹ density is a multiple of λ when the chain is ergodic. Singular invariant measures can be added but cannot lower the minimal mass, because the a.c. part of a non-negative measure is non-negative. Examples are δ₀ when the moves are linear automorphisms fixing 0, or uniform measures on finite orbits of rational points.
  - Nothing on mixing times of non-reversible chains, and nothing on Lovász–Winkler, Rost or filling schemes; none of these is cited.
- **(x) Q10 sample complexity.** No concentration or MSE bound. Only practice: prefix-TB on N_max-truncated rollouts, a flow regulariser ρ·r/d_F, and a reward-prioritised replay buffer. Truncation bias is not analysed. [V] The stopping floor d_F ≥ 10⁻⁵ gives E[n_τ] ≤ 10⁵, the geometric-tail device that makes Assumption 3.1 automatic. [D] It is the analogue of EGF's f_term ≥ … lower bound. Without an analysis, V4 (P(τ > t_max) ≤ E τ/t_max) is neither used nor refuted.
- **(xi) Q11 / Lean.**
  - [D] Plausibly provable from Mathlib: Prop. 3.3 and Prop. 3.5 (occupation measure, E[n_τ] = F(S)/F({s₀}) by Tonelli, `MeasureTheory.lintegral_tsum`, `ProbabilityTheory.Kernel.comp`). In lean-egf terms, the equality case of `EGF.sampling_theorem` for the occupation-measure flow. The uniqueness-up-to-λ step is a statement on `MeasureTheory.Lp` (invariant L¹ densities of an ergodic Markov operator).
  - V1: silent. V2: silent on rates. [D] Corollary 3.7 shows that the ε = 0 version of V2 has the L^∞ answer above rather than a log(1/ε)/gap answer. V3: silent. V4: silent (truncation unanalysed). **V5: [V] partly.** For **exact** matching, the minimal mean length over state-dependent stopping rules on a fixed kernel is n*_Q ("requires at least n*_Q steps on average"); [D] this extends to all stopping rules by the exit-frequency argument in Contradictions. The paper does not compare n*_Q with relaxation or mixing times, nor treat ε-approximate stopping.

## Contradictions and tensions
- Confirms [[brunswic2024theory]] (its ref. [8]), E[n_τ] ≤ F(S)/F({s₀}), and sharpens it to an equality for the occupation-measure flow, extending [[morozov2025revisiting]] (its ref. [28]) from discrete to general state spaces. Both notes are pending in round 5. Consistent with EGF's Theorem 2.1 (E τ ≤ F_out(S)/F_init(S) + 1); [D] Korolev's equality is EGF's bound at equality. EGF (Brunswic et al., ICML 2025) is **not cited**.
- Tension with [[roberts1997geometric]], [[kontoyiannis2011geometric]] and [[rudolf2018perturbation]]. Theorem 3.6 assumes uniform geometric ergodicity in TV from every initial law. Those notes record that such TV/Doeblin hypotheses are vacuous for atomic kernels on a non-atomic space. So the theorem does not apply to EGF as stated; only its mechanism does ([D], see (ix)).
- [[beveridge2010exit]] (round 5, note pending) and the Lovász–Winkler exit-frequency theory, which is not cited. [D] Korolev's V − π is the **exit-frequency measure** (expected exits by a move). (69) is the conservation equation σ + xP = τ + x. "Minimal n_Q" corresponds to the existence of a **halting state**: ess inf of the F_out density relative to π_Q equal to 0. The stopping rule d_F = π/(π + F_out density) is the standard way to realise given exit frequencies by a memoryless rule. Any stopping rule from p₀ to π, history-dependent or not, has exit frequencies x ≥ 0 satisfying the same equation. So E(length) ≥ n*_Q holds for all stopping rules, a general-state-space form of the access time H(p₀, π). This is a reader's derivation, to be checked against Lovász–Winkler when that note is written.
- [[lei2026stable]]: same GFlowNet framework. Lei's guarantees are for finite DAGs; Korolev's is for non-acyclic continuous flows, with no loss-to-TV bound.
- [[brunswic2026universality]] (note pending): the universality construction should be compared with Corollary 3.7. Korolev's exact minimum versus the follow-up's ε-truncated outflow.

## Open questions
- Bound n*_Q (equivalently ‖(Gφ)⁻‖_∞) by C, ρ or a gap. Under (13), the L¹ (TV) mass of U is at most of order C/(1 − ρ). Does a sup-norm bound need a density bound on Qⁿ (ultracontractivity)?
- ε-approximate stopping: what is the minimal E[n_τ] when P_T is only required to be ε-close to π in TV? This is the V5 question. Korolev treats only ε = 0.
- Does Theorem 3.6 hold for V-geometrically ergodic kernels (ULA on ℝᵈ), with p₀, π ∈ L^V?
- For EGF on 𝕋², with π_Q = λ and bounded f_init, f_term: is Gφ bounded below for the minimal four moves? If not, exact flow matching has infinite minimal mean length.

## Leads for next round
- term: "occupancy measure" flow; "measure Poisson equation" V(I − Q) = p₀ − πQ; "accumulated discrepancy" Σ(p₀Qⁿ − π); "prefix trajectory balance"; "flow regularization"; "uniformly geometrically ergodic"; [D] "exit frequencies" and "halting state" (Lovász–Winkler), not used by the paper.
- cited: [8] Brunswic, Li, Xu, Feng, Jui, Ma 2024, AAAI (KB brunswic2024theory). [28] Morozov, Maksimov, Tiapkin, Samsonov, ICML 2025 (KB morozov2025revisiting). [29] Morozov et al. 2026, "Learning shortest paths with generative flow networks", arXiv:2603.01786 (prefix TB, trajectory length). [22] Lahlou et al. 2023, "A theory of continuous generative flow networks", ICML. [10] Deleu & Bengio 2023, "Generative flow networks: a Markov chain perspective", arXiv:2307.01422. [12] Douc, Moulines, Priouret, Soulier 2018, *Markov chains* (Poisson equation, uniform ergodicity). [45] Wu & Kawai 2025, "Stopping rules for Monte Carlo methods: a review", arXiv:2510.22688. [21] Kwon et al. 2025, "MCMC stopping rules in latent variable modelling". [15] Gritsaev et al. 2025, "Adaptive destruction processes for diffusion samplers", arXiv:2506.01541.
- author: Sergey Samsonov and Nikita Morozov (HSE; the non-acyclic GFlowNet line); Daniil Tiapkin.
