# brunswic2024theory — A Theory of Non-acyclic Generative Flow Networks

Leo Maxime Brunswic, Yinchuan Li, Yushun Xu, (Yijun Feng), Shangling Jui, Lizhuang Ma
AAAI 2024 (Proc. AAAI 38(10):11124–11131) · doi:10.1609/aaai.v38i10.28989 · arXiv:2312.15246 · `pdf/brunswic2024theory.pdf` — **the archived file is arXiv v1 (23 Dec 2023)**, which carries the AAAI copyright line. Its author list has five names and omits Yijun Feng, whom the KB metadata and the proceedings citation in [[brunswic2026universality]] include. The proceedings PDF was not compared.

**Tier: T2** — peer-reviewed (AAAI 2024). Its sampling theorem (E τ bound on measurable spaces) has been re-proved, refined to an identity on finite graphs by an independent group ([[morozov2025revisiting]], Prop. 3.12) and Lean-certified in [[brunswic2026universality]]. Not T1: the stability programme is partly contested by [[morozov2025revisiting]], the experiments are small (conceded), and several proofs are compressed or lost to extraction.
**Relevance: 2** — Q9: the source of EGF's Theorem 2.1 (E τ ≤ F_out/R on measurable spaces), the sampler-flow identity, and acyclic 0-flows (the irrational rotation) as the continuous mechanism inflating E τ. Q10: no rates or sample complexity, but the experiments introduce the cut-off, p_t-weighted path batches that EGF v2's Algorithm 1 uses. Q11: nothing formal.
**Read:** full text (arXiv v1, main text + Appendices A–C; proofs partially garbled in extraction).

## Summary
The paper extends GFlowNets from DAGs to measurable state spaces with cycles. An edgeflow is a finite measure on S × S, the in- and outflows are its marginals, and the forward and backward policies are Markov kernels obtained by Radon–Nikodym disintegration. Theorem 2 is Bengio's sampling theorem in this generality: for an R-flow with R ≠ 0, τ is a.s. finite, s_τ ∼ R/R(S*), and E(τ) ≤ F_out(S*)/R(S*).

The paper then introduces several objects:
- **0-flows**: flows with null reward, i.e. circulations; on graphs they are sums of cycles.
- **Sampler flow F̄**: the occupation measure of the forward chain. Expected sampling time equals the sampler flow's mass, and F̄ ≤ F.
- **Stability**: a loss is stable if adding a 0-flow never decreases it.

FM, DB and TB losses (generalized f-divergence forms) are shown unstable (Thm 3), and a family of stable "Δ" losses is proposed (Thm 4). A regularizer on total flow pushes minimizers toward acyclic flows (Thm 1, countable S). Experiments on hypergrids, Cayley graphs of S_n and a continuous control task show that unstable FM losses inflate path lengths. In the continuous case, cycles are not the only problem: an irrational rotation is an *acyclic 0-flow*, a "perpetually wandering" circulation.

## Key points
- [V] **Theorem 2 (sampling theorem on measurable spaces).** For an R-flow with R ≠ 0, τ is a.s. finite and the sampling distribution is proportional to R. The display "E(τ) ≤ F_out(S*)/R(S*), s_τ ∼ R/R(S*)" is [P], from a garbled extraction (§3.2; App. B, eq. (29)). It is an **inequality** on **general measurable spaces**, with finite measures throughout.
  - [P] τ = max{t | s_t ≠ s_f} for the chain started at the source s₀, so τ counts the visits to S* (§3.2, eq. (8)). F_out(S*) = F(S* → S) includes the terminal edges, so the bound reads E τ ≤ 1 + F(S* → S*)/R(S*). This is exactly [[brunswic2026universality]] Thm 1 and EGF Theorem 2.1 (reader's mapping).
- [V] **Definition 5 (sampler flow).** For an edgeflow with E(τ) < ∞, F̄ = F̄_out ⊗ π_f, with F̄_out(A) = F_out(s₀)·E(card{t : s_f ≠ s_t ∈ A}): the expected-visit (occupation) measure. An edgeflow is **exactly sampled** if F̄ = F (App. A.3). [V] Proposition 2: if E(τ) < ∞ then F̄ is a flow; if F is an R-flow then F̄ is an R-flow and F̄ ≤ F (App. A.3).
- [P] **Corollary 1 ("The total flow bounds the expected sampling time").** E(τ) = F̄(S* → S*)/R(S*) ≤ F(S* → S*)/R(S*): an **identity for the sampler flow** and an inequality for the flow. The overbars are lost in extraction (App. A.3).
  - [D] As extracted, the identity omits the terminal mass. Counting visits gives E τ = F̄_out(S*)/R(S*) = 1 + F̄(S* → S*)/R(S*). The printed corollary is off by one relative to its own Theorem 2, unless the bar notation hides a different convention.
- [V] **Decomposition (Prop. 3).** Every edgeflow is F = F₀ + F_min, with F₀ a maximal 0-subflow, by Zorn's lemma. For a flow, minimal implies acyclic and exactly sampled. On uncountable S, a flow may be acyclic and exactly sampled without being minimal (App. A.3–A.4).
- [V] **Structure on graphs (Prop. 4 / Thm 5).** On a connected directed graph, F_R is a non-empty affine subspace of ℓ¹(E) with direction H¹(G), the closed span of cycles. All generalized 0-flows on graphs are of cyclic type (Kalpazidou 2007, Thm 3.3.1) (App. A.5).
- [V] **Acyclic 0-flows in the continuous case.** A deterministic irrational rotation π_f(z) = exp(2iπθ)z on the circle is an acyclic 0-flow. "Controlling 0-flows is thus at the very least a theoretical necessity to control that perpetually wandering trajectories and bounding the expected sampling time" (§3.2).
- [V] **Expected sampling time explodes in training.** With cycles, training converges toward infinite edgeflow along cycles and E(τ) → +∞ (§3.1). On hypergrids "the expected path length induced by LFM explodes" (§5.1).
- [V] **Theorem 3 (instability).** If div_f is a proper divergence, L_{FM,f} and L_{DB,f} are unstable unless div_f is total variation, and L_{FM,g,ν}, L_{DB,g,ν}, L_{TB,g,ν} are unstable (§4.1; App. B.1). [P] The mechanism: along a 0-flow direction the ratio d(F₂ + tF₀)/d(F₁ + tF₀) → 1, so the directional derivative is ≤ 0 (App. B.1, Lemma 4).
- [V] **Theorem 4 (stable losses).** Under conditions on f, g (f ≥ 0, f(x) = 0 ⇔ x = 0, g ≥ 1, monotonicity, ∂_{(1,1)}g ≥ 0), the losses L_{FM,Δ,f,g} and L_{DB,Δ,f,g} (functions of the *difference* of in- and outflow) are stable. TB has no stable variant (§4.2).
- [V] **Theorem 1 (regularization).** With L stable, α_n → 0⁺ and R a regularizer with ∂_{F₀}R > 0 on 0-subflows: if the L_{α_n}-minimizing R-edgeflows converge to a flow, the limit is an acyclic R-flow. The appendix version assumes S at most countable (§3.1; App. B).
  - [V] The authors read it as: regularizers on total edgeflow "might help kill cycles thus shortening the expected sampling time" (§3.1).
- [V] **Experimental truncation and weighting (Cayley graphs).** Paths are generated with the forward policy, neglecting the transition to s_f, up to a cutoff length. Each reached state s_t is weighted by the probability that t ≤ τ. This keeps state batches of fixed size and reduces the variance of the loss estimator (App. C.2). [D] This is the p_t-weighted path batch of EGF v2's Algorithm 1.
- [V] **Exact evaluation (hypergrids).** F_out restricted to S* = F(s₀ → ·)(I − π_f|S*)⁻¹ is too expensive, so a power method is used with a cutoff at λW, λ > 1 ("a good sampler should not need much more step than the width") (App. C.1).
- [V] **Table 1, measurable column.** "sf finitely absorbing: τ ≤ τmax" versus, on finite measures, the E(τ) bound (§3.2, Table 1).
- [V] **Conceded limits.** Hypotheses are "not optimal"; the TB analysis is limited; "the experiments conducted are rather limited"; ergodicity of exploration is "completely open"; initial-flow convergence on Cayley graphs failed (§6.2).

## Verified quotes
> "arXiv:2312.15246v1 [cs.LG] 23 Dec 2023" — p. 1

> "Copyright © 2024, Association for the Advancement of Artificial Intelligence (www.aaai.org). All rights reserved." — p. 1

> "Theorem 2. Assuming R ≠ 0, the sampling time τ of a Rflow is almost surely finite and the sampling distribution is proportional to R." — §3.2

> "Consider (st )t≥0 the Markov chain of transition kernel πf and starting at s0 , the sampling time of the edgeflow F is the last position before reaching the sink:" — §3.2

> "Finite measure: E(τ ) ≤" — §3.2, Table 1

> "sf finitely absorbing: τ ≤ τmax" — §3.2, Table 1

> "The sampler flow of an edgeflow F of forward policy πf and such that E(τ ) < +∞ is the edgeflow F = F out ⊗ πf with" — §A.3, Def. 5

> "Let F be an edgeflow such that E(τ ) < +∞, then F is a flow. If furthermore F is a R-flow then F is a R-flow and F ≤ F ." — §A.3, Prop. 2

> "Corollary 1. The total flow bounds the expected sampling time:" — §A.3

> "For a edgeflow, minimal implies acyclic. For a flow, minimal also implies exactly sampled. If S is uncountable, then a flow may be acyclic and exactly sampled but not be minimal." — §A.4

> "FR is a non-empty affine subspace of ℓ1 (E) :" — §A.5, Prop. 4

> "In particular, F0 = H 1 (G)." — §A.5, Prop. 4

> "In particular, the expected sampling time τ grows to infinity: E(τ ) → +∞." — §3.1

> "One may even take πf deterministic taking rotations such as πf (z) = exp(2iπθ)z with θ irrationnal." — §3.2

> "The above is an instance of acyclic 0-flow. Controlling 0-flows is thus at the very least a theoretical necessity to control that perpetually wandering trajectories and bounding the expected sampling time." — §3.2

> "the expected path length induced by LFM explodes as the paths wander while for LFM,∆,f,g the paths are relatively straight to reward yielding areas." — §5.1

> "Theorem 3. If divf is a proper divergence, then LFM,f , LDB,f are unstable except if divf is the total variation. The losses LFM,g,ν , LDB,g,ν and LTB,g,ν are unstable." — §B.1

> "Assume the sequence (Fn )n∈N converges to a flow, then it converges toward an acyclic R-flow." — §3.1, Thm 1

> "Assume S is at most countable." — §B, Thm 1

> "Theorem 1 suggests that regularizations controlling the size of the total edgeflow, such as the norm of the edgeflow matrix on graphs, might help kill cycles thus shortening the expected sampling time." — §3.1

> "In order to train the flow, a batch of paths are generated using the forward policy the flow neglecting transition to the sink sf so that all paths reach a cutoff length. The states reached by such an unstopped path (st )t≥0 are weighted by the probability that t ≤ τ conditioned by" — §C.2

> "This allows to work with fixed size state batchs and reduce the variance of the estimator of a loss with ν given by the density of paths generated by the flow itself." — §C.2

> "Instead, we use a power method to approximate Fout with a cutoff at λW and λ > 1 with the rationale that a good sampler should not need much more step than the width." — §C.1

> "Paths are drawn with a cut-off length of 80. An optimal strategy yields an expected reward of 20 with an expected length of 5." — §5.2, Fig. 4

> "GFlowNets benefit from finite mixing-time by opposition of the infinite mixing-time of MCMC" — §6.1

> "First, the hypotheses we used on our instability/stability results are not optimal, and they are technical to allow the use of simple arguments." — §6.2

> "Third, the experiments conducted are rather limited compared to the theoretical range of the work." — §6.2

> "However, the ergodicity of exploration with GFlowNets is completely open" — §6.2

## Methods and evidence
- **Data / setting.** Measurable state spaces (Polish in practice) with finite measures. Graphs are the case where the edgeflow is dominated by the counting measure on edges. Hypergrids (cyclic version), Cayley graphs of S_p (p = 20), and Point-Robot-Sparse (CFlowNets).
- **Baselines.** FM/DB/TB losses (Bengio et al., Malkin et al.); CFlowNets, DDPG, TD3, SAC, PPO on the continuous task; a Metropolis–Hastings baseline on Cayley graphs.
- **Evaluation.** Training curves of reward, sampling error E_F, initial-flow error E_I and E(τ). No seeds or variance reported for the graph tasks. E(τ) on hypergrids is estimated with a power-method cutoff, not computed exactly.
- **Artifacts.** None named in the archived text. Morozov et al. thank Brunswic for "providing implementation details" (i.e. the code was not public).

## Limitations and caveats
- **Version.** The archived text is arXiv v1 with the AAAI copyright notice. The author list differs from the proceedings (no Yijun Feng), and the two texts were not compared.
- **Extraction.** Overbars (F̄ vs F) and most displays are lost. Proposition 2's proof, as extracted, ends with "1_{S*} lim F_out π_f^k = 0". Read without bars this would force F̄ = F for every R-flow, contradicting Example 7.1 (flows with a 0-subflow). The bars cannot be restored from the text. Corollary 1 appears off by one (Key points, [D]).
- **Scope.**
  - Theorem 1 needs a countable S and assumes the minimizers converge.
  - Theorem 3 is a directional-derivative statement. It shows the losses do not penalize circulation, not that training dynamics end in cycles. With a frozen backward policy the optimum is unique (Morozov Cor. 3.11), and circulation is how strictly unimodal generators reach it ([[brunswic2026universality]] §5). The abstract's "losses used so far push flows to get stuck into cycles" therefore holds in the free-edgeflow regime the paper studies, not universally. The text supports it there, so `claims_exceed_evidence = false`, but it is contested in scope [C: vs morozov2025revisiting].
- **No quantitative claims.** No rate, no sample complexity, and no bound on E τ in terms of mixing. E(τ) is controlled only through flow mass.
- **Small experiments** (conceded), with no variance reported on graphs.

## Relevance to the questions
- **(ix) Q9 trajectory length.**
  - Theorem 2 is the **inequality** E τ ≤ F_out(S*)/R(S*) on **general measurable spaces**, the origin of EGF's Theorem 2.1. It transfers to EGF verbatim (atomic kernels are allowed; nothing needs densities).
  - The sharper statement is Corollary 1: E τ equals the mass of the **sampler (occupation) flow**, and F̄ ≤ F with equality iff F is exactly sampled. The gap F − F̄ is a 0-flow.
  - On graphs every 0-flow is a sum of cycles. On continuous spaces there are **acyclic 0-flows**, and the paper's example, an irrational rotation, is exactly EGF's situation. [D] For any λ-preserving π, (π, cλ) is a 0-flow, so the multiple R = (T+1)Mλ added in lean-egf's `tvMass_construction` is an acyclic 0-flow of mass (T+1)M. It leaves the sampled law unchanged and raises the bound on E τ by its mass per unit initial flow, as [[brunswic2026universality]] §1.2 says of circulations.
  - [D] Whether it raises the *actual* E τ is the question of exact sampling. Under λ-ergodicity and F_term ≠ 0, F − F̄ = 0 for flows ≪ λ (argument in [[brunswic2026universality]] (ix)), so the bound is an identity for EGF.
  - No Green operator, Poisson equation, stopping-rule or mixing-time content.
- **(x) Q10 sample complexity.**
  - No guarantees.
  - Methodologically relevant: the **cut-off path batches with states weighted by P(t ≤ τ)** (App. C.2), the estimator EGF v2's Algorithm 1 inherits (p_t-weighted paths to t_max), motivated by variance reduction. The paper gives no analysis of its bias (the truncation at the cutoff) or variance.
  - The power-method cutoff at λW for E(τ) and F_out is a heuristic truncation.
- **(xi) Q11 / Lean.**
  - Nothing formal in the paper. Theorem 2 is Lean-certified downstream as `GFNBounds.Core.SamplingGeneral.MFlow.sampling_theorem` ([[brunswic2026universality]] Thm 1/14) and in lean-egf as `EGF.sampling_theorem`.
  - [D] The sampler-flow identity (E τ = occupation mass) is a Tonelli argument (`MeasureTheory.lintegral_tsum`, `ENNReal.tsum_comm`) once the stopped chain's laws are defined by recursion, as GFNBounds does.
  - **V2:** supports the E τ-vs-mass side (bound by total outflow).
  - **V1, V3, V4, V5:** silent.

## Contradictions and tensions
- [[morozov2025revisiting]] [C], on several points:
  1. Morozov refine Theorem 2 to an identity, E[nτ] = Σ_s F(s)/F(s_f), for flows induced by a positive backward policy on finite graphs. This is consistent with Corollary 1 here, since those flows are exactly sampled.
  2. Morozov argue that "flows cannot be consistently defined as unnormalized visitation probabilities", against this paper's claim that all acyclic definitions extend. They define flows as expected visit counts, which is this paper's sampler flow.
  3. With a fixed backward policy, stability "does not play a factor" (Cor. 3.11). With a trained backward policy, Morozov find the *scale* of the error (Δ log F vs ΔF) matters more than stability. Stable ΔF losses are biased, and unstable Δ log F losses with state-flow regularization sample better.
  4. Morozov note this paper "overlooked" that P_B can be fixed by hand.
- [[brunswic2026universality]] keeps this paper's stability notion and its sampling theorem (Thm 1, certified). It shows that freezing gives curvature but not stability. It adds that under a frozen P_B, circulation is how strictly unimodal generators reach balance, which qualifies "push flows to get stuck into cycles".
- With the round-1–4 KB: the acyclic 0-flow on the circle is the GFlowNet face of the ergodic-rotation examples. An irrational rotation alone has no spectral gap (cf. [[bekka2015spectral]], [[hoory2006expander]] on when averaging operators have gaps), so the wandering it creates is not damped. For EGF it is the gap of the averaged family that makes F − F̄ vanish ([D]).
- (Round 6) [[lovasz2021flows]] Thm 4.17 realises every acyclic flow on a standard Borel space by its own random walk, the measurable counterpart of exact sampling for acyclic flows.

## Open questions
- Is Corollary 1's identity off by one in the published version too (F̄(S* → S*) vs F̄_out(S*))? The proceedings PDF should be checked.
- On uncountable S, which acyclic 0-flows can a trained flow acquire when π is ergodic? [D] For λ-preserving ergodic π the only absolutely continuous ones are multiples of λ, which are not sampled-through when F_term ≠ 0.
- What is the bias of the cut-off, P(t ≤ τ)-weighted path estimator at a finite cutoff? This feeds V4 / t_max.

## Leads for next round
- term: sampler flow / exactly sampled flow; 0-flow, acyclic 0-flow, cyclic type; minimal edgeflow; stable loss; trajectory flow; cycle representations of Markov processes.
- cited (author–year; no reference numbers in the paper):
  - Kalpazidou 2007, *Cycle representations of Markov processes*, Thm 3.3.1 (flows as sums of cycles).
  - Lahlou et al. 2023 (continuous GFlowNets).
  - Bengio et al. 2021b, "GFlowNet Foundations" (sampling theorem; JMLR 2023).
  - Malkin et al. 2022 (trajectory balance).
  - Madan et al. 2022 (subtrajectory balance).
  - Andrieu & Thoms 2008 (adaptive MCMC ergodicity criteria).
  - Douc–Moulines–Priouret–Soulier 2018 (*Markov chains*).
  - Kifer 2012 (random transformations).
  - Polyanskiy & Wu (f-divergences).
- author: L. M. Brunswic; Y. Li (Huawei Noah's Ark); follow-ups by N. Morozov et al. and Brunswic et al. 2025a (EGF).
