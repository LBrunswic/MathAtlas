# morozov2025revisiting — Revisiting Non-Acyclic GFlowNets in Discrete Environments

Nikita Morozov, Ian Maksimov, Daniil Tiapkin, Sergey Samsonov (HSE Moscow; CMAP École polytechnique; Paris-Saclay)
ICML 2025 (PMLR 267:44887–44910) · arXiv:2502.07735 (archived text is **v3, 11 Sep 2025**, carrying the ICML 2025 proceedings header) · `pdf/morozov2025revisiting.pdf`

**Tier: T2** — peer-reviewed (ICML 2025), with code released (github.com/GreatDrake/non-acyclic-gfn), proofs given in full in the appendix, and 3 seeds on the permutation tasks. Its existence result and hitting-time machinery are re-proved and Lean-certified in [[brunswic2026universality]], but that is a withdrawn preprint, so this is not counted as independent replication.
**Relevance: 2** — Q9: the published **identity** E[nτ] = (Σ_s F(s))/F(s_f), the equivalence "smallest expected trajectory length ⇔ smallest total flow", and finiteness of E[nτ] under P_B > 0, all on **finite graphs**. Q10: state-flow regularization and the on-policy weighting of the regularizer; no sample complexity.
**Read:** full text (v3: main text, Appendices A (proofs), B (training policy, scaling, exact solution), C–D (experiments)).

## Summary
The paper rebuilds the theory of non-acyclic GFlowNets on finite graphs from scratch, without the measure theory of [[brunswic2024theory]], starting from a backward policy P_B > 0. The trajectory distribution P(τ) = ∏ P_B(s_t | s_{t+1}) is the time reversal of an absorbing random walk from s_f to s₀. It is a probability on the (now infinite) set of finite trajectories, with **finite expected length** (Lemma 3.4).

State and edge flows are defined as F(s_f) times **expected visit counts**, not as visitation probabilities, which fail flow matching on cyclic graphs. These flows satisfy flow and detailed balance (Prop. 3.6). Every positive flow-matching edge flow arises this way (Prop. 3.7), and each P_B has a unique forward policy P_F with the same trajectory distribution (Prop. 3.8).

Consequences:
- With P_B fixed, any acyclic-GFlowNet loss learns P_F and the solution is unique, so the "stability" of [[brunswic2024theory]] plays no role (Cor. 3.11).
- E[nτ] equals the normalized total state flow (Prop. 3.12), so minimizing expected trajectory length is minimizing total flow. The paper approximates this by DB plus λΣF(s) regularization.
- The GFlowNet ↔ entropy-regularized RL equivalence of Tiapkin et al. extends to cyclic graphs (Thm 3.13).

Experiments on cyclic hypergrids and permutation Cayley graphs support a "scaling hypothesis": the flow scale of the error (Δ log F vs ΔF), not stability, controls trajectory length.

## Key points
- [V] **Assumption 3.1:** G is finite, has a source s₀ and a sink s_f, and every state lies on a path from s₀ to s_f. The set T of trajectories can be infinite (§3.1). **All theorems are finite-graph theorems.**
- [V] **Lemma 3.4.** If P_B(s | s′) > 0 on every edge, then P(τ) is a probability distribution on T and its **expected trajectory length is always finite** (§3.2). [V] The proof uses the reversed walk, which is an absorbing finite-state chain: each state's return probability is < 1 (App. A.1).
- [V] **Flows cannot be visitation probabilities on cyclic graphs** (they fail flow matching). Flows are defined as F(s) := F(s_f)·E[Σ_t 1{s_t = s}], the expected number of visits (Def. 3.5, eq. (8)) (§2.2, §3.3).
- [P] **Prop. 3.6:** these flows satisfy flow matching, detailed balance with P_B, and F(s₀) = F(s_f). **Prop. 3.7:** every positive edge flow F : E → ℝ_{>0} satisfying flow matching is induced by its own backward policy P_B(s | s′) = F(s → s′)/Σ F(s″ → s′) and by F(s_f). So **every positive flow on a finite graph is a visit-count flow** (§3.3).
- [P] **Prop. 3.8:** for any P_B > 0 there is a unique P_F inducing the same P(τ), satisfying detailed balance (§3.4).
- [V] **Corollary 3.11:** with P_B > 0 fixed, any acyclic-GFlowNet loss learns P_F. There is always a unique solution with finite expected trajectory length, so "the stability of the loss ... does not play a factor" (§3.4).
- [V] **The cost of a fixed P_B:** the expected trajectory length of a manually chosen P_B "can be large". On the 20⁴ hypergrid it is "several orders of magnitude larger" than on the small grid, "making this approach impractical" (§3.5, §4.2).
- [V] **Prop. 3.12 (the identity).** "Given a trajectory distribution P, its expected trajectory length is equal to the normalized total flow": E[nτ] = (1/F(s_f))·Σ_{s∈S∖{s₀,s_f}} F(s). The display is [P], garbled (§3.5, eq. (10)).
  - [V] The proof is one line: a trajectory's length is the sum of its visits to each state, and the expectation is exchanged with the sum (App. A.6).
  - [V] "This result is a refinement of Theorem 2 of (Brunswic et al., 2024), which states only '≤' inequality" (§3.5).
- [V] **The equivalence:** "Learning a non-acyclic GFlowNet with the smallest expected trajectory length is equivalent to learning a non-acyclic GFlowNet with the smallest total flow" (§3.5).
- [P] **State-flow regularization.** The constrained problem min Σ_s F(s) subject to detailed balance and the reward constraint (eq. (11)) is approximated by the DB loss plus λF_θ(s) (eq. (12)). λ trades expected length against accuracy (§3.5).
  - [V] Larger λ gives shorter trajectories but, if too large, a "significantly biased" forward policy (App. D, Fig. 5).
- [V] **On-policy weighting (App. B.1).** Trained on-policy, the regularizer's expected gradient weights each state's flow by its expected number of visits. "on-policy training tries to minimize the sum of squared state flows rather than the sum of state flows". Applying the regularizer only at the first state of each trajectory (with a uniform P_F(· | s₀)) restores Σ F(s).
- [V] **Exact solution (App. B.4).** The normalized flows F(s)/F(s_f) are the s_f-row of the Kemeny–Snell fundamental matrix N = Σ Q^k = (I − Q)⁻¹ of the absorbing reversed chain, "where I − Q is always invertible (Kemeny & Snell, 1969, Theorem 3.2.1)".
- [V] **Theorem 3.13:** non-acyclic GFlowNets with fixed P_B are entropy-regularized RL with λ = 1 in the deterministic graph MDP (rewards log P_B and log R; no discount). The Tiapkin et al. proof by topological induction does not transfer, so a new proof is given (§3.6; App. A.7).
- [V] **Experiments.** Hypergrids 7×7 and 20⁴; permutations n = 8 and n = 20, the latter with ≈ 2.4·10¹⁸ states (the exponent is [P], garbled as "1018"). Mean ± std over 3 seeds on permutations. Fixed-P_B training converges to the true expected length (Fig. 1). With trained P_B, Δ log F losses without regularization have mean length → ∞ on the large grid (Fig. 4). ΔF losses keep lengths small but are biased (§4.2–4.4).

## Verified quotes
> "arXiv:2502.07735v3 [cs.LG] 11 Sep 2025" — p. 1

> "Proceedings of the 42 nd International Conference on Machine Learning, Vancouver, Canada. PMLR 267, 2025." — p. 1

> "Source code: github.com/GreatDrake/non-acyclic-gfn." — §1

> "0) graph G is finite; 1) There is a special initial state s0 with no incoming edges and a special sink state sf with no outgoing edges; 2) For any state s ∈ S there exists a path from s0 to s and a path from s to sf ." — §3.1, Assumption 3.1

> "While G itself is always finite, the main difference with acyclic GFlowNets is that T can be infinite, and T can contain trajectories of arbitrary length." — §3.1

> "Let PB (s | s′ ) be a backward policy, such that PB (s | s′ ) > 0 for any edge s → s′ ∈ E." — §3.2, Lemma 3.4

> "Moreover, its expected trajectory length is always finite" — §3.2, Lemma 3.4

> "First, notice that ps < 1." — §A.1, proof of Lemma 3.4

> "flows cannot be consistently defined as unnormalized visitation probabilities." — §2.2

> "we cannot define edge flows as visitation probabilities" — §3.3

> "Let F : E → R>0 be a function that satisfies the flow matching conditions (3)." — §3.3, Prop. 3.7

> "Lemma 3.4 and Proposition 3.8 imply that there is always a unique solution with a finite expected trajectory length, thus the stability of the loss (Brunswic et al., 2024) does not play a factor." — §3.4, Cor. 3.11

> "The main disadvantage of learning with a fixed backward policy in non-acyclic GFlowNets that does not arise in acyclic GFlowNets is the fact that the expected trajectory length Eτ ∼P [nτ ] of a manually chosen PB can be large." — §3.4

> "In addition, (Brunswic et al., 2024) show that the expected trajectory length is" — §2.2

> "bounded by the total normalized state flow" — §2.2, eq. (6)

> "Given a trajectory distribution P, its expected trajectory length is equal to the normalized total flow:" — §3.5, Prop. 3.12

> "This result is a refinement of Theorem 2 of (Brunswic et al., 2024), which states only ’≤’ inequality in (10)." — §3.5

> "Learning a non-acyclic GFlowNet with the smallest expected trajectory length is equivalent to learning a non-acyclic GFlowNet with the smallest total flow." — §3.5

> "Using the fact that the length of a trajectory is the sum of the numbers of visits to each individual state in the graph, we obtain that" — §A.6

> "where λ > 0 is a hyperparameter that controls a trade-off between an expected trajectory length and an accuracy of matching the reward distribution." — §3.5

> "This implies that on-policy training tries to minimize the sum of squared state flows rather than the sum of state flows." — §B.1

> "where I − Q is always invertible (Kemeny & Snell, 1969, Theorem 3.2.1). One can note that normalized flows F(s)/F(sf ) coincide with the expected number of visits to s when starting from sf" — §B.4

> "Note that the proof of (Tiapkin et al., 2024) cannot be directly transferred to the non-acyclic setting since it is based on induction over the topological ordering of vertices of G, which exists only for acyclic graphs." — §3.6

> "An expected trajectory length induced by the chosen fixed backward policy is several orders of magnitude larger than for a smaller grid, making this approach impractical." — §4.2

> "First, we note that both (DB, ∆ log F) and (SDB, ∆F) with fixed PB converge to the true expected trajectory length induced by the fixed backward policy, which is in line with Corollary 3.11." — §4.2

> "Here we note that when ∆ log F scale losses are employed without state flow regularization, mean trajectory length tends to infinity." — §D, Fig. 4

> "Larger values of λ lead to smaller mean trajectory length, however, if λ is too large, the obtained forward policy will be significantly biased." — §D, Fig. 5

> "n = 20 results in a more challenging environment with ≈ 2.4 · 1018 states" — §4.3

> "Mean and std values are computed over 3 random seeds." — §4.3, Table 1

> "Table 1 presents the results for n = 8 and n = 20." — §4.3

> "We begin our analysis with a 7 × 7 grid to study the effects of learning under a fixed backward policy compared to a trainable backward policy." — §4.2

> "Next, we consider a larger 20 × 20 × 20 × 20 hypergrid." — §4.2

> "An important fact from the literature on acyclic GFlowNets (Malkin et al., 2022; Bengio et al., 2023) that was overlooked in the work of (Brunswic et al., 2024), but holds in the non-acyclic case as well, is that it is generally easy to manually pick a backward policy such that the induced trajectory distribution will satisfy the reward matching condition." — §3.4

## Methods and evidence
- **Data / setting.** Finite directed graphs with cycles (Assumption 3.1), a positive backward policy, and rewards R > 0 on terminal states. Environments: cyclic hypergrids (7×7, 20×20×20×20) and permutations with adjacent swaps plus a circular shift (n = 4, 8, 20) and reward exp(½·#fixed points).
- **Baselines.** DB, the stable DB (SDB) of [[brunswic2024theory]], each in Δ log F and ΔF scale, with and without the state-flow regularizer λ ∈ {10⁻³, 10⁻⁵}. Fixed vs trained P_B.
- **Evaluation.**
  - Metrics: TV/L¹ of empirical vs exact target (hypergrids; exact Z); fixed-point statistics C(k), the mean-reward error ΔR and |log Z_θ − log Z| (permutations, with exact reference values); mean trajectory length.
  - 3 seeds (Table 1); on-policy Adam training.
- **Artifacts.** Code public (GreatDrake/non-acyclic-gfn). Exact flows for small environments via (I − Q)⁻¹ (App. B.4).

## Limitations and caveats
- **Finite graphs only.** Every theoretical statement assumes G finite (Assumption 3.1) and P_B > 0. Lemma 3.4's finiteness of E[nτ] uses finiteness essentially: return probabilities < 1 over finitely many states. On a countable graph it fails: [[brunswic2026universality]]'s doubling graph has a positive P_B with a transient backward chain (s < 1), or finite mean length with an unbounded Green operator (s = 1, c < 1).
- **The identity is for visit-count flows.** Prop. 3.12 holds for flows induced by P_B, i.e. expected visit counts. Prop. 3.7 shows every *positive* flow on a finite graph is of that kind. Flows with zero edges carrying a closed circulation (the 0-flows of [[brunswic2024theory]]) are outside it, which is why Brunswic's general statement is an inequality.
- **The scaling hypothesis is empirical**, not proved (§4). The authors flag the on-policy regularizer bias (App. B.1) and did not resolve it ("does not significantly influence the results").
- **Abstract vs results.** The abstract is hedged ("simpler theoretical framework", "insights") and matches the propositions, so `claims_exceed_evidence = false`.
- **No rates, no sample complexity, no generalization bounds.** The n = 20 experiments need generalization to unseen states, but no theory is given.

## Relevance to the questions
- **(ix) Q9 trajectory length.**
  - **Identity, finite graphs.** E[nτ] = Σ_{s∉{s₀,s_f}} F(s)/F(s_f) (Prop. 3.12), proved by summing visit indicators. [D] In EGF notation Σ_s F(s) = F_term(S) + F*_out(S) (the total outflow, including stopping), F(s_f) = Z = F_init(S), and nτ counts the visited states, as EGF's τ does. So the identity reads **E τ = 1 + F*_out(S)/F_init(S)**: the equality case of EGF Theorem 2.1 and of [[brunswic2026universality]] Thm 1 (whose exp19a finds "the bound is attained").
  - **Transfer to 𝕋².** The paper says nothing beyond finite graphs. [D] The identity extends to EGF's atomic kernels on 𝕋² whenever π is λ-ergodic (e.g. under the L² gap 23/2640), F_term ≠ 0 and F_out ≪ λ. The non-sampled part D = V − Ō of the total outflow is π-invariant, ≪ λ and supported on {f_term = 0}, hence 0 (argument in [[brunswic2026universality]] (ix)). This is the measurable analogue of Prop. 3.7's "positive flows are visit-count flows".
  - **Finiteness (Lemma 3.4).** E[nτ] < ∞ under P_B > 0 is a finite-graph fact and **does not transfer**. In EGF, finiteness of E τ comes instead from finiteness of the outflow mass (Theorem 2.1).
  - **Comparison with the universality construction.** In lean-egf's `tvMass_construction` the outflow has mass (T+1)M by design (R = (T+1)Mλ). By the identity, [D] the actual E τ of the (forced-)balanced sampler is 1 + (outflow mass)/(initial mass), so **V2's E τ ≤ M(T+1) + 1 is tight given the construction, not slack**. Shortening trajectories means shrinking the outflow, which is Morozov's "smallest total flow". [D] The minimal outflow for *exact* matching is ess sup(−Sφ), which can be infinite for EGF ([[brunswic2026universality]] (ix)). So the ε-truncation is what makes total flow finite.
  - **Exact solve.** Normalized flows are the s_f-row of the Kemeny–Snell fundamental matrix N = (I − Q)⁻¹ of the absorbing reversed chain. That is a Green function of a *killed* chain, which needs no gap, in contrast with the Green operator of an ergodic chain (B̂ in [[brunswic2026universality]]).
  - No mixing-time, spectral-gap, Poisson-equation or stopping-rule optimality content. V5 (lower bounds) is untouched.
- **(x) Q10 sample complexity.**
  - No guarantees.
  - Relevant methodology: (i) the regularizer λΣF(s) is exactly a penalty on E τ − 1 by Prop. 3.12 ([D]: in EGF terms, adding λF_out(S) to the KL-weak-FM loss penalizes E τ linearly); (ii) **on-policy sampling weights states by the occupation measure**, so a per-visit regularizer minimizes Σ F(s)² instead (App. B.1). [D] This is the same occupation-weighting that makes EGF v2's path averages (p_t-weighted paths) estimate ν-integrals under the visit measure rather than λ.
  - The practical guidance is empirical: Δ log F scale with state-flow regularization for accuracy; ΔF scale is biased toward small flows.
- **(xi) Q11 / Lean.**
  - Nothing formal in the paper. [D] The identity is elementary to formalize: Tonelli on visit indicators, `MeasureTheory.lintegral_tsum` / `ENNReal.tsum_comm`. The finite-graph part is linear algebra (`Matrix.inv` of I − Q).
  - [[brunswic2026universality]] certifies the related results in GFNBounds/Graph/Morozov.lean (`coercivity_morozov`, `morozov_rate`, `lam_eq_visits_div`; App. E) and names Morozov as the source of existence.
  - **V2:** supports the relation E τ ⇔ outflow mass as an *identity* (finite graphs).
  - **V1, V3, V4, V5:** silent.

## Contradictions and tensions
- [[brunswic2024theory]] [C], on four points:
  1. (a) This paper refines Theorem 2's "≤" to "=" for visit-count flows. That is consistent with Brunswic's Corollary 1 (E τ = sampler-flow mass), not contradictory.
  2. (b) It contradicts Brunswic's claim that all acyclic definitions extend to cycles: flows cannot be visitation probabilities.
  3. (c) It contests the role of stability. With P_B fixed, stability is irrelevant (Cor. 3.11). With P_B trained, the error *scale* matters more (scaling hypothesis), and the stable SDB in ΔF scale is biased.
  4. (d) It notes Brunswic overlooked that P_B can be fixed by hand.
- [[brunswic2026universality]]:
  - **Agreement.** It credits Morozov with existence on finite graphs and reproves it via the loop closure. It uses Morozov's mean backward length σ̄ in its hitting-time bound and global rate (Thms 6, 12).
  - **Tension in scope.** The doubling graph shows that finiteness of E[nτ] (Lemma 3.4), automatic on finite graphs, is **not sufficient** on infinite graphs. There a finite mean backward length coexists with B̂ = ∞ and failed exact L² flow matching, and the mean backward length "is not the quantity to estimate": B̂ is.
  - The two papers measure different things. Morozov minimize E[nτ] to keep *sampling* short; Brunswic 2026 argue *training* speed is priced by B̂.
- With round-5 notes on stopping rules (not yet present at writing: [[lovasz1995exact]], [[beveridge2010exit]]): the identity "mean length = total exit frequency" is the conservation identity of exit frequencies. Morozov's flows are the exit frequencies of the stopping rule "walk forward with P_F until s_f". To be cross-linked when those notes exist.
- (Round 6) [[maksimov2026your]] and [[morozov2026learning]] answer the first open question below: with a trained P_B the least total flow is a Kantorovich (Beckmann) cost with graph distance, not the access time of a fixed chain. Its minimizers lie outside the class P_B > 0. [[kelner2010electric]] and [[kolesov2026electric]] give an explicit flow, the electric walk.

## Open questions
- Is the minimal total flow over trained P_B (Morozov's objective) the Lovász–Winkler access time from the initial distribution to the target, as the round's guiding lead suggests? Morozov give no characterization of the minimum.
- On infinite or continuous spaces, what replaces Lemma 3.4? [D] For EGF, finiteness of E τ is finiteness of the outflow mass; with exact matching that is ess sup(−Sφ) < ∞, an L^∞ condition.
- Does on-policy training of EGF's KL-weak-FM loss carry the same Σ F² bias for any outflow regularizer?

## Leads for next round
- term: expected visit counts / visit-count flows; absorbing Markov chain fundamental matrix; state-flow regularization; flow scale vs log-flow scale (scaling hypothesis); regularized shortest path problem; soft Bellman / entropy-regularized RL with γ = 1.
- cited (author–year; no reference numbers in the paper):
  - Kemeny & Snell 1969, Thm 3.2.1 (invertibility of I − Q).
  - Tiapkin et al. 2024, AISTATS (GFlowNets as entropy-regularized RL).
  - Deleu 2025, arXiv:2501.05498 (constrained optimization for cycles).
  - Gritsaev et al. 2025, ICLR (backward policy optimization).
  - Jang et al. 2024a (pessimistic backward policy).
  - Shen et al. 2023, ICML (mean-reward metric).
  - Bertsekas 2012 (stochastic shortest path).
  - Douc et al. 2018.
  - Malkin et al. 2022; Bengio et al. 2023.
- author: N. Morozov, D. Tiapkin, S. Samsonov (HSE / CMAP); T. Deleu.
