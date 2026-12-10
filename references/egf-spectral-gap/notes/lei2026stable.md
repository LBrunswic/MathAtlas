# lei2026stable — Stable GFlowNets with TV Monitoring and Probabilistic Guarantees

Zengxiang Lei, Ananth Shreekumar, Jonathan Rosenthal, Ruoyu Song, Álvaro A. Cárdenas, Daniel J. Fremont, Dongyan Xu, Satish V. Ukkusuri, Z. Berkay Celik
arXiv 2026 (v4, 6 Nov 2026, cs.LG; marked "Preprint.") · arXiv:2605.01729 · `pdf/lei2026stable.pdf`

**Tier: T3**. This is an unreviewed preprint (`preprint_only`). It has released code (`artifacts`, GitHub URL given; not inspected) and full proofs in Appendix B. The reader re-checked the proofs of Theorems 3.5 and 3.6 line by line and found them correct. There are 5 seeds per experiment. The abstract matches the theorems. The headline certificate (B_TV) is vacuous (1.0000) on 3 of the 7 settings of Table 3; the authors concede this.
**Relevance: 2**. It bears on Q10: GFlowNet loss-to-TV bounds, a finite-sample TV certificate from i.i.d. trajectories, and the converse that small TV does not bound the loss. It bears on Q9 only negatively: the per-transition (FM/DB) bounds grow with the maximal trajectory length L, so they are vacuous for non-acyclic flows. Q11 is touched only through elementary order-statistics arguments.
**Read:** full text, §§1–6 and Appendices A–E. Appendix F (extra experiments) was skimmed.

## Summary
The paper studies GFlowNets on a **finite DAG** and asks what a bounded training loss certifies about the total-variation (TV) error of the terminal distribution. It first shows that the converse direction fails. When one rare leaf gains reward in a g-ary tree of depth h, the TV error is about 1/gʰ, but the FM/DB/TB/subTB losses equal (log ε)², which diverges. The loss is driven by the worst *local* contrast ratio, while TV is driven by the aggregate ratio. It then proves loss-to-TV bounds. A uniform TB bound L_TB(τ) ≤ c² on every trajectory gives TV ≤ 1 − e^{−2c}, independently of trajectory length. Per-transition (DB/FM) bounds give TV ≤ 1 − e^{−2Lc}, where L is the maximal number of transitions. To make the uniform hypothesis checkable, Theorem 3.6 adds a finite-sample certificate. It uses m trajectories sampled from the target (x ∼ π_target, then backward policy P_B) and n trajectories from the forward policy. If c² is the largest TB loss observed among them, then with confidence 1 − 2α, TV ≤ e^{2c} − 1 + log(1/α)/m + log(1/α)/n. This is a distribution-free tolerance (order-statistics) argument, not a concentration inequality for an average. A "reference flow" δ(τ) added to both sides of TB caps the loss at a multiplicative fidelity cost (Theorem 3.10). Theorem 3.11 is a version of the certificate that holds simultaneously over the threshold c. The resulting Stable GFlowNets algorithm is evaluated on Regular Tree, Hypergrid, L14-RNA1 and sEH.

## Key points
- [V] Setting: a **finite directed acyclic graph**, unique source s₀ and sink s_f, complete trajectories of finite length; TV is half the L¹ distance between the terminal law P_T and π_target = R/Z* (§2, eq. 5).
- [V] Converse fails (Remarks 3.1–3.2): adding reward to one leaf of a gʰ-leaf tree gives TV ≈ 1/gʰ while the non-zero FM/DB/TB/subTB losses are all (log ε)², diverging as ε → 0 (§3.1).
- [V] Proposition 3.4: the supremum of the loss is governed by the worst-case local contrast ratio, sup L_GFN = (log min_{x} Λ_{x})², for GFN ∈ {FM, DB, TB, subTB} (§3.1, eq. 9). [P] Proposition 3.3 sandwiches TV between (Z* − Z*_{X_sub})(1 − Λ_X)/Z* and 1 − Λ_X (eq. 8; formula garbled in extraction).
- [V] Theorem 3.5 (trajectory level): if L_TB(τ) ≤ c² **for every** complete trajectory τ ∈ T, then TV(P_T, π_target) ≤ 1 − e^{−2c}, a bound "independent of the trajectory length" (§3.2, eq. 10). The hypothesis is a **uniform** (sup) control of the log-ratio log(ZP_F(τ)/(R(x)P_B(τ|x))). No average-loss version is given.
- [V] Theorem 3.5 (transition level): if L_DB ≤ c² or L_FM ≤ c² and trajectories have at most L transitions, TV ≤ 1 − e^{−2Lc} (eq. 11). The proof telescopes the signed residuals along a trajectory, so the TB loss is at most L²c² (App. B).
- [V] Theorem 3.6 (finite-sample certificate): sample m trajectories i.i.d. from π̂(τ) = π_target(x_τ)P_B(τ|x_τ) and n i.i.d. from P_F. Let c² be the largest observed TB loss. With confidence 1 − 2α, TV ≤ e^{2c} + 1 − α^{1/m} − α^{1/n} ≤ e^{2c} − 1 + log(1/α)/m + log(1/α)/n (§3.2, eq. 12). [P] The square-root sign in "c = √(max L_TB)" and the exponents 1/m, 1/n are lost in extraction. The reading is fixed by the proof (App. B), which bounds ε_c by 1 − α^{1/m}.
- [V] Mechanism of the certificate: a one-sided distribution-free tolerance bound (Hahn–Meeker), P(ε_c > ξ) ≤ (1 − ξ)^m, for the target mass ε_c of the "bad set" {L_TB > c²}. The same bound is applied to its forward mass η_c, followed by a union bound. Then TV(P_F, π̂) ≤ (e^{2c} − 1) + ε_c + η_c. Terminal TV is at most trajectory TV (App. B).
- [P] Hence the sample-size dependence is **log(1/α)/m + log(1/α)/n, not 1/√m**. The certificate only says that *every* sampled trajectory has loss ≤ c² (the empirical maximum), so it is a coverage statement about an order statistic, not a concentration bound for an empirical mean (App. B, reader's reading of the proof).
- [V] The certificate is "independent of the state-space size" (§3.2). [P] It needs **exact i.i.d. samples from the target trajectory law** (x ∼ π_target, then P_B). In practice this is replaced by a top-K high-reward buffer, which only certifies the renormalised subgraph X_sub (Corollary 3.7, §3.4, Algorithm 1).
- [V] Theorem 3.10 (reference flow): adding δ(τ) ≥ 0 to both sides of TB with L_aug ≤ c² gives TV ≤ (1 − e^{−2c})(1 + Δ/Z*)/(1 + (1 − e^{−c})Δ/Z*) ≤ (1 − e^{−2c})(1 + Δ/Z*), where Δ = Σ_τ δ(τ) (eq. 16). [P] The formula is garbled in extraction and was read from the proof in App. B.
- [V] Theorem 3.11 holds **simultaneously for every c ∈ C**. It uses the two-sided tolerance bound β_k(α), which solves (1 − β)^{k−1}[1 + (k − 1)β] = α, or the looser 2 log(2/α)/m + 2 log(2/α)/n (eq. 18–19, App. B).
- [V] Empirical certificate quality (Table 3): best B_TV is 0.0747 on RegularTree D = 5 and 0.2542 on Hypergrid D = 4, H = 8. It is **1.0000 (vacuous)** on Hypergrid H = 16, H = 32 and L14-RNA1 (§5.3, Table 3). The settings are confidence 0.9 (α = 0.05) and TV target d = 0.01; only the Regular Tree run met the certification stop (App. E.2).
- [V] Training result (Table 2, 5 seeds): on sEH, Stable finds 14,142.6 scaffolds against 8,680.2 for TB with backward sampling, a 63% improvement (§5.2).
- [V] Related work as the paper states it: Krichel et al. [2024] relate the **average** TB loss to its sampled estimate; Silva et al. [2025a] connect flow perturbations to TV (FCS metric); Silva et al. [2025b] bound TV through trajectory-level violations computed with the true π(x) (§4).
- [V] Conceded limits: guarantees rely on backward sampling, which "could be difficult in continuous settings"; the certificate "can be overly conservative"; extending Theorem 3.6 to continuous state spaces is open (§6).

## Verified quotes
> "we first assess the sensitivity of GFlowNet objectives, demonstrating that a small Total Variation (TV) distance between the learned and target distributions does not preclude an unbounded training loss." — §Abstract

> "Notation. We consider a finite directed acyclic graph (DAG) G = (S, A)" — §2

> "adding a reward to a single leaf in a large tree (g h leaves) results in a negligible Total Variation error of T V (PT , πtarget ) ≈ 1/g h . However, Remark 3.2 reveals that the local loss scales as (log ϵ)2 . As ϵ → 0, the training loss diverges to +∞, even though the global distribution is nearly correct." — §3.1

> "the supremum of the training loss is governed by the worst-case local contrast ratio, given by:" — §3.1, Prop. 3.4

> "Trajectory-level Objective. If the trajectory loss is bounded, i.e., LT B (τ ) ≤ c2 , ∀τ ∈ T , the TV error is bounded by:" — §3.2, Thm 3.5

> "TV(PT , πtarget ) ≤ 1 − e−2c" — §3.2, eq. 10

> "This bound is independent of the trajectory length, as TB optimizes the full path consistency directly." — §3.2

> "For trajectories of maximum number of transitions L, the error bound degrades linearly with depth in the log-domain:" — §3.2

> "TV(PT , πtarget ) ≤ 1 − e−2Lc" — §3.2, eq. 11

> "Thus LTB (τ ) ≤ L2 c2 for every τ ∈ T ." — §B, proof of Thm 3.5

> "As verifying the loss LT B ≤ c2 for each trajectory is intractable, we develop a probabilistic certificate using random sampling. Notably, this certificate is independent of the state-space size." — §3.2

> "Sample another n trajectories independently using PF . Let c = maxi≤m+n LT B (τi ), with confidence 1 − 2α, the global TV error is bounded by:" — §3.2, Thm 3.6

> "TV(PT , πtarget ) ≤ e2c + 1 − α m − α n ≤ e2c − 1 +" — §3.2, eq. 12

> "The one-sided distribution-free tolerance bound [Hahn and Meeker, 2011] gives, for any ξ ∈ (0, 1)" — §B, proof of Thm 3.6

> "P r(ϵc > ξ) ≤ (1 − ξ)m" — §B, proof of Thm 3.6

> "By the union bound, we have ϵc ≤ 1 − α1/m and ηc ≤ 1 − α1/n together hold with confidence 1 − 2α." — §B, proof of Thm 3.6

> "TV(PF , π̂) ≤ (e2c − 1) + ϵc + ηc" — §B, proof of Thm 3.6

> "If the reference training loss is bounded by Laug (τ ) ≤ c2 , the terminal distribution PT induced by the learned forward policy satisfies:" — §3.3, Thm 3.10

> "With confidence 1 − 2α, the following bound holds simultaneously for every c ∈ C:" — §B, Thm 3.11

> "By the two-sided distribution-free tolerance bound [Hahn and Meeker, 2011] and the union bound, with confidence 1 − 2α, simultaneously for every c ∈ C, one has" — §B, proof of Thm 3.11

> "(1 − βk (α))k−1 [1 + (k − 1)βk (α)] = α" — §B, Thm 3.11

> "2 log(2/α) 2 log(2/α)" — §3.3, eq. 18

> "A computationally simpler but looser bound follows by controlling the tails separately. Assigning failure probability α/2 to each tail gives, with confidence 1 − 2α, one has" — §B, proof of Thm 3.11

> "RegularTree D = 5 0.0747" — §5.3, Table 3

> "Hypergrid D = 4, H = 8 0.2542" — §5.3, Table 3

> "Hypergrid D = 4, H = 16 1.0000" — §5.3, Table 3

> "Hypergrid D = 4, H = 32 1.0000" — §5.3, Table 3

> "L14-RNA1 1.0000" — §5.3, Table 3

> "We set the TV target to d = 0.01 and the confidence level to 0.9 (α = 0.05), which is relatively strict." — §E.2

> "Under these settings, only the simplest Regular Tree environment terminates early when the certification condition is met." — §E.2

> "All results are mean ± std over 5 seeds." — §5, Table 2

> "Stable discovers 14, 142.6 scaffolds, compared with 8, 680.2 for TB with backward sampling, corresponding to a 63% improvement." — §5.2

> "Krichel et al. [2024] relate the average TB loss to its sampled estimate, while Silva et al. [2025a] connect flow perturbations to total variation (TV) error" — §4

> "our guarantees currently rely on backward sampling, which could be difficult in continuous settings, and the probabilistic certificate can be overly conservative due to its worst-case dependence on the reference flow." — §6

> "Other directions include extending Theorem 3.6 to continuous state settings" — §6

## Methods and evidence
- Data / setting: finite DAG GFlowNets; Regular Tree (3-ary, exact TV), Hypergrid (D = 4, H ∈ {8, 16, 32}), L14-RNA1 (8,967 modes among 4¹⁴ sequences), sEH molecules (≈10¹⁶ terminal states).
- Baselines: TB, DB, SubTB, Weighted DB, Adaptive Teacher; FM only for RQ1; internal ablation "TB + backward sampling".
- Evaluation: 5 seeds for RQ2 (mean ± std). RQ1 uses one seed and the extended L14-RNA1 run uses seed 0. RQ3 compares the true TV with M_TV, B_TV and FCS across 10 checkpoints; the linear calibration of M_TV is fitted on 5 checkpoints and tested on the other 5.
- Artifacts: code at github.com/tjleizeng/StableGFlowNets (not inspected by the reader).

## Limitations and caveats
- Conceded: backward sampling from the target is required; the certificate is conservative; continuous state spaces are open.
- [P] The certificate needs **exact i.i.d. samples from the target** π_target, the distribution the sampler is supposed to produce. Without them, only a subgraph certificate over a top-K buffer is available. That buffer is built adaptively from the model's own samples, so the i.i.d. hypothesis of Theorem 3.6 is not obviously met in Algorithm 1. Reader's remark: the authors reset B_TV after every update, but the buffer X_sub itself depends on past samples.
- [P] All bounds assume a finite DAG (bounded trajectory length). The transition-level bound degrades as 1 − e^{−2Lc}. Nothing is said about non-acyclic flows or flows of unbounded length.
- [P] Theorem 3.5 needs a **uniform** bound over all trajectories, and Theorem 3.6 a bound over all sampled ones. Neither gives a TV bound from an **average** loss, which is what training minimises. The converse (Prop. 3.4) shows the uniform bound can be huge while TV is tiny.
- [P] The certificate e^{2c} − 1 + … is weaker than the deterministic 1 − e^{−2c}. It exceeds 1 (is vacuous) once c ≥ ½ log 2. This is consistent with the 1.0000 cells of Table 3.
- Abstract versus body: the abstract's "converse guarantees … certify global fidelity from bounded trajectory balance losses" matches Theorems 3.5–3.6. "Certifiability" is improved only on the small environments (Table 3), but the abstract does not claim non-vacuous certificates on large tasks. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(ix) Q9 trajectory length.** Nothing on Green operators, stopping rules or mixing. The only length statement is negative for EGF. The per-transition bounds (FM/DB) give TV ≤ 1 − e^{−2Lc} with L the **maximal** number of transitions. The proof telescopes the per-state log-residual along the path ("L_TB ≤ L²c²"). [D] For a non-acyclic generative flow (EGF; Brunswic et al.), trajectory length is unbounded although E τ < ∞, so this route gives nothing. EGF's Theorem 3.8 avoids length dependence because its defect is a **mass** δF_init(S) (an L¹ quantity, summed over visits through the flow), not a sup of log-ratios accumulated per step. TB's length-free bound (eq. 10) is the only one that would survive cycles, and it needs a backward policy over whole trajectories.
- **(x) Q10 sample complexity.**
  - [V] Theorem 3.6 is the finite-sample certificate. Its inputs are m i.i.d. target trajectories, n i.i.d. forward trajectories, and the largest observed TB loss c². It gives TV ≤ e^{2c} − 1 + log(1/α)/m + log(1/α)/n with confidence 1 − 2α. Theorem 3.11 is the version uniform over the threshold, with 2 log(2/α)/m + 2 log(2/α)/n.
  - [P] The rate is 1/m, not 1/√m, because the certificate concerns the empirical **maximum**: a tolerance bound on the mass above the sample maximum. There is no Hoeffding/Bernstein step, no variance, no truncation (a DAG needs none) and no importance weights.
  - [D] Comparison with EGF. Theorem 3.8 bounds TV by a relative **mass defect**, δF_init(S)/F̂_term(S), an average-type control. Lei et al. bound TV by a **uniform log-ratio** e^{±c}. The two hypotheses are not comparable. A uniform log-ratio bound gives a multiplicative closeness that implies a small defect. A small defect allows large pointwise ratios on small sets, which is exactly the regime of Prop. 3.4.
  - [D] Comparison with v2's KL-weakFM loss, estimated from 2B i.i.d. paths to t_max. That is an **empirical mean** of a bounded path functional, so its sample complexity is the Hoeffding/Bernstein 1/√B type, plus the truncation bias P(τ > t_max). Lei's tolerance-interval trick applies only to sup-type statements, such as "no sampled path has a defect above c".
  - [D] EGF's target is available as data samples (the κ batch), which could play the role of Lei's "m samples from the target". EGF has no backward policy, though, so the trajectory-level π̂ of Theorem 3.6 has no direct analogue.
- **(xi) Q11 / Lean.**
  - [D] The certificate proof is elementary. Its ingredients are: the order-statistic tolerance bound P(μ{L > max_{i≤m} L_i} > ξ) ≤ (1 − ξ)^m for i.i.d. samples, a union bound, and finite sums over a finite trajectory set. It is provable from Mathlib's `Measure.pi` / `iIndepFun` and `measure_union_le`. It needs no Markov-chain theory.
  - V1–V5: silent. No gap, no mixing, no stopping-time bound.

## Contradictions and tensions
- No direct contradiction with a KB source. [D] It is complementary to EGF's Theorem 3.8 (see (x)): uniform log-ratio control versus mass-defect control. Both hold; neither implies the other.
- [[brunswic2024theory]], [[morozov2025revisiting]] (round 5, notes pending): non-acyclic GFlowNets, where trajectory length is unbounded. Lei's transition-level bound 1 − e^{−2Lc} does not extend there, and TB needs a backward policy over trajectories of unbounded length.
- [[brunswic2026universality]] (note pending): its Section 5 convergence rate concerns the training dynamics, not a certificate. Whether it states a sampled-certificate result should be compared when that note is written.
- [[korolev2026stop]]: same GFlowNet framework, non-acyclic and continuous. Korolev et al. train with prefix-TB on trajectories truncated at N_max, a regime Lei's DAG theory does not cover.
- [[fan2018hoeffding]], [[paulin2012concentration]] (notes pending): the Markov-chain concentration route to Q10. Lei uses no concentration at all; its certificate is an i.i.d. order-statistics argument.

## Open questions
- Is there a TV bound from the **average** (expected) TB or FM loss under the forward or target law? That is what training controls. Krichel et al. 2024 is the lead.
- Does a tolerance-type certificate exist for non-acyclic flows, with trajectories of unbounded length and a stopping rule? It would need a sup over sampled paths of a defect that does not accumulate with length.
- Can Theorem 3.6 be run with the data batch κ (samples of the target) in place of exact target trajectories, when the flow has no backward policy?

## Leads for next round
- term: "distribution-free tolerance interval" / "tolerance bound" (order statistics, coverage of [X_(1), X_(k)]); "Flow Consistency in Sub-graphs (FCS)"; "reference flow"; "local contrast ratio"; "loss-to-TV bound".
- cited: Krichel, Malkin, Lahlou, Bengio 2024, "On generalization for generative flow networks", arXiv:2407.03105 (average TB loss vs its sampled estimate). Silva et al. 2025a, "When do GFlowNets learn the right distribution?", ICLR 2025 (flow perturbation → TV, FCS). Silva, Souza, Rivasplata, Garg, Kaski, Mesquita 2025b, "Generalization and distributed learning of GFlowNets", ICLR 2025 (TV from trajectory-level violations; PAC-Bayes-style?). Hahn & Meeker 2011, *Statistical intervals* (tolerance bounds). Tiapkin et al. 2024 (GFlowNets as entropy-regularized RL).
- author: Z. Berkay Celik and Satish Ukkusuri (Purdue); Tiago da Silva and Diego Mesquita (GFlowNet theory: TV, generalization).
