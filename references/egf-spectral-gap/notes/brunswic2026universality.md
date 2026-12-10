# brunswic2026universality — Universality and Convergence of Generative Flows

Léo Brunswic (LLM Suite Team, JP Morgan Chase & Co.), single author
arXiv 2026 · arXiv:2610.05490 (doi:10.48550/arxiv.2610.05490) · `pdf/brunswic2026universality.pdf` — **the archived text is v1 (4 Oct 2026)**. arXiv v2 (8 Oct 2026) withdraws it with the comment "pending corporate approval". The master saw this on the arXiv abstract page on 2026-12-10; this reader did not re-check it (no network), and the withdrawal is not in the archived text, so it is `[S]`. The paper is unreviewed and withdrawn. **The withdrawal is administrative, not a scientific retraction.**

**Tier: T3** — capped at T3 because it is an unreviewed preprint (`preprint_only`), withdrawn in v2 pending corporate approval. Within T3 it has a public Lean 4 development behind every theorem (5,803 declarations, 0 unproved goals outside the scaffold; GFNBounds is in this hub at `lean/GFNBounds`) and exact-computation experiments. Against it: a single author, a formalization written entirely by AI, and an abstract that drops the "square-integrable" qualifier from its exact-flow-matching claim (`claims_exceed_evidence`, mild).
**Relevance: 3** — Q9: the Green operator B̂ and its coercivity; E τ ≤ 1 + F*_out/F_init, attained in experiments; the L^∞ exact join; exact flow matching failing when B̂ = ∞. Q10: training rates g''(1)w_min/B̂² near balance and loss-to-TV certificates. Q11: GFNBounds, `lem_sigma_mixing`.
**Read:** full text of v1, 59 pp.: body §1–7; Appendix A (every statement with proof sketch and its reading against Lean); B (dynamics); C (experiments); D (provenance); E (Lean references).

## Summary
The paper asks three things of a generative-flow training loss: does a small loss certify the sampler, can the loss reach zero, and how fast does gradient descent get there.

- **Certification.** Losses that compare the two sides of the balance by their *difference* bound the total-variation error of the forced sampler, with policy-free constants. These are the stable loss of [[brunswic2024theory]] and EGF's KL-weak-FM loss (Thms 3–4). A *ratio* (flow-matching) loss whose generator is continuous at 1 admits no such bound, already on one cycle: a circulation drives every ratio to 1 without changing what is sampled (Thms 5, 27).
- **The frozen chain and its constant.** Freeze the backward policy on a finite graph and wrap the sink back to the source. Balance then becomes invariance under one Markov chain. The norm B̂ of its Green operator S = (I − P + Π)⁻¹ − Π equals the least coercivity constant in ‖h − Πh‖ ≤ B̂‖(I − P)h‖ (Thm 33). B̂ is bounded by backward hitting times (Thm 6/24) or by the mixing sum Σ‖Pⁿ − Π‖ (Thm 19, the hub's `lem_sigma_mixing`).
- **Existence and universality.** Existence on finite graphs is free (Thm 7, after [[morozov2025revisiting]]). On a general space, summable L^p mixing gives approximate (weak L^p) universality (Thm 8/20). Summable L^∞ mixing gives an exact join, built by shifting the Green image of the mismatch by its sup norm (Thm 21).
- **Training dynamics.** Near balance, gradient descent is a diffusion along the backward chain, and the curvature is of order 1/B̂² from both sides. Linearized training contracts at rate ≥ g''(1)w_min/B̂², and on finite graphs the full dynamics keeps half of that rate (Thms 9–11).
- **The doubling graph.** On this countable graph, at s = 1 and c < 1, the mean backward length is finite (ȷ̄/(1 − c)), yet B̂ = ∞ in every L^p, exact L² flow matching fails, and only weak universality survives (§6, App. A.5).

## Key points
- [S] **Status.** v1 of 4 Oct 2026 is archived. Per the master, v2 of 8 Oct 2026 withdraws it "pending corporate approval". This is not in the archived text and was not re-checked here. [V] The v1 carries a JPMC disclaimer and the arXiv stamp (p. 1).
- [V] **Theorem 1 (sampling theorem, certified [L1], imported from Bengio et al. 2021 and [[brunswic2024theory]]).** Take a balanced flow F_init + F*_→π*_→ = F_term + F*_→ with F_init, F_term ≠ 0. Then the sampler stops a.s., F_init(S) = F_term(S), and s_τ ∼ F_term/F_term(S). The formula **E(τ) ≤ 1 + F*_→(S)/F_init(S)** is [P] (garbled display) (§1.2; A.1.1, Thm 14).
  - It is an **inequality**, certified on an **arbitrary measurable space**, with F*_→ any finite measure rather than a density (A.1.1).
  - The expected length is read as a sum of tail probabilities in [0, ∞] (A.1.1).
- [V] **The bound is attained in experiment.** On 130 exactly computed balanced flows, E τ equals 1 + F*_→(S)/F_init(S) to within 7.7·10⁻¹¹ (App. C, exp19a).
- [V] **Adding a 0-flow** (a circulation) leaves the flow balanced between the same ends and the sampled law unchanged, "while the bound on E(τ) grows with the circulation" (§1.2).
- [P] **Theorem 2/15 (forcing balance, from EGF; certified [L2]).** Run an unbalanced flow from F_init and stop it at F̂_term = F_term + δF_term. Then it stops a.s. and TV(s_τ ‖ F̂_term) ≤ δF_init(S)/F̂_term(S). [V] Proof by linearity: the samplers from F_init, from δF_init and from their sum share one kernel (A.1.1).
- [P] **Theorem 3/16 (stable-loss certificate, q ∈ [1, ∞], ν_B ≤ Mν_T).** TV(s_τ ‖ κ) ≤ (2C₀/κ(S))·L^stable_{FM,q} and |F_init(S) − κ(S)| ≤ C₀·L^stable_{FM,q}, with C₀ = ν_B(S)^{1−1/q}M^{1/q}. [V] At q = 1 the factor ν_B(S)^{1−1/q} is one, and the constant depends on ν_B, on how ν_T covers it, and on the target's mass, but not on the policy (§2; A.1.2).
- [P] **Theorem 4/17 (KL-weak-FM certificate, b ≥ 1 + ‖dν_B/dν_T‖_{L^{q*}}).** The loss is floored by the target's self-entropy H, and TV(s_τ ‖ κ) ≤ √(½(L − H)) + min(1, ‖dν_B/dν_T‖_{q*}(L − H)). Thm 18 turns this into TV ≤ (1/√2 + N)√(L − H) once L − H ≤ 1. [V] "the error is of order the square root of the excess" (§2; A.1.2). The displays are garbled; the reading is [P].
- [V] **Theorems 5/27/28 (ratio losses).** On the N-cycle, for every generator continuous at 1, no Φ(L) → 0 bounds the sampling error. inf_{ν_T} sup{TV : L_FM,g ≤ ε} = 1. On C8, a circulation up to k = 10⁶ leaves TV at 0.98571 while the (log x)² loss falls to 2.2·10⁻¹³ (§2; A.2.3; App. C exp4).
- [V] **The Green operator** is S := (I − P + Π)⁻¹ − Π: the Kemeny–Snell fundamental matrix minus Π, and the group inverse of I − P (Meyer 1975). B̂ := ‖S‖ on L²(λ) (§1.2; A.1.3).
  - **Theorem 33.** On a finite path-connected graph with a positive frozen backward policy, ‖S‖ is the least c with ‖h − Πh‖ ≤ c‖Ah‖, where A = P − I (A.2.4).
  - [V] The experiments compute B̂ "from the singular values of I − P" (App. C). [D] So B̂ = 1/σ_min of (I − P) on L²₀(λ).
- [V] **Theorem 19 (`lem_sigma_mixing`, certified [L9]).** Let T be a Markov kernel on a standard Borel space with λT = λ finite and non-zero, P its density action on L²(λ), and B₂ := Σ_{n≥0}‖Pⁿ − Π‖ < ∞. Then:
  - S = Σ(Pⁿ − Π) converges in operator norm;
  - S(I − P) = I − Π;
  - ‖h − Πh‖ ≤ B₂‖(I − P)h‖;
  - if λ is not a multiple of a Dirac mass, ‖I − Π‖ = 1 and B₂ ≥ 1.
  [P] "B̂ ≤ B₂" (garbled commentary). That S equals (I − P + Π)⁻¹ − Π is not a clause of the statement (A.1.3).
- [D] **B̂ ≤ 1/(1 − c) under a norm gap (not stated in the paper).** If ‖P|L²₀‖ ≤ c < 1, then Pⁿ − Π = Pⁿ(I − Π), so ‖Pⁿ − Π‖ = ‖P₀ⁿ‖ ≤ cⁿ, and the n = 0 term is ‖I − Π‖ = 1. Hence B₂ ≤ 1/(1 − c) and B̂ ≤ B₂. Directly, ‖(I − P)h‖ ≥ (1 − c)‖h − Πh‖ gives B̂ ≤ 1/(1 − c) without the series. Under PowContraction N₀ c, B₂ ≤ N₀/(1 − c). For EGF's four moves on 𝕋², c = 1 − 23/2640, so B₂ ≤ 2640/23 ≈ 114.8.
  - The paper says only that B̂ "plays the role of an inverse spectral gap" (abstract) and that "for a reversible chain B̂ is exactly the reciprocal spectral gap". [V] A loop closure with an internal state is never reversible, so for a backward policy "the reciprocal gap is a reading and not an identity" (§3).
- [V] **Theorem 6/24 (hitting-time bound on B̂).** ‖h − Πh‖ ≤ σ*√((2 + σ̄)/min N)·‖(I − P)h‖, with no aperiodicity and no mixing hypothesis. The formula is [P] (§3; A.2.1).
  - [V] The mixing sum exceeds B̂ by a factor 1.01–65.3 on the 17 chains where it is finite (App. C exp3).
  - [V] Measured and predicted local rates agree on all 20 chains, while the hitting-time guarantee "is conservative by orders of magnitude" (§5, Fig. 3).
- [V] **Theorem 51 (periodic chains).** On a periodic loop closure (leveled graphs, i.e. fixed-length autoregressive generation), Σ‖Pⁿ − Π‖ = ∞ while B̂ stays finite. This is why the paper's constant is B̂ and not the mixing sum (§3; A.3.5).
- [V] **Theorem 23.** λ(x) = N(x)/(2 + σ̄): the visit ratio, i.e. Kac's formula / the cycle representation of Levin & Peres Prop. 1.14 (§3; A.2.1). The formula is [P].
- [V] **Theorem 7/25–26 (existence on finite graphs, "due to Morozov et al. (2025)").** The balanced flow is the invariant measure of the loop closure, needs no aperiodicity or mixing, and its sampler satisfies E(τ) ≤ 1 + F*_→(S)/F_init(S) (§4; A.2.2).
- [V] **Theorem 8/20 (weak L^p universality).** Hypotheses: p ∈ [1, ∞), standard Borel space, ν_B π*_← = ν_B, a bounded density action, and Σ‖P⋆ⁿ − Π‖_{L^p} < ∞. Conclusion: any two L^p densities of equal mass are joined by flows of arbitrarily small residual (§4; A.1.4).
  - The proof truncates the Neumann series of the Green operator and clips the free density at a level that goes to infinity: the same construction as lean-egf's `tvMass_construction`.
  - [V] "Read with a frozen forward policy and a free outflow, the same statement is the universality of ergodic generative flows (Brunswic et al., 2025a), strengthened from L1 to Lp." The condition is sufficient, not necessary (§4).
- [V] **Theorem 21 (strong universality at p = ∞).** If Σ‖P⋆ⁿ − Π‖_{L^∞} < ∞, any two L^∞ densities of equal mass are joined by a flow of **zero residual**. The proof shifts the Green image of the mismatch by its sup norm. The "inflow bill", at most twice the mixing sum times the mismatch, is read off the construction and is not a clause of the statement (A.1.4).
- [V] **Theorems 9–10 (Section 5, the follow-up's rate; certified [L14], [L17]).** Setting: a finite path-connected graph, a frozen positive backward policy, ν = wλ, and g ∈ C³ with g'(1) = 0 < g''(1). Near balance the gradient of L_{g,ν} is H h + O(ε‖Ah‖), with H = g''(1)A†M_wA. With ϱ := g''(1)w_min/B̂²:
  - the gradient flow satisfies ‖1 + h_t − c_∞‖ ≤ 2e^{−ϱt/2}‖h₀ − Πh₀‖;
  - gradient descent satisfies ‖h_{k+1} − Πh_{k+1}‖ ≤ (1 − γϱ/4)‖h_k − Πh_k‖.
  So **ϱ is the linearized rate ("on any state space"), and the full dynamics gets ϱ/2 (flow) or γϱ/4 per step, on finite graphs only** (§5; A.2.4).
- [V] **Theorems 11/34/36 (two-sided curvature).** The best curvature constant lies in [g''(1)w_min/B̂², g''(1)w_max/B̂²]. It equals g''(1)w/B̂² at constant weight and is the slowest linearized rate (§5; A.2.4).
  - Whether the half-rate of the full dynamics is sharp "is not settled" (A.2.4).
  - Detailed balance pays 1 + B̂ (Thm 44). Trajectory balance gets only a step cap (Thms 45–46).
- [P] **Theorem 12/47 (global, g = (log x)²).** Convergence from every positive initialization, in a Łojasiewicz phase and then an exponential phase. The rate ϱ_σ/(2m²) uses ϱ_σ = 2w_min min N/(σ*²(2 + σ̄)) (§5; A.3.3).
- [V] **Theorem 13/39 (leakage on countable graphs).** If the backward walk escapes, the sampler of a balanced flow stops with probability Z⟨ρ, h⟩/m. Such a µ has infinite total mass, so the sampling theorem, which needs a finite outflow, does not apply (§6; A.2.6).
- [V] **The doubling graph (§6; A.5).** Backward policy ε_{c,s}(j) = c/(j + 1)^s.
  - Transient for s < 1, and for s = 1 with c > 1/ln 2. Null recurrent for s = 1, 1 ≤ c < 1/ln 2. Positive recurrent for s = 1, c < 1, and for s > 1. Only positive recurrence is excluded at s = 1, c = 1/ln 2; whether that case is null recurrent or transient is open.
  - At s = 1, c < 1: the mean backward length is ȷ̄/(1 − c) (Thm 67). λ decays like m^{−p*}, with p* the Cramér root (Thm 62). There is no bounded inverse of I − P⋆ in any L^p, p < ∞ (Thm 70). Σ‖P⋆ⁿ − Π‖_{L²} = ∞ (Thm 71).
  - There is **no bounded inverse in L^∞ either**: clipped ramps (Thm 72).
  - Exact flow matching with **L²** outflows fails for some pair of L² densities (Thm 76), while weak L²(λ)-universality holds (Thm 77).
  - Geometric damping ε(j) = aρ^j restores a bounded Green operator (Thm 75).
- [V] **Truncation (Thms 79–81).** Every truncation at K has a finite B̂_K, but ‖S⋆‖² ≥ c₈K, i.e. it grows at least like √K, while the mean backward length stays ≤ ȷ̄/(1 − c).
  - Measured at c = 1/4: mean length 6.00000, while B̂_K grows from 17.2 to 1,048 as K goes from 64 to 4,096 (log-log slope 0.989).
  - The "outflow bill" of the universality certificate at c = 1/2 stays at 11.35 for a target at the foot of the ladder, and grows from 1.44·10⁴ to 6.03·10⁶ for a target loaded at the top (App. C exp20).
- [V] **Lean provenance.** The development is public (github.com/LBrunswic/GFNBoundsLean), at commit 25704bfe, experiment commit b9713c73, lean4 v4.31.0 and Mathlib fabf563a.
  - "Certified" means closed with no axiom beyond propext, Classical.choice and Quot.sound.
  - The prose around the statements is not formalized.
  - The Lean, statements and proofs alike, "was written entirely by AI under our review" (§1.3; AI statement; App. D).
- [V] **[L9] location.** `GFNBounds.Core.lem_sigma_mixing` is at `GFNBounds/Core/SigmaMixing.lean:505` at the paper's commit (App. E). [P] In this hub it is at `lean/GFNBounds/Core/SigmaMixing.lean:510`, with the same three-part conclusion plus the Dirac clause, and `sampling_theorem` is at `lean/GFNBounds/Core/SamplingGeneral.lean:646` (paper: :637). Reader's check of the hub files.
- [V] **Conceded limits.**
  - The theory is global only where it is tabular (finite graphs); the rates are untested in the parameterized case.
  - The rates are proved for ratio losses and the certificates for difference losses.
  - The backward policy is frozen, not trained.
  - Trajectory balance gets no rate (§7).
- [V] **Minibatch training (App. C exp23).** With sampled minibatches, 0 of 16 configurations on grids above 64 states certify TV ≤ ε within 100,000 steps: "the certificate needs the defect small on every state, including those a minibatch rarely draws".

## Verified quotes
> "arXiv:2610.05490v1 [cs.LG] 4 Oct 2026" — p. 1

> "Disclaimer: This paper was prepared for informational purposes by the LLM Suite group of JP Morgan Chase and its affiliates" — p. 1

> "The constant can be infinite while backward trajectories are short on average, and exact flow matching can then fail." — § Abstract

> "one constant — the norm of that chain’s Green operator, which plays the role of an inverse spectral gap — fixes the order of the curvature of the loss around the balanced flow, from above and below, and sets a floor under the rate at which training converges near it." — § Abstract

> "The sampling theorem formalizes the intuition that balance makes the sampler exact." — §1.2

> "The sampler from Finit along π→ , stopped at the rate Fterm prescribes, stops almost surely, and" — §1.2, Thm 1

> "Added to a balanced flow, a 0-flow leaves it balanced between the same ends. The sampler therefore still draws Fterm , while the bound on E(τ ) grows with the circulation." — §1.2

> "The sampling theorem of the main text as it is stated there, imported and not claimed" — § A.1.1

> "measurable space rather than a Polish one, and with F→ any finite measure rather than a density against νB , both weakenings of the hypotheses." — § A.1.1

> "The expected length is a sum of tail probabilities in [0, ∞]" — § A.1.1

> "On 130 balanced flows computed exactly, the expected stopping time ... one plus the star outflow per unit of initial mass: the ratio of ... the two differs from one by at most 7.7 · 10−11 , so the bound is attained." — § App. C, exp19a

> "The samplers from Finit , from δFinit and from their sum share one kernel, so their laws are linear in the initial mass at every time" — § A.1.1

> "At q = 1 the factor νB (S)1−1/q is one." — § A.1.2

> "The constant is explicit: it depends on νB , on how νT covers it and on the target’s mass, and not on the policy." — § A.1.2

> "As the loss approaches the floor the linear term is dominated and the error is of order the square root of the excess (Theorem 18)." — §2

> "Adding the circulation kγ for k up to 1 · 106 leaves the sampling error at 0.98571 for every k (spread 0.0), while that loss falls to 2.2 · 10−13" — § App. C, exp4

> "the Green operator is S := (I − P + Π)−1 − Π, the fundamental matrix of Kemeny & Snell (1960)" — §1.2

> "Then ∥S∥ is the least c with ∥h − Πh∥ ≤ c ∥Ah∥ for every h:" — § A.2.4, Thm 33

> "is computed from the singular values of I − P" — § App. C, protocols

> "its density action on L2 (λ), Π the λ-mean projection, and B2 := n≥0 ∥P n − Π∥ < ∞." — § A.1.3, Thm 19

> "S(I − P ) = I − Π, ∥h − Πh∥ ≤ B2 ∥(I − P )h∥" — § A.1.3, Thm 19

> "If λ is not a multiple of a Dirac mass, ∥I − Π∥ = 1 and B2 ≥ 1." — § A.1.3, Thm 19

> "What is stated is the series, the identity S(I − ... P ) = I − Π and the coercivity with constant B2" — § A.1.3

> "is exactly the reciprocal spectral gap (Levin & Peres, 2017). No loop closure of a marked graph ... with an internal state is reversible" — §3

> "so for a backward policy the ... reciprocal gap is a reading and not an identity." — §3

> "graph, whether or not the chain mixes, the backward trajectories the practitioner already samples bound it" — §3

> "path-connected graph, with no aperiodicity and no mixing hypothesis." — § A.2.1

> "On the 17 chains of the rate study where the mixing sum B is finite, it" — § App. C, exp3

> "by a factor in 1.01–65.3: a valid bound, loosest on the Cayley graph of S5 by" — § App. C, exp3

> "the rate predicted from the norm of the Green operator agrees with the measured rate of the exact gradient flow on every chain, to the precision Appendix C reports, while the hitting-time guarantee holds everywhere and is conservative by orders of magnitude" — §5, Fig. 3

> "a periodic loop closure the mixing sum diverges, while ... the norm of the Green operator, stays finite on any finite path-connected graph by the hitting-time bound." — § A.3.5

> "it is the visit ratio, the expected number of visits to a state by one backward trajectory drawn from the target row, divided by two plus that trajectory’s expected length (Theorem 23)" — §3

> "Existence itself is due to Morozov et al. (2025), as the chapter’s opening says" — § A.2.2

> "the abstract theorem then solves the residual equation to any accuracy by truncating the Neumann series of the Green operator and clipping the free density at a level that goes to infinity" — § A.1.4, proof of Thm 20

> "Read with a frozen forward policy and a free outflow, the same statement is the universality of ergodic generative flows (Brunswic et al., 2025a), strengthened from L1 to Lp ." — §4

> "The condition is sufficient and not necessary; it is the one place where the mixing sum rather than the Green operator enters; and the boundedness of the density action is a requirement on the parameterization that the definitions do not supply." — §4

> "at p = ∞ the Green operator’s image of the mismatch is bounded, so shifting it by its supremum norm gives a non-negative density that solves the residual equation exactly" — § A.1.4, proof of Thm 21

> "The inflow bill the main text quotes — at most twice the mixing sum times the mismatch — is read off the construction and is not a clause of this statement" — § A.1.4

> "The curvature transverse to the balanced flow is therefore at least g ′′ (1)wmin /B ... contracts at that rate on any state space, and on a finite graph the full dynamics inherits half of it from an explicit neighbourhood" — §5

> "∥1 + ht − c∞ ∥L2 (λ) ≤ 2e−ϱt/2 ∥h0 − Πh0 ∥L2 (λ) ;" — §5, Thm 10

> "∥hk+1 − Πhk+1 ∥ ≤ (1 − γϱ/4) ∥hk − Πhk ∥." — §5, Thm 10

> "lower bound (Theorem 30), and whether that half is sharp is not settled here." — § A.2.4

> "No rate is proved for trajectory balance, only a step cap." — §7

> "Such a µ has infinite total mass, since the escaping backward trajectories are infinitely long (a remark, not part of this statement), which is why the sampling theorem, which asks for a finite outflow, does not apply." — § A.2.6

> "Freezing a backward policy on the graph of Figure 4 is the example that separates the constant of this paper from the expected length of a backward trajectory, which Morozov et al. (2025) minimize, with a trained backward policy, to keep sampling short and which is automatically finite on their finite graphs" — §6

> "There the chain is positive recurrent and the mean backward length is ... finite as on a finite graph, and yet the invariant measure decays only polynomially, at the Cramér root of the doubling probability, the mixing sum is infinite, the Green operator is unbounded in every Lp , and exact flow matching with square-integrable outflows fails for some initial and terminal densities" — §6

> "Truncating the ladder past the target’s support restores exact flow matching and a finite constant, but one that grows at least like the square root of the truncation’s length while the mean length stays bounded (Theorem 81)." — §6

> "Exact flow matching fails on the infinite chain, but approximate flow matching does not: the frozen family is weakly L2 (λ)-universal there (Theorem 77)," — §6

> "The obstruction belongs to the policy and not to the graph: a geometrically damped doubling probability keeps the Green operator bounded" — §6

> "What this refutes is exact L2 flow matching on the infinite chain: a pair of L2 probability densities for which the flow-matching equation has no solution in L2 (λ)." — § A.5.7

> "The chain is weakly and not strongly L2 -universal." — § A.5.7

> "The failure therefore reaches the uniform norm as well, which is the exponent of the main text’s strong universality theorem (Theorem 21)" — § A.5.5, after Thm 72

> "the diffusion constant of the truncation is finite but grows at least like K, so it diverges as the truncation is lifted" — § A.5.8

> "At c = 1/4 the mean backward length is 6.00000, yet B ... from 17.2 to 1,048 as the truncation K grows from 64 to 4,096, with log-log slope 0.989" — § App. C, exp20

> "its shadow is the outflow bill of the certificate, which at c = 1/2 from a Dirac initial flow stays at 11.35 at every truncation (spread 4.6 · 10−13 ) for a target at the foot of the ladder and grows from 1.44 · 104 to 6.03 · 106 for one loaded at its top" — § App. C, exp20

> "the doubling graph is the reminder that it is not the mean backward length: the mean can be finite where the constant is infinite, and on a truncation the constant grows with the size while the mean does not." — §7

> "The theory is global only where it is tabular, on finite graphs; in the parameterized case the rates are untested" — §7

> "The rates are proved for the ratio losses that are trained, the certificates for difference losses" — §7

> "The backward policy is frozen, not trained" — §7

> "yet 0 of the 16 sampled configurations on grids larger than 64 states certify TV ≤ ε within 100,000 steps, in either regime: the certificate needs the defect small on every state, including those a minibatch rarely draws." — § App. C, exp23

> "What is not modelled. The development builds no stochastic process." — § A.5

> "Certified means closed with no axiom beyond propext, Classical.choice and Quot.sound" — §1.3

> "the prose around the statements — remarks, readings, measurements — is not formalized." — §1.3

> "the Lean formalization, statements and proofs alike, was written entirely by AI under our review." — § AI use statement

> "This document was built from its commit 25704bfe and from experiment commit b9713c73, against lean4 v4.31.0 and Mathlib fabf563a." — § App. D

> "The Lean development contains 5,803 declarations and 0 unproved goals outside its scaffold." — § App. D

> "GFNBounds.Core.lem_sigma_mixing GFNBounds/Core/SigmaMixing.lean:505" — § App. E, [L9]

> "GFNBounds.Core.SamplingGeneral.MFlow.sampling_theorem GFNBounds/Core/SamplingGeneral.lean:637" — § App. E, [L1]

> "The local rate of the exact gradient flow on each of the 20 chains of the rate study" — § 5, Fig. 3 caption

> "transient for s < 1 and for s = 1, c > 1/ ln 2; null recurrent for s = 1, 1 ≤ c < 1/ ln 2; positive recurrent for s = 1, c < 1 and for s > 1; and at s = 1, c = 1/ ln 2 only the absence of positive recurrence is established" — § A.5, Phases

## Methods and evidence
- **Data / setting.** A measurable theory of generative flows (that of [[brunswic2024theory]], reward-free as in EGF). The frozen-backward-policy results are on finite path-connected marked graphs. The doubling graph is countable. Universality is on standard Borel spaces.
- **Baselines.** da Silva et al. 2025b (model-free bounds on finite DAGs, shown not to be state-space-free: Thms 52–53); [[morozov2025revisiting]] (existence; the mean backward length); Deleu & Bengio 2023 (loop closure); Kemeny–Snell; Meyer.
- **Evaluation.** Exact computation (linear algebra on transition matrices) on Cayley graphs of S_n, product-replacement graphs, leveled graphs, hypergrids, torus lattices, sorting instances, C8 and truncations of the doubling ladder. Each measurement is typed CHECK, SIZE, PREDICTION, LIMIT, BEYOND or MECHANISM.
  - Four discrepancies are open. D5: the committed tightness ratios use a constant larger by a factor 3/2. D1: the torus-lattice rates disagree with the register. D2 and D3 are also open.
  - Torus rates are not quoted (D1), so no 𝕋² number is usable.
- **Artifacts.** The Lean 4 development is public (GFNBoundsLean; in this hub as `lean/GFNBounds`). The experiment sub-repository is pinned at b9713c73.

## Limitations and caveats
- **Status.** Withdrawn in v2, "pending corporate approval" ([S], via the master). The paper is unreviewed. The withdrawal is not a retraction, and nothing in v1 signals an error.
- **Abstract vs theorem.**
  - **Mild overstatement.** "exact flow matching can then fail" comes from Thm 76, which refutes exact matching with **square-integrable** outflows only. Whether a non-negative finite (L¹) outflow exists on the doubling chain is not settled in the paper. The body states the L² qualifier correctly (§1.3, §6). Hence `claims_exceed_evidence = true`, mild.
  - "Short on average" means a finite mean ȷ̄/(1 − c), which can be large near c = 1.
  - The rest of the abstract matches its theorems, including the "on graphs" and "every finite path-connected graph" qualifiers.
- **Scope of the rates.**
  - Section 5 rates are for **ratio** losses (FM/DB with a generator g) and a **frozen backward** policy, and the full dynamics only on **finite** graphs.
  - EGF trains the **KL-weak-FM difference** loss with a parameterized forward policy, for which the paper proves certificates but **no rate**.
  - Theorem 41's diffusion form holds on standard Borel spaces, but only for flows whose balance is invariance under a *fixed* kernel. With a frozen forward policy and a free outflow (EGF's reading), the stopping rates depend on the outflow, so the kernel is not frozen. [D] Section 5 therefore does not transfer to EGF training as stated.
- **The B̂ ≤ 1/(1 − c) link is not in the paper.** The paper never connects B̂ to an L² norm gap ‖P₀‖ ≤ c. The bound is the reader's one-line derivation ([D], in Key points).
- **Not modelled in Lean.** No stochastic process. Recurrence classes are read from least solutions of linear systems, and the "trajectory reading" of S is not formalized (A.5.9). On finite graphs, the visit counts and expected lengths of Theorems 6/23/24 are solutions of linear systems, not random variables.
- **An inconsistency (reader's).** A.1.4 says "The inflow bill the main text quotes", but the v1 main text contains no such quote; "outflow bill" appears only in App. C. This is a small editorial gap.
- **Formalization.** The Lean was written entirely by AI under the author's review. Badges certify the Lean statements; the readings of Lean statements as paper statements are prose (A, "how the Lean statement reads the paper's"). Hub line numbers differ from the paper's commit (`lem_sigma_mixing` :505 → :510; `sampling_theorem` :637 → :646).

## Relevance to the questions
- **(ix) Q9 trajectory length.**
  - **Sampling theorem (Thm 1).** **E τ ≤ 1 + F*_out(S)/F_init(S)** is an **inequality** on **general measurable spaces**. It transfers to EGF verbatim, as a weakening of lean-egf's `EGF.sampling_theorem` (Theorem 2.1). [V] It is attained on 130 finite instances (exp19a). [D] The equality holds whenever the chain cannot circulate without stopping:
    - the sampler's occupation measure Ō is the minimal solution of V = F_init + (gV)π, with g = f_out/(f_term + f_out) and V = F_term + F_out;
    - D := V − Ō ≥ 0 satisfies D = (gD)π, so g = 1 D-a.e. and Dπ = D;
    - D ≤ V ≪ λ, so if π is λ-ergodic (implied by an L² gap) then D = cλ with D({f_term > 0}) = 0, hence D = 0 when F_term ≠ 0.
    So **for EGF with a gap, Theorem 2.1 is an identity E τ = 1 + F_out(S)/F_init(S)**. This is the measurable analogue of [[morozov2025revisiting]] Prop. 3.12. It is a reader's derivation, to be checked.
  - **Green operator (Thms 19, 33).** In L²(λ): ‖h − Πh‖ ≤ B̂‖(I − P)h‖. B̂ = ‖(I − P + Π)⁻¹ − Π‖ on finite graphs, and B̂ ≤ B₂ = Σ‖Pⁿ − Π‖ on standard Borel spaces. Neither needs minorization or reversibility. The finite-graph identity needs finiteness for invertibility, and the hitting-time bound needs a finite path-connected graph. [D] Under ‖P₀‖ ≤ c, B̂ ≤ B₂ ≤ 1/(1 − c), or N₀/(1 − c) under PowContraction N₀ c. **V3: B₂ ≤ 2640/23 ≈ 114.8 on 𝕋².**
  - **The L^∞ side.** The paper confirms the round's mechanism `[V]`: exact flow matching is the Green image of the mismatch shifted by a constant. That shift is finite when the Green operator is bounded in L^∞, which Thm 21 derives from summable L^∞ mixing. The inflow bill is ≤ 2·(L^∞ mixing sum)·mismatch, so by Thm 1, [D] E τ ≤ 1 + 2B_∞‖φ‖_∞/F_init(S), with **no log(1/ε)**.
  - **The L^∞ side fails for EGF ([D]).**
    - The L^∞ mixing sum is infinite for every finite family of λ-preserving maps on a non-atomic space. For a tiny ball B and A := ∪_{|w|=n}Φ_w(B), (Pⁿ − Π)1_A ≥ 1 − kⁿλ(B) on B, so ‖Pⁿ − Π‖_{L^∞} ≥ 1 for every n. This is the L^∞ face of the no-Doeblin fact in [[kontoyiannis2011geometric]] and [[rudolf2018perturbation]].
    - The clipped-ramp argument of Thm 72 transfers verbatim for a **symmetric** family such as {S^{±1}, T^{±1}}. Take f = max(0, n − d), with d the word distance from a tiny ball. Then ‖(I − L)f‖_∞ ≤ 1 while ‖f − Πf‖_∞ ≥ n − 1, so I − L has no bounded inverse on L^∞₀(λ).
    - Exact matching reduces to one solution: by the gap, the L¹-solutions of (I − L)f = φ are exactly Sφ + const. The fixed points of L in L¹ are constants, by truncating |h| and using the L² gap. So **a non-negative finite outflow exists iff ess inf Sφ > −∞, and the minimal one has mass ‖(Sφ)⁻‖_∞ (Sφ has mean 0)**. The minimal exact E τ is then 1 + ‖(Sφ)⁻‖_∞/F_init(S), with equality by the ergodicity argument above.
    - The closed-graph theorem then gives some φ ∈ L^∞₀ with Sφ unbounded below. If every Sφ were bounded, S would be bounded L^∞₀ → L^∞₀ and would invert I − L there, contradicting the ramp. Take f_init = 1 + φ/‖φ‖_∞ and f_term = 1.
    - **So for EGF's 𝕋² family, exact flow matching fails for some bounded initial density with the uniform target, despite the L² gap.** The ε-truncated `tvMass_construction` is necessary, not a convenience. This is a reader's derivation, non-constructive, to be checked. The paper proves the analogous L² failure only on the doubling graph, where B̂ = ∞.
  - **Stopping rules / access times.** Not mentioned. [D] The minimal exact mean length 1 + ess sup(−Sφ) has the shape of the Lovász–Winkler access time: the halting state is where the minimal outflow vanishes. To check against [[lovasz1995exact]] and [[beveridge2010exit]] when those notes appear.
  - **Mixing of non-reversible chains.** The paper notes that loop closures are never reversible, so B̂ (a singular-value-type quantity) and not the reciprocal gap is the right constant. No TV mixing-time bounds from points.
- **(x) Q10 sample complexity.**
  - **No statistical sample complexity anywhere.** All rates are for exact, population gradients on tabular flows. There is no concentration, no truncation t_max, no path-buffer or importance-weight analysis.
  - **Loss-to-TV with explicit constants.**
    - Stable loss: TV ≤ (2C₀/κ(S))·L, with C₀ = ν_B(S)^{1−1/q}M^{1/q} and M the coverage ‖dν_B/dν_T‖_∞.
    - KL-weak-FM: TV ≤ √(½(L − H)) + min(1, ‖dν_B/dν_T‖_{q*}(L − H)), and ≤ (1/√2 + N)√(L − H) once L − H ≤ 1. These are [P] formulas.
    - [D] For EGF's Algorithm 1, a statistical error δ in the estimated excess L − H enters under the square root, so ε in TV needs δ ≈ ε².
  - **Coverage matters in practice ([V] exp23).** The certificate needs the defect small on every state, and with minibatches 0/16 configurations above 64 states certify. The paper's diagnosis is a coverage (‖dν_B/dν_T‖) effect, which is the statistical face of Q10.
  - **GFlowNet-specific guarantees.** Rates g''(1)w_min/B̂² (linearized; full dynamics ϱ/2 on finite graphs). A global (log x)² rate from hitting times. A step cap only for TB. No result for difference losses.
- **(xi) Q11 / Lean.**
  - **`lem_sigma_mixing`** (hub: `lean/GFNBounds/Core/SigmaMixing.lean:510`). For a Markov kernel with an invariant finite λ, the density action on `Lp ℝ 2 ν`, `meanProj`, and `Summable (‖Pⁿ − Π‖)`, it proves: partial sums → `Mixing.S`; `S * (1 − P) = 1 − Π`; `‖h − Πh‖ ≤ Mixing.B * ‖(1 − P)h‖`; and the Dirac clause. StandardBorelSpace is load-bearing only in the Dirac clause.
  - [D] The corollary `Mixing.B ≤ 1/(1 − c)` from ‖P − Π‖ ≤ c is short. For n ≥ 1, Pⁿ − Π = (P − Π)ⁿ because PΠ = ΠP = Π = Π², so `norm_pow_le'` and `tsum_geometric_of_lt_one` apply, with the n = 0 term ‖1 − Π‖ ≤ 1. The bridge needed is lean-egf's transfer operator ↔ GFNBounds' `densityActionL2`.
  - **Other declarations.**
    - `SamplingGeneral.MFlow.sampling_theorem` and `expectedTau_le` (inequality): the equality under ergodicity would be a new lemma.
    - `stronglyUniversal_of_kernel_top` (StrongUniversality.lean): the L^∞ exact join. Its hypothesis fails for EGF ([D]).
    - `Doubling.main_unsolvable` and `main_unbounded_infty` (clipped ramps) are templates for an EGF L^∞ non-invertibility lemma.
  - **V1:** silent on the statement itself. It supplies the forcing-balance step TV ≤ δF_init(S)/F̂_term(S) that V1 feeds.
  - **V2:** structurally confirmed. Thm 20's proof is the truncated-Neumann-plus-clipping construction, and Thm 1 gives E τ ≤ 1 + mass. The paper states no log(1/ε)/gap formula.
  - **V3:** silent; the torus-lattice rates are withheld (D1). [D] B₂ ≤ 2640/23.
  - **V4:** silent.
  - **V5:** partial. Thm 81 is a lower bound on the *constant* (B̂_K ≥ √(c₈K)), not on E τ. Measured outflow bills grow polynomially with truncation on the doubling ladder. [D] The minimal exact E τ is 1 + ‖(Sφ)⁻‖_∞/F_init(S), which can be infinite for EGF.

## Contradictions and tensions
- [[morozov2025revisiting]]: Morozov's Lemma 3.4 (finite mean trajectory length under P_B > 0) is automatic on finite graphs. The doubling graph shows that on infinite graphs a finite mean backward length coexists with B̂ = ∞ and failed exact L² matching, and that P_B > 0 does not prevent transience (s < 1). These are complementary results, not a contradiction. Morozov's identity E nτ = Σ F(s)/F(s_f) is the equality case of this paper's Theorem 1, consistent with exp19a "the bound is attained". This paper reproves and certifies Morozov's existence result (`coercivity_morozov`, `morozov_rate` in GFNBounds/Graph/Morozov.lean).
- [[brunswic2024theory]]: the 2024 stability notion is kept ("used here in that sense only"). Freezing the backward policy "buys curvature, not stability": a circulation still lowers FM and DB losses (Thms 37–38). This agrees with Morozov that stability does not decide the optimum under a frozen P_B. Under a frozen P_B, gaining circulation is how strictly unimodal generators reach balance, which qualifies the 2024 abstract's "push flows to get stuck into cycles".
- [[chatterjee2025spectral]]: consistent ([D]). B̂ = 1/σ_min(I − P|L²₀) is the inverse of Chatterjee's singular-value gap of I − P, and Chatterjee's Poisson-equation bound ‖f‖ ≤ τ‖g − µg‖ is the coercivity inequality ‖h − Πh‖ ≤ B̂‖(I − P)h‖.
- [[roberts1997geometric]]: agrees that the reciprocal gap equals the right constant only for self-adjoint (reversible) P. The paper calls it "a reading and not an identity" for non-reversible loop closures.
- [[conze2013ergodicity]]: same Poisson-equation solvability in L²₀ under a gap (P − I invertible on L²₀).
- [[kontoyiannis2011geometric]], [[rudolf2018perturbation]]: consistent ([D]). Uniform/L^∞ convergence is impossible for atomic λ-preserving kernels, so Thm 21's L^∞ mixing hypothesis never holds for EGF, and only the L² route (Thm 20 at p = 2) applies.
- Round-5 notes not present at writing: [[lovasz1995exact]], [[beveridge2010exit]], [[rost1971markoff]] (exit frequencies, access times, filling scheme). The [D] formula "minimal exact E τ = 1 + ess sup(−Sφ)/F_init(S)" should be compared with their minimal stopping-rule length. [[levin2008markov]] holds the Kac / cycle-representation formula cited as Levin & Peres 2017, Prop. 1.14. [[montenegro2006mathematical]] is relevant to singular-value constants for non-reversible chains. [[lei2026stable]] and [[korolev2026stop]] were not yet available.

## Open questions
- Is the reader's [D] argument right that EGF's 𝕋² family (symmetric four moves, L² gap 23/2640) admits a bounded initial density with no exact non-negative finite outflow? Can an explicit φ be exhibited (e.g., a ramp-like density around a periodic orbit)?
- Is the minimal exact-matching E τ (1 + ‖(Sφ)⁻‖_∞/F_init) the Lovász–Winkler/Rost minimal stopping-rule length for EGF's Markovian stopping class? Or can non-Markovian stopping rules do better?
- Is there a rate for the KL-weak-FM (difference) loss? The paper gives certificates only. Is the full-dynamics half-rate ϱ/2 sharp (open in the paper)?
- Does Thm 76's L² failure on the doubling chain extend to L¹ (finite non-negative) outflows? The abstract's wording suggests so; the theorem does not say.
- The boundary case s = 1, c = 1/ln 2 (null recurrent or transient) is open in the paper.

## Leads for next round
- term: Green operator / group inverse of I − P; fundamental matrix; least coercivity constant; condition number of a Markov chain; loop closure; visit ratio / cycle representation; weak vs strong (L^p vs L^∞) universality; inflow/outflow bill; clipped ramps; Cramér–Lundberg adjustment coefficient; Łojasiewicz phase; forcing balance / negative control; coverage ‖dν_B/dν_T‖.
- cited (author–year; the paper has no reference numbers):
  - Meyer 1975, "The role of the group generalized inverse in the theory of finite Markov chains", SIAM Rev. 17(3):443–464.
  - Meyer 1980, "The condition of a finite Markov chain and perturbation bounds for the limiting probabilities", SIAM J. Alg. Disc. Meth. 1(3):273–283.
  - Kemeny & Snell 1960, *Finite Markov Chains*.
  - Deleu & Bengio 2023, arXiv:2307.01422 (Markov-chain perspective, loop trick).
  - **da Silva et al. 2025b, "Generalization and distributed learning of GFlowNets", ICLR 2025** (model-free bounds on DAGs; Q10).
  - **da Silva et al. 2025a, "When do GFlowNets learn the right distribution?", ICLR 2025** (Q10).
  - Gritsaev et al. 2025, ICLR (trained backward policies).
  - Mei et al. 2020 and Cen et al. 2022 (linear rates of entropy-regularized policy gradient; Q10).
  - Tiapkin et al. 2024, AISTATS (GFlowNets as entropy-regularized RL).
  - Asmussen & Albrecher 2010.
  - Lubotzky & Pak 2001 (product replacement and property (T)).
  - Kac 1947; Levin & Peres 2017, Prop. 1.14.
- author: L. Brunswic; T. da Silva and D. Mesquita (GFlowNet generalization/sample bounds); N. Morozov, D. Tiapkin, S. Samsonov; T. Deleu.
