# Round 5 plan — quantitative convergence from explicit gaps (DEC-305 (2), T-egf-quant-litreview)

Round 5 extends the KB to a third question set. Rounds 1–3 gave the gap notions and the explicit
constants (Q1–Q4), and round 4 the state-dependent weights (Q5–Q8). This round asks how an explicit
gap turns into **bounds on trajectory length and sample complexity**, the 𝕋² constants first, for
the Lean plan T-egf-quant-torus / T-egf-quant-lean-plan.

## What is already proved (strict lean-egf), and what the round starts from

- EGF's minimal four moves {S^{±1}, T^{±1}} on 𝕋², uniform weights, every translation:
  ‖P₀‖ ≤ 1 − 23/2640 (`EGF.minimalMoves_normGap`), γₙ ≤ (1 − 23/2640)^{2n}, summable mixing and
  exponential decay (`EGF.minimalMoves_gaps`).
- The Cesàro rate 2/(nγ) under a one-sided gap; the lazy chain; the transfer operator of any kernel
  leaving λ invariant (`EGF.SpectralGap.Relations`).
- Sampling: `EGF.sampling_theorem` (EGF/Sampling.lean:1636), Theorem 2.1, gives
  E τ ≤ F_out(S)/F_init(S) + 1 for a flow-matching flow; `EGF.main_quantitative_sampling`
  (Theorem 3.8) without flow matching; `EGF.tvMass_construction` (EGF/Universality.lean:273), the
  truncated outflow Σ_{t≤T} pushIter π t F_init + (R − Σ_{t≤T} pushIter π t F_term), whose error is
  tvMass(pushIter^{T+1} F_init, pushIter^{T+1} F_term).
- The planning run's sketch (T-egf-quant-torus (1)–(6)): with R = (T+1)M·λ and f_term ≤ M,
  E τ ≤ M(T+1) + 1, and under PowContraction N₀ c, T + 1 = N₀⌈log(‖φ‖₂/ε)/log(1/c)⌉ with
  φ = f_init − f_term; the Green operator Σₙ‖P₀ⁿ‖ ≤ N₀/(1 − c), the B̂ of GFNBounds'
  `lem_sigma_mixing` (lean/GFNBounds/Core/SigmaMixing.lean:510) and of the follow-up's Section 5
  (arXiv 2610.05490); truncation P(τ > t_max) ≤ E τ / t_max.

**A structural observation to source or refute (`[D]`, the round's guiding lead).** The
flow-matching equation F_init + F_out π = F_term + F_out is the **conservation equation of exit
frequencies** of a stopping rule (F_out(A) = expected number of exits from A), and Theorem 2.1's
E τ is the stopping rule's mean length. Exact flow matching from F_init to F_term therefore asks a
non-negative solution of F_out(I − π) = F_init − F_term, i.e. the Green operator applied to
φ = f_init − f_term **shifted by a multiple of λ until it is non-negative**: an **L^∞ lower bound
on Gφ**. An L² gap does not give one, because deterministic moves give no L²-to-L^∞ smoothing; the
truncated construction of `tvMass_construction` avoids the issue at the price of ε. The finite-chain
theory of optimal stopping rules (Lovász–Winkler: access times, halting states, the filling rule) and
its general-state-space ancestor (Rost; Baxter–Chacon; the Chacon–Ornstein filling scheme) are the
literatures that should state this.

## Questions (added to Q1–Q8)

- **Q9 — from a gap to the length of trajectories.** Neumann-series and Poisson-equation (Green
  operator) bounds under a norm gap or a spectral radius < 1 on L²₀, and the L^p / L^∞ side that
  non-negative outflows need (Markov operators are L^∞ contractions; deterministic moves give no
  L²-to-L^∞ smoothing); how the expected stopping time of a generative-flow sampler follows the
  outflow's mass (Theorem 2.1), and what is optimal; mixing times of non-reversible chains from a
  one-sided gap, a norm gap or a spectral radius (Fill; Montenegro–Tetali; Levin–Peres–Wilmer),
  from an L² (warm) initial density.
- **Q10 — sample complexity.** Concentration for Markov-chain and path-buffer Monte Carlo estimates
  under a spectral gap (Lezaud; Paulin's pseudo-spectral gap; Glynn–Ormoneit; Hoeffding/Bernstein for
  general-state chains); the variance of additive functionals along a path; the bias of truncating at
  t_max; the estimation error of the KL-weakFM loss (v2 Eq. (equ:weakFM), Algorithm 1: 2B i.i.d.
  paths to t_max, p_t-weighted, plus a κ batch for the cross-entropy); statistical rates for
  learning a density by cross-entropy; GFlowNet and generative-flow convergence results, the
  follow-up's first (arXiv 2610.05490, Section 5).
- **Q11 — formal proof.** Concentration inequalities, stopping times and Markov-chain bounds in
  Mathlib at the pin `fabf563a` (`rounds/mathlib-inventory.md`, extended with a round-5 section) and
  in other systems.

## Validation cases (from T-egf-quant-torus; confirm, refute or source, else `[D]`)

- **V1** PowContraction N₀ c of the transfer operator on L²₀(λ) ⇒
  tvMass(pushIterⁿ F_init, pushIterⁿ F_term) ≤ ‖f_init − f_term‖₂ c^{⌊n/N₀⌋} (L¹ ≤ L² on a probability;
  the reversibility-free half of roberts1997geometric Thm 2, already `[V]` in the KB).
- **V2** E τ ≤ M(T + 1) + 1 with T + 1 = N₀⌈log(‖φ‖₂/ε)/log(1/c)⌉, i.e. E τ = O(N₀ log(1/ε)/(1 − c)).
- **V3** the 𝕋² instance, now at c = 1 − 23/2640 (the roadmap's 1 − 1/4608 is superseded):
  T + 1 ≤ ⌈(2640/23)·log(‖φ‖₂/ε)⌉ + 1, and B̂ = Σₙ‖P₀ⁿ‖ ≤ 2640/23 ≈ 114.8.
- **V4** truncation: P(τ > t_max) ≤ E τ / t_max, so t_max ≥ (M(T + 1) + 1)/ε costs ε in TV.
- **V5** (new) whether the bound of V2 is of the right order: lower bounds on E τ for exact or
  ε-approximate stopping rules in terms of mixing or relaxation times.

## Rows

Budget: about 12 papers read, tagged `r5#n`; screening as strict as rounds 2 and 4 (a paper is
included only if it answers a row).

| # | derived from (key point / gap / lead, with key) | strategy | query or seeds | what would change our view |
|---|---|---|---|---|
| 1 | the structural observation above; lean-egf `sampling_theorem` (Theorem 2.1) | terminology expansion + named work | "stopping rule" Markov chain "exit frequencies"; Lovász–Winkler "efficient stopping rules", "mixing times", "access time", "halting state", "filling rule"; Beveridge "exit frequency matrix" | a theorem that the mean length of a stopping rule from σ to τ is Σ of exit frequencies satisfying σ + xP = τ + x, that the minimum is the access time H(σ, τ), and how H relates to mixing / relaxation times (V5) |
| 2 | row 1 on a general state space (EGF's 𝕋², non-atomic λ) | named work | Rost 1971 "stopping distributions of a Markov process"; Baxter–Chacon 1974 "potentials of stopped distributions"; "filling scheme" Chacon–Ornstein; "Skorokhod embedding" Markov chain | whether a law ν is reachable from μ by a stopping time iff a potential (balayage) order holds, with the minimal mean time = an L^∞-type quantity of the Green function, which an L² gap does not control |
| 3 | GFNBounds `lem_sigma_mixing` (B̂ = Σ‖Pⁿ − Π‖); round-1 SYNTHESIS B7; roberts1997geometric note (iv) | terminology expansion | Poisson equation Markov chain solution bound spectral gap; "fundamental matrix" / "Kemeny constant"; Glynn–Meyn "Liapounov bound for solutions of the Poisson equation"; "deviation matrix" | explicit L² and weighted-L^∞ bounds on the Poisson solution (I − P)g = f in terms of a gap, and whether an L^∞ bound needs a drift / minorization that EGF lacks |
| 4 | the target's "L^∞ side"; kontoyiannis2011geometric (L^V_∞ gap vs L² gap); round-4 SYNTHESIS gap (α) 2 | adversarial + terminology | "L^p spectral gap" Markov operator Riesz–Thorin interpolation; L² geometric ergodicity implies L^p; "uniform ergodicity" Doeblin equivalence; warm start | (a) interpolation: an L² gap gives L^p decay for 2 ≤ p < ∞ with explicit constants; (b) a source that ‖Pⁿ − Π‖_{L^∞} → 0 forces uniform ergodicity (Doeblin), impossible for atomic kernels on non-atomic λ, so no L^∞ rate exists for EGF |
| 5 | round-1 SYNTHESIS Q1 (N1 gives only Cesàro; N2/N3 give decay); dyer2006markov; chatterjee2025spectral; KB candidates fill1991eigenvalue, montenegro2006mathematical, montenegro2006eigenvalues | named work | Fill 1991 "eigenvalue bounds … nonreversible"; Montenegro–Tetali "mathematical aspects of mixing times"; Levin–Peres–Wilmer (2nd ed., Ch. 4, 12, 24 open copy) | the published non-reversible χ²/TV bound ‖μPⁿ − π‖_TV ≤ ½ σ₁(P)ⁿ √χ²(μ‖π) via the multiplicative reversibilization PP*, with its exact constants, to source V1–V2 |
| 6 | Q10; KB candidate paulin2012concentration (round 1, unread) | named work | Paulin "concentration inequalities for Markov chains by Marton couplings and spectral methods"; "pseudo-spectral gap" | a Bernstein inequality for non-reversible chains with explicit constants in a gap that a PowContraction certificate bounds (γ_ps ≥ (1 − c²)/N₀-type), and its non-stationary start |
| 7 | Q10, general state space | terminology expansion | Hoeffding inequality general state space Markov chain "spectral gap" (Fan–Jiang–Sun; Miasojedow); Lezaud Chernoff Markov; León–Perron | a Hoeffding/Chernoff bound valid for non-reversible chains on a general state space under the **absolute** (norm) L² gap, with an L² initial density: the exact form EGF's 1 − 23/2640 plugs into |
| 8 | row 7 adversarial | adversarial | Glynn–Ormoneit Hoeffding uniformly ergodic; Doeblin-based concentration | confirmation that minorization/uniform-ergodicity-based bounds do not apply to EGF (atomic kernels), so only spectral-gap-based ones do |
| 9 | Q10: MSE of MCMC averages with explicit gap and warm start; Algorithm 1's path averages | terminology expansion | Rudolf "explicit error bounds for Markov chain Monte Carlo"; Łatuszyński–Miasojedow–Niemiro nonasymptotic; "mean square error" MCMC spectral gap burn-in | an explicit MSE bound of the form σ²(1 + ρ)/(n(1 − ρ)) + burn-in·‖dν/dπ − 1‖ for path averages, with L^p (warm-start) refinements |
| 10 | Q10: GFlowNet convergence and trajectory length; the follow-up arXiv 2610.05490 named in the target | named work + people | arXiv 2610.05490; Brunswic et al. "theory of non-acyclic generative flow networks"; Morozov et al. "revisiting non-acyclic GFlowNets"; "expected trajectory length" GFlowNet; GFlowNet convergence / sample complexity / generalization | (a) the follow-up's Section 5 rate g''(1)w_min/B̂² and its B̂; (b) a published identity E[trajectory length] = total state flow / Z for non-acyclic GFlowNets, matching Theorem 2.1; (c) any sample-complexity result for GFlowNet training |
| 11 | Q10: statistical rate of the cross-entropy term −E_κ log f̂_term | terminology (background) | maximum likelihood density estimation convergence rate Hellinger KL; "sieve MLE" rates; cross-entropy estimation error bounded log-density | one citable rate (Hellinger/KL) for a likelihood-trained density in terms of bracketing entropy, or nothing if only generic |
| 12 | Q11; round-3/4 Q4/Q8 inventories; karayel2025derandomization (Isabelle expander-walk Chernoff) | gap filling + web | Lean / Mathlib concentration inequality Hoeffding sub-Gaussian formalization; Lean generalization bound / PAC formalization; Isabelle AFP concentration inequalities; Coq Chernoff; formal Markov chain mixing time | the formal assets a sample-complexity target can reuse: Hoeffding/sub-Gaussian bounds in Mathlib, stopping times and optional stopping, Ionescu-Tulcea path measures; outside Lean, Markov-chain Chernoff bounds (Isabelle) |
| 13 | Q11, Mathlib at the pin | source read (no index search) | grep of `lean-egf/.lake/packages/mathlib` at `fabf563a` | the exact names and files for Markov/Chebyshev, Hoeffding, sub-Gaussian MGFs, stopping times, optional stopping, `Kernel.traj`; written into `rounds/mathlib-inventory.md` §round 5 |
| 14 | saturation | citation snowballing | `KB chain … --round 5 --max-tier 2 --min-relevance 2 --status read --to-round 6 --min-votes 2` | share of the top chain candidates already in the KB |

## Process

- Searches sequential (OpenAlex primary, arXiv for recent preprints), plus `WebSearch` per question;
  web hits enter through `kb.py add --found-by web:<query>`.
- Readers: parallel `general-purpose` agents, three or four papers each, briefed by
  `rounds/reader-brief-r5.md` (this round's setting, Q9–Q11, V1–V5 and the section
  *Relevance to the questions* items (ix)–(xi)). Every `kb.py` command that writes runs under
  `flock /tmp/egf-kb-r5.lock`.
- Nothing outside `references/egf-spectral-gap/` is written; no git command that changes state.
