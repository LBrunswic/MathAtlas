# beveridge2010exit — Exit Frequency Matrices for Finite Markov Chains

Andrew Beveridge, László Lovász
Combinatorics, Probability and Computing 19 (2010) 541–560 · doi:10.1017/s0963548310000118 · `pdf/beveridge2010exit.pdf` (the journal's typeset version, "Published online by Cambridge University Press")

**Tier: T2** — peer-reviewed (CPC), complete proofs. Its §1 restates the standard Lovász–Winkler/Pitman stopping-rule toolkit, which [[choi2018hitting]] uses in the same form (`consensus`). The paper's own results (exit-frequency duality, X_τ⁻¹, spectrum of X_π) are proved but not yet reused elsewhere in this KB. Finite irreducible chains only.
**Relevance: 3** — Q9 / the round's guiding lead: it states, citably and verbatim, the **conservation equation of exit frequencies** (Pitman), the partition of the mean length into exit frequencies, the **halting-state criterion** for optimality, the access-time formula H(σ, τ) = max_j (H(σ, j) − H(τ, j)), the fundamental-matrix (Green) form of exit frequencies, and a relaxation-time lower bound on the reset time (V5).
**Read:** full text (20 pp.; the winning-streak computations of §2.3 skimmed).

## Summary
For a finite irreducible chain (M, π), a (σ, τ)-stopping rule halts the walk started from σ so that the halting state has law τ. Its **exit frequencies** x_i are the expected numbers of exits from each state before halting; they partition the expected length and satisfy Pitman's conservation equation Σ_i p_ij x_i − x_j = τ_j − σ_j, and any non-negative solution is realised by some rule. Two rules' exit-frequency vectors differ by a multiple of π. So the optimal rules (minimal mean length = the **access time** H(σ, τ)) are exactly those with a **halting state** (some x_k = 0). The paper organises the optimal rules from all singletons to a target τ into an exit-frequency matrix X_τ, proves a duality between X_τ and the reverse chain's matrix for a "contrast" distribution τ* (Thm 2.2), and uses it to reprove Lovász–Winkler's T_mix = T̂_mix and T_forget = T̂_reset without linear-programming duality. §4 identifies X_k (singleton target) with the inverse of I − M restricted off k (the Doyle–Snell fundamental matrix), inverts X_τ for non-singleton τ, and computes the spectrum of X_π: T_reset and 1/(1 − λ_k), whence 1/(1 − λ₂) ≤ T_reset.

## Key points
- [V] Setting: a finite, irreducible, discrete-time chain on |S| = n states with transition matrix M and stationary π; the reverse chain is M̂ = R Mᵀ R⁻¹ with R = diag(1/π_i) (§1.1).
- [V] The access time H(σ, τ) is the expected length of an optimal (minimal mean length) stopping rule from σ to τ; it generalises the hitting time H(i, j) (§1.1).
- [V] Mixing measures defined by access times: T_mix = max_i H(i, π) (pessimal), T_reset = Σ_j π_j H(j, π) (average), T_forget = min_τ max_i H(i, τ). Thm 1.1 (Lovász–Winkler [12]): T_mix = T̂_mix. Thm 1.2: T_forget = T̂_reset and T_reset = T̂_forget, with a unique forget distribution, eq. (1.2) (§1.1).
- [V] Exit frequency x_i(Γ) = expected number of times the walk leaves i before halting. The rule's expected length is partitioned by state into exit frequencies, so E(Γ) = Σ_i x_i(Γ) (the identity is [P], read from "we partition its expected length according to the expected number of exits at each state") (§1.2).
- [V] **Conservation equation** (1.4), due to Pitman [14]: Σ_i p_ij x_i(Γ) − x_j(Γ) = τ_j − σ_j for every j. In vector form σ + xM = τ + x ([P], the Σ is lost in extraction) (§1.2).
- [V] **Converse**: if non-negative numbers x_i satisfy the conservation equation, a (σ, τ)-stopping rule with exactly these exit frequencies exists; [10] (Lovász–Winkler, STOC '95) gives "multiple ways" to construct it. The constructions are not reproduced in this paper (§1.2).
- [V] (1.5): the exit-frequency vectors of two (σ, τ)-rules differ by Kπ, K = difference of their expected lengths. Hence every optimal rule has the same exit frequencies x(σ, τ) (§1.2).
- [V] (1.6) **Halting-state criterion**: a rule is optimal iff some state k has x_k(Γ) = 0, "the single most useful criterion for determining whether a given rule is optimal" (§1.2).
- [V] (1.7), from [11] Thm 4.4: x_k(σ, τ) = π_k (H(σ, τ) + H(τ, k) − H(σ, k)) (§1.2).
- [V] Matrix form (1.9) for a τ-family: X(I − M) = I − 1τᵀ ([P] for the transposes lost in extraction) (§1.2).
- [V] Access-time formula (1.16), from [11]: H(σ, τ) = max_j (H(σ, j) − H(τ, j)). (1.17): j is an (i, π)-halting state iff H(j, i) = max_k H(k, i). (1.19): H(i, π) = H(i′, i) − H(π, i), with i′ the i-pessimal state (§1.3).
- [V] Theorem 4.1: for a singleton target k, X_k with row and column k deleted is the inverse of I − M′ (M with row and column k deleted). This is the Doyle–Snell fundamental matrix N = (I − Q)⁻¹ = Σ_t Qᵗ of the chain absorbed at k, whose entries are expected visit counts before absorption (§4.1).
- [P] Theorem 4.2: for τ not concentrated on one state, X_τ⁻¹ = I − M + (1/T_regen(τ)) R τ* τᵀ, with T_regen(τ) = Σ_i τ_i H(i, τ) (formula garbled in extraction; statement sentence quoted) (§4.1).
- [V] Theorem 4.5: listing the eigenvalues of M as 1 = λ₁ ⩾ λ₂ ⩾ … ⩾ λ_n ⩾ −1, X_π has largest eigenvalue T_reset (left eigenvector π) and remaining eigenvalues 1/(1 − λ_k), 2 ⩽ k ⩽ n. [P] Consequence (4.2): 1/(1 − λ₂) ⩽ T_reset, "originally proved indirectly in [13]"; the trace gives T_hit = Σ_{k≥2} 1/(1 − λ_k) (§4.2).
- [V] Corollary 4.4: on a non-trivial tree, T_mix < 2 T_reset; for time-reversible chains the known bound is T_mix ⩽ 4 T_reset ([2], Aldous–Lovász–Winkler 1997) (§4.1).
- [V] Proposition 4.6: X is the exit-frequency matrix of some τ-family iff (a) (I − M)X(I − M) = (I − M) and (b) I − X(I − M) ⩾ 0; it is optimal iff moreover (c) every row has minimum 0 (§4.3).
- [V] Theorem 2.2 (main duality): R X_τ R⁻¹ is the reverse exit-frequency matrix of a (not necessarily optimal) reverse τ*-family, and the optimal one is R(X_τ − b1ᵀ)R⁻¹ with b_k = min_i x_k(i, τ) (§2.2).
- [V] The original proof of Thm 1.2 used "a difficult linear programming duality argument": the optimal stopping problem is an LP in the exit frequencies (§1.1).
- [D] **Minimal mean length as a sup-norm Green quantity.** By (1.5) and the rank-(n − 1) argument in the proof of Thm 2.2, the solutions of the conservation equation are x = x₀ + cπ, with x₀ = (σ − τ)Z for the fundamental matrix Z = Π + Σ_t (Mᵗ − Π); note x₀·1 = 0. The halting-state criterion (1.6) picks c = −min_k x₀ₖ/π_k. So H(σ, τ) = Σ_k x_k = max_k ((τ − σ)Z)_k / π_k: the **sup over states of the π-density of the Green operator applied to τ − σ**. This agrees with (1.16) and with [[choi2018hitting]] Thm 1.1 via the standard identity E_i τ_j = (Z_jj − Z_ij)/π_j (Aldous–Fill; not stated in this paper). The reader's derivation, not a statement of the paper.
- [D] **EGF dictionary.** F_init ↔ σ, F_term ↔ τ, π (EGF kernel) ↔ M, F_out ↔ the exit-frequency vector x. Flow matching F_init + F_out π = F_term + F_out **is** the conservation equation (1.4), and F_out(S) ↔ Σ_i x_i = the rule's mean length. EGF's sampler stops at s with probability f_term/(f_term + f_out). It is the Markovian rule realising given exit frequencies: expected visits to i are x_i + τ_i, each visit ends in an exit or a halt, and halting with probability τ_i/(x_i + τ_i) reproduces both. The paper does not state this construction; it only cites [10] for "multiple ways". The reader's derivation.

## Verified quotes
> "Consider a finite, irreducible, discrete time Markov chain on the state space S, where |S| = n" — §1.1

> "The access time is the expected length of such an optimal stopping rule, which we denote by H(σ, τ)." — §1.1

> "We may think of the access time as a generalization of the state-to-state hitting time H(i, j)." — §1.1

> "Tmix = max H(i, π)," — §1.1

> "We interpret Tmix as the pessimal mixing time and Treset as the average mixing time." — §1.1

> "The forget time Tforget is the minimum expected time to achieve some distribution regardless of our initial state" — §1.1

> "Theorem 1.1. For every finite Markov chain, Tmix = T̂mix ." — §1.1

> "Theorem 1.2. For every finite Markov chain, Tforget = T̂reset and Treset = T̂forget ." — §1.1

> "The original proof of Theorem 1.2 relies on a difficult linear programming duality argument." — §1.1

> "Given a (σ, τ)-stopping rule Γ, we partition its expected length according to the expected number of exits at each state." — §1.2

> "For each i ∈ S we define its ith exit frequency xi (Γ) to be the expected number of times the walk leaves state i before halting." — §1.2

> "A key observation, due to Pitman [14], is that exit frequencies satisfy the conservation equation" — §1.2

> "pij xi (Γ) − xj (Γ) = τj − σj" — §1.2, eq. (1.4)

> "Moreover, [10] describes multiple ways to construct stopping rules from a given set of desired exit frequencies." — §1.2

> "if we have a set of non-negative numbers {xi }i∈S such" — §1.2

> "then we can construct a (σ, τ)-stopping rule Γ such that xi (Γ) = xi for all i ∈ S." — §1.2

> "The conservation equation guarantees that ... = Kπ where K = E(Γ) − E(Γ" — §1.2, eq. (1.5)

> "Subsequently, we conclude that every optimal (σ, τ)-stopping rule has the same exit frequencies." — §1.2

> "Γ is an optimal stopping rule ⇐⇒ ∃ k ∈ S, xk (Γ) = 0." — §1.2, eq. (1.6)

> "The presence of a halting state is the single most useful criterion for determining whether a given rule is optimal." — §1.2

> "xk (σ, τ) = πk (H(σ, τ) + H(τ, k) − H(σ, k))." — §1.2, eq. (1.7)

> "XΓ(S ,τ) (I − M) = I − 1 τ" — §1.2, eq. (1.9)

> "We have the following formula for access times:" — §1.3

> "H(σ, τ) = max(H(σ, j) − H(τ, j))." — §1.3, eq. (1.16)

> "j is an (i, π)-halting state ⇐⇒ H(j, i) = max H(k, i)." — §1.3, eq. (1.17)

> "H(i, π) = H(i ... , i) − H(π, i)." — §1.3, eq. (1.19)

> "The rank of I − M is n − 1 and 1 is a right eigenvector for 0, so L = b1 ... for some constant vector b." — §2.2, proof of Thm 2.2

> "Then Xk ... is the inverse of (I − M ... )." — §4.1, Thm 4.1

> "We note that this theorem is equivalent to a special case of the so-called fundamental matrix, described by Doyle and Snell on page 27 of [6]." — §4.1

> "Doyle and Snell observe that Nij is the expected number of times ... that the chain will be in state i before absorption when it is started in state j." — §4.1

> "If τ is a target distribution that is not concentrated on a single state, then" — §4.1, Thm 4.2

> "Denote the eigenvalues of M by λ1 = 1 ⩾ λ2 ⩾ · · · ⩾ λn ⩾ −1." — §4.2, Thm 4.5

> "The largest eigenvalue for Xπ is Treset , with corresponding left eigenvector π. The remaining eigenvalues are" — §4.2, Thm 4.5

> "1/(1 − λk ) for 2 ⩽ k ⩽ n." — §4.2, Thm 4.5

> "which was originally proved indirectly in [13]." — §4.2

> "Since the eigenvector π > 0, the Frobenius–Perron theorem" — §4.2, proof of Thm 4.5

> "For any non-trivial tree, Tmix < 2 Treset ." — §4.1, Cor. 4.4

> "This gives a tighter bound for trees than the known bound Tmix ⩽ 4 Treset for a time-reversible Markov chain (see [2])." — §4.1

> "(b) I − X(I − M) ⩾ 0." — §4.3, Prop. 4.6

> "We prove that Markov chain duality extends to matrices of exit frequencies." — p. 541, abstract

## Methods and evidence
- Data / setting: finite irreducible discrete-time Markov chains, reversible or not; stopping rules may be randomised.
- Baselines: Lovász–Winkler [10]–[13] (stopping rules, access times, mixing measures, forget time), Pitman 1977 [14] (occupation measures, the conservation equation), Doyle–Snell [6] (fundamental matrix), Aldous–Fill [1] (random target identity), Coppersmith–Tetali–Winkler [5] (cycle reversing identity).
- Evaluation: proofs only. Worked examples: complete graph, trees (paths), the winning-streak digraph (§2.3).
- Artifacts: none.

## Limitations and caveats
- **Finite, irreducible chains only.** Irreducibility is used to make the solution set of the conservation equation one-dimensional (rank of I − M is n − 1). Finiteness makes every target reachable with finite mean length, so the sup in (1.16) is always finite. Neither holds automatically for EGF: atomic kernels on non-atomic (𝕋², λ) are not irreducible in the matrix sense, and the analogue of the sup can be +∞ (see Relevance (ix)).
- Theorem 4.5 lists M's eigenvalues as real and ordered, and its proof uses right eigenvectors v₂, …, v_n. This presumes a real, diagonalisable spectrum (e.g. reversible chains), although the rest of the paper is about non-reversible chains. A reader's repair, not in the paper: X_π⁻¹ = I − M + rank one, so X_π's other eigenvalues are 1/(1 − λ_k) for the complex eigenvalues λ_k ≠ 1 of M. X_π is non-negative with the positive left eigenvector π, so T_reset is its Perron root, and **T_reset ⩾ max_{k≥2} 1/|1 − λ_k|** holds for every finite irreducible chain. [D]
- All mixing measures here (T_mix, T_reset, T_forget, H(i, ·)) start from **singletons**. For EGF they are infinite: from δ_x a stopping rule halts on the countable orbit of x, so it cannot produce a law ≪ λ [D]. Only access times H(σ, τ) between laws ≪ λ transfer.
- The constructions of rules from exit frequencies are only cited ([10]), not given; the "filling rule" and threshold rules of Lovász–Winkler are not discussed in this paper.
- The abstract's headline (X̂_τ* = R(X_τᵀ − bᵀ1)R⁻¹; the transposes are lost in the extracted abstract) matches Theorem 2.2(b). `claims_exceed_evidence = false`.

## Relevance to the questions
- **(ix) Q9 trajectory length.**
  - *Confirmation of the guiding lead* (`[V]` for each ingredient, `[D]` for the identification). Flow matching F_init + F_out π = F_term + F_out is Pitman's conservation equation (1.4), with F_out the exit-frequency measure. Theorem 2.1 of EGF (E τ ≤ F_out(S)/F_init(S) + 1) is the finite-chain identity "mean length = Σ exit frequencies", up to EGF's normalisation and its "+1" counting of the initial state. The minimal-length rules are those whose outflow vanishes somewhere (the halting state).
  - *Minimal E τ* (`[D]`, derivation in Key points). H(σ, τ) = max_k ((τ − σ)Z)_k/π_k, the sup of the Green operator applied to τ − σ, in π-density.
  - *EGF transcription* (`[D]`, the reader's derivation). Assume an ergodic λ-preserving family and φ = f_init − f_term ∈ L²₀. Under a norm gap, G = Σₙ Lⁿ converges on L²₀. Any outflow density h ∈ L¹ with (I − L)h = φ differs from Gφ by a constant: the L¹ fixed points of L are constants, by ergodicity. The minimal outflow mass is therefore F_out(S) = −ess inf Gφ = ess sup G(f_term − f_init), finite iff Gφ is essentially bounded below. Any stopping rule's exit measure is ≪ λ, because it is dominated by Σₙ F_init πⁿ. So **exact flow matching needs an L^∞ lower bound on Gφ**, and the L² gap gives only ‖Gφ‖₂ ≤ B̂‖φ‖₂. The truncated construction (`tvMass_construction`) replaces ess inf Gφ by the explicit bound −(T+1)M, at the price of ε.
  - *Norms.* The Green operator appears as the fundamental matrix (Thm 4.1, the absorbed chain; Thm 4.2, general τ). The paper uses no norm: everything is exact finite linear algebra plus non-negativity.
  - *Assumptions.* Finiteness and irreducibility, no reversibility (except Thm 4.5 as printed). It does not survive for atomic kernels on a non-atomic space as written; the transcription above needs ergodicity and λ-invariance instead.
  - *V5.* Thm 4.5 gives T_reset ⩾ 1/(1 − λ₂), an access-time-from-points lower bound by the relaxation time, plus [D] T_reset ⩾ max_k 1/|1 − λ_k| for non-reversible chains. Also T_mix ⩽ 4T_reset (reversible, [2]). For EGF these point-start quantities are infinite, so V5 needs the L¹-start analogue H(σ, λ) = ess sup G(1 − f_σ) [D].
- **(x) Q10 sample complexity.** Nothing (no concentration, truncation or estimation).
- **(xi) Q11 / Lean.**
  - *Finite-state lemmas, provable with Mathlib's `Matrix` library:* the conservation identity for exit frequencies (Pitman), the kernel of the conservation map being ℝπ under irreducibility, the halting-state characterisation of the minimum, and H(σ, τ) = max_k ((τ − σ)Z)_k/π_k. The minimisation is an LP (min Σx s.t. x(I − M) = σ − τ, x ≥ 0); Mathlib has no LP library at the pin (grep found none).
  - *For EGF, the useful Lean statement is the [D] transcription:* `F_out` solves flow matching ⇒ its density is `Gφ + c`; minimal mass `= -essInf (Gφ)`. It needs Mathlib's L¹/L² `MeasureTheory.Lp`, `essInf`, ergodicity (`Ergodic`), and lean-egf's Green operator (B̂ of `lem_sigma_mixing`).
  - *Pathwise realisation* of a rule from exit frequencies would use `MeasureTheory.IsStoppingTime` (`Mathlib/Probability/Process/Stopping.lean:75`) and `ProbabilityTheory.Kernel.traj` (`Mathlib/Probability/Kernel/IonescuTulcea/Traj.lean:518`), but EGF's `sampling_theorem` already does that.
  - *V1–V4 silent.* V2's exact counterpart: the minimal E τ is the sup-norm quantity above, not a function of ‖φ‖₂ [D].

## Contradictions and tensions
- [[levin2008markov]] — independent agreement from a T1 textbook: Lemma 10.5 there is the conservation equation for a stopping time from µ to ν, Thm 24.14 the halting-state characterisation of mean-optimal stationary times, and E_µτ = Σ_x ρ(x) the mean as total exit mass. This is `consensus` for (1.4)–(1.6) here.
- [[korolev2026stop]] — agreement in **continuous** state space (fixed kernel on ℝᵈ, state-dependent stopping): the occupation measure solving exact flow matching is the Green operator applied to the mismatch plus a multiple of the stationary law, its mass is the mean length, and the minimum is a sup-type quantity n*_Q (their Thm 3.6, Cor. 3.7). That is the general-state form of the [D] transcription in Relevance (ix), under their uniform-ergodicity hypothesis, which EGF does not satisfy.
- [[brunswic2026universality]] — agreement: its Thm 21 (summable L^∞ mixing ⇒ exact join by shifting the Green image of the mismatch by its sup norm) and Thm 76 (exact flow matching with L² outflows fails for some pair of L² densities) are the general-space counterparts of the [D] statement that exact matching needs an L^∞ lower bound on Gφ.
- [[choi2018hitting]] — agreement: Choi's Thm 1.1 H(µ, ν) = max_j Σ_i (µ_i − ν_i)E_i[τ_j] is (1.16) here, since H(σ, j) = Σ_i σ_i H(i, j). Attribution differs: Choi cites Lovász–Winkler STOC '95 Thm 5.2; this paper cites the Surveys-in-Combinatorics paper [11]. Both are Lovász–Winkler 1995. On the complete graph the two agree: H(i, j) = n − 1 here on K_n, and E_i[τ_j] = n in Choi on n + 1 vertices.
- [[rost1971markoff]] — agreement, general state space: Rost's filling-scheme identity (Prop. 1(b)), summed over n, is this paper's conservation equation with exit measure Σₙ μₙ [D]. Rost's existence criterion (excessive-function order) is trivial in a finite irreducible chain (excessive functions are constants), which is why this paper never needs it.
- [[lovasz1995exact]] — same authors' programme. That paper defines T_mix by optimal stopping rules ([5]) and uses them only qualitatively; the formulas are here.
- [[roberts1997geometric]], [[kontoyiannis2011geometric]] — consistent. Those notes record that convergence from point masses is vacuous for EGF and only L² initial laws transfer. The same holds here: T_mix, T_reset and T_forget start from singletons and are infinite for EGF [D].
- [[chatterjee2025spectral]] — complementary. Chatterjee's relaxation time is 1/(smallest singular value of I − P). Thm 4.5 here gives T_reset ⩾ 1/(1 − λ₂), and by the [D] repair ⩾ max 1/|1 − λ_k|. Since min_k |1 − λ_k| ⩾ the smallest singular value of I − P on 1⊥, T_reset ⩾ max 1/|1 − λ_k| is weaker than a bound by Chatterjee's τ. Neither paper compares the two.

## Open questions
- Is there a general-state-space (L¹(λ)) theory of access times between absolutely continuous laws, with H(σ, τ) = ess sup G(dτ/dλ − dσ/dλ) proved, for chains that are ergodic but nowhere irreducible (deterministic-map families)? Not in this paper. Partial answers in this round: [[korolev2026stop]] (continuous state, under uniform geometric ergodicity) and [[brunswic2026universality]] (under summable L^∞ mixing); the case of EGF, with an L² gap only, stays open.
- For non-reversible finite chains, is T_reset (or T_mix) bounded **above** by a multiple of a singular-value relaxation time times log(1/π_min)? Not addressed here.

## Leads for next round
- term: exit frequency; conservation equation; halting state; access time; forget time / forget distribution; reset time; regeneration time; contrast map; τ-core; naive rule; random target identity; fundamental matrix of the absorbed chain.
- cited: [10] Lovász & Winkler 1995, "Efficient stopping rules for Markov chains", STOC '95, 76–82 (constructions of rules from exit frequencies, the filling / threshold rules, optimality; **the key primary source not yet in the KB**); [11] Lovász & Winkler 1995, "Mixing of random walks and other diffusions on a graph", Surveys in Combinatorics, LMS LN 218, 119–154 (Thm 4.4 = (1.7), formula (1.16)); [12] Lovász & Winkler 1998, "Reversal of Markov chains and the forget time", CPC 7, 189–204 (LP duality; Thm 7.1); [13] Lovász & Winkler 1998, "Mixing times", DIMACS (1/(1 − λ₂) ⩽ T_reset); [14] Pitman 1977, "Occupation measures for Markov chains", Adv. Appl. Probab. 9, 69–86 (**the conservation equation, possibly in general state space**); [2] Aldous, Lovász & Winkler 1997, "Mixing times for uniformly ergodic Markov chains", SPA 71, 165–185 (T_mix ⩽ 4T_reset; **uniformly ergodic general-state chains**); [6] Doyle & Snell (fundamental matrix); [4] Beveridge & Lovász 1998, J. Graph Theory 29 (regeneration time).
- author: L. Lovász; P. Winkler; A. Beveridge; J. Pitman; D. Aldous.
