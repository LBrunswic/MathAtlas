# hsu2019mixing — Mixing time estimation in reversible Markov chains from a single sample path

Daniel Hsu, Aryeh Kontorovich, David Levin, Yuval Peres, Csaba Szepesvári, Geoffrey Wolfer (journal version); the archived text has only Hsu, Kontorovich, Szepesvári
The Annals of Applied Probability 2019 · doi:10.1214/18-aap1457 · arXiv:1506.02903 (archived: v3, 3 Nov 2015) · `pdf/hsu2019mixing.pdf`

**Tier: T2** — the work is peer-reviewed (AAP 2019, after the three-author 2015 version). The archived text has full proofs (matrix Bernstein with blocking, Weyl perturbation, martingale tails, group-inverse sensitivity) and explicit lower-bound constructions. It is the 2015 three-author arXiv v3, **not** the journal version. The AAP abstract in refs.jsonl claims stronger rates than the archived theorems prove (version mismatch, not over-claiming). Those AAP-only claims are `[S]` here.
**Relevance: 2** — Q3: what a statistical (Monte-Carlo, single-trajectory) estimate of a spectral gap gives, at what confidence, and under which assumptions. The answer for EGF is negative: inapplicable to deterministic-map chains on continuous spaces, and never a certificate. Q1: the absolute spectral gap of a reversible chain, and its relation to the mixing time.
**Read:** full text of arXiv v3 (main text and Appendices A–D skimmed for assumptions); the AAP 2019 version only through its abstract.

## Summary
The paper takes an ergodic, reversible Markov chain on a finite state space [d] with unknown transition matrix P. From one observed trajectory of length n, it estimates the absolute spectral gap γ⋆ = 1 − max{λ₂, |λ_d|}, the minimum stationary probability π⋆, and through t_relax = 1/γ⋆ the mixing time, which satisfies (t_relax − 1) ln 2 ≤ t_mix ≤ t_relax ln(4/π⋆). Lower bounds show that Ω(1/π⋆) and Ω(d log d/γ⋆) steps are necessary (Theorems 1–2). A plug-in estimator, the eigenvalues of the symmetrised D_π̂^{−1/2} M̂ D_π̂^{−1/2} built from doublet frequencies, is accurate after Õ(1/(π⋆γ⋆³)) steps (Theorem 3). Its error bars, however, depend on the unknown γ⋆ and π⋆. Algorithm 1 removes that dependence. It smooths the frequency estimate of P, computes the stationary distribution and its sensitivity through the group inverse of I − P̂, and propagates the observable entrywise bounds on P̂ − P through perturbation theory. The result is a fully empirical interval γ⋆ ∈ [γ̂⋆ − ŵ, γ̂⋆ + ŵ] valid with probability ≥ 1 − δ, of width O(√(d log log n/(π⋆n))) times a sensitivity factor (Theorem 4), refined in Theorem 5. Reversibility is essential: without it, eigenvalue perturbation gives only an O(n^{−1/(2d)}) width. The authors leave continuous or large state spaces open, and note that without structure the problem is information-theoretically intractable.

## Key points
- [V] Setting: P is a d × d row-stochastic matrix of an **ergodic** (irreducible, aperiodic) chain on a **finite** state space [d]. P is **reversible** with respect to its stationary π, and π⋆ := min_i π_i > 0 (§1, §2.2).
- [V] The estimated quantity is the absolute spectral gap γ⋆ := 1 − λ⋆, with λ⋆ := max{λ₂, |λ_d|} the eigenvalues of L = D_π^{1/2} P D_π^{−1/2} (symmetric by reversibility) (§2.2).
- [P] For reversible P, γ⋆ = 1 − ‖P|L²₀(π)‖ = 1 − r(P|L²₀(π)): the **two-sided** notion, notions (b) = (c) of the round-1 summary, not the one-sided 1 − λ₂ (§2.2; reader's identification).
- [V] Relaxation and mixing (citing Levin–Peres–Wilmer Thms 12.3–12.4): (t_relax − 1) ln 2 ≤ t_mix ≤ t_relax ln(4/π⋆), with t_relax = 1/γ⋆. Here t_mix is the first t with sup over **all** initial distributions q of max_A |Pr_q(X_t ∈ A) − π(A)| ≤ 1/4, a total-variation worst case that includes Dirac starts (§1, eq. (1)–(2)).
- [V] Theorem 1. For any π̄ ∈ (0, 1/4) and any estimator using n ≤ 1/(4π̄) steps, some two-state reversible chain with γ⋆ ≥ 1/2 and π⋆ ≥ π̄ has Pr[|γ̂⋆ − γ⋆| ≥ 1/8] ≥ 3/8 (§3.1).
- [V] Theorem 2. For d ≥ 3, γ̄ ∈ (0, 1/2) and n < c·d log(d)/γ̄, some reversible chain with γ⋆ ∈ [γ̄, 2γ̄] and π⋆ ≥ 1/(2d) has Pr[|γ̂⋆ − γ⋆| ≥ γ̄/2] ≥ 1/4. Every state must be visited about log(d)/γ⋆ times (§3.1, App. A).
- [V] Theorem 3 (plug-in estimator): multiplicative accuracy after Õ(1/(π⋆γ⋆³)) steps. The deviation bounds depend on the unknown γ⋆ and π⋆, so they "can never rule out 0" and do not give an empirical interval (§3.2).
- [V] Non-reversible chains. Estimating P̂ and perturbing its eigenvalues (Ostrowski–Elsner) gives interval widths O(n^{−1/(2d)}), "an exponential slow-down". The d-th root is unavoidable in general (§3.2).
- [V] Theorem 4 (Algorithm 1, fully empirical). On an event of probability ≥ 1 − δ, simultaneously π_i ∈ [π̂_i − b̂, π̂_i + b̂] for all i and γ⋆ ∈ [γ̂⋆ − ŵ, γ̂⋆ + ŵ]. Almost surely ŵ = O((κ/π⋆)√(log log n/(π⋆n)) + √(d log log n/(π⋆n))), with κ ≤ d/γ⋆. The ŵ rate is [P], read from a garbled display; κ ≤ d/γ⋆ is quoted (§4, App. C).
- [V] Theorem 5. Plugging the empirical lower bounds π⋆ ≥ min[π̂_i − b̂]₊ and γ⋆ ≥ [γ̂⋆ − ŵ]₊ into Theorem 3 gives a valid 1 − 2δ interval whose width eventually matches Theorem 3's rate (§4).
- [V] Cost: O(n + d³) time and O(d²) space, dominated by the group inverse (§4).
- [V] Discussion: extending to continuous or exponentially large state spaces is open. Without further structure, fully data-dependent mixing-time estimation is "intractable for information theoretical reasons" (§5).
- [S] AAP 2019 version, from the refs.jsonl abstract only: multiplicative estimation once n ≳ 1/(γ⋆π⋆) up to logs, nearly matching a d/γ⋆ lower bound when π is uniform, and an interval width converging "roughly at a 1/√n rate". Not checkable against the archived text, whose Theorem 3 rate is Õ(1/(π⋆γ⋆³)) and whose lower bound is Ω(d log d/γ⋆ + 1/π⋆).
- [P] The archived text never mentions the pseudo-spectral gap. That notion, for non-reversible chains, is in Paulin 2015 (its ref. [37], used here only for a Bernstein inequality) and in later Wolfer–Kontorovich work (whole text; grep).

## Verified quotes
> "This article provides the first procedure for computing a fully data-dependent interval that traps the mixing time tmix of a finite reversible ergodic Markov chain at a prescribed confidence level."

> "be an irreducible, aperiodic time-homogeneous Markov chain on a finite state space [d] := {1, 2, . . . , d} with transition matrix P ."

> "tmix := min t ∈ N : sup max |Prq (Xt ∈ A) − π(A)| ≤ 1/4 ."

> "and the supremum is over all possible initial distributions q."

> "(trelax − 1) ln 2 ≤ tmix ≤ trelax ln"

> "where trelax := 1/γ⋆ is the relaxation time."

> "be a d × d row-stochastic matrix for an ergodic (i.e., irreducible and aperiodic) Markov chain."

> "We also assume that P is reversible (with respect to π):"

> "Let λ⋆ := max{λ2 , |λd |}, and define the (absolute) spectral gap to be γ⋆ := 1 − λ⋆ , which is strictly positive on account of ergodicity."

> "Consider any estimator γ̂⋆ that takes as input a random sample path of length n ≤ 1/(4π̄) from a Markov chain starting from any desired initial state distribution."

> "Pr [|γ̂⋆ − γ⋆ | ≥ 1/8] ≥ 3/8."

> "There is an ergodic and reversible Markov chain distribution with spectral gap γ⋆ ∈ [γ̄, 2γ̄] and minimum stationary probability π⋆ ≥ 1/(2d) such that"

> "Pr [|γ̂⋆ − γ⋆ | ≥ γ̄/2] ≥ 1/4."

> "n < cd log(d)/γ̄ from a d-state reversible Markov chain starting from any desired initial state distribution."

> "The lower bounds indicate that, unless further restrictions are placed on the chain, no procedure can achieve this accuracy level before seeing each state at least Ω(trelax ) times on the average."

> "In Section 3.2, we give a point-estimator for γ⋆ , and prove in Theorem 3 that it achieves multiplicative accuracy from a single sample path of length Õ(1/(π⋆ γ⋆3 ))."

> "However, the valid confidence intervals suggested by Theorem 3 depend on the unknown quantities π⋆ and γ⋆ ."

> "This is because the deviation terms themselves depend inversely both on γ⋆ and π⋆ , and hence can never rule out 0 (or an arbitrarily small positive value) as a possibility for γ⋆ or π⋆ ."

> "way to extend to non-reversible chains, as we would no longer rely on the symmetry of M or L."

> "this approach will give a confidence interval for γ⋆ whose ... width shrinks at a rate of O(n−1/(2d) )—an exponential slow-down compared to the rate from Theorem 3."

> "Suppose Algorithm 1 is given as input a sample path of length n from an ergodic and reversible Markov chain and confidence parameter δ ∈ (0, 1)."

> "Then, on an event of probability at least 1 − δ,"

> "γ⋆ ∈ [γ̂⋆ − ŵ, γ̂⋆ + ŵ]."

> "The first part of Theorem 4 provides valid empirical confidence intervals for each πi and for γ⋆ , which are simultaneously valid at confidence level δ."

> "We show in Appendix C.5 that κ ≤ d/γ⋆"

> "γ⋆ ≥ [γ̂⋆ − ŵ]+ ;"

> "The interval is a valid 1 − 2δ probability confidence interval for γ⋆ , and for sufficiently large n, the width shrinks at the rate given in Eq. (5)."

> "Thus, with a standard implementation of matrix inversion, the algorithm’s time complexity is O(n + d3 ), while its space complexity is O(d2 )."

> "Perhaps more important, however, is to extend our results to large state space Markov chains: In most practical applications the state space is continuous or is exponentially large in some natural parameters."

> "As follows from our lower bounds, without further assumptions, the problem of fully data dependent estimation of the mixing time is intractable for information theoretical reasons."

## Methods and evidence
- Data / setting: one trajectory (X₁, …, X_n) of a finite, ergodic, reversible chain, started from an arbitrary (non-stationary) distribution. Statistics: visit counts N_i, transition counts N_ij, the doublet matrix M̂.
- Baselines: asymptotic MCMC diagnostics (Garren–Smith, Flegal–Jones, Atchadé, Gyori–Paulin), which give point estimates or asymptotic intervals only. Testing with a reset oracle (Batu et al.). Complexity barriers for circuit-described chains (Bhatnagar–Bogdanov–Mossel).
- Evaluation: theorems only.
  - Lower bounds by two-point and (d+1)-point indistinguishability (coupon collector, Paley–Zygmund).
  - Upper bounds via Paulin's Bernstein inequality for Markov chains, matrix Bernstein plus Bernstein blocking, and Weyl's inequality on the symmetrised L̂.
  - Empirical bounds via martingale tails (Freedman), group-inverse perturbation (Cho–Meyer) and eigenvalue perturbation (Stewart–Sun).
  - No experiments in the archived version.
- Artifacts: none (Algorithm 1 is specified completely in the text).

## Limitations and caveats
- Hypotheses, all essential: a **finite** state space, an **irreducible and aperiodic** chain with π⋆ > 0, and **reversibility**. Reversibility is what allows Weyl's inequality; without it the rate collapses to n^{−1/(2d)}.
- The output is a **statistical** confidence interval: γ⋆ lies in [γ̂⋆ − ŵ, γ̂⋆ + ŵ] on an event of probability ≥ 1 − δ over the random trajectory. It is two-sided. Its lower end [γ̂⋆ − ŵ]₊ is a lower *confidence* bound on the gap, not a certificate: on a given dataset one cannot tell whether the good event occurred.
- The sample size needed exceeds the size of P. Theorem 2 needs Ω(d log d/γ⋆) steps, and P has d² entries. When P is known, exact computation is cheaper than estimation; the method is meant for unknown P.
- Version mismatch: the archived text is the 2015 three-author arXiv v3. The six-author AAP 2019 version improves the rates (abstract: 1/(γ⋆π⋆) and d/γ⋆). Those improvements are not verified here. The abstract in refs.jsonl therefore says more than the archived theorems; this is a version difference, not over-claiming, so `claims_exceed_evidence` is false and `version_mismatch` is true.
- The archived version does not treat non-reversible chains, beyond the Ostrowski–Elsner remark, or the pseudo-spectral gap.

## Relevance to the questions
- **(i) Notion.**
  - The absolute spectral gap γ⋆ = 1 − max{λ₂, |λ_d|} of a reversible chain, i.e. 1 − ‖P|L²₀(π)‖ = 1 − r(P|L²₀(π)).
  - Its link to the TV mixing time: (t_relax − 1) ln 2 ≤ t_mix ≤ t_relax ln(4/π⋆).
  - Non-reversible chains are explicitly out of scope.
- **(ii) Constants.** Lower-bound constructions only (two-state chain with γ⋆ ≥ 1/2; d-state chains with γ⋆ ∈ [γ̄, 2γ̄]). No gap of any specific chain is computed.
- **(iii) Computation, and the side of the bound.**
  - A Monte-Carlo **estimate** with a two-sided confidence interval at level 1 − δ (or 1 − 2δ, Theorem 5). The lower endpoint is a probabilistic lower bound on the gap, valid with probability ≥ 1 − δ. The point estimate has no side.
  - Neither is a certificate a proof checker could verify: the guarantee is about the law of the trajectory, not about the data in hand.
  - Applicability to EGF (reader's derivation, graded [P]):
    - **State space.** T^d, S² and ℝ² are uncountable. The estimator counts visits N_i and transitions N_ij. EGF's kernel is atomic, P(x, ·) = Σαᵢ δ_{Φᵢ(x)}, so a trajectory from x stays in the countable orbit of x under the semigroup generated by the Φᵢ. For a free action and generic x, no state is ever revisited (N_i ≤ 1), and the estimator is undefined in substance.
    - **Ergodicity in the chain sense fails.** Pⁿ(x, ·) is finitely supported while λ is non-atomic, so ‖Pⁿ(x, ·) − λ‖_TV = 1 for every n. The paper's t_mix (a sup over initial distributions, Dirac included) is **infinite** even when r(P|L²₀(λ)) < 1. The bound t_mix ≤ t_relax ln(4/π⋆) degenerates because π⋆ = 0. The L² gap of EGF's P governs convergence only for initial laws with an L² density, consistent with [[kontoyiannis2011geometric]] Prop. 1.5, where the TV bound carries ‖μ − π‖₂.
    - **Reversibility fails** for EGF's non-symmetric families. P is self-adjoint on L²(λ) only when each Φᵢ⁻¹ occurs with the same weight; {S, T} and trainable translations do not qualify. The non-reversible route gives n^{−1/(2d)}.
    - **Finite discretisations.** A Fourier or Wigner-D truncation is not a stochastic matrix: complex phases, and frequencies leave the box. There is no chain to sample, and the block is known exactly, so its spectrum is computed, not estimated. An Ulam (partition) matrix or the chain on a discrete torus (ℤ/N)^d is a genuine finite chain, but also known exactly. Estimation would cost Ω(N^d log N^d/γ) samples, more than an exact eigen-solve. Its gap bounds the L² gap of P in neither direction without a separate comparison theorem: a discrete torus is a Γ-invariant null set of T^d.
    - **Conclusion.** This paper offers EGF nothing beyond the confirmation that statistical estimation is not certification. The only Monte-Carlo quantity that makes sense for EGF is an unbiased estimate of matrix coefficients ⟨Pⁿf, g⟩ = E_{x∼λ, word}[f(x)g(Φ_w x)] for chosen test functions. It gives statistical *lower* estimates of ‖Pⁿ|L²₀‖, i.e. the "upper bound on the gap" side, like any test function, and never a certified lower bound on the gap.
- **(iv) Lean.**
  - Nothing to carry for the estimator.
  - The mixing/relaxation inequality (t_relax − 1) ln 2 ≤ t_mix ≤ t_relax ln(4/π⋆) (Levin–Peres–Wilmer 12.3–12.4) is provable from Mathlib for finite reversible chains: spectral theorem for symmetric matrices (`Matrix.IsHermitian.eigenvalues`), TV ≤ ½·L¹. It would be a sanity lemma for a finite-model test suite, not for EGF's continuous families, where t_mix = ∞.
  - Weyl's inequality |λ̂ᵢ − λᵢ| ≤ ‖Â − A‖ for symmetric matrices is the one transferable ingredient. It is how a *certified* enclosure of a finite symmetric block's eigenvalues follows from an exact or interval enclosure of the block's entries. Mathlib has min-max only partially; round 1 listed it as absent.

## Contradictions and tensions
- [[chatterjee2025spectral]]: terminology tension, no mathematical conflict. Hsu et al.'s "spectral gap" is the absolute gap 1 − max{λ₂, |λ_d|} (two-sided). Chatterjee's is the singular-value gap of I − P, which for reversible chains is the one-sided 1 − λ₂. Chatterjee covers non-reversible chains, which Hsu et al. exclude. This confirms the round-1 finding that "spectral gap" names different quantities in different papers. Chatterjee's citation of Wolfer–Kontorovich 2019 is the follow-up of this line.
- [[kontoyiannis2011geometric]]: consistent. KM's equivalences need ψ-irreducibility and aperiodicity. Hsu et al. need irreducibility and aperiodicity on a finite space. Both frameworks exclude EGF's deterministic-map chains, which are not λ-irreducible because Pⁿ(x, ·) is atomic. This confirms round 1's conclusion that Markov-chain mixing theory (TV, Harris) does not apply to EGF directly.
- [[roberts1997geometric]]: consistent. For reversible P, norm = radius, and γ⋆ is both.
- [[gamburd1999spectra]] (uncertified floating-point eigenvalues) and [[martindorel2016reflexive]] (certified PSD checks): consistent with the round-1 Q3 picture. A statistical estimate, like a floating-point eigenvalue, sits on no certified side. Certification needs an exact or interval-arithmetic argument about a known operator.
- [[bekka2016spectral]]: the survey's Cheeger inequality (h²/8 ≤ λ₁ ≤ 2h) and Hsu et al.'s relaxation bounds address the same reversible finite or countable chains. One is a deterministic bound from a combinatorial quantity, the other a statistical estimate. No conflict.

## Open questions
- Does the AAP 2019 version (six authors) treat non-reversible chains, or the pseudo-spectral gap? Its abstract says neither. Wolfer–Kontorovich (2019, PMLR 99) is cited by [[chatterjee2025spectral]] for exactly that.
- Is there any trajectory-based estimator for the L² gap of a **deterministic-map** Markov operator (Koopman setting)? The data-driven Koopman literature (EDMD, Ulam with sampling) estimates spectra from samples x ∼ λ rather than from one trajectory. Does any of it come with a side of the bound?
- For EGF's finite test models (discrete tori with affine maps mod N), is there a comparison theorem relating the finite gap to the L²₀(T^d) gap as N → ∞, in the direction needed for certification?

## Leads for next round
- term: absolute spectral gap; relaxation time; pseudo-spectral gap (Paulin); fully empirical confidence interval; group inverse / Drazin inverse of I − P; Ostrowski–Elsner theorem; Weyl's inequality; matrix Bernstein with blocking. Not cited in the paper but the natural Q3 continuation for deterministic maps: "Ulam's method" transfer-operator spectra; "extended dynamic mode decomposition" (EDMD) Koopman spectral estimation; "rigorous computation of Koopman / transfer operator spectra" with error bounds (Colbrook–Townsend "ResDMD")
- cited: [25] Levin–Peres–Wilmer, *Markov Chains and Mixing Times*, Thms 12.3–12.4 (relaxation vs mixing); [37] Paulin, EJP 20 (2015) (Bernstein inequality and pseudo-spectral gap for non-reversible chains); [15] Garren–Smith, Bernoulli 6 (2000) (estimating the second eigenvalue); [17] Gyori–Paulin, arXiv:1212.2016 (non-asymptotic MCMC intervals); [8] Bhatnagar–Bogdanov–Mossel, RANDOM 2011 (hardness of estimating MCMC convergence time); [41] Stewart–Sun, *Matrix perturbation theory*; [44] Tropp, matrix concentration; [31] Meyer, SIAM Rev. 17 (1975) (group inverse); the AAP 2019 version itself (doi:10.1214/18-aap1457); Wolfer–Kontorovich 2019 (PMLR 99), via [[chatterjee2025spectral]]
- author: G. Wolfer; A. Kontorovich; D. Paulin; D. Hsu
