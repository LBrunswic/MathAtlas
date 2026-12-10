# dyer2006markov — Markov chain comparison

Martin Dyer, Leslie Ann Goldberg, Mark Jerrum, Russell Martin
Probability Surveys 2006 · doi:10.1214/154957806000000041 · arXiv:math/0410331 · `pdf/dyer2006markov.pdf` — the archived text is arXiv v2 (3 May 2006) and carries the journal pagination (Vol. 3, pp. 89–111).

**Tier: T2** — peer-reviewed survey (Probability Surveys) with complete proofs. Its comparison theorems restate Diaconis–Saloff-Coste 1993 and Fill 1991, which are standard tools, but its own additions (Thms 5, 18, 22–26, Obs. 12, 21) rest on its own proofs. It covers finite state spaces only, and it does **not** write the constant for chains with different stationary laws.
**Relevance: 3** — Q6: the Dirichlet-form comparison (Thm 1) is stated for chains with different stationary distributions and does not need reversibility. Mihail's identity (proof of Thm 23) is F4's second identity, verbatim. The non-reversible section shows exactly what a one-sided gap buys (continuous-time decay) and what it does not (discrete-time convergence).
**Read:** full text (23 pp.; proofs of Thms 5, 17, 18 and Lemma 27 skimmed).

## Summary
An expository catalogue of the Diaconis–Saloff-Coste (DSC) comparison method on a finite state space. Take two ergodic chains M (P, π) and M′ (P′, π′) on the same set. An (M, M′)-flow routes π′(x)P′(x, y) units of flow from x to y along M-paths, and its congestion A(f) bounds the ratio of Dirichlet forms: E_{M′} ≤ A(f)E_M (Thm 1). For odd flows the same holds for the "sum" forms F (Thm 2). The authors note that DSC's proofs never use reversibility. For reversible chains with a common stationary law, this gives a mixing-time comparison (Thm 8). Odd flows are needed there (Ex. 11, Obs. 12). Section 4 treats non-reversible chains. The Poincaré constant λ₁ is the gap of the additive reversibilization (proof of Thm 19). λ₁ controls continuous-time mixing (Thm 22) but not discrete-time mixing (the directed 3-cycle). Discrete time needs λ₁ of the multiplicative reversibilization R(M)M, through Mihail's identity var(Pϕ) = var ϕ − E_{R(M)M}(ϕ, ϕ) (Thm 23, after Fill). The resulting non-reversible comparison (Thm 24) loses a square, and Observation 21 shows the loss is necessary.

## Key points
- [V] Setting: the state space is always discrete and finite, and chains are ergodic (connected and aperiodic). E_M(ϕ, ϕ) = ½Σ π(x)P(x, y)(ϕ(x) − ϕ(y))². λ₁(M) = inf E_M/var_π over non-constant ϕ. λ_{N−1}(M) = inf F_M/var_π, with F_M using (ϕ(x) + ϕ(y))². Both definitions "make sense even for non-reversible Markov chains" (§2.1).
- [V] §2 allows **different stationary laws**: M has (P, π) and M′ has (P′, π′) on the same state space. A flow routes π′(x)P′(x, y) units, and the congestion of an M-edge (z, w) is A_{z,w}(f) = (1/π(z)P(z, w))Σ_γ r((z, w), γ)|γ| f(γ), with A(f) its maximum (§2.1).
- [V] Theorem 1 (= DSC 1993, Theorem 2.3): for every (M, M′)-flow, E_{M′}(ϕ, ϕ) ≤ A(f)E_M(ϕ, ϕ). Theorem 2 (DSC Theorem 2.2, extended to flows): F_{M′} ≤ A(f)F_M for odd flows. DSC state both for reversible chains, "but the proof does not use this fact" (§2.2).
- [S] DSC 1993 [5] Theorems 2.2–2.3 and their reversible hypothesis are known here only through this survey (§2.2). diaconis1993comparison is not readable in the KB.
- [V] **The F5 constant is not in this paper.** The remark after Theorem 8 says the proof "goes through if M and M′ have different stationary distributions", but "an extra factor arises to account for the difference between var_π ϕ and var_π′ ϕ". The factor is never written: there is no a, A or max π/π′ anywhere in the text (§3.4).
- [P] Reader's derivation of F5 from Theorem 1 (not in the paper). Take M = P_α (stationary λ̂ = ρλ) and M′ = P_w (stationary λ), with length-1 paths x → Φᵢx. Then A(f) = sup_{x,i} λ(x)wᵢ/(λ̂(x)αᵢ(x)) = 1/inf(ραᵢ/wᵢ) ≤ 1/(c·m), and var_λ̂ ϕ ≤ ∫(ϕ − E_λϕ)² dλ̂ ≤ M·var_λ ϕ. Hence λ₁(P_α) ≥ (inf ραᵢ/wᵢ)/(sup ρ)·λ₁(P_w) ≥ (c·m/M)·λ₁(P_w). The sharp constant is inf_{x,i} ρ(x)αᵢ(x)/wᵢ over sup ρ, which can beat c·m/M (see [[biskup2011recent]]).
- [P] Facts 3–4: for reversible M, 1 − β₁ = λ₁(M) and 1 + β_{N−1} = λ_{N−1}(M) (§3.1). Theorem 7 (Diaconis–Stroock, Sinclair) gives τ_x(M, ε) ≤ (1 − β_max)⁻¹ ln(1/(επ(x))). Theorem 5 is a matching lower bound (§3.2–3.3).
- [P] Theorem 8 (reversible, same stationary law, odd flow): τ_x(M, ε) ≤ A(f)[τ(M′, δ)/ln(1/2δ) + 1] ln(1/(επ(x))), for 0 < δ < ½ (§3.4). Example 11 / Observation 12: without odd flows no such bound holds. A two-state nearly periodic chain has A(f) ≤ 3 against the uniform chain, yet mixes in time ≥ ⌊1/(2δ)⌋ (§3.4).
- [V] Observation 13 (holding c = min_x P(x, x) > 0) is proved by writing P = cI + (1 − c)P̂ with P̂ stochastic, so β_{N−1} ≥ −1 + 2c. This is the decomposition of F1 with w = δ_identity (§3.4).
- [V] Observation 14: the lazy chain ½(I + P) has λ₁ halved. In Example 11, M mixes arbitrarily slowly while its lazy version mixes in at most 17 steps. Laziness hides M's own behaviour (§3.4).
- [V] Theorem 19 (Cheeger, any ergodic chain): λ₁(M) ≥ Φ(M)²/8. The proof uses the additive reversibilization P̂(x, y) = ½(P(x, y) + π(y)P(y, x)/π(x)), whose Dirichlet form **equals** E_M. So λ₁(M) is the one-sided gap of (P + P*)/2 (§4.2).
- [V] Corollary 20: λ₁(M) ≥ (½ − 1/2e)²/(8τ(M, 1/2e)²) (constant [P], the display is garbled). Observation 21: the square cannot be removed. The Diaconis–Holmes–Neal chain on 2n states (i → i+1 with probability 1 − 1/n, i → −i with probability 1/n) has τ = O(n) and λ₁ = O(1/n²) (§4.2).
- [V] Theorem 22 (continuized chain P̃ᵗ = exp(t(P − I))): d/dt var_π(P̃ᵗϕ) = −2E_M(P̃ᵗϕ, P̃ᵗϕ) ≤ −2λ₁(M)var_π(P̃ᵗϕ), so var_π(P̃ᵗϕ) ≤ var_π(ϕ)e^{−2λ₁t}. Hence τ_x(M̃, ε) ≤ (2λ₁)⁻¹ ln(1/(ε²π(x))). This needs no reversibility; the mixing-time formula is [P], since the display is garbled (§4.3).
- [V] Remark after Theorem 22: for non-reversible M a discrete-time version can fail, even as a function of both 1/λ₁ and 1/λ_{N−1}. The deterministic directed 3-cycle has λ₁ and λ_{N−1} bounded away from 0 but is not ergodic (§4.3).
- [V] Theorem 23 (after Fill 1991, Thm 2.1). R(P)(x, y) = π(y)P(y, x)/π(x) is the time reversal and R(M)M is "one step of R(M) followed by one step of M". Mihail's identity (Fill Prop. 2.3) reads E_{R(M)M}(ϕ, ϕ) = ½Σ π(y)P(y, x)P(y, z)(ϕ(x) − ϕ(z))² = var_π ϕ − var_π(Pϕ). Hence var_π(Pᵗϕ) ≤ (1 − λ₁(R(M)M))ᵗ var_π ϕ ≤ exp(−tλ₁(R(M)M)) var_π ϕ (§4.3).
- [S] Fill 1991 [10] Thm 2.1 / Prop. 2.3 and Mihail 1989 [15] are attributed by the survey; fill1991eigenvalue is not readable in the KB.
- [V] Theorems 24–26 (non-reversible M, common stationary law): a comparison of mixing times with the **square** of τ(M′, 1/2e). The squared form appears for an (M, M′)-flow (Thm 24) and for an (R(M)M, M′)-flow (Thm 25). It is replaced by a linear one when M′ is reversible (Thm 26). Exact constants are [P], since the displays are garbled (§4.4).
- [V] Lemma 27: a flow with small state congestion B(f) yields one with edge congestion A(f′) ≤ 8κ(f)B(f) (§5).

## Verified quotes
> "While the inequalities of Diaconis and Saloff-Coste are stated for reversible Markov chains, their proof does not use reversibility."

> "The Dirichlet forms correspond more closely to mixing times in the time-reversible case, but there is still some correspondence even without reversibility, as has been observed by Mihail [15] and Fill [10]."

> "The main result (Theorem 24) is rather weaker than the corresponding theorem for reversible chains (Theorem 8)"

> "In this paper, the state space Ω will always be discrete and finite."

> "where the infimum is over all non-constant functions ϕ from Ω to R and the Dirichlet form is given by EM (ϕ, ϕ) = 1 X π(x)P (x, y)(ϕ(x) − ϕ(y))2"

> "Although this explains the notation, the definitions of λ1 and λN −1 make sense even for non-reversible Markov chains."

> "Suppose that M is an ergodic Markov chain on state space Ω with transition matrix P and stationary distribution π, and that M′ is another ergodic Markov chain on the same state space with transition matrix P ′ and stationary distribution π ′ ."

> "An (M, M′ )-flow is a function f from P to the interval [0, 1] such that for every (x, y) ∈ E ∗ (M′ ),"

> "If f is an (M, M′ )-flow then for every ϕ : Ω → R, EM′ (ϕ, ϕ) ≤ A(f )EM (ϕ, ϕ)."

> "Remark. The statement of Theorem 2.3 in [5] requires M and M′ to be reversible, but the proof does not use this fact."

> "If f is an odd (M, M′ )-flow then for every ϕ : Ω → R, FM′ (ϕ, ϕ) ≤ A(f )FM (ϕ, ϕ)."

> "Remark. The proof of Theorem 8 goes through if M and M′ have different stationary distributions as long as they have the same state space. However, an extra factor arises to account for the difference between varπ ϕ and varπ′ ϕ in the application of Theorems 1 and 2."

> "Let c = minx P (x, x), and assume c > 0."

> "Proof. Write P = cI + (1 − c)Pb . Since the matrix Pb is stochastic, its eigenvalues"

> "Proof. We will reduce to the reversible case, in which Cheeger’s inequality is well-known."

> "π(x)P (x, y)(ϕ(x) − ϕ(y))2 + π(y)P (y, x)(ϕ(x) − ϕ(y))2 4 x,y 4 x,y = EM (ϕ, ϕ)."

> "minimisations of EM b (ϕ, ϕ) and EM (ϕ, ϕ) over ϕ"

> "we can make M mix arbitrarily slowly, while MZZ mixes in at most 17 steps."

> "Corollary 20 seems quite weak compared to Corollary 6 because of the squaring of the mixing time in the denominator. It turns out that our bound cannot be improved for the general (non-reversible) case."

> "If j ≡ i + 1 (mod 2n) then P (i, j) = 1 − 1/n. Also, if j ≡ −i (mod 2n) then P (i, j) = 1/n."

> "We show that λ1 (M) ∈ O(1/n2 )"

> "Theorem 22. Suppose that M is an ergodic Markov chain with stationary distribution π. Then"

> "≤ −2λ1 (M) varπ [Pet ϕ]."

> "Plugging in t = 0 we get w ≤ (varπ ϕ) exp(−2λ1 (M)t)."

> "Remark. If M is not reversible, it may not always be possible to get a discretetime version of Theorem 22. In fact, we cannot always upper-bound τx (M, ε) even as a function of both 1/λ1 (M) and 1/λN −1 (M)."

> "Let M be the Markov chain which deterministically follows a directed cycle of length 3. Both λ1 (M) and λN −1 (M) are bounded above 0."

> "But M is not ergodic (so certainly we cannot upperbound its mixing time!)."

> "Consider the chain R(M)M which does one step of R(M) followed by one step of M during each transition."

> "This is based on Theorem 2.1 of Fill [10]."

> "The following equality, due to Mihail [15], is Proposition 2.3 of [10]."

> "π(y)P (y, x)P (y, z)(ϕ(x) − ϕ(z))2"

> "= varπ ϕ − varπ (P ϕ)."

> "varπ (P ϕ) = varπ ϕ − ER(M)M (ϕ, ϕ)"

> "varπ (P t ϕ) ≤ 1 − λ1 (R(M)M) varπ ϕ ≤ exp(−tλ1 (R(M)M)) varπ ϕ."

> "Theorem 24. Suppose that M is an ergodic Markov chain with stationary distribution π and that M′ is another ergodic Markov chain with the same stationary distribution. Suppose that f is an (M, M′ )-flow. Then"

> "Lemma 27. Suppose that f is an (M, M′ )-flow. Then there is an (M, M′ )flow f ′ with A(f ′ ) ≤ 8κ(f )B(f )."

## Methods and evidence
- Data / setting: finite state space Ω, ergodic discrete-time chains (continuized chains in §4), the L²(π) variance and Dirichlet forms. Different stationary laws are allowed in §2 only.
- Baselines: DSC 1993 (comparison inequalities), Randall–Tetali 2000 (combination with mixing times), Sinclair, Aldous, Fill, Mihail, Dyer–Frieze–Jerrum.
- Evaluation: proofs. The examples are counterexamples showing necessity: Example 11 (odd flows), Observation 21 (squared mixing time), the directed 3-cycle (no discrete-time bound from λ₁ and λ_{N−1}).
- Artifacts: none.

## Limitations and caveats
- **Finite state space only.** For EGF the quadratic-form statements (Thms 1, 2, Mihail's identity, the variance contraction in Thm 23, the decay in Thm 22) are algebraic. They transfer to L²(λ̂) for kernels Σᵢ αᵢ(x)δ_{Φᵢx} by integral algebra and measure preservation (reader). The total-variation mixing statements (Thms 5, 7, 8, 24–26, Cor. 20) do not: EGF kernels are atomic, so Pⁿ(x, ·) never approaches a non-atomic λ̂ in total variation.
- **The different-π constant is announced, not given** (remark after Thm 8). This note's F5 derivation is the reader's, not the survey's. The DSC original [5] should be read for the published form.
- The survey assumes ergodicity (hence a unique stationary π) throughout. It says nothing about existence or absolute continuity of invariant measures (Q5).
- Several displays (Thms 22–26, Cor. 20) are garbled in the archived text. Their constants are taken from the proofs, where legible, and graded [P].
- The abstract matches the content ("a catalogue of theorems"; "We focus particularly on the case in which the chains are not reversible"). `claims_exceed_evidence = false`.

## Relevance to the questions
- **(v) Q5 invariant measures.** Nothing. Stationary laws are given and unique by ergodicity on a finite set.
- **(vi) Q6 gaps.**
  - *Comparison inequality.* Theorem 1, E_{M′} ≤ A(f)E_M, holds for chains with different stationary laws and without reversibility `[V]`. The only constant is the congestion A(f). The variance factor that converts it into a gap comparison is not written `[V]` (remark after Thm 8).
  - *EGF instance (reader, `[P]`).* Use length-1 paths x → Φᵢx, so that A(f) = 1/inf_{x,i}(ρ(x)αᵢ(x)/wᵢ). The one-sided gaps compare as λ₁(P_α; λ̂) ≥ (inf ραᵢ/wᵢ)/(sup ρ)·λ₁(P_w; λ) ≥ (c·m/M)·λ₁(P_w; λ).
  - *Squared-norm gap.* Mihail's identity gives 1 − ‖P|L²₀(π)‖² = λ₁(R(M)M) = inf (var ϕ − var Pϕ)/var ϕ `[V]` for the identity, `[P]` for the reformulation. For P_α the R(M)M form is ½∫Σᵢⱼ αᵢαⱼ(f∘Φᵢ − f∘Φⱼ)² dλ̂. It dominates c²·m times the same form for P_w and λ. So 1 − ‖P_α‖² ≥ (c²m/M)(1 − ‖P_w‖²) (reader).
  - *Reversibilizations.* Additive (P + P*)/2 has the same Dirichlet form as P (proof of Thm 19). Multiplicative R(M)M = P*P controls the discrete-time norm (Thm 23).
  - *What a one-sided gap buys for non-reversible chains.* Continuous-time L² decay var(e^{t(P−I)}ϕ) ≤ e^{−2λ₁t} var ϕ (Thm 22). No discrete-time convergence: the directed 3-cycle has λ₁ > 0 and never converges (remark after Thm 22). This is the finite-state shadow of EGF correction C-30.
  - *Perturbation.* Nothing.
- **(vii) Q7 ergodicity / mixing without a gap.** Nothing on regularity of weights. Ergodicity is assumed. Laziness (Obs. 13–14) is the only "positivity" device: holding probability ≥ c gives λ_{N−1} ≥ 2c. In EGF terms, an identity map with weight ≥ c in the family makes P_α ⪰ −(1 − 2c) in quadratic form. Whether the methods survive isometries: the L² identities do (they use no contraction); the TV mixing theorems are irrelevant for atomic kernels.
- **(viii) Q8 / Lean.**
  - *Definitions:* `dirichletForm κ μ f := ½ ∫∫ (f y − f x)² κ x (dy) μ (dx)`, built with `Measure.bind` or `μ ⊗ₘ κ`, on `ProbabilityTheory.Kernel` with `Kernel.Invariant`. For EGF use the finite sum ½∫Σᵢ αᵢ(f∘Φᵢ − f)² dλ̂, since kernels as L² operators are absent from Mathlib (`rounds/mathlib-inventory.md` §2).
  - *Provable from Mathlib:*
    - (1) F4 first identity: ⟨(I − P_α)f, f⟩_λ̂ = ½∫Σᵢαᵢ|f∘Φᵢ − f|² dλ̂ for real f when λ̂ is P_α-invariant. This is integral algebra plus invariance (`MeasureTheory.integral_add`, the invariance hypothesis as ∫P_α g dλ̂ = ∫g dλ̂).
    - (2) Mihail's identity: ‖f‖² − ‖P_αf‖² = ½∫Σᵢⱼαᵢαⱼ(f∘Φᵢ − f∘Φⱼ)² dλ̂ for real f, using Σᵢαᵢ = 1 and invariance applied to f². This is F4 second.
    - (3) Length-1 DSC comparison, by termwise `integral_mono` together with var_λ̂ ≤ M·var_λ (`withDensity` bound). This is F5 in both forms.
    - (4) The continuized decay of Thm 22 on L²₀, via `NormedSpace.exp` and a Grönwall argument (`norm_le_gronwallBound`). It is not needed for C-30 but gives an honest "convergence" statement from the one-sided gap already in lean-egf.
    - (5) The directed 3-cycle on `ZMod 3` as a counterexample, by `decide`/`norm_num`: one-sided gap > 0, no convergence.
  - *Nothing needs to be carried as a cited Prop.* The F5 proof is short and self-contained. The DSC citation is optional provenance.
  - *F status:*
    - F1 partially sourced `[V]`: the special case w = δ_id, P = cI + (1 − c)P̂ (Obs. 13).
    - F2 silent.
    - F3 silent.
    - **F4 confirmed** `[V]` on finite spaces. The Dirichlet form of a non-reversible chain is the quadratic form of (P + P*)/2 (proofs of Thms 19 and 22). Mihail's identity E_{R(M)M} = var ϕ − var(Pϕ) is F4's second identity exactly.
    - **F5: framework confirmed, constant not stated** `[V]` (remark after Thm 8). The c·m/M and c²·m/M forms follow by the reader's derivation above `[P]`.
    - F6 silent.

## Contradictions and tensions
- [[chatterjee2025spectral]]: agrees. Dyer's λ₁(M) is Chatterjee's γ_A (gap of the additive reversibilization). Dyer's Corollary 20 / Observation 21 (λ₁ can be of order 1/τ², sharp) matches Chatterjee's Thm 1.4 ("the τ² is necessary"). Dyer's directed 3-cycle is the n = 3 case of Chatterjee's deterministic rotation, which "never mixes". Both say a one-sided gap is compatible with no discrete-time convergence.
- [[wang2013criteria]]: agrees. Wang's "spectral gap of P" is the gap of (P + P*)/2, which by Dyer's proof of Theorem 19 is the Poincaré constant λ₁ of P itself.
- [[kontoyiannis2011geometric]] and [[roberts1997geometric]]: no conflict, different notions. KM and RR use spectrum- or norm-based gaps tied to geometric ergodicity. Dyer's λ₁ is a numerical-range gap and is shown (3-cycle) not to control discrete-time convergence. That is consistent with KM's example of non-reversible chains where L² notions and geometric ergodicity separate.
- [[conze2013ergodicity]]: that note's reader identity Re⟨Pf, f⟩ = ‖f‖² − ½Σαᵢ‖f∘Φᵢ − f‖² (constant weights) is Dyer's E_M specialised to EGF. Consistent.
- [[choi2017metropolis]] (round 4): Choi uses the same two reversibilizations (P + P*)/2 and PP* (via Fill). Choi's γ((P + P*)/2) is Dyer's λ₁. See that note for Choi's misstatement that the spectral right gap equals it.
- [[biskup2011recent]] (round 4): in the reversible conductance subclass, the length-1 comparison has a better constant than F5's c·m/M (see that note). Consistent with the remark above that the sharp DSC constant is inf ραᵢ/wᵢ over sup ρ.
- [[montenegro2006mathematical]] (round 5) restates Mihail's identity (its Lemma 2.13, "as formulated by Fill") and the multiplicative reversibilization PP* for discrete time, the additive one for continuous time, in agreement with this note; [[levin2008markov]] Lemma 10.5 gives the occupation-measure (conservation) equation that round 5 identifies with EGF's flow matching.

## Open questions
- What is the exact published form of the different-π comparison in DSC 1993 [5] (constants a, A in "Ẽ ≤ A·E and π̃ ≥ a·π")? This survey only announces "an extra factor".
- Does the EGF convergence statement need discrete time at all? Theorem 22 shows that the one-sided gap already proved in lean-egf gives exponential L² decay of the continuized operator e^{t(P_α − I)}. That may be an acceptable corrected form of the paper's claim.
- For P_α, is there a flow longer than one step (through words in Γ) whose congestion beats the length-1 bound inf ραᵢ/wᵢ when α is small on some region?

## Leads for next round
- term: comparison of Dirichlet forms; canonical paths; multicommodity flow; congestion; odd flows; optimal Poincaré constant; Mihail's identity; multiplicative reversibilization R(M)M; continuization; state congestion; Randall–Tetali inequality.
- cited: [5] Diaconis & Saloff-Coste, "Comparison theorems for reversible Markov chains", Ann. Appl. Probab. 3 (1993) 696–730 — the different-π factor (KB key diaconis1993comparison, unread); [6] Diaconis & Saloff-Coste, "Comparison techniques for random walk on finite groups", Ann. Probab. 21 (1993) 2131–2156 — the group-walk version, the closest to EGF's constant-weight P_w; [10] Fill 1991, Ann. Appl. Probab. 1, 62–87 (fill1991eigenvalue, unread); [15] Mihail, PhD thesis, Harvard 1989; [18] Randall & Tetali, J. Math. Phys. 41 (2000) 1598–1615; [19] Sinclair 1992, CPC 1; [4] Diaconis, Holmes & Neal 2000, Ann. Appl. Probab. 10 (the non-reversible lifted chain of Obs. 21); [14] Miclo (hypercontractivity, entropy, R(M)M); [7] Diaconis & Saloff-Coste 1996, PTRF 105 (walks on generating sets of abelian groups; different state spaces).
- author: P. Diaconis; L. Saloff-Coste; J. A. Fill; M. Jerrum; D. Randall; P. Tetali; L. Miclo.
