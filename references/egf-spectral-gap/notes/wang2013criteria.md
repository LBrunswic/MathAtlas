# wang2013criteria — Criteria of spectral gap for Markov operators

Feng-Yu Wang
Journal of Functional Analysis 266 (2014; online 2013) · doi:10.1016/j.jfa.2013.11.016 · arXiv:1305.4460 · `pdf/wang2013criteria.pdf`

**Tier: T2** — peer-reviewed (JFA), with complete short proofs that build on Miclo's published solution of the Simon–Høegh-Krohn conjecture. Not independently reproduced within this KB. The archived text is arXiv v6, which may differ cosmetically from the JFA version.
**Relevance: 2** — Q1: it pins down exactly what a "spectral gap" of a non-symmetric Markov operator means in this literature. That is the gap of the additive symmetrisation (P + P*)/2, which is the same as EGF's one-sided Rayleigh bound. It also gives Cheeger-type and tail-norm criteria. It is not about convergence of Pⁿ, and its criteria are not tailored to composition operators.
**Read:** full text (arXiv v6).

## Summary
Let P be a Markov operator on L²(μ) (positive, P1 = 1) with invariant probability μ, and let P̂ = (P + P*)/2 be its additive symmetrisation. The paper takes "spectral gap" to mean that 1 is isolated in σ(P̂), equivalently the Poincaré inequality μ(f²) ≤ (1 − θ)⁻¹ μ(f(f − Pf)) + μ(f)² for some θ < 1, equivalently σ(P̂|H₀) ⊂ [−1, θ] on mean-zero functions. Theorem 1.1, for ergodic P, says this holds iff the "τ tail norm" ‖P‖_τ := lim_{R→∞} sup_{μ(f²)≤1} μ(f(Pf − R)⁺) is < 1, iff inf_m ‖P^{2m−1}‖_τ < 1, iff inf_m ‖P̂^m‖_tail < 1. This strengthens the hyperboundedness conjecture of Simon and Høegh-Krohn, solved by Miclo. The tool, for symmetric P, is a characterisation of λ_ess(P) < 1 through higher-order Cheeger (isoperimetric) constants κ_n (Theorem 2.1), extending a finite-state higher-order Cheeger inequality (Lee–Oveis Gharan–Trevisan, Miclo) by finite σ-field approximation (Lemma 2.2). The corollaries cover Dirichlet forms (defective Poincaré ⇒ Poincaré) and sub-Markov operators (Corollary 4.2: ‖P‖₂ < 1 iff ‖P‖_tail < 1 when Ker(1 − P*P) = 0).

## Key points
- [V] For non-symmetric P, the Poincaré inequality (1.2) is equivalent to σ(P̂|H₀) ⊂ [−1, θ] with H₀ the mean-zero functions. "Spectral gap of P" in this paper means 1 isolated in σ(P̂) (§1, abstract). Since ⟨Pf, f⟩ = ⟨P̂f, f⟩ for real f, this is exactly lean-egf's one-sided `HasBGSpectralGap` (reviewer's identification).
- [V] Ergodicity (1 a simple eigenvalue of P) is equivalent to L²-convergence of the Cesàro means (1/n)Σ P^k f → μ(f). This is quoted as well known from the ergodic theorem, with no rate (§1).
- [V] Theorem 1.1: for ergodic Markov P, the following are equivalent: (1) Poincaré / P̂ has a gap; (2) ‖P‖_τ < 1; (3) inf_m ‖P^{2m−1}‖_τ < 1; (4) inf_m ‖P̂^m‖_tail < 1 (§1).
- [V] Quantitatively, the direction (1) ⇒ (2) gives ‖P‖_τ ≤ θ, where θ is the Poincaré / one-sided constant (proof of Theorem 1.1, §3). The converse, (3) ⇒ (1), is by contradiction and gives no constant.
- [V] For symmetric P: a gap exists iff P is ergodic and λ_ess(P) < 1. A gap exists iff the Cheeger constant κ₂ > 0 (Lawler–Sokal). λ_ess(P) < 1 iff sup_n κ_n > 0 (Theorem 2.1, §2).
- [V] Lemma 2.2: κ_n ≥ λ_n ≥ c(n)² κ_n², where λ_n is the n-th variational eigenvalue of 1 − P and c(n) a constant depending only on n (§2). The text says c(n) can be taken as a universal c₀ over a power of n, but the exponent is garbled in the extraction ("nc04"), so no value is recorded here.
- [V] Remark 1.1(a): for symmetric P, a gap at the top (one-sided) does not control the bottom of the spectrum. If P has a gap but −1 ∈ σ_ess(P) is not an eigenvalue, then ‖P‖_tail = 1, and the author "would believe" that a gap does not imply ‖P‖_tail < 1 in general (§1). This is the one-sided vs two-sided distinction.
- [V] To pass from P to P̂ in (3) ⇒ (1), the paper expands P̂^{2m−1} into words in P, P* and gets ‖P̂^{2m−1}‖_τ ≤ 2^{1−2m}ε + 1 − 2^{1−2m} < 1 (§3).
- [V] Corollary 4.2: for a sub-Markov contraction P with Ker(1 − P*P) = {0}, ‖P‖₂ < 1 iff ‖P‖_tail < 1. The author believes ‖P‖_τ < 1 is not enough here and says a proof or counterexample "seems hard" (§4).
- [P] The paper never discusses ‖P‖ on H₀, the spectral radius r(P|H₀), or exponential decay of ‖Pⁿf‖ for non-symmetric P. "Spectral gap" is used only for P̂ (whole paper).

## Verified quotes
> "Then P̂ := 21 (P + P ∗ ) has a spectral gap, i.e. 1 is isolated in the spectrum of P̂ , if and only if"

> "Let P̂ = 21 (P + P ∗ ) be the additive symmetrization of P , where P ∗ is the adjoint operator of P on L2 (µ)."

> "When P is non-symmetric, (1.2) is equivalent to σ(P̂ |H0 ) ⊂ [−1, θ], where H0 := {f ∈ L2 (µ) : µ(f ) = 0}. Thus, (1.2) holds for some θ ∈ [−1, 1) if and only if P̂ has a spectral gap."

> "It is well known by the ergodic theorem that 1 is a simple eigenvalue of P if and only if P is ergodic"

> "When P is symmetric, the spectrum σ(P ) of P is contained in [−1, 1]. Then P has a spectral gap if P is ergodic and σ(P ) ⊂ {1} ∪ [−1, θ] for some θ ∈ [−1, 1)"

> "Theorem 1.1. Let P be an ergodic Markov operator on L2 (µ). Then the following statements are equivalent:"

> "(1) The Poincaré inequality (1.2) holds for some constant θ ∈ [−1, 1), i.e. P̂ has a spectral gap."

> "(3) inf m∈N kP 2m−1 kτ < 1."

> "µ f (P f − R)+ ≤ θ < 1."

> "So, if P has a spectral gap but −1 ∈ σess (P ) is not an eigenvalue, then kP ktail = 1. From this we would believe that in general the existence of spectral gap for P does not imply kP ktail < 1."

> "Obviously, P has a spectral gap if and only if it is ergodic and λess (P ) < 1."

> "By the Cheeger inequality we know that P has a spectral gap if and only if κ2 > 0"

> "Lemma 2.2 ([10]). Let c(n) be in (2.1) for n ≥ 1. Then κn ≥ λn ≥ c(n)2 κ2n ."

> "we may take c(n) = nc04 for a universal constant c0 > 0."

> "we obtain kP̂ 2m−1 kτ ≤ 21−2m ε + 1 − 21−2m < 1, since ε < 1."

> "Let P be a sub-Markov operator on L2 (µ); i.e. P is a contraction linear operator on L2 (µ) with P 1 ≤ 1 such that f ≥ 0 implies P f ≥ 0."

> "Correspondingly to Remark 1.1(a) in the ergodic setting, we would believe that in the present situation kP kτ < 1 is not enough to imply kP k2 < 1. But it seems hard to give a proof or a counterexample."

> "the conjecture has been open for more than 40 years until Miclo found a complete proof in his recent paper"

## Methods and evidence
- Data / setting: an abstract probability space and a Markov operator on L²(μ) with μP = μ. The paper covers general symmetric and non-symmetric operators, Dirichlet forms, and sub-Markov operators.
- Baselines: compared with Miclo's hyperboundedness result (ref. [10]), Gong–Wu's tail-norm criterion (ref. [3]) and Wu's uniform-integrability criterion (ref. [21]).
- Evaluation: proofs. Theorem 2.1 extends the finite-state higher-order Cheeger inequality to L²(μ) by conditioning on finite σ-fields and martingale convergence (Lemma 2.2). Theorem 1.1 (3) ⇒ (1) is by contradiction using Theorem 2.1, then the symmetrisation estimate.
- Artifacts: none.

## Limitations and caveats
- The notion of gap is the gap of P̂ (one-sided). For non-self-adjoint P it does not give ‖P‖_{H₀} < 1 or r(P|H₀) < 1, and the paper claims neither. A measure-preserving swap has P̂ with ⟨P̂f, f⟩ ≤ 0 on suitable H₀ while ‖Pⁿf‖ = ‖f‖ (the reader brief's example), and nothing here excludes that.
- The τ- and tail-norm criteria are about the large-value (essential-spectrum) behaviour of P. For composition operators f ↦ Σ α_i f∘Φ_i of measure-preserving maps they are not obviously computable. Reviewer's remark, not in the paper: for a single measure-preserving map, normalised indicators of small sets give ‖P‖_tail = 1. These criteria are aimed at kernel or diffusion operators.
- The equivalences are qualitative except (1) ⇒ (2) (‖P‖_τ ≤ θ) and the two-sided κ_n–λ_n inequality of Lemma 2.2. The lower bound in Lemma 2.2 needs c(n), which is legible here only as "a universal c₀ over a power of n".
- Abstract vs body: they agree. The abstract states Theorem 1.1's equivalence (1) ⇔ (2) exactly as proved.

## Relevance to the questions
- **(i) Notion.** Wang's "spectral gap of P" is σ(P̂|H₀) ⊂ [−1, θ], θ < 1, which is the Poincaré inequality (1.2). For real f, ⟨P̂f, f⟩ = ⟨Pf, f⟩, so this is exactly EGF's one-sided `HasBGSpectralGap` with c = θ. This paper is the standard functional-analytic name for lean-egf's notion. Proved or cited relations: gap ⇔ ‖P‖_τ < 1 (Theorem 1.1); for symmetric P, gap ⇔ κ₂ > 0 ⇔ (ergodic and λ_ess < 1) (Theorem 2.1); a symmetric P can have a gap while −1 ∈ σ_ess(P) (Remark 1.1(a)), so one-sided ≠ two-sided even in the symmetric case; for sub-Markov P with Ker(1 − P*P) = 0, ‖P‖₂ < 1 ⇔ ‖P‖_tail < 1 (Corollary 4.2). Not in the paper: anything about Pⁿ, r(P), or ‖P‖ on H₀.

  Two facts relevant to Q1 are reviewer derivations, not paper claims (elementary; the Lean proofs need only Mathlib's inner-product API). (a) ‖Pf‖² = ⟨P*Pf, f⟩, and P*P is a symmetric Markov operator. So ‖P|H₀‖ < 1 iff P*P has a gap in Wang's sense, and Wang's criteria apply to P*P. In group language P*P is the averaging operator of μ̌ * μ (or μ * μ̌ with the other convention): a symmetric measure supported on {g⁻¹h : g, h ∈ supp μ}. (b) A one-sided bound Re⟨(I − P)f, f⟩ ≥ (1 − θ)‖f‖² makes I − P invertible on H₀ (Lax–Milgram) with ‖(I − P)⁻¹‖ ≤ 1/(1 − θ). The Cesàro means then converge at rate O(1/n): (1/n)Σ_{k<n} P^k f = (1/n)(I − Pⁿ)(I − P)⁻¹f, with norm ≤ 2‖f‖/(n(1 − θ)). The lazy chain (I + P)/2 has norm ≤ √((1 + θ)/2) < 1 on H₀. These show what the one-sided gap does give for non-symmetric P: quantitative Cesàro convergence and a contracting lazy chain, but not convergence of Pⁿ itself.
- **(ii) Constants.** No family-specific constants. Generic quantitative pieces: ‖P‖_τ ≤ θ (from a Poincaré constant θ); κ_n ≥ λ_n ≥ c(n)²κ_n², with c(n) not legibly recoverable from the extraction; and ‖P̂^{2m−1}‖_τ ≤ 2^{1−2m}ε + 1 − 2^{1−2m}.
- **(iii) Computation.** None in the paper. For estimation, Lemma 2.2's upper half (λ_n ≤ κ_n) means that any explicit test partition (A₁, …, A_n) gives an upper bound on the gap, through the ratio μ(1_A P 1_{A^c})/μ(A). This is the same side as a test-function Rayleigh quotient. The lower half (λ₂ ≥ c κ₂²) needs a lower bound on an infimum over all sets, which is not computable directly. Cheeger therefore offers no certification route for the lower side.
- **(iv) Lean.**
  - Definitions: `additiveSymmetrization P := (P + P†)/2`; Poincaré constant; Cheeger constant κ₂(P) := inf_{A} μ(1_A P 1_{A^c})/μ(A) over 0 < μ(A) ≤ 1/2, or Wang's κ₂ as an inf over disjoint pairs.
  - Provable from Mathlib (InnerProductSpace, ContinuousLinearMap.adjoint, IsSelfAdjoint, plus the elementary facts above): `HasBGSpectralGap μ ↔ spectral gap of P̂` (inner products only); ‖P|H₀‖ < 1 ↔ `HasBGSpectralGap` for μ̌ * μ; one-sided gap ⇒ Cesàro rate 2/(n(1 − θ)), and lazy chain norm ≤ √((1 + θ)/2).
  - Theorem 1.1 and the Cheeger lower bound need spectral theory (essential spectrum, spectral measures) that Mathlib lacks in usable form. Carry them, if needed, as named Props: `Wang13.gap_iff_tau`. Hypotheses: (Ω, μ) a probability space, P Markov on L²(μ), μP = μ, P ergodic. Conclusion: (∃ θ < 1, Poincaré(θ)) ↔ ‖P‖_τ < 1. For EGF they are probably not worth carrying, since the τ-norm is not a practical handle for composition operators.

## Contradictions and tensions
- [[bekka2015spectral]] uses "spectral gap" for the action (no almost-invariant vectors) and states that, for aperiodic μ, it is equivalent to ‖U⁰(μ)‖ < 1 and to r(U⁰(μ)) < 1. Wang's "spectral gap of P" is the one-sided gap of P̂. These are different notions under the same name. For non-symmetric P, Wang's is the weakest of the three. For lean-egf they must be kept as distinct definitions.
- Not a contradiction but a scope tension with [[shalom2000explicit]]: Shalom's Theorem C works with the spectral radius r_sp π(μ) for non-symmetric μ, Wang with P̂. Neither relates the two.
- Terminology clash, a fourth meaning of "spectral gap" (see the clash recorded in [[kontoyiannis2011geometric]] and [[roberts1997geometric]]). There, "L² spectral gap" means r(P|L²₀) < 1 (Kontoyiannis–Meyn, and Conze–Guivarc'h's (SG)), a one-step norm bound (Roberts–Rosenthal), or a singular value of I − P ([[chatterjee2025spectral]]). Wang's is the one-sided gap of (P + P*)/2: the weakest for non-symmetric P, and the only one that coincides with lean-egf's `HasBGSpectralGap`.
- [[varju2013random]] makes the same reduction as derivation (a) above, ‖P|H₀‖² = ‖P*P|H₀‖ with P*P the averaging operator of μ̌ * μ. Consistent.

## Open questions
- For composition operators of measure-preserving maps, does Wang's τ-norm reduce to anything computable (for example via Fourier modes on 𝕋^d)? Probably not, since it sees only large values.
- Is there a quantitative version of (3) ⇒ (1), giving a Poincaré constant from a τ-norm bound? The proof is by contradiction.
- Is there a Cheeger-type lower bound for the gap of non-reversible operators that is computable? Leads, recalled from memory and not cited in this paper, so verify before use: Fill 1991 on non-reversible chains and the multiplicative reversibilisation P*P; a recent preprint by S. Chatterjee on spectral gaps of non-reversible Markov chains.

## Leads for next round
- term: "additive symmetrization", "multiplicative reversibilization P*P" (Fill), "Poincaré inequality non-reversible", "essential spectrum Markov operator", "higher-order Cheeger inequality", "tail norm", "uniformly integrable operator", "hyperbounded operator", "weak Poincaré inequality", "resolvent-uniform-positive-improving"
- cited: [10] L. Miclo, "On hyperboundedness and spectrum of Markov operators" (HAL preprint hal-00777146 as cited; the journal version is not given in the paper) (the finite-state approximation and c(n)); [3] F. Gong, L. Wu, "Spectral gap of positive operators and applications", J. Math. Pures Appl. 85 (2006) (tail norm and the rsp(π) = 1 setting used in the proof); [8] Lawler–Sokal 1988, Cheeger inequality for Markov chains; [9] Lee–Oveis Gharan–Trevisan, higher-order Cheeger; [21] L. Wu, "Uniformly integrable operators and large deviations" (2000); [13] Röckner–Wang, weak Poincaré inequalities and L²-convergence rates
- author: F.-Y. Wang; L. Miclo; L. Wu; F. Gong
- term (not cited here, for Q1; recalled from memory, verify): J. A. Fill, "Eigenvalue bounds on convergence to stationarity for nonreversible Markov chains" (Ann. Appl. Probab. 1991), where ‖P|H₀‖² = λ_max(P*P|H₀) governs the decay of ‖Pⁿf‖
