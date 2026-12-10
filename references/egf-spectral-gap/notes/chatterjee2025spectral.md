# chatterjee2025spectral — Spectral gap of nonreversible Markov chains

Sourav Chatterjee
The Annals of Applied Probability 2025 · doi:10.1214/25-aap2183 · arXiv:2310.10876 · `pdf/chatterjee2025spectral.pdf` — the archived file is **arXiv v3 (4 Jan 2025)**; the journal version was not compared.

**Tier: T2** — peer-reviewed (AAP), complete proofs, author with a strong track record. It is recent, and no other source in this KB yet reproduces or extends it. It covers finite state spaces only.
**Relevance: 3** — Q1: its gap (singular value of I − P) is the notion that the EGF one-sided Rayleigh bound actually controls, and it characterises Cesàro/empirical-average convergence, not convergence of Pⁿ. Q3: exact Fourier computation for normal (abelian) chains, and a Fourier-orbit argument for the affine Chung–Diaconis–Graham chain, a template for affine maps of tori.
**Read:** full text (arXiv v3, 34 pp.; proofs of Thms 2.2–2.6 skimmed)

## Summary
For a finite-state chain with stationary µ > 0, Chatterjee defines the spectral gap γ as the second-smallest singular value of the generator L = I − P in L²(µ); equivalently γ = min ‖Lf‖ over µf = 0, ‖f‖ = 1. The relaxation time is τ = 1/γ. It coincides with 1 − λ₂ for reversible chains. The main theorem (Thm 1.2) characterises τ, for every chain, as the time for empirical averages of the stationary chain to converge in L²: Δn ≤ √(4τ/n), and Δn ≥ 1/132 for n ≤ τ/3. The relaxation time is compared with the additive and multiplicative reversibilizations (Thm 1.3), the mixing time (Thm 1.4; upper bound of order τ², necessarily), the Cheeger constant (Thm 1.5), and a path-argument lower bound (Thm 1.6). For normal P the singular values are |1 − λ_j| (Thm 1.7). Worked examples (walks on ℤ/Nℤ and on tori (ℤ/Nℤ)^d, the Chung–Diaconis–Graham chain, a card shuffle, walks on finite groups) show that τ can be far smaller than the mixing time. The canonical case is the deterministic rotation: it never mixes, yet γ ~ 1/N.

## Key points
- [V] Definition 1.1: on a finite state space with stationary µ, µ(x) > 0, γ := second-smallest singular value of L = I − P in L²(µ), and τ := 1/γ (§1.1). Equivalently γ = min{‖Lf‖ : µf = 0, ‖f‖ = 1}, attained by a real f (§3.1).
- [V] It uses singular values of I − P, not of P (Fill-type analyses). For nonreversible chains the two have no obvious relation (§1.1).
- [V] For reversible chains γ = 1 − λ₂, the *one-sided* gap, which differs from the absolute gap. The classical relaxation time equals τ only after making the chain lazy (§1.1, §1.3).
- [V] Theorem 1.2 (any finite chain, stationary start), with Δn := sup over ‖g − µg‖ = 1 of ‖µ_n g − µg‖_{L²(P)}: Δn ≥ 1/132 for n ≤ τ/3, and max_{n≤k≤2n} Δk ≥ 1/(2nγ + 3) = τ/(2n + 3τ). The upper bound Δn ≤ √(4τ/n) is [P] from a garbled display, though the "4τ" is verified (§1.2, §3.1).
- [V] Lemma 3.1, an **operator Cesàro bound**: Σ_x µ(x)(E_x(µ_n g) − µg)² ≤ 4τ²‖g − µg‖²/n², i.e. ‖(1/n)Σ_{k<n}Pᵏg − µg‖_{L²(µ)} ≤ 2τ‖g − µg‖/n. The proof solves the Poisson equation Lf = g − µg with ‖f‖ ≤ τ‖g − µg‖ and telescopes (§3.1).
- [V] Theorem 1.3, with A = (P+P*)/2 and M = PP*: ½γ_A ≤ γ ≤ √(2γ_A); ½γ_M ≤ γ; and γ ≤ √(2γ_M) if P(x,x) ≥ ½ for all x. The upper bound uses LL* = 2L_A − L_M with L_M ⪰ 0 (§1.4, §3.2).
- [P] Reader's sharpening, not in the paper: for f ⊥ 1, Re⟨(I−P)f, f⟩ = ⟨(I−A)f, f⟩ ≥ γ_A‖f‖², so Cauchy–Schwarz gives **γ ≥ γ_A** (constant 1 rather than ½). This fits the paper's remark that the lower bounds can be improved "perhaps [in] the constants" (§1.4).
- [V] The upper bounds in Thm 1.3 are sharp in order. For the lazy biased walk on ℤ/Nℤ, γ ~ 1/N while γ_A, γ_M ~ 1/N². The deterministic rotation "never mixes but has τ of order N", and its γ_M = 0 (§1.4, §1.5).
- [V] Theorem 1.4: τ ≤ (4/log(2/(1+4ε+2ε²)) + 2)·τ_mix(ε) for ε < 1/5 (formula [P], garbled). With holding P(x,x) ≥ ½: τ_mix(ε) ≤ 1 + 12τ² log(1/(2εµ_min)). The τ² is necessary (§1.5).
- [V] Theorem 1.5: ξ²/16 ≤ γ ≤ 32ξ for the Cheeger constant ξ (§1.6). Theorem 1.6 (path argument): γ ≥ 1/B (§1.7).
- [V] Theorem 1.7: if P*P = PP* (normal), the singular values of L are |1 − λ_j|, so γ = min_{j≥1}|1 − λ_j| (§1.8).
- [V] Theorem 2.1: for the walk on ℤ/Nℤ with jumps a_r taken with probability p_r (circulant, hence normal), τ = max_{1≤j≤N−1}|1 − Σ_r p_r e^{2πija_r/N}|⁻¹ (formula [P], garbled) (§2.1, §3.6). Simple symmetric walk: τ = 1/(1 − cos(2π/N)), of order N². Lazy biased walk: τ = 1/|sin(π/N)|, of order N, while its mixing time is of order N² (§2.1).
- [V] Theorems 2.3–2.6, local walks on (ℤ/Nℤ)^d: τ ≤ C₁N² always; τ ≥ C₁N^{2d/(d+1)} for every choice of p_i; τ = N^{2d/(d+1)+o(1)} for a.e. p; for d = 2 with a quadratic irrational α, C₁N^{4/3} ≤ τ ≤ C₂N^{4/3}. Diophantine approximation of the step probabilities governs the gap (§2.2).
- [V] Theorem 2.7: the Chung–Diaconis–Graham chain X_n = 2X_{n−1} + ε_n mod N (an **affine** random map), N prime, has τ between C₁ log N and C₂ log N. Upper bound: in Fourier, Pⁿ sends a character e_j to a multiple of e_{2ⁿj} (the text's exponent is 2ⁿ⁺¹πijx/N). The product of noise Fourier coefficients along the dual orbit is ≤ (2/3)^{⌊n/(2+log₂N)⌋}, which gives ‖Pⁿf‖ ≤ (2/3)^{⌊n/(2+log₂N)⌋}‖f‖ on mean-zero f (§2.3, §3.12).
- [V] Theorem 2.9: for a finite group G with generating set A, τ(walk on A) ≤ 2·τ(reversible walk on A ∪ A⁻¹). This is Theorem 1.3 applied to the additive reversibilization (§2.5).
- [V] Survey of other nonreversible gap notions: Fill (singular values of P / multiplicative reversibilization); Kontoyiannis–Meyn (spectrum near the circle consisting of isolated finite poles); Paulin's pseudo-spectral gap γ_ps, with γ ≥ ½γ_ps; Chung (directed graphs); Hermon (hitting times) (§1.9).

## Verified quotes
> "arXiv:2310.10876v3 [math.PR] 4 Jan 2025" — p.1

> "Let X0 , X1 , . . . be a time-homogeneous stationary Markov chain on a finite state space S . Let P be the transition matrix of the chain and L = I − P be the generator." — §1.1

> "We define the spectral gap of the chain, γ , to be the second-smallest singular value of L with respect to the above inner product on CS (counting singular values with multiplicities), and call τ := 1/γ the relaxation time of the chain." — §1.1, Def. 1.1

> "Recall that in this case, the spectral gap is defined to be 1 − λ2 , which is the same as our definition of spectral gap." — §1.1

> "Early readers of this paper had trouble understanding the difference between the present notion of spectral gap and the singular value analysis already in use for nonreversible chains." — §1.1

> "The difference is this: the present paper uses the singular values of I − P while earlier analyses use the singular values of P . For nonreversible chains, there is no obvious relation between these." — §1.1

> "Take any f that minimizes kLf k subject to µf = 0 and kf k = 1. Note that f is real-valued, since the entries of L are real. Also, note that γ = kLf k." — §3.1

> "The following theorem, which is the main result of this article, shows that ∆n is small if and only if n ≫ τ ." — §1.2

> "Putting it all together, we get ... 4τ kgk2 kgk2" — §3.1, end of proof of (1.2)

> "Combining the last two displays, we get ∆m ≥ 1/132, proving (1.3)." — §3.1

> "1 ≤ (2nγ + 3) max ∆k . n≤k≤2n This proves (1.4)." — §3.1

> "In particular, given any g : S → R, there is a solution f of the Poisson equation Lf = g − µg." — §3.1

> "Since g − µg is orthogonal to µ, the definition of τ implies that kf k ≤ τ kg − µgk." — §3.1

> "For any n, X 4τ 2 kg − µgk2 µ(x)(Ex (µn g − µg))2 ≤ . n2" — §3.1, Lemma 3.1

> "For nonreversible chains, this characterization of the relaxation time as the time required for decorrelation is no longer true." — §1.3

> "This shows that γ ≥ 21 γA ." — §3.2

> "Taking infimum over f on both sides shows that γ 2 ≤ 2γA ." — §3.2

> "Thus, γM ≥ 12 γ 2 ." — §3.2

> "In the above, it is clear that the lower bounds cannot be improved other than perhaps the constants, because if our Markov chain is reversible, then γA = γ and γM = 1 − (1 − γ)2 ≤ 2γ ." — §1.4

> "It is not hard to show that γ is of order 1/N for this chain, whereas γM and γA are both of order 1/N 2 ." — §1.4

> "The condition that P (x, x) ≥ 1/2 for all x (or at least some holding) is also necessary, as can be seen by considering the chain on Z/N Z that moves to the right at each step, which never mixes but has τ of order N ." — §1.5

> "Moreover, if P (x, x) ≥ 1/2 for all x, then for any ε ∈ (0, 1/2), 1 τmix (ε) ≤ 1 + 12τ 2 log" — §1.5, Thm 1.4

> "Note the important difference with (1.5) that the upper bound on τmix (ε) in the above result is of order τ 2 instead of τ ." — §1.5

> "since P is an L2 (µ)-contraction." — §3.3

> "Let ξ be the Cheeger constant of the chain, defined in (1.6). Then ξ2 ≤ γ ≤ 32ξ. 16" — §1.6, Thm 1.5

> "Then our spectral gap γ satisfies γ ≥ 1/B ." — §1.7, Thm 1.6

> "Suppose that P ∗ P = P P ∗ . Let λ0 , λ1 , . . . be the eigenvalues of P , repeated by multiplicities, and arranged in such a way that (1.9) holds. Then |1 − λ1 | is the second-smallest singular value of L." — §1.8, Thm 1.7

> "According to the definition in [27], the chain has a spectral gap if there exists ε0 > 0 such that S ∩ {z : |z| ≥ 1 − ε0 } is finite, and contains only poles of finite multiplicity." — §1.9

> "Incidentally, it turns out that our spectral gap γ is bounded below by 12 γps ." — §1.9

> "For the above Markov chain, the relaxation time according to our definition is given by the formula" — §2.1, Thm 2.1

> "Note that the transition matrix P is a circulant matrix in this problem. It is easy to check that any circulant matrix is normal with respect to the ordinary inner product." — §3.6

> "This shows that the relaxation time is of order N 2 , which is a well-known result." — §2.1

> "which grows like a multiple of N . It is not hard to show that the mixing time of the biased random walk is of order N 2 ." — §2.1

> "The lower bound is proved by exhibiting a function f with µf = 0 and k(I − P )f k ≤ CN −2 kf k." — §2.2

> "Then τ ≥ C1 N 2d/(d+1) , where C1 is a positive constant depends only on d and the pi ’s. Moreover, for almost every (pi )−d≤i≤d (with respect to Lebesgue measure on the simplex), we have τ = N 2d/(d+1)+o(1) as N → ∞." — §2.2, Thm 2.4

> "relaxation time of this walk (according to our definition) satisfies C1 N 4/3 ≤ τ ≤ C2 N 4/3 ," — §2.2, Thm 2.5

> "There are positive constants C1 and C2 such that for any prime N ≥ 3, the relaxation time of the Chung–Diaconis–Graham chain is bounded between C1 log N and C2 log N ." — §2.3, Thm 2.7

> "The upper bound is proved by showing that for any f with µf = 0 and any n, kP n f k ≤ e−Cn/ log N kf k, and then using this to show that the second-smallest singular value of I − P is at least of order (log N )−1 ." — §2.3

> "≤ (2/3)⌊n/(2+log 2 N )⌋ ." — §3.12, Lemma 3.9

> "The upper bound is proved using a result from [10], which says that the second-largest singular value of the transition matrix is bounded above by 1 − 1/(41N 3 )." — §2.4

> "The relaxation time (according to our definition) of the random walk defined by A is bounded above by twice the relaxation time of the reversible walk defined by A ∪ A−1 ." — §2.5, Thm 2.9

## Methods and evidence
- Data / setting: finite state space, stationary chain, µ(x) > 0, the L²(µ) inner product; worked examples on ℤ/Nℤ, (ℤ/Nℤ)^d, S_N and finite groups.
- Baselines: compared with the classical reversible relaxation time, Fill's singular values of P, Kontoyiannis–Meyn's spectral definition, Paulin's pseudo-spectral gap, and Diaconis–Stroock path bounds.
- Evaluation: proofs. The examples come with matching upper and lower bounds up to unspecified constants C₁, C₂.
- Artifacts: none.

## Limitations and caveats
- **Finite state space only.** EGF operators act on infinite-dimensional L²₀(λ), where "second-smallest singular value" must be read as inf{‖(I − P)f‖ : f ∈ L²₀, ‖f‖ = 1}. Reader's note: Lemma 3.1's Poisson-equation argument extends whenever I − P is invertible on L²₀. For a contraction, a positive lower bound on L²₀ already gives invertibility, because ker(I − P*) = ker(I − P) in Hilbert space, so the range is dense and closed. The paper does not discuss this.
- Δn measures the stationary chain's trajectory averages, not a bound uniform in the starting point. Lemma 3.1 is the operator-level statement that EGF needs.
- **A positive γ does not make Pⁿ converge.** The rotation (always move right) has γ ~ 1/N and never mixes. Large γ certifies only Cesàro / empirical-average convergence, by design.
- Minor internal inconsistency: the proof of Thm 1.4 uses "γ ≤ √(6γ_M)" and (1 − γ²/6), apparently from the first draft, while Thm 1.3 states √(2γ_M). The constant 12 in Thm 1.4 comes from the 6. This is harmless (6 ≥ 2) but makes the stated constant looser than necessary.
- Example constants C₁, C₂ are unspecified: the orders of magnitude are explicit, the constants are not.
- The abstract matches the theorems. "For any Markov chain" means any finite chain with positive stationary µ, started in stationarity. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(i) Notion.** γ = inf_{f∈L²₀, ‖f‖=1}‖(I − P)f‖, the singular-value gap of the generator. Relations proved: reversible case γ = 1 − λ₂ (one-sided); in general ½γ_A ≤ γ ≤ √(2γ_A) (Thm 1.3), where γ_A = 1 − sup_{f⊥1, ‖f‖=1}⟨Af, f⟩ is the gap of the additive reversibilization; normal P gives γ = min|1 − λ| (Thm 1.7). **Bridge to EGF (reader):** for real f, ⟨Af, f⟩ = ⟨Pf, f⟩, so `EGF.HasBGSpectralGap` with constant c says exactly γ_A ≥ 1 − c. Hence the one-sided bound is equivalent, up to a square, to Chatterjee's gap: 1 − c ≤ γ (reader's sharpening; the paper proves (1−c)/2) and γ ≤ √(2(1 − c)). The paper proves the upper bound in finite dimensions via ‖L*f‖. It transfers to L²₀ because, for a Hilbert-space contraction, inf‖(I − P)f‖ = inf‖(I − P*)f‖ on L²₀ (reader). The deterministic rotation shows γ > 0 is compatible with ‖Pⁿf‖ = ‖f‖ for all n. Hierarchy: ‖P|L²₀‖ < 1 ⇒ r(P|L²₀) < 1 ⇒ γ > 0 ⇔ one-sided gap, with each converse failing for non-normal or non-symmetric P. The second arrow holds because r < 1 makes I − P invertible on L²₀ (reader). The singular-value notion yields **Cesàro** convergence at rate O(1/n) (Lemma 3.1), not geometric convergence of Pⁿ.
- **(ii) Constants.** Explicit, but for finite toy chains only: simple symmetric walk τ = 1/(1 − cos(2π/N)); lazy biased walk τ = 1/|sin(π/N)|; card shuffle with second singular value ≤ 1 − 1/(41N³) (cited from [10]); CDG decay (2/3)^{⌊n/(2+log₂N)⌋}; Cheeger constants 1/16 and 32; 1/132; 4τ. None applies directly to EGF families.
- **(iii) Computation.**
  - (a) Exact Fourier diagonalisation for normal (abelian-group) chains, Thm 2.1. EGF translation-only families on T^d are normal: P e_k = µ̂(k)e_k with µ̂(k) = Σα_i e^{2πi⟨k,b_i⟩}. Reader's observation: inf_{k≠0}|1 − µ̂(k)| = 0 by Dirichlet's simultaneous approximation, so such families have no gap in any of the senses here. Thm 2.4's N^{2d/(d+1)} Diophantine lower bound is the finite shadow of this amenability obstruction.
  - (b) The CDG proof (§3.12) is a template for affine maps on tori. Characters are pushed along dual-map orbits and the Fourier coefficients of the translation noise multiply along each orbit. For EGF: P e_k = Σα_i e^{2πi⟨k,b_i⟩} e_{A_iᵀk}, a twisted convolution on ℤ^d \ {0}.
  - (c) Path argument (Thm 1.6): gives a certified **lower** bound on γ.
  - (d) A test function f with small ‖(I − P)f‖/‖f‖ gives a certified **upper** bound on γ, i.e. a lower bound on τ (used in Thms 2.3–2.7).
  - No interval arithmetic, SDP or Monte Carlo. Wolfer–Kontorovich [37] (estimating mixing times from a trajectory) is the Monte-Carlo lead.
- **(iv) Lean.**
  - *Definition:* `singularGap P := ⨅ f ∈ L²₀, ‖f‖ = 1, ‖(1 - P) f‖`.
  - *Provable from Mathlib:* (1) `HasBGSpectralGap c → singularGap ≥ 1 - c`, by Cauchy–Schwarz (`real_inner_le_norm`). (2) I − P is coercive on real L²₀, hence invertible with ‖(I − P)⁻¹‖ ≤ 1/(1 − c), via Lax–Milgram `IsCoercive.continuousLinearEquivOfBilin` (`Mathlib/Analysis/InnerProductSpace/LaxMilgram.lean`). (3) On L²₀, (1/n)Σ_{k<n}Pᵏ = (1/n)(I − Pⁿ)(I − P)⁻¹, so ‖(1/n)Σ_{k<n}Pᵏ|L²₀‖ ≤ 2/(n(1 − c)). This is a **corrected, EGF-ready conclusion for C-30**: the one-sided bound already proved in lean-egf yields O(1/n) Cesàro convergence with an explicit constant. (4) Laziness (reader, related to the paper's holding condition P(x,x) ≥ ½): if the identity map has weight w > 0 in the family, ‖Pf‖² ≤ (1 − 2w(1 − c))‖f‖² on L²₀, so ‖P|L²₀‖ < 1 explicitly. This is elementary inner-product algebra.
  - *Normal case (Thm 1.7):* for translation families it needs Fourier diagonalisation on T^d, which Mathlib supports (`mFourierBasis : HilbertBasis (d → ℤ) ℂ L²(UnitAddTorus d)` in `Mathlib/Analysis/Fourier/AddCircleMulti.lean`).
  - *Nothing here needs to be carried as a cited Prop* for the EGF use; the finite-state theorems (1.2, 1.4, 1.5) are not needed.

## Contradictions and tensions
- **"Spectral gap" means different things.** Here it is the singular value of I − P. In [[kontoyiannis2011geometric]] it is spectrum-based (≡ r(P|L²₀) < 1). In [[roberts1997geometric]] Thm 2(ii) it is a one-step norm. In [[conze2013ergodicity]], (SG) is the spectral radius. For reversible chains Chatterjee's γ is the one-sided 1 − λ₂, whereas RR's and KM's are the absolute gap 1 − max(λ₂, |λ_min|). Not a factual contradiction, but a synthesis must keep them apart: the EGF one-sided bound matches Chatterjee's notion, not KM's, RR's or CG's.
- [[wang2013criteria]]: Wang's "spectral gap of P" (the gap of (P + P*)/2) is Chatterjee's γ_A, i.e. EGF's one-sided constant. That note's reviewer independently derives the same Cesàro rate 2/(n(1 − θ)) and lazy-chain bound √((1+θ)/2) as Lean (3)–(4) here. Consistent; the two notes agree on what the one-sided bound buys.
- [[bekka2015spectral]]: the reviewer's EGF family {S, T} on T² has ‖P|L²₀‖ = 1 while r(P|L²₀) < 1. This is an infinite-dimensional instance of the hierarchy above: one-sided gap ⇒ γ > 0 ⇐ r < 1, with the norm failing. Consistent.
- With [[conze2013ergodicity]]: CG's Cor. 3.12 says that for group actions the gap between "γ > 0" (≡ no almost-invariant vectors) and r < 1 is exactly an aperiodicity condition. Chatterjee's rotation example is the finite instance, with support in a coset of the kernel of a character. The two are consistent.
- [[choi2017metropolis]] (round 4): Choi equates his spectral right gap with the gap of (P + P*)/2. Chatterjee's Thm 1.3 keeps γ, γ_A and the spectrum apart, and the round-4 reader found a counterexample on Choi's own Example 5.1. Choi's comparison lemmas are correct for the numerical-range gap γ_A only. Consistent with this note.
- [[montenegro2006mathematical]] (round 5) confirms that a one-sided gap alone does not bound discrete-time mixing: its Example 6.12 (deterministic rotation of the n-cycle) has λ > 0 and PP* = I, and holding probability α gives λ_{PP*} ≥ 2αλ (2.12), the lazy-chain route already in lean-egf.

## Open questions
- An infinite-dimensional version of Thm 1.2 / Lemma 3.1 for P = π(µ) on L²₀: the Cesàro bound transfers (see Lean (3)). Do the lower bounds (1.3)–(1.4), which show that τ is the *right* time scale, also transfer?
- Is the sharper γ ≥ γ_A (constant 1) recorded somewhere in the literature?
- Can Thm 2.4's Diophantine lower bound be turned into a quantitative statement about *trainable translations* in EGF, i.e. how fast the gap closes as the b_i approach rational points?

## Leads for next round
- term: singular-value gap of the generator; relaxation time of nonreversible chains; additive / multiplicative reversibilization; pseudo-spectral gap; normal Markov operator; convergence of empirical averages; Poisson equation; Diophantine approximation and random walks on tori; affine random maps x ↦ ax + ε.
- cited: [16] Fill 1991, Ann. Appl. Probab. (eigenvalue bounds for nonreversible chains via PP*); [33] Paulin 2015, EJP 20 (pseudo-spectral gap); [19] Hermon 2023, arXiv:2304.05878 (relaxation times as hitting times); [36] Saloff-Coste & Zúñiga 2007, SPA 117 (inhomogeneous chains via singular values); [10] Diaconis & Saloff-Coste 1996, J. Theoret. Probab. 9 (Nash inequalities; singular values of P); [6] Chung, Diaconis & Graham 1987, Ann. Probab. 15 (affine chain); [15] Eberhard & Varjú 2021, PTRF 179 (CDG cutoff); [37] Wolfer & Kontorovich 2019, PMLR 99 (estimating mixing times from data, a Monte-Carlo lead for Q3); [31] Lezaud 1998 (Chernoff bounds for nonreversible chains); [12] Diaconis & Stroock 1991 (path method); [23] Hildebrand 2005 (random random walks); [21] Hermon & Olesker-Taylor 2023 (random Cayley graphs of abelian groups); [27, 28] Kontoyiannis & Meyn.
- author: S. Chatterjee; J. A. Fill; D. Paulin; J. Hermon; P. P. Varjú; L. Saloff-Coste.
