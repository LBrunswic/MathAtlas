# kaluba2018property — On property (T) for Aut(F_n) and SL_n(ℤ)

Marek Kaluba, Dawid Kielak, Piotr W. Nowak
Annals of Mathematics 193(2) (2021) (arXiv 2018) · doi:10.4007/annals.2021.193.2.3 · arXiv:1812.03456 (v2, 20 Jan 2021, read) · `pdf/kaluba2018property.pdf`

**Tier: T2** — peer-reviewed (Annals). Code and data are released (Julia notebooks and a Zenodo record, SL_n notebooks run in under 10 minutes). The base SL₃(ℤ) certificate it restates (Δ₃² − 0.2799Δ₃) agrees with [[kaluba2018certifying]] Table 2, which [[fujiwara2017computing]] and [[netzer2014kazhdan]] reproduce independently. The symmetrisation argument (§§3–4) is fully proved, purely algebraic and re-checkable. Not T1: the new certificates (Adj₃ − 0.157999Δ₃; Remark 5.5's SL₄ and SL₅ elements) are the authors' own SDP computations, not reproduced in this KB. This paper does not state whether the residual ‖b‖₁ was bounded in interval arithmetic.
**Relevance: 3** — Q2: certified, explicit spectral-gap and Kazhdan-constant lower bounds for SL_n(ℤ) with elementary generators, for **every** n ≥ 3. Through a Fourier positivity argument (reader's derivation) these give explicit **two-sided** bounds ‖P|L²₀(𝕋^d)‖ ≤ 1 − λ_d/(2d(d − 1)) for EGF's elementary affine families on 𝕋^d, d ≥ 3, with any translations. Q3: SOS certificates plus residual absorption. Q4: a clean split into one finite certificate (a named Prop) and Lean-provable group-ring algebra.
**Read:** full text (arXiv v2, 24 pp.).

## Summary
The paper proves property (T) for Aut(F_n), n ≥ 6 (n ≥ 5 together with Kaluba–Nowak–Ozawa), and gives a new proof for SL_n(ℤ), n ≥ 3. Both use Ozawa's criterion: (T) holds iff Δ² − λΔ is a sum of hermitian squares in ℝG for some λ > 0, where Δ = |S| − Σ_{s∈S} s. The new idea is to split Δ_n² = Sq_n + Adj_n + Op_n according to whether the generator-indexing edges of the (n − 1)-simplex coincide, are adjacent, or are opposite. Sq_n and Op_n are automatically sums of squares, the latter because generators on opposite edges commute. Averaging an SOS certificate for Adj_n + k·Op_n − λΔ_n over the alternating group A_m gives an SOS certificate for Δ_m² − (λ(m − 2)/(n − 2))Δ_m for every m with k(n − 3) ≤ m − 3 (Proposition 4.1). One numerically found, rigorously certified SOS decomposition in SL₃(ℤ) (Adj₃ − 0.157999Δ₃, Proposition 5.2) thus proves (T) for all SL_n(ℤ), with Kazhdan radius 2. It also gives κ(SL_n(ℤ), E_n) ≥ √(0.157999(n − 2)/(n² − n)), improved for n ≥ 4 and n ≥ 6 by SL₄ and SL₅ certificates (Remark 5.5). Numerical SOS is turned into proof by an order-unit argument (Lemmas 4.7, 4.10, Corollary 4.9).

## Key points
- [V] Theorem 1 / Theorem 5.9: Aut(F_n) has (T) for n ≥ 6; with [KNO19], n ≥ 5 (abstract, §1, §5.2).
- [V] Ozawa's definition (§1): the Laplacian Δ ∈ ℝG and the condition Δ² − λΔ = Σ ξ_i*ξ_i for some λ > 0 and finitely many ξ_i. (G, S) has Kazhdan radius ≤ R if the ξ_i can be supported in the ball B_R (Def. 2.2).
- [V] Generating set for SL_n(ℤ): "the set of all elementary matrices E_ij^{±1}", with E_ij the identity plus a 1 in position (i, j) (§1). [P] |E_n| = 2n(n − 1) (reader's count, consistent with Corollary 4.2's formula giving the Remark 5.4/5.5 constants).
- [V] Lemma 3.5: Sq_n + Adj_n + Op_n = Δ_n² ∈ Σ²₁. Lemma 3.6: Sq_n ∈ Σ²₁ and Op_n ∈ Σ²₂. The latter holds because generators indexed by opposite edges commute (§3).
- [V] Proposition 4.1 (Method I): if Adj_n + k·Op_n − λΔ_n ∈ Σ²_R RG_n with R ≥ 2, k ≥ 0, λ > 0, then G_m has (T) for every m ≥ n with k(n − 3) ≤ m − 3, with Kazhdan radius ≤ R (§4.1).
- [V] Corollary 4.2: "the spectral gap of ∆m is bounded below by" λ(m − 2)/(n − 2) (fraction garbled in the extraction), and κ(G_m, S_m) ≥ √(2λ(m − 2)/((n − 2)|S_m|)). The κ step is "a direct consequence of e.g. [BdlHV08, Remark 5.4.7]" (§4.1).
- [V] Lemma 4.7: if a has word length ≤ R > 1, then (2 − a* − a) ≤_{⌈R/2⌉} εΔ for every ε ≥ 2^{2⌈log₂R⌉} (§4.2).
- [V] Definition 4.8, Corollary 4.9 and Lemma 4.10 together absorb the residual (§4.2):
  - Corollary 4.9: if y − λΔ has an ε-approximate SOS decomposition in B_R with λ ≥ ε, then y ∈ Σ²_R.
  - Lemma 4.10: b ≤_R x with b supported in B_{2R} gives an ε-approximate decomposition for ε ≥ 2^{2⌈log₂R⌉}‖b‖₁.
  - The constant is 2^{2⌈log₂R⌉−1}‖b‖₁ if no generator is an involution.
- [V] SL₃(ℤ) base, restated from [KN18]: Δ₃² − 0.2799Δ₃ − b ∈ Σ²₂ with b supported in B₄ (§5.1). [P] The garbled bound reads ‖b‖₁ < 10⁻⁹, giving a "4·10⁻⁹-approximate" decomposition; by Corollary 4.9, Δ₃² − 0.279899996Δ₃ ∈ Σ²₂ (reader's arithmetic).
- [V] Proposition 5.2: Adj₃ − 0.157999Δ₃ ∈ Σ²₂ I SL₃(ℤ). A computer calculation found ξ_i on B₂ with Adj₃ − 0.158Δ₃ − b = Σξ_i*ξ_i, ‖b‖₁ < 2·10⁻⁸, hence an 8·10⁻⁸-approximate decomposition (§5.1).
- [V] Theorem 5.3: SL_n(ℤ) has (T) for every n ≥ 3, with Kazhdan radius ≤ 2 for the standard generators (§5.1).
- [V] Remark 5.4: the previous best bounds were Kassabov's lower bound 1/(42√n + 860) and Żuk's upper bound √(2/n) (radicals lost in the extraction). The new bound is √(0.157999(n − 2)/(n² − n)) ≤ κ(SL_n(ℤ), S_n) for all n ≥ 3 (§5.1).
- [V] Remark 5.5:
  - Adj₄ + Op₄ − 0.82Δ ∈ Σ²₂ gives √(0.41(n − 2)/(n² − n)) ≤ κ for n ≥ 4.
  - Adj₅ + 1.5Op₅ − 1.5Δ₅ ∈ Σ²₂ gives √(0.5(n − 2)/(n² − n)) ≤ κ for n ≥ 6.
  - The new bound is "asymptotically a half of the upper bound", and at least "2/5-ths" of it at n = 6. The details are in the notebook (§5.1).
- [P] Laplacian-gap form (reader's derivation from Corollary 4.2 with Proposition 5.2 and Remark 5.5). In every unitary representation without invariant vectors, π(Δ_n) ≥ λ_n with:
  - λ_n = 0.157999(n − 2) for n ≥ 3;
  - λ_n = 0.41(n − 2) for n ≥ 4;
  - λ_n = 0.5(n − 2) for n ≥ 6.

  For the uniform walk P = (1/|E_n|)Σ_{s∈E_n} s this is the one-sided bound ⟨Pv, v⟩ ≤ (1 − λ_n/(2n(n − 1)))‖v‖², of order 1/(4n).
- [V] The paper calls its new bounds "necessarily weaker" than [KN18] for n = 3, 4, 5 (§1, Remark 5.4). [P] Check: κ ≥ 0.1623 at n = 3 here, against 0.21599 in [[kaluba2018certifying]].
- [V] Certification method (§1, App. A):
  - A positive-definite Gram matrix is "found numerically, using a solver designed to perform semidefinite optimization" (SCS via JuMP, Julia).
  - An "additional argument following [Oza16] and [NT15]", resting on the order structure of the augmentation ideal, turns the numerical result into "a rigorous proof".
  - The algorithm is unchanged from [KNO19]. The data are on Zenodo [KKN20].
- [V] Obstruction (§2): because SL₂(ℤ) lacks (T), the Kazhdan radius of SL₂(F_p) tends to infinity with p for every fixed generating set.
- [P] Symmetrisation uses the **alternating groups** A_n permuting indices (Lemmas 3.2–3.8). A wreath product (ℤ₂ ≀ Sym_n) appears only in the product-replacement remark (§5.2), not in the SOS argument.

## Verified quotes
> "We prove that Aut(F n ) has Kazhdan's property (T) for every n Ê 6."

> "We also provide explicit lower bounds for the Kazhdan constants of SAut(F n ) (with n Ê 6) and of SL n (Z) (with n Ê 3) with respect to natural generating sets. In the latter case, these bounds improve upon previously known lower bounds whenever n > 6."

> "The Laplacian ∆ ∈ RG is defined by"

> "where ∗ : RG → RG is induced by g 7→ g−1 ."

> "The group G is said to satisfy Kazhdan's property (T) if there exists λ > 0 and finitely many elements ξ i ∈ RG such that"

> "we say that the pair (G, S ) has Kazhdan radius at most R if (for some λ > 0) the element ∆2 − λ∆ admits a sum of squares decomposition as above, with the elements ξ i supported in the ball of radius R around 1 in the word-length metric on (G, S )."

> "Similarly, we give a new proof of property (T) for SL n (Z) for n Ê 3, and bound the Kazhdan radius above by 2 as well."

> "The new argument, however, provides necessarily weaker bounds on the Kazhdan constants than [KN18] (for n = 3, 4, 5) – see Remark 5.4."

> "for SLn (Z) we take S to be the set of all elementary matrices E i j ±1 , where"

> "denotes the matrix which differs from the identity only in position ( i, j), where its entry is 1."

> "we decompose the left hand side of the equation (2) into summands that behave well under symmetrisation by the alternating groups acting naturally on the bases elements of F m and Z m ."

> "Using this method we reduce the problem of determining property (T) for an infinite family of groups to finding a single sum of squares decomposition of a single element in a group algebra."

> "As explained in [KN18, Section 2], finding such a decomposition can be accomplished by producing a single real positive definite matrix."

> "This positive definite matrix is then found numerically, using a solver designed to perform semidefinite optimization."

> "An additional argument following [Oza16] and [NT15], that relies on the order structure of the self-adjoint elements in the augmentation ideal, allows for the turning of the numerical result into a proof of the existence of an exact solution, i.e. leads to a rigorous proof of property (T)."

> "Setting n = 2 and observing that SL2 (Z) does not have property (T), we conclude that the Kazhdan radius of SL2 (F p ) with respect to ρ p (S ) tends to infinity with p for every fixed finite symmetric generating set S of SL2 (Z)."

> "if l n (s) and l n ( t) are opposite edges, then s and t commute in G n ."

> "Lemma 3.6. We have Sqn ∈ Σ21 RG n and Opn ∈ Σ22 RG n ."

> "for some R Ê 2, k Ê 0, and λ > 0. Then G m has Kazhdan's property (T) for every m Ê n such that k(n − 3) É m − 3. Moreover, the Kazhdan radius of (G m , S m ) is bounded above by R ."

> "The following corollary is a direct consequence of e.g. [BdlHV08, Remark 5.4.7]."

> "Under the same assumptions as above, the spectral gap of ∆m is bounded below by"

> "Let a ∈ G be of word-length bounded above by R > 1. Then"

> "for every ε Ê 22⌈log2 R ⌉ , where ⌈·⌉ denotes the ceiling function."

> "We say that an element x ∈ IG h admits an ε-approximate sum of squares decomposition supported in B R if x + ε∆ ∈ Σ2R IG ."

> "Let y ∈ IG h and suppose that y − λ∆ admits an ε-approximate sum of squares decomposition supported in B R , with λ Ê ε and R Ê 1. Then y ∈ Σ2R IG ."

> "Suppose that b ÉR x for some b supported in B2R . Then x admits an ε-approximate sum of squares decomposition supported in B R for every ε Ê 22⌈log2 R ⌉ kbk1 ."

> "As in the previous lemma, we could use ε Ê 22⌈log2 R ⌉−1 kbk1 if none of the generators of G were involutive."

> "∆3 2 − 0.2799 ∆3 − b ∈ Σ22 I SL3 (Z),"

> "Proposition 5.2. The element Adj3 ∈ R SL3 (Z) satisfies Adj3 −0.157999∆3 ∈ Σ22 I SL3 (Z)."

> "A computer calculation yielded elements ξ i ∈ I SL3 (Z) supported on B2 such that"

> "is of magnitude kbk1 < 2 · 10−8 ."

> "Thus, Adj3 −0.158∆3 admits an 8 · 10−8 -approximate sum of squares decomposition supported on B2 and therefore Adj3 −0.157999∆3 ∈ Σ22 I SL3 (Z) by Corollary 4.9."

> "For every n Ê 3, the group SL n (Z) has Kazhdan's property (T). Moreover, endowed with the standard generating set, its Kazhdan radius is at most 2."

> "An explicit construction of vectors in representations of the groups SLn (Z) provided by A. Żuk (see [Sha99]) established an upper bound on the Kazhdan constant. A lower bound was obtained by M. Kassabov [Kas05] via bounded generation property."

> "42 n + 860"

> "0.157999(n − 2) É κ(SLn (Z), S n ) n2 − n"

> "An even better estimate is obtained from the fact that Adj4 + Op4 −0.82∆ ∈ Σ22 ISL 4 (Z). The details of this computation are provided in the jupyter notebook linked in Appendix A."

> "0.41(n − 2) É κ(SLn (Z), S n ) n2 − n for n Ê 4."

> "Similarly, a yet stronger estimate is implied by the existence of a sum of squares decomposition for Adj5 +1.5 Op5 −1.5∆5 ∈ Σ22 ISL 5 (Z). This is used to obtain (for n Ê 6)"

> "0.5(n − 2) É κ(SLn (Z), S n )."

> "While asymptotically optimal, the previously known bounds differ in almost two orders of magnitude even for n = 1000."

> "The lower bound obtained here is asymptotically a half of the upper bound and is already 2 5 -ths of the upper bound for n = 6."

> "noting that the action of Z2 ≀ Sym n is transitive on the generating set S n"

> "It uses the SCS solver [OCPB16] through the JuMP modeling language [DHL17]"

> "The dataset and the detailed replication instructions are deposited in the Zenodo research data repository [KKN20]."

> "Carrying out the calculations should take no longer than 10 minutes on a regular laptop computer."

> "The algorithm computing approximate sum of squares decompositions has not changed since its description in [KNO19]"

## Methods and evidence
- Data / setting: G_n ∈ {SL_n(ℤ), SAut(F_n)} with natural symmetric generating sets: elementary matrices E_ij^{±1}, and Nielsen transvections ρ_ij^{±1}, λ_ij^{±1}. Group rings ℝG_n, SOS cones Σ²_R filtered by support radius, the augmentation ideal IG.
- Baselines: Kassabov's analytic Kazhdan lower bound and Żuk's upper bound (Remark 5.4); [KN18] for n = 3, 4, 5; [KNO19] for SAut(F₅).
- Evaluation: one certified SOS element per base case. SL₃: Adj₃ − 0.157999Δ₃ (main text, with residual bound). SL₄ and SL₅: Remark 5.5 (notebook only). SAut(F₅): Proposition 5.7, Remark 5.8. The algebraic reduction from n to m is proved (§§3–4). Residual bounds ‖b‖₁ are reported. The arithmetic used to bound ‖b‖₁ is not described here; the text defers to [KNO19].
- Artifacts: Julia code (SCS via JuMP, AbstractAlgebra), two Jupyter notebooks, precomputed SAut(F₅) data (orbit decomposition, multiplication table, Gram matrices) on Zenodo [KKN20] (record 4118043, not inspected).

## Limitations and caveats
- **Certified vs numerical.** Proposition 5.2 is stated with its residual. Remark 5.5's two stronger SL₄ and SL₅ certificates are only asserted, with details in a notebook. Treat 0.41 and 0.5 as weaker evidence than 0.157999. The text does not say whether ‖b‖₁ was bounded with interval arithmetic: "kbk1 < 2·10⁻⁸" could be a floating-point evaluation. [[kaluba2018certifying]] (the same group, an earlier pipeline) used exact rational projection plus an interval-arithmetic residual. Whether [KNO19]'s and this paper's code do the same is unchecked here.
- **One-sided only.** The bound controls the top of spec π(P) away from invariants, not the bottom. For EGF tori the bottom comes free from positivity of the Fourier kernel (Relevance (ii)). In a general unitary representation it needs a separate argument; the reader's commutator argument is in Relevance (i).
- **Kassabov's constant is quoted as (42√n + 860)⁻¹.** That is the sketched Theorem A′, not the proved Theorem A; see Contradictions.
- **Only the elementary generating set, uniform weights.** Other generating sets and weights need a transfer, e.g. Lemma 4.7 (reader's derivation in Relevance (iv)).
- Abstract vs body: the abstract's "improve upon previously known lower bounds whenever n > 6" is supported. Already √(0.157999(n − 2)/(n² − n)) far exceeds Kassabov's, and [KN18] covers n ≤ 6. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(i) Notion.**
  - **The gap notion.** The paper's gap is that of the unnormalised Laplacian Δ = Σ_{s∈S}(1 − s) in every unitary representation without invariant vectors. Δ² − λΔ ∈ Σ² is equivalent to spec π(Δ) ⊂ {0} ∪ [λ, ∞) in every π. For P = (1/|S|)Σ s, that is the uniform one-sided Rayleigh bound ⟨π(P)v, v⟩ ≤ (1 − λ/|S|)‖v‖² on (H^π)^⊥, i.e. lean-egf's `HasBGSpectralGap` shape, uniformly in π.
  - **Kazhdan constant.** κ ≥ √(2λ/|S|) (Corollary 4.2, citing BdlHV08 Remark 5.4.7). The converse, κ ⇒ 1 − λ_max ≥ κ²/(2|S|), is [[anshu2026depth]] Lemma 2.4. Composing the two loses a factor |S| (reader). The direct gap is λ/|S|; going through κ gives only λ/|S|². For d = 3 that is 0.0132 against 0.0011. **lean-egf should carry the Laplacian (Ozawa) form, not κ.**
  - **The bottom of the spectrum.** Not addressed by the paper. Reader's derivation, [P], unconfirmed by any source: for n ≥ 3 every E_ij^{±1} is a commutator of two other generators ([E_ik, E_kj] = E_ij, a Steinberg relation).
    - If ⟨π(P)v, v⟩ ≤ −1 + η with ‖v‖ = 1, then every ‖sv + v‖ ≤ δ := √(2|S|η).
    - Hence ‖sv − v‖ ≤ 4δ, and 2 ≤ 5δ.
    - So λ_min(π(P)) ≥ −1 + 2/(25|S|) in every unitary representation, and ‖π(P)|_{(H^π)^⊥}‖ ≤ 1 − min(λ_n, 0.08)/|S|.
- **(ii) Constants** (all for E_n, uniform weights, unnormalised Δ; [V] as quoted, normalised forms [P]):
  - **SL₃(ℤ).** Δ₃² − 0.279899996Δ₃ ∈ Σ²₂ (the [KN18] base with ‖b‖₁ < 10⁻⁹ absorbed). Normalised one-sided gap ≥ 0.279899996/12 = 0.0233250.
  - **SL_n(ℤ), all n ≥ 3.** gap(Δ_n) ≥ 0.157999(n − 2), from Proposition 5.2 and Corollary 4.2. κ ≥ √(0.157999(n − 2)/(n² − n)) [V]. Normalised one-sided gap ≥ 0.157999(n − 2)/(2n(n − 1)): 0.013167 at n = 3, 4 and 0.011850 at n = 5.
  - **n ≥ 4 and n ≥ 6.** gap(Δ_n) ≥ 0.41(n − 2) and ≥ 0.5(n − 2) (Remark 5.5). Normalised gaps 0.034167 (n = 4), 0.030750 (n = 5), 0.033333 (n = 6), 0.022222 (n = 10); asymptotically 1/(4n).
  - **EGF tori, reader's derivation, [P].** Let Φ_E(x) = Ex + b_E on 𝕋^d, E ∈ E_d, weights 1/(2d(d − 1)), translations b_E arbitrary.
    1. Fourier: (Pf)^(k) = Σ_E α_E e^{iθ_E(k)} f̂(E^{−T}k), so |(Pf)^| ≤ P₀|f̂| pointwise. P₀ is the Markov operator of the permutation representation of SL_d(ℤ) on ℤ^d∖{0} (the transpose-inverse automorphism preserves E_d).
    2. That representation has no invariant vector, because every orbit is infinite. So ⟨P₀g, g⟩ ≤ (1 − λ_d/|E_d|)‖g‖².
    3. P₀ is self-adjoint and positivity-preserving, so ‖P₀‖ = sup_{g≥0}⟨P₀g, g⟩/‖g‖².
    4. Hence **‖P|L²₀(𝕋^d)‖ ≤ 1 − λ_d/(2d(d − 1))**: a two-sided bound, with r(P) ≤ ‖P‖, valid for any translations.
  - **Numbers.**

    | d | ‖P‖ ≤ (this paper) | ‖P‖ ≤ ([[kaluba2018certifying]], d ≤ 5) |
    |---|---|---|
    | 3 | 0.986833 (Prop. 5.2) | 0.976675 (the restated 0.2799 base) |
    | 4 | 0.965833 | 1 − 1.315/24 ≈ 0.94521 |
    | 5 | 0.969250 | 1 − 2.65/40 = 0.93375 |
    | 6 | 0.966667 | — |
    | 10 | 0.977778 | — |

  - **The other side.** Żuk's vector gives one-sided gap ≤ 1/d for b = 0 ([[kassabov2005kazhdan]] note). So for d = 3 the true gap lies in [0.0233, 0.333].
- **(iii) Computation.**
  - Numerical SDP (SCS) for a Gram matrix over the ball B₂, giving an approximate SOS with residual b.
  - Residual absorbed by the order-unit lemmas: Lemma 4.10 (ε ≥ 2^{2⌈log₂R⌉}‖b‖₁) and Corollary 4.9 (λ − ε).
  - The algebraic symmetrisation over A_m (Lemmas 3.2–3.8, Proposition 4.1) then turns one SL₃(ℤ) certificate into all SL_m(ℤ), m ≥ 3, at no further computational cost.
  - **Side: a certified LOWER bound on the Laplacian gap**, i.e. an upper bound on the top of spec π(P), valid in every unitary representation. The solver's λ (0.158) becomes a bound only after subtracting ε (0.157999).
  - Symmetry reduction is by alternating groups, not wreath products, in this paper.
- **(iv) Lean.**
  - **Named cited Prop, minimal and finite** (preferred). `KKN21.prop_5_2`: ∃ finitely many ξ_i ∈ ℝ[SL₃(ℤ)], supported in the word ball B₂ of E₃, with Adj₃ − 0.157999·Δ₃ = Σ ξ_i*ξ_i. Similarly `KN18.sl3`: Δ₃² − 0.279899996·Δ₃ ∈ Σ². These are finite statements, Lean-checkable in principle if an exact rational certificate is produced. The [[netzer2014kazhdan]] note reports that B₂ has 121 elements, and that paper's rational pipeline is the template. The Zenodo data are floating point and would need re-rationalising.
  - **Provable from Mathlib (algebra only).** Lemmas 3.2, 3.5–3.8 and Proposition 4.1 (symmetrisation), Lemma 4.7 and Corollary 4.9 / Lemma 4.10 (order-unit absorption). They need:
    - `MonoidAlgebra ℝ G` with the involution g ↦ g⁻¹. No star structure on `MonoidAlgebra` turned up in the pinned Mathlib's `Algebra/MonoidAlgebra/` (reader's grep), so it must be defined.
    - The A_n action on SL_n(ℤ) by index permutation.
    - The Steinberg commutation of opposite-edge generators.
  - **Provable, analytic part.**
    - SOS ⇒ operator inequality in a unitary representation (`MonoidAlgebra.lift` to bounded operators; positivity of T*T). See the [[ozawa2014noncommutative]] note.
    - The EGF torus transfer of (ii): Parseval on 𝕋^d, pointwise domination, Perron-type ‖P₀‖ = sup over nonnegative g, infinite orbits ⇒ no invariant vectors. Mathlib has Fourier analysis on `AddCircle`; the d-torus version needs checking.
  - **Generating-set transfer for other EGF families** (reader's derivation from Lemma 4.7). If every E ∈ E_d has word length ≤ R in a symmetric S′, then Δ_E = ½Σ_E(2 − E* − E) ≤ ½|E_d|·2^{2⌈log₂R⌉}·Δ_{S′}. So gap(Δ_{S′}) ≥ 2λ_d/(|E_d|·2^{2⌈log₂R⌉}), and for weights α, ½Σα_s(2 − s − s*) ≥ min α·Δ_{S′}. This covers any EGF torus family on 𝕋^d, d ≥ 3, whose linear parts generate SL_d(ℤ), given explicit words. The constant degrades like R².

## Contradictions and tensions
- [[kassabov2005kazhdan]]: **tension (propagated constant).** Remark 5.4 cites Kassabov's lower bound as 1/(42√n + 860). The kassabov note found that constant only sketched (Theorem A′, Remark 7.5) and flagged `claims_exceed_evidence`; the fully proved Theorem A gives (64√n + 2850)⁻¹, itself with an arithmetic slip. KKN's own bounds do not depend on it, so their results are unaffected, but they propagate the sketched figure as "best known". The mirror entry belongs in the kassabov note (not edited here: write scope).
- [[kaluba2018certifying]]: **confirmed.**
  - The base Δ₃² − 0.2799Δ₃ with ‖b‖₁ < 10⁻⁹ matches that note's Table 2 values: (1 − δ)λ₀ = 0.27990 and ‖r‖₁ < 8.6·10⁻¹⁰.
  - The "necessarily weaker for n = 3, 4, 5" claim checks numerically.
  - **Refinement.** That note said a group-ring certificate "cannot exist" for EGF families because the groups lack (T). That is right for 𝕋² (SL₂(ℤ)). For 𝕋^d, d ≥ 3, with linear parts generating SL_d(ℤ), this paper supplies exactly such a certificate.
  - That note's garbled m(S) is now explicit in Lemma 4.10 as KKN use it: ε ≥ 2^{2⌈log₂R⌉}‖b‖₁ for b in B_{2R}, halved without involutive generators.
- [[netzer2014kazhdan]]: Lemma 4.10 is "a specialisation of [NT15, Lemma 2.1]". Reader's comparison, [P]: for support in B₄ (R = 2, NT's d = 2), KKN's constant is 4‖b‖₁ (2‖b‖₁ without involutions), against the netzer note's reading 2^{2d−1}‖c‖₁ = 8‖c‖₁ (4‖c‖₁ without). KKN's accounting is a factor 2 sharper: it uses ‖b‖₁ = 2Σ_{g≠1}|b_g| for b in the augmentation ideal. Both are sufficient constants, so this is consistent, but the netzer note's 2^d reading stays [P].
- [[anshu2026depth]]: Corollary 4.2 (λ ⇒ κ) and anshu's Lemma 2.4 (κ ⇒ gap) are compatible, and their composition shows the loss of |S| (Relevance (i)). Consistent; it settles the round-2 question of which normalisation to use (use the Laplacian directly).
- [[shalom1999bounded]]: its constant (20ν_n)⁻¹ with ν_n = O(n²) is far below √(0.157999(n − 2)/(n² − n)) ~ 0.4/√n. Consistent with the paper's improvement claim.
- [[ozawa2014noncommutative]]: the criterion used is the one recorded there. Consistent.
- [[pardo2018cone]] / [[bekka2016spectral]] (𝕋² bound 0.98248): the d ≥ 3 bounds here (0.9767 at d = 3 via the KN18 base) are of the same size. They rest on (T) and a group-ring SOS, not on Kesten weak containment, which fails for d ≥ 3 (non-amenable stabilisers; [[kassabov2005kazhdan]] note). Complementary.

## Open questions
- Was ‖b‖₁ in Proposition 5.2 (and Remark 5.5) bounded in interval or exact arithmetic? Check [KNO19] §§3–4 and the Zenodo notebook.
- Can an exact rational certificate for Δ₃² − λΔ₃ (121-element ball) or Adj₃ − λΔ₃ be produced and checked by Lean's kernel? Cost estimate in the [[netzer2014kazhdan]] note: about 1.8M 3 × 3 integer matrix products.
- For EGF tori of dimension d ≥ 3 generated by few matrices (e.g. two generators of SL_d(ℤ)), how long are the words expressing E_ij, and is Lemma 4.7's R² loss the best available transfer? Would a direct SOS certificate for that generating set (SL₃ only) be cheaper?
- Is the bottom-of-spectrum argument (Relevance (i)) in the literature, with a better constant than 2/(25|S|)?

## Leads for next round
- cited: [KNO19] Kaluba–Nowak–Ozawa, "Aut(F₅) has property (T)", Math. Ann. 375 (2019) 1169–1191 (the certification algorithm this paper reuses); [KKN20] Zenodo record 4118043 (data and notebooks); [KNO17] Zenodo record 1913734; [Oza16] Ozawa, JIMJ 15 (2016) (in the KB as ozawa2014noncommutative); [NT15] Netzer–Thom (in the KB); [FK17] Fujiwara–Kabaya (in the KB); [KN18] (in the KB); [Kas05] (in the KB); [Sha99] (in the KB); [BdlHV08] Bekka–de la Harpe–Valette, *Kazhdan's property (T)*, Remark 5.4.7 (λ ⇒ κ); [LP01] Lubotzky–Pak, "The product replacement algorithm and Kazhdan's property (T)", JAMS 14 (2001) (mixing from Kazhdan constants); [Fis06] Fisher, "Out(F_n) and the spectral gap conjecture".
- term: "Kazhdan radius", "order unit", "augmentation ideal", "approximate sum of squares decomposition", "symmetrisation by alternating groups", "Steinberg relations" (reader), "PropertyT.jl".
- author: M. Kaluba; D. Kielak; P. W. Nowak; N. Ozawa. Search handles from the reader's memory, unverified, not cited here: M. Nitsche, "Computer proofs for property (T), and SDP duality"; Kaluba–Mizerka–Nowak on the cohomological Laplacian of SL₃(ℤ).
- formal: export an exact rational SOS certificate for SL₃(ℤ) (B₂) and check it with the exact-LDLᵀ template of [[jeong2026formalizing]]. Pair it with a Lean proof of the A_m-symmetrisation (Proposition 4.1) to get every d ≥ 3 at once.
