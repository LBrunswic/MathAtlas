# kassabov2005kazhdan — Kazhdan constants for SL_n(ℤ)

Martin Kassabov
International Journal of Algebra and Computation 15 (2005) · doi:10.1142/s0218196705002712 · arXiv:math/0311487 · `pdf/kassabov2005kazhdan.pdf` (arXiv v1, Nov 2003)

**Tier: T2** — peer-reviewed (IJAC). It extends [[shalom1999bounded]]'s scheme, and later certificate papers use its constants as the analytic baseline: [[kaluba2018certifying]] and [[fujiwara2017computing]] quote (42√k + 860)^{−1} for k = 3, 4, 5. The asymptotic order n^{−1/2} matches Żuk's upper bound √(2/n). Two things keep it below T1. The headline constant (42√n + 860)^{−1} (Theorem A′, abstract) is only sketched ("more detailed consideration", Remark 7.5). The fully written Theorem A has an arithmetic slip in its last step (Theorem 7.4; see Limitations). The text read is arXiv v1, not the journal version.
**Relevance: 3** — Q2: explicit Kazhdan constants for SL_n(ℤ), n ≥ 3, with elementary generators: the route to explicit gaps for EGF tori of dimension d ≥ 3, where frequency stabilisers are non-amenable and the Kesten/weak-containment route is unavailable. Also an improved relative-(T) constant for SL_p(ℤ) ⋉ ℤ^p (p = 2 included). Q1: a Kazhdan-constant-to-spectral-gap conversion (cited from Pak–Żuk), and an upper bound obtained from the very representation EGF uses.
**Read:** full text (arXiv v1; radical signs are dropped by the extraction, so formulas are read with care).

## Summary
The paper proves that the Kazhdan constant of SL_n(ℤ), n ≥ 3, with respect to the set E_n of elementary matrices with ±1 off the diagonal, is at least of order n^{−1/2}: (64√n + 2850)^{−1} (Theorem A, proved in full) and (42√n + 860)^{−1} (Theorem A′, by "carefully tracking all constants"). Together with Żuk's upper bound √(2/n), from the natural representation on ℓ²(ℤⁿ), this gives the exact asymptotic order. The method refines [[shalom1999bounded]]. Instead of SL₂(ℤ) ⋉ ℤ², it uses maximal parabolics (SL_p(ℤ) × SL_q(ℤ)) ⋉ ℤ^{pq}, with relative Kazhdan constants of order (p + q)^{−1/2} (Theorems 4.1, 5.1). These rest on a sharper almost-invariance estimate for spectral measures, |μ(gB) − μ(B)| ≤ 2ε√μ(B) + ε² (Lemma 4.4), in place of Burger's and Shalom's 2ε. They are combined with a new bounded generation by "generalised elementary" (abelian unipotent) blocks: every element of SL_n(ℤ) is a product of at most 60 + 13 ln n matrices from conjugates of abelian unipotent radicals (Corollary 6.9). The applications are: spectral gaps of Cayley graphs of SL_n(F_p), mixing times, and the product replacement algorithm. A section on other rings gives constants with unspecified universal constants.

## Key points
- [V] Definition 2.1: the Kazhdan constant K(G, Q) is the maximal ε such that every unitary representation with a unit vector v satisfying ‖π(g)v − v‖ ≤ ε for all g ∈ Q has a G-invariant vector (§2).
- [V] E_n is the set of all elementary matrices with ±1 off the diagonal, which generates SL_n(ℤ) (§2). [P] |E_n| = 2n(n − 1).
- [V] Theorem A: K(SL_n(ℤ), E_n) ≥ (64√n + 2850)^{−1} (§2, proved in §7).
- [V] Theorem A′: K(SL_n(ℤ), E_n) ≥ (42√n + 860)^{−1}, "using the same methods but carefully tracking all constants" (§2). This is the constant in the abstract. Its proof is Remark 7.5's one-paragraph sketch.
- [V] Theorem A″: K(SL_n(F_p), E_n) ≥ (31√n + 700)^{−1} (§2).
- [P] Numeric values (reader's arithmetic from the stated formulas): A′ gives 0.0010721, 0.0010593, 0.0010483 for n = 3, 4, 5. A gives 3.38·10⁻⁴ for n = 3. These match the "Kassabov" column quoted in [[kaluba2018certifying]] Table 2 (A′ values).
- [V] Upper bound (Żuk, unpublished, reported in [8] = [[shalom1999bounded]]): in the natural representation of SL_n(ℤ) on L²(ℤⁿ) there is a unit vector (orthogonal to the invariant δ₀) moved by every element of E_n by √(2/n), so K(SL_n(ℤ), E_n) ≤ √(2/n) (§2). The extraction drops the radicals (here and in the abstract, where a stray "p" marks the lost √). The reading √(2/n) is confirmed two ways. The reader computed that the indicator of {e₁, …, e_n} is moved by exactly √(2/n) by each E_ij(±1). And [[kaluba2018certifying]] lists Żuk's bounds as 0.81650, 0.70711, 0.63246 = √(2/k) for k = 3, 4, 5.
- [V] Restatement of Shalom's proof (§2). SL₂(ℤ) ⋉ ℤ² has relative property (T) w.r.t. ℤ² with Kazhdan constant at least 1/10 (elementary matrices of SL₂ plus basis vectors of ℤ²). Hence an ε-almost-invariant vector is moved by at most 20ε by every elementary matrix with any integer off the diagonal. Carter–Keller bounded generation (≈ 3n²/2 elementary matrices) then gives 30n²ε for every element, hence an O(n^{−2}) Kazhdan constant. This route cannot do better, because a generic element of SL_n(ℤ) is not a product of fewer than n² elementary matrices.
- [V] Theorem 4.1: let F be the elementary matrices of SL_p(ℤ) and G the p standard basis vectors of ℤ^p. Every representation of SL_p(ℤ) ⋉ ℤ^p with an (F ∪ G, 1/l(p))-invariant vector has a ℤ^p-invariant vector, for p ≥ 2, with l(p) = √(p + 25) + 3. The radical is dropped by the extraction ("l(p) = p + 25 + 3"); the reading is fixed by the proof's last line "ε ≥ 1/(√(p + 25) + 3)" and Lemma 4.7. The proof idea is Burger's, which Burger attributes to Furstenberg (§4, fn. 6).
- [V] Lemma 4.4 (key improvement): for every Borel B ⊂ 𝕋^p and elementary g, |μ_v(gB) − μ_v(B)| ≤ 2ε√μ_v(B) + ε², using ‖P(B)v‖² = μ_v(B) (§4). Remark 4.5: with the earlier bound 2ε (Burger, Shalom) one only gets 1/p for the relative constant, hence O(1/n) for SL_n(ℤ).
- [V] Lemma 4.6 (p = 2): if μ(|x| ≥ 1/4), μ(|y| ≥ 1/4) ≤ ε²/2 and μ satisfies Lemma 4.4's inequality for all elementary g ∈ SL₂(ℤ), then μ(𝕋² ∖ {0}) ≤ (2 + √10)²ε² and μ(x ≠ 0, y = 0) ≤ (1 + √3)²ε² (§4). The proof partitions (−1/2, 1/2]² into eight regions Aᵢ, A′ᵢ (a two-scale refinement of Burger's cones) and uses four inclusions of the form g(A_a ∪ A′_b) = A_a ∪ A_b.
- [P] Reader's corollary of Lemma 4.6: for (SL₂(ℤ) ⋉ ℤ², ℤ²) with F ∪ G as in Theorem 4.1, the relative Kazhdan constant is ≥ 1/(2 + √10) ≈ 0.194, better than Shalom's 1/10. Theorem 4.1 at p = 2 gives only 1/(√27 + 3) ≈ 0.122.
- [V] Remark 4.2: the representation of SL_p ⋉ ℤ^p ⊂ SL_{p+1} on L²(ℤ^{p+1} ∖ ℤ) has no ℤ^p-invariant vectors and shows the relative constant is at most √(2/p) (radical dropped in the extraction) (§4).
- [V] Theorem 5.1: relative constant 1/k(p + q) for (SL_p(ℤ) × SL_q(ℤ)) ⋉ ℤ^{pq}, with k(n) = √(5n/2 + 60) + 6 (radicals dropped; [P] reading from Lemma 5.5's "(√(3p + 2q + 60) + 6)²") (§5).
- [V] Corollary 6.9: for n ≥ 3, every g ∈ SL_n(ℤ) is a product of at most 60 + 13 ln n matrices, each conjugate by a permutation of rows and columns to a block-unipotent [[I, ∗], [0, I]]. It uses Carter–Keller's bound of 60 elementary matrices for SL₃(ℤ) (§2, §6).
- [V] Theorem 7.4: h(n) < 90√n + 4000, where h(n) is the smallest factor with "ε-almost invariant under E_n ⇒ moved by ≤ h(n)ε by every g ∈ SL_n(ℤ)" (Definition 7.1). The input is Shalom's bound written as h(n) ≤ 33n² − 11n + 1152, i.e. h(7) ≤ 2692 (§7).
- [V] Proof of Theorem A: a unit vector moved by less than √2 by every group element yields an invariant vector, so K ≥ √2/h(n) (§7). The printed line ends "≥ (50√n + 2850)^{−1}", which disagrees with the statement's 64. [P] √2/(90√n + 4000) = 1/(63.64√n + 2828.4), so the statement's 64√n + 2850 is the consistent one and "50" is a typo (reader's arithmetic).
- [V] Remark 7.5: a sharper count gives h(n) ≤ 2(5√5 + 1)(√2 + 1)√n + 22 log₂ n + 350 < 2(42√n + 860) (radicals partly lost) and is followed by "K ≥ (33√n + 317)^{−1}". [P] Reader's check. With the printed prefactor 2, √2/h(n) ≥ (42√n + 860)^{−1} holds for all n ≥ 3, and (33√n + 317)^{−1} does not follow. If the prefactor is √2 (one radical may be lost), both hold.
- [V] §3.1: "Applying the result by I. Pak and A. Zuk", the spectral gap of the Cayley graph of SL_n(ℤ) satisfies β ≥ K²/4 ≥ 1/(4(42√n + 860)²) = O(1/n), against a previous O(n^{−4}). The argument of §2 gives β ≤ 1/n (§3.1). β is not defined in the paper. [P] The reader's computation shows the normalised one-sided gap of the uniform walk on E_n at Żuk's vector is exactly 1/n, which fits β being normalised.
- [V] §3.2–3.5: SL_n(F_p) gap ≥ 1/(4(31√n + 700)²); mixing time O(n³ log p); product replacement algorithm mixing O(n² log|Γ|) (via Lubotzky–Pak: n·K^{−2} log|Γ|); particle-system relaxation n log n (Diaconis–Saloff-Coste conjecture) (§3).
- [V] Theorems B and C (rings of integers O): K ≥ [50√n + (B + CΔ)6^m]^{−1} "where B and C are universal constants". They are not given numerically, so these are not explicit constants (§2, §8).

## Verified quotes
> "In this article we improve the known Kazhdan constant for SLn (Z)"

> "that the Kazhdan constant is bounded from below by [42 n + 860]−1 ,"

> "goes to infinity, since 2/n is an upper bound."

> "ǫ with this property is called the Kazhdan constant of G with respect to Q and"

> "Let En be the set of all elementary matrices with ±1 off the diagonal."

> "Theorem A. The Kazhdan constant for SLn (Z) with respect to the set En of"

> "K(SLn (Z), En ) ≥ (64 n + 2850)−1."

> "Using the same methods but carefully tracking all constants, allows us to"

> "K(SLn (Z), En ) ≥ (42 n + 860)−1 ."

> "K(SLn (Fp ), En ) ≥ (31 n + 700)−1 ."

> "Let us consider the natural representation of SLn (Z)"

> "K(SLn (Z), En ) ≤ 2/n."

> "This upper bound for the Kazhdan constant for SLn (Z) was found by A. Zuk"

> "This representation contains one dimensional space of invariant vectors, however the vector"

> "The group SL2 (Z) ⋉ Z2 has relative property T , with respect to the normal"

> "subgroup Z2 with Kazhdan constant at least 1/10 (using the elementary matrices in SL2 and the basis vectors of Z2 as generating set)."

> "11n + 1152)−1 is a lower bound for the Kazhdan constant."

> "matrix (with any integer off the diagonal) moves the same vector v by at most"

> "the vector v by at most 30n2 ǫ."

> "because a generic element in SLn (Z) can not be written as a product of less"

> "than n2 elementary matrices."

> "that any matrix in SL3 (Z) can be written as a product of at most 60 elementary"

> "s(n) = 60 + 13 ln n matrices lying in some Hi"

> "Applying the result by I. Pak and A. Zuk from [7], we have that the spectral"

> "β(SLn (Z)) ≥ K(SLn (Z))2 /4 ≥"

> "β(SLn (Z)) ≤ 1/n."

> "This bound is better than the previously known one which was O(n−4 )."

> "proof of Theorem 4.1 is based to the one used by Burger in [1]6 for estimating"

> "In his paper [1], Burger attributes the idea of this proof to Furstenberg."

> "l(p) = p + 25 + 3."

> "Then H contains Zp invariant vector, provided that p ≥ 2."

> "|µv (gB) − µv (B)| ≤ 2ǫ µv (B) + ǫ2 ."

> "Similar lemma was used in [1] and in [8], but the upper bound"

> "for |µv (gB) − µv (B)| was 2ǫ. If we use that lemma we could only obtain 1/p"

> "where the final inequality follows from the facts that v is (F, ǫ) invariant vector"

> "Lemma 4.3. Let Ki = {x | 1/4 > |xi |}, then µv (Ki ) ≥ 1 − ǫ2 /2."

> "≤ (14 + 4 10)ǫ2 = (2 + 10)2 ǫ2 ,"

> "decomposes as a sum of two representations, one is trivial and isomorphic to"

> "h(n) < 90 n + 4000."

> "By the Shalom result we have h(n) ≤ 33n2 − 11n + 1152, i.e., h(7) ≤ 2692."

> "h(n) < (15 10 + 10 15) n + 60 log3/2 n + 3900 < 90 n + 4000."

> "K(SLn (Z), En ) ≥ 2/h(n) ≥ (50 n + 2850)−1 ."

> "h(n) ≤ 2(5 5 + 1)( 2 + 1) n + 22 log2 n + 350 < 2(42 n + 860),"

> "K(SLn (Z), En ) ≥ (33 n + 317)−1 ."

> "we have that ||π(g)(v) − v|| ≤ 22f (n)ǫ, where f (n) = 3(n2 − n)/2 + 51, which is"

> "where B and C are universal constants and ∆ is the number of different prime"

## Methods and evidence
- Data / setting: unitary representations of SL_n(ℤ), n ≥ 3, and of parabolic subgroups (SL_p(ℤ) × SL_q(ℤ)) ⋉ ℤ^{pq}. Projection-valued measures on dual tori 𝕋^{pq}.
- Baselines: Burger (SL₃(ℤ), relative (T) for SL₂ ⋉ ℤ²); Shalom [[shalom1999bounded]], O(n^{−2}); Żuk's upper bound √(2/n); previous Cayley-graph gap O(n^{−4}).
- Evaluation: proofs. Lemma 4.4 (sharper almost-invariance of spectral measures); two-scale region decompositions of 𝕋² (Lemma 4.6) and their p-dimensional extension (Lemma 4.7); vector systems in ℤ^k and "prime" subgroups via Dirichlet's theorem (Theorem 6.1); a recursive inequality h(n) ≤ h(n − i) + 10k(n) solved in Lemma 7.3.
- Artifacts: none.

## Limitations and caveats
- **Headline vs proof (`claims_exceed_evidence`).** The abstract's (42√n + 860)^{−1} is Theorem A′, supported only by Remark 7.5's sketch ("More detailed consideration…"). The fully written result is Theorem A, (64√n + 2850)^{−1}. Same asymptotic order, about 3 times weaker for small n.
- **Arithmetic slip in Theorem 7.4 (reader's check, [P]).** The proof's last display asserts (15√10 + 10√15)√n + 60 log_{3/2} n + 3900 < 90√n + 4000. Note 15√10 + 10√15 ≈ 86.16. The inequality fails for every n from 3 to 197,392, e.g. n = 1000 gives 7646.9 vs 6846.0. Using the exact pre-simplified bound printed just before it (with h(7) ≤ 2692), the bound exceeds 90√n + 4000 for 66 ≤ n ≤ 79,746. The supremum of (bound − 90√n) over n ≥ 7 is ≈ 4403.3. So h(n) < 90√n + 4404 holds and gives K ≥ 1/(63.64√n + 3114); "64√n + 2850" is not established for those n by the printed arithmetic. The order n^{−1/2} is unaffected. Theorem A′'s chain (Remark 7.5) does hold arithmetically for all n under either reading of the dropped radical. Check the IJAC version before citing exact constants.
- **Other internal inconsistencies.**
  - The proof of Theorem A prints (50√n + 2850)^{−1}; its arithmetic supports 64.
  - Remark 7.5 ends with (33√n + 317)^{−1}, which is neither Theorem A nor A′.
  - Shalom's constant is restated twice: as 33n² − 11n + 1152 (§2, §7.4) and as 22f(n) with f(n) = 3(n² − n)/2 + 51 (§7). The OCR of [[shalom1999bounded]] gives 1122 and ν_n ≤ ½(3n² − n) + 51; see Contradictions.
- **The Pak–Żuk conversion β ≥ K²/4 is cited, not proved, and β is undefined.** A generic conversion for the normalised walk on S is K²/(2|S|) (one generator is guaranteed to move a vector). The |S|-free form is plausible for E_n because E_n is a single orbit under automorphisms of SL_n(ℤ) (conjugation by signed permutation matrices). Averaging a near-optimal vector over those automorphisms in ⊕_w π∘w makes every generator move it equally, which gives the normalised gap ≥ K²/2 (reader's argument, [P]; to be checked against Pak–Żuk IMRN 2002).
- Theorems B and C contain unspecified universal constants B, C, so they are not explicit.
- The constants are tiny for small n: 0.00107 for n = 3. Certified SOS bounds ([[kaluba2018certifying]]) are about 200 times larger for SL₃(ℤ) (κ ≈ 0.216). Kassabov's value is the uniform-in-n asymptotics, not small-n numbers.
- arXiv v1 (2003) read, not the IJAC 2005 version.

## Relevance to the questions
- **(i) Notion.** Kazhdan constant K(G, Q) over all unitary representations (Definition 2.1), and relative Kazhdan constants for (N ⋉ H, H) (Theorems 4.1, 5.1). The spectral gap β of a Cayley graph appears only through the cited Pak–Żuk inequality β ≥ K²/4 (§3.1), and with the matching upper bound β ≤ 1/n from Żuk's vector.

  Reader's conversions for EGF (they agree with the round-1 [D] identity Re⟨Pf, f⟩ = ‖f‖² − ½ Σ αᵢ‖Uᵢf − f‖²):
  - For P the uniform average over E_n on an invariant-free representation: one-sided gap ≥ K²/(2|E_n|) = K²/(4n(n − 1)) generically, and ≥ K²/2 by the automorphism-averaging argument above (the Koopman representation on L²₀(𝕋ⁿ) is invariant under conjugation by signed permutations, since U_W intertwines).
  - **Two-sided.** For n ≥ 3, every E_ij(±1) is a commutator [E_ik(±1), E_kj(1)] of length 4. So a unit f with ‖U_E f + f‖ ≤ η for all E ∈ E_n has ‖U_E f − f‖ ≤ 4η, hence η ≥ K/4. The bottom of the spectrum is then ≥ −1 + K²/(32|E_n|), and ‖P|L²₀‖ ≤ 1 − K²/(32|E_n|) (reader's derivation, [P]). This is a norm bound, so it gives r(P) < 1, the C-30 notion.
- **(ii) Constants.**
  - K(SL_n(ℤ), E_n) ≥ (64√n + 2850)^{−1} (Theorem A, [V]; see the arithmetic caveat) and ≥ (42√n + 860)^{−1} (Theorem A′, [V], sketched).
  - K(SL_n(F_p), E_n) ≥ (31√n + 700)^{−1} (Theorem A″, [V]).
  - Upper bound √(2/n) [V].
  - Relative constant 1/(√(p + 25) + 3) for (SL_p(ℤ) ⋉ ℤ^p, ℤ^p) [V/P radical]. For p = 2 the reader reads ≥ 1/(2 + √10) ≈ 0.194 off Lemma 4.6 [P].

  **For EGF's tori of dimension d ≥ 3 (reader's derivation, [P]).**
  - The Koopman representation of SL_d(ℤ) on L²₀(𝕋^d) has no invariant vectors: every non-zero frequency has an infinite orbit. So Theorem A/A′ applies to the linear family Φ_E(x) = Ex, E ∈ E_d, uniform weights.
    - One-sided gap ≥ K²/(4d(d − 1)), or ≥ K²/2 via automorphism averaging.
    - Norm ≤ 1 − K²/(32·2d(d − 1)).
  - With arbitrary translations b_E: the affine lifts need not generate a copy of SL_d(ℤ), so the Kazhdan constant does not apply directly. [[bekka2015spectral]] Prop. 19 (‖U⁰(μ)‖ ≤ ‖U⁰(p_a μ)‖ for every probability on Aff(𝕋^d)) transfers the linear norm bound to the affine family: ‖P_aff‖ ≤ 1 − K²/(64d(d − 1)), any translations, no symmetry of the translations needed.
  - For d = 3 this is ≈ 1 − 3·10⁻⁹ with A′ (K² ≈ 1.15·10⁻⁶, divided by 384). Explicit but useless numerically. The certified SOS bound of [[kaluba2018certifying]] (normalised one-sided gap ≥ 0.27990/12 ≈ 0.0233 for the 12 elementary matrices of SL₃(ℤ)) is the practical constant for d = 3. Kassabov matters for large d and for the uniform-in-d statement.
  - **Upper bound side.** Żuk's vector, the indicator of {e₁, …, e_d} in ℓ²(ℤ^d ∖ 0), is the EGF test function f(x) = Σᵢ e^{2πi xᵢ}. It shows the one-sided gap of the uniform linear elementary family on 𝕋^d is ≤ 1/d, which is Kassabov's "β ≤ 1/n" exactly. So the gap of these families decays with d whatever the method.
  - Why this route for d ≥ 3: the stabiliser of e₁ contains SL_{d−1}(ℤ) ⋉ ℤ^{d−1}, which is non-amenable, so the "amenable stabilisers ⇒ weak containment ⇒ Kesten" route of [[shalom2000explicit]] and [[pardo2018cone]] is closed (round-1 open question in [[bekka2015spectral]]).
- **(iii) Computation.** No numerics. The method is a certified analytic lower bound on the Kazhdan constant, hence on the gap, uniformly over all representations. Żuk's vector is a test function giving the other side (upper bound on K and on the gap).
- **(iv) Lean.**
  - **Named cited Prop** `Kassabov05.thmA`. Hypotheses: n ≥ 3; π a unitary representation of SL_n(ℤ) on a Hilbert space with no non-zero invariant vector; v a unit vector. Conclusion: ∃ E ∈ E_n, ‖π(E)v − v‖ ≥ 1/(64√n + 3115). Use the reader-corrected constant, or A′'s (42√n + 860)^{−1}, labelled "sketched in source", until the journal version is checked.
  - **Provable from Mathlib** (inner-product algebra plus finite sums):
    - Kazhdan pair ⇒ one-sided bound;
    - the commutator trick ⇒ two-sided bound;
    - automorphism averaging (needs a finite group acting on the index set transitively);
    - Żuk's test-vector upper bound, a finite computation on 2n(n − 1) maps once the Fourier/Koopman lemma for linear maps of 𝕋ⁿ exists;
    - E_ij(ab) = [E_ik(a), E_kj(b)] (matrix algebra, `Matrix.stdBasisMatrix`).
  - **Carried Prop** [[bekka2015spectral]] Prop. 19 for the translations.
  - **Better for d = 3:** check an Ozawa SOS certificate ([[netzer2014kazhdan]], [[kaluba2018certifying]]) in Lean. It is a finite exact-rational identity in ℚ[SL₃(ℤ)] over 121 group elements, where the word problem is integer matrix multiplication. Then derive the one-sided bound for every invariant-free representation, including L²₀(𝕋³).

## Contradictions and tensions
- [[kaluba2018property]] Remark 5.4 cites this paper's bound as the sketched (42√n + 860)⁻¹ (Thm A′) and calls it the previous best; only (64√n + 2850)⁻¹ is proved here. kaluba2018property's certified κ ≥ √(0.157999(n−2)/(n²−n)) supersedes both for every n ≥ 3.
- [[shalom1999bounded]]: Kassabov restates Shalom's constant as (33n² − 11n + 1152)^{−1} and as 1/(22f(n)) with f(n) = 3(n² − n)/2 + 51. Shalom's OCR prints "1122" and ν_n ≤ "{3n2 - n) + 51" (i.e. ½(3n² − n) + 51), and 22·(½(3n² − n) + 51) = 33n² − 11n + 1122. Kassabov's 1152 and f(n) look like transcription slips. Shalom's own Theorem 2.6 gives the slightly better (20ν_n)^{−1}. The relative constant 1/10 and the "20ε" step agree. Mirrored in the Shalom note.
- [[kaluba2018certifying]] Table 2 quotes "Kassabov's analytic lower bounds" 0.0010721, 0.0010593, 0.0010483 and Żuk's upper bounds 0.81650, 0.70711, 0.63246 for k = 3, 4, 5. The reader recomputes exactly these from (42√k + 860)^{−1} and √(2/k). Confirmation, and it shows the community uses the sketched Theorem A′, not the fully proved Theorem A.
- [[fujiwara2017computing]] quotes "Kassabov 0.001072…" for SL(3,ℤ): the same A′ value. Confirmation.
- [[netzer2014kazhdan]] and [[kaluba2018certifying]] use the conversion κ ≥ √(2λ/|S|) (BHV Rem. 5.4.7), i.e. gap ⇒ Kazhdan. Kassabov uses the converse direction, Kazhdan ⇒ gap, as β ≥ K²/4 (Pak–Żuk). The two are not in conflict, but the KB now holds three normalisations (unnormalised Δ, normalised walk, Pak–Żuk's undefined β). lean-egf should fix one: the normalised one-sided gap of P = (1/|S|)Σ π(s).
- [[bekka2015spectral]] (open question: for d ≥ 3, is the Koopman representation tempered, and what replaces Kesten?): Kazhdan constants of SL_d(ℤ) answer the second half for families whose linear parts contain E_d. Through Prop. 19 they apply with arbitrary translations. Consistent, and complementary.

## Open questions
- Exact constants in the IJAC 2005 version: is Theorem 7.4's slip corrected, and which of (42√n + 860)^{−1} and (33√n + 317)^{−1} is the stated Theorem A′?
- Pak–Żuk's conversion: the definition of β and the exact inequality (with or without |S|), and whether it uses automorphism invariance of the generating set.
- For EGF's affine families on 𝕋^d with linear parts generating SL_d(ℤ) but not containing E_d (e.g. two generators), what explicit constant follows? Word-length conversion costs a factor of the maximal word length of E_d in the generators.

## Leads for next round
- term: "relative Kazhdan constant", "generalised elementary transformation", "vector systems", "prime subgroup", "stable range", "Kazhdan constant of SL_n(F_p)", "product replacement algorithm", "uniform Kazhdan constants".
- cited: [7] Pak–Żuk, "On Kazhdan constants and mixing of random walks", IMRN 2002 (36) 1891–1905 — the K → β conversion. [6] Lubotzky–Pak, JAMS 14 (2001) — product replacement and (T). [1] Burger, Crelle 413 (1991) — the cone argument. [2, 3] Carter–Keller (1983, 1984) — 60 elementary matrices for SL₃(ℤ). [4] Diaconis–Saloff-Coste, PTRF 105 (1996). [10] Vaserstein–Wheland (1990).
- later work: Kassabov, "Universal lattices and unbounded rank expanders" (Invent. Math. 2007); Ershov–Jaikin-Zapirain (Invent. Math. 2010); Kaluba–Nowak–Ozawa "Aut(F₅) has property (T)" (Math. Ann. 2019); Kaluba–Kielak–Nowak (Ann. Math. 2021) — certified constants for SL_n(ℤ) for all n via SOS plus symmetrisation; Netzer–Thom.
- author: M. Kassabov; I. Pak; A. Żuk; A. Lubotzky; M. Ershov; A. Jaikin-Zapirain; M. Kaluba; P. Nowak; N. Ozawa.
