# netzer2014kazhdan — Kazhdan's Property (T) via Semidefinite Optimization

Tim Netzer, Andreas Thom
arXiv 2014 (published Experimental Mathematics 24(3):371–374, 2015, per kaluba2018certifying ref [14]) · arXiv:1411.2488 (v1 read) · `pdf/netzer2014kazhdan.pdf`

**Tier: T1** — peer-reviewed (Exp. Math., known from kaluba2018certifying's bibliography); its SL(3,ℤ) d=2 computation is independently reproduced by fujiwara2017computing (numerical ε 0.2804) and kaluba2018certifying (λ₀ 0.28174) against its ε = 0.2805; the certification step is exact rational arithmetic with the data attached.
**Relevance: 3** — Q3 (first certified SOS lower bound on a group-Laplacian gap: the residual-absorption lemma and exact rationalisation), Q4 (the exact shape of what a Lean checker verifies), Q2 (explicit constant for SL(3,ℤ)).
**Read:** full text (7 pages, arXiv v1). The attached Mathematica file and `RootOfP.txt` were not inspected.

## Summary
Following Ozawa's criterion, the authors look for an exact identity Δ² − εΔ = Σ b_i* b_i in ℝ[SL(3,ℤ)]. Here Δ = 12 − Σ M_i is the unnormalised Laplacian of the 12 elementary matrices. Membership in the SOS cone of a finite-dimensional subspace W is equivalent to the existence of a PSD Gram matrix, so the search is an SDP feasibility problem. With W spanned by the m = 121 group elements of word length ≤ 2, Yalmip/SeDuMi found a numerical Gram matrix for ε = 0.2805. They take a square root Q of the numerical Gram matrix, round it to rationals (common denominator 10⁶), and adjust Q so every row sums to zero (so the SOS lies in the augmentation ideal). The rational residual c = (Δ² − εΔ) − b then has ‖c‖₁ ≤ 0.0225. A quantitative form of Ozawa's Lemma 2 (their Lemma 2.1) shows c + 0.09Δ is SOS. This yields Δ² − (ε − 0.09)Δ ∈ Σ², with ε − 0.09 ≥ 0.19 ≥ 1/6, all checked in exact rational arithmetic in Mathematica. The stated result is a spectral gap 1/6 for Δ, i.e. 1/72 for the random-walk operator, about 2500 times the previous analytic bound.

## Key points
- [V] Result: Δ² − (1/6)Δ is a hermitian sum of squares in ℝ[SL(3,ℤ)] for the natural 12-element generating set. This is a spectral gap 1/72 ≈ 0.014 for the random-walk operator (abstract; §2). The ".txt" renders 1/6 as "61" and 1/72 as "72".
- [V] The certified constant actually reached is larger than the stated 1/6. The SDP was run at ε = 0.2805, the residual cost 0.09, and "ǫ − 0.09 ≥ 0.19 ≥ 1/6" (§2). fujiwara2017computing reports NT's certified value as 0.1905 and the implied Kazhdan constant as 0.1783 (see that note).
- [V] Certificate size: ε = 1/6, n ≤ 121 squares, each b_i a combination of at most 121 monomials supported on elements of length ≤ 2 (§1). The basis W consists of m = 121 group elements of length ≤ 2, identity included (§2).
- [V] Gram-matrix method: a ∈ Σ²W iff a admits a **positive semidefinite symmetric Gram matrix**. The Gram matrices of a form an affine subspace, so the search is an SDP feasibility problem (§2).
- [V] Rationalisation pipeline: compute a square root of the numerical P, round it to rationals with common denominator 10⁶, adjust it so all rows sum to zero, and set P := Qᵗ Q / 10¹² (rendered "10112 Qt Q"). P is then rational and PSD by construction, and its entries sum to zero, so b lies in the augmentation ideal (§2). With a factor Q given, **no PSD test is needed**: positivity is structural.
- [V] Residual: c = a − b is hermitian, lies in the augmentation ideal, and is supported on products of at most four generators. The computed ‖c‖₁ ≤ 0.0225, and Lemma 2.1 with d = 2 makes c + 0.09·Δ SOS (§2). All final-step computations are exact rational arithmetic (§2).
- [V] Lemma 2.1 (quantitative Ozawa Lemma 2): for c ∈ ω[Γ]^h supported on products of at most 2^d generators, c + 2^{2d−1}‖c‖₁·Δ ∈ Σ²ℝ[Γ], and 2^{2d−2}‖c‖₁ suffices if S has no self-inverse elements (§2). The ".txt" prints "2d" for 2^d. The proof's iteration of the doubling inequality and the application (four generators, d = 2, factor 4 × 0.0225 = 0.09, elementary matrices not self-inverse) fix the reading as 2^d. [P] for the reading.
- [V] Previous best: Kazhdan constant 1/300 (Brown–Ozawa Thm 12.1.14), giving a gap of at least 1/15000 for the unnormalised Laplacian (via Pak–Żuk). The improvement factor is "about 2500" (§1).
- [V] Tools: Matlab + Yalmip + SeDuMi for the SDP, Mathematica for the exact verification (§1, §2).
- [V] Limits reported: attempts for Aut(F₄) and related groups failed "due to lack of computational power". The authors also doubt the certificate could have been found without a computer (§1).
- [P] Implied Kazhdan constant, derived with the BHV inequality κ ≥ √(2λ/|S|) quoted in kaluba2018certifying and fujiwara2017computing: λ = 1/6, |S| = 12 gives κ ≥ 1/6; λ = 0.1905 gives κ ≥ 0.178. The paper itself states no Kazhdan constant.

## Verified quotes
> "by showing that ∆2 − 61 ∆ is a hermitian sum of squares in the group algebra, where ∆ is the unnormalized Laplace operator with respect to the natural"

> "This corresponds to a spectral gap of 72 ∼ 0.014 for the associated random walk operator."

> "The sum of squares representation was found numerically by a semidefinite programming algorithm, and then turned into an exact symbolic representation, provided in an attached Mathematica file."

> "In our solution to Equation (1), we have that ε = 16 , n ≤ 121, and each bi a sum of at most 121 monomials in the real group ring and supported on elements of length ≤ 2 with respect to the generating set."

> "we could improve all previous bounds on the spectral gap by a factor of about 2500."

> "To the best of our knowledge, the best previously known bound for the Kazhdan constant was 1/300, see [2, Theorem 12.1.14], and this leads to a spectral gap for unnormalized Laplace operator of at least 1/15000"

> "The crucial (and straightforward) observation is that a ∈ Σ2 W if and only if a admits a positive semidefinite symmetric Gram matrix."

> "After removing multiples, this results in m = 121 group elements, including the identity matrix."

> "with ǫ = 0.2805. We used the Matlab plugin Yalmip with sdp-solver SeDuMi to find a positive semidefinite matrix P ∈ Mm (R) satisfying (2) in the group algebra R[Γ]."

> "From the numerical result P we computed a square-root, rounded to rational entries, and multiplied with a common denominator 106 ."

> "We take the matrix Q stored in ”RootOfP.txt” and change it slightly to make all rows sum to zero."

> "Thus P is a positive semidefinite matrix with rational entries, and the total sum over all entries equals zero."

> "Furthermore, each group element in the support of c is a product of at most four of our generators Mi , since each ai is a product of at most two of them."

> "We compute kck1 ≤ 0.0225. From Lemma 2.1 below applied when d = 2 we know that c + 0.09 · ∆ is a sum of squares"

> "Since ǫ − 0.09 ≥ 0.19 ≥ 61 , this finishes the proof. Note that all computations in this final step are done with Mathematica and involve rational numbers only – and are therefore exact."

> "then g is a product of at most 2d elements from S. Then c + 22d−1 kck1 · ∆ ∈ Σ2 R[Γ],"

> "If S does not contain self-inverse elements, then even"

> "it seems unlikely that this sum-of-squares representation (and maybe any other) could have been found without computer assistance."

> "Any attempt like this for groups like Aut(F4 ) and related groups has failed so far due to lack of computational power"

## Methods and evidence
- Data / setting: Γ = SL(3,ℤ), S = the 12 elementary matrices (M₁, M₂, M₃ closed under transpose and inverse). Unnormalised Δ = 12 − Σ M_i. W = span of the 121 elements of length ≤ 2.
- Baselines: The analytic Kazhdan constant 1/300 (Brown–Ozawa) and the resulting gap ≥ 1/15000. Shalom and Kassabov are cited as earlier explicit bounds.
- Evaluation (metrics, seeds, variance, held-out?): A single certified computation. Exact rational verification in Mathematica.
- Artifacts (code / data / weights): Attached "RootOfP.txt" (integer matrix) and "Sl3ZComment.nb" (Mathematica), as arXiv ancillary files per the text. Not inspected here.

## Limitations and caveats
- Single group, single generating set, single support radius (d = 2 in the sense of ball radius 2). No scaling study. The authors say Aut(F₄) was out of reach.
- The verification depends on Mathematica (closed source) and on the attached files, which were not inspected here. A third party can, however, re-run the exact check.
- Headline vs evidence: the abstract's 1/6 (1/72 normalised) is *weaker* than the 0.19 actually certified in §2. A conservative rounding, not an overclaim: `claims_exceed_evidence = false`.
- The Lemma 2.1 statement is garbled in the extracted text ("2d" for 2^d). The reading 2^d is fixed by the proof and the numbers, but anyone reusing the lemma should re-derive it.
- The certificate is uniform over all unitary representations. That is only possible because SL(3,ℤ) has (T). The method says nothing about groups without (T), such as the EGF groups.

## Relevance to the questions
- **(i) Notion.** "Δ has a spectral gap at zero": sp(Δ) ⊂ {0} ∪ [ε, ∞) in every unitary representation (§1). Since Δ = |S|(1 − P) for the uniform symmetric walk P, this is the one-sided bound ⟨Pf,f⟩ ≤ (1 − ε/|S|)‖f‖² on invariant-free representations. 1/72 is the normalised version. No statement on the −1 end of spec(P), on norm, or on radius. The measure is symmetric by construction (S = S⁻¹).
- **(ii) Constants.** SL(3,ℤ), 12 elementary matrices: Δ-gap ≥ 1/6 (stated), ≥ 0.19 (actually certified), random-walk gap ≥ 1/72. Previous analytic bound 1/15000. The paper states no Kazhdan constant; the derived one is ≥ 1/6, or 0.178 from 0.19. These are effective constants for a (T) group, not for any EGF family.
- **(iii) Computation.** SDP over the Gram matrix of the length-≤2 ball → numerical square root → rational rounding → projection to the augmentation ideal → exact rational residual → residual absorbed by Lemma 2.1 at a cost of 2^{2d−2}‖c‖₁ in the gap. **Side: a certified LOWER bound** on the Laplacian gap in every unitary representation, i.e. a certified upper bound on the top of spec(P) away from invariants. The SDP value 0.2805 is not a bound until certified; the certified value is 0.19.
- **(iv) Lean.** This paper fixes the checker's input format: (Γ with decidable equality and computable multiplication, e.g. 3×3 integer matrices; the finite list of basis elements a₁..a_m; a rational matrix Q; rational ε). The checker must prove (1) b := Σ_i (Σ_j Q_{ji} a_j)*(Σ_j Q_{ji} a_j) is SOS, which is true by construction, so no PSD test is needed; (2) c := Δ² − εΔ − b is hermitian with augmentation 0, by finite computation in `MonoidAlgebra ℚ Γ` / `Finsupp`; (3) supp c ⊆ products of ≤ 2^d generators, by exhibiting words; (4) ‖c‖₁ ≤ r by exact sum; then conclude Δ² − (ε − 2^{2d−2} r)Δ ∈ SOS. Lemma 2.1 is purely algebraic and **provable in Lean from scratch** by induction, using the SOS identity behind Ozawa's doubling inequality; no analysis library is needed. The passage from SOS to an operator inequality in a representation is the analytic part (see the ozawa2014noncommutative note). Rough cost, reviewer's estimate: 121 squares × 121² products ≈ 1.8M multiplications of 3×3 integer matrices plus rational additions. That is feasible with compiled evaluation but heavy for kernel `decide`, so a verified list-based normal form for Finsupp arithmetic would be needed. For EGF families the group-ring version is unavailable (no (T)). The transferable parts are the rational-factor-plus-residual-absorption design for finite blocks, e.g. I − P restricted to Fourier or Wigner-D blocks, where a Gershgorin or ℓ¹ bound plays Lemma 2.1's role.

## Contradictions and tensions
- Stated vs certified constant: the paper states 1/6 but certifies 0.19. [[fujiwara2017computing]] cites the certified value as 0.1905 (κ 0.1783). [[kaluba2018certifying]] describes the improvement as "three orders of magnitude"; the paper says "a factor of about 2500". The two descriptions are consistent.
- Superseded constant: [[kaluba2018certifying]] certifies λ ≥ 0.27990 at the same radius and 0.54050 at radius 3 for SL(3,ℤ); [[fujiwara2017computing]] certifies 0.278648 at radius 2. These are improvements, not contradictions. Its numerical SDP value (0.2805) agrees with theirs (0.2804, 0.28174).

## Open questions
- How large is the exact certificate (bit size of the rationals)? Would a Lean kernel check be practical, or only `native_decide` / compiled evaluation?
- Could the PSD Gram matrix be replaced by an exact LDLᵀ with nonnegative rational diagonal to cut bit size? The paper uses QᵗQ with Q rounded at 10⁻⁶.

## Leads for next round
- term: Gram-matrix method; hermitian sums of squares in group algebras; augmentation ideal projection; rounding SDP solutions to exact rational SOS (Peyrl–Parrilo style rationalisation); product replacement algorithm mixing (Lubotzky–Pak).
- cited: [9] Ozawa, the SOS criterion; [8] Netzer–Thom, "Real closed separation theorems and applications to group algebras" (Pacific J. Math. 2013); [11] Pak–Żuk, "On Kazhdan constants and mixing of random walks" (IMRN 2002) — the Kazhdan-constant-to-gap conversion; [2] Brown–Ozawa Thm 12.1.14 (the 1/300 bound); [3] Burger, "Kazhdan constants for SL(3,Z)" (Crelle 1991); [4] Kassabov, "Kazhdan constants for SL_n(Z)" (2005); [12] Shalom, bounded generation and (T); [13] Shalom, explicit Kazhdan constants; [6] Lubotzky–Pak, product replacement and (T); [16] Wolkowicz–Saigal–Vandenberghe, *Handbook of SDP*.
- author: T. Netzer, A. Thom; later rounds should look for "Netzer Real Algebraic Geometry and its Applications" (cited as [12] in kaluba2018certifying).
