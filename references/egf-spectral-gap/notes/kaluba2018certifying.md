# kaluba2018certifying — Certifying numerical estimates of spectral gaps

Marek Kaluba, Piotr W. Nowak
Journal of Groups, Complexity, Cryptology 2018 · doi:10.1515/gcc-2018-0004 · arXiv:1703.09680 (v3 read) · `pdf/kaluba2018certifying.pdf`

**Tier: T2** — peer-reviewed. Code released (MIT). Its radius-2 SL(3,ℤ) and SL(4,ℤ) results agree with the independent fujiwara2017computing; the certification argument is short and sound (exact rational projection plus interval-arithmetic residual). Not T1: the larger-radius and SL(5,ℤ) numbers are not reproduced by anyone in this KB, the validation code is not formally verified, and the table caption subtracts an unexplained solver "prec" term.
**Relevance: 3** — Q3 (the key template for turning an approximate SDP solution into a rigorous lower bound on a gap: residual lemma + rational projection + interval arithmetic), Q4 (what a checker needs), Q2 (constants for SL_n(ℤ), n = 3, 4, 5), Q1 (the gap-to-Kazhdan-constant inequality).
**Read:** full text (9 pages + 2 tables, arXiv v3). Table values were read from `pdftotext -layout` of the archived PDF because the plain `.txt` scrambles the table cells; the quoted numbers below are substrings of the `.txt`.

## Summary
The paper improves the Netzer–Thom pipeline for certifying a lower bound λ on the spectral gap of the unnormalised group Laplacian Δ_S = |S| − Σ s via Ozawa's criterion Δ² − λΔ = Σ ξ_i*ξ_i. An approximate SDP solution (λ₀, P₀) over the span of a word-length ball B_d(e,S) is turned into a certificate in five steps:
1. Take a square root Q of P₀.
2. Round Q to rationals.
3. Project each column of Q to the augmentation ideal, in exact rational arithmetic.
4. Compute the residual r = Δ² − λ₀Δ − Σ ξ_i*ξ_i, using interval arithmetic.
5. Absorb r with Ozawa's Lemma 2 in Netzer–Thom's quantitative form, giving λ(G,S) ≥ λ₀ − 2^{m(S)}‖r‖₁.

Two changes to the SDP improve accuracy: capping λ ≤ (1−δ)λ₀ and adding the constraint Σ p_ij = 0. They use a first-order ADMM solver (SCS via JuMP in Julia). Results: certified bounds for SL(2,p), SL(3,p), SL(4,p), SL(5,p) for small p, and for SL(3,ℤ), SL(4,ℤ), SL(5,ℤ) with elementary generators; for SL(3,ℤ) the Kazhdan-constant bound reaches 0.30014 at radius 3. The paper also explains why bounded-radius SOS must fail for SL(2,p) at large p, and reports heuristic solver stalls for SOut(F₃) and SOut(F₄).

## Key points
- [V] Claim: a lower bound on the spectral gap of the Laplacian on special linear groups by conic optimisation, giving a constructive computer-assisted proof of (T). Software for other finitely presented groups is provided (abstract).
- [V] Notions (§1): κ(G,S,π) = inf over unit ξ ⊥ H^π of sup_{g∈S} ‖π(g)ξ − ξ‖, with κ(G,S) the infimum over orthogonal representations. λ(G,S,π) is the spectral gap of π(Δ_S), its first nonzero eigenvalue, and λ(G,S) the infimum over representations without invariant vectors. They satisfy √(2λ(G,S)/|S|) ≤ κ(G,S) (citing BHV Remark 5.4.7).
- [V] The λ in Ozawa's identity is a lower bound for λ(G,S), and the maximal such λ equals λ(G,S) (§1). If G has (T) and V = ℝ[G], problem (2) is strictly feasible for all 0 ≤ λ < λ(G,S), with no duality gap by Slater (§2).
- [V] Residual lemma (§1): for r ∈ ω[G]^h, r + RΔ is SOS for R large. Netzer–Thom give R ≤ 2^m‖r‖₁, with m depending on the maximal word length in supp r, and χ(S) = 1 if S has elements of order 2, 2 otherwise. [P] The `.txt` renders m as "max 2wl_S(g) − χ(S)". Consistency with netzer2014kazhdan's Lemma 2.1 (c + 2^{2d−1}‖c‖₁Δ for support in products of ≤ 2^d generators, 2^{2d−2} without self-inverse generators) indicates m = 2⌈log₂ wl⌉ − χ(S). The exact formula should be re-derived from netzer2014kazhdan.
- [V] Certification pipeline (§2, "The residual", steps 1–5), ending in "which certifies λ(G,S) ≥ λ₀ − 2^{m(S)}‖r‖₁".
- [V] Validated numerics (§3): steps 2–3 must be exact rational arithmetic, because the lemma needs r exactly in the augmentation ideal. Step 4 uses interval arithmetic, and the **left end** of the resulting interval is the lower bound. Netzer–Thom and Fujiwara–Kabaya did the whole validation in rational arithmetic, which is expensive.
- [V] SDP modification (3): add λ ≤ (1−δ)λ₀ and Σ_{ij} p_ij = 0. Capping λ forces the solver to spend accuracy on P, and the sum constraint reduces the projection distance in step 3 (§3). The certified bound is "not stable with respect to δ" (§4).
- [V] SL(3,ℤ), |S| = 12, radius 2 (Table 2): λ₀ = 0.28174, (1−δ)λ₀ = 0.27990, ‖r‖₁ < 8.6·10⁻¹⁰, certified κ ≈ 0.21599 (Fujiwara–Kabaya's κ_n = 0.2155).
- [V] SL(3,ℤ), radius 3: λ₀ = 0.54197, (1−δ)λ₀ = 0.54050, κ ≈ 0.30014 (Table 2).
- [V] SL(4,ℤ), |S| = 24: λ₀ = 1.31686, (1−δ)λ₀ = 1.31500, κ ≈ 0.33103 (FK 0.3285). SL(5,ℤ), |S| = 40: λ₀ = 2.6877, (1−δ)λ₀ = 2.65000, ‖r‖₁ < 2.0·10⁻⁴, κ ≈ 0.36400 (Table 2). [P] As normalised random-walk gaps λ/|S| these are ≈ 0.045, 0.055 and 0.066, derived.
- [V] Comparison (Table 2 caption): Kassabov's analytic lower bounds for SL(k,ℤ) are 0.0010721, 0.0010593, 0.0010483 and Żuk's upper bounds 0.81650, 0.70711, 0.63246 (k = 3, 4, 5).
- [V] κ in the tables is "a down-rounded numerical approximation of our certified bound". The certified inequality is λ > (1−δ)λ₀ − prec − 2^{m(S)}‖r‖₁ (Table 1 caption).
- [V] Obstruction (§2): for SL(2,p), for every d there is a prime p such that no SOS decomposition over B_d(e,S) exists. Otherwise it would lift to SL(2,ℤ), which lacks (T). In particular no positive estimate over B₂ for p > 7.
- [V] Scaling (§2): dim V and the error term both grow exponentially with d. Experiments go up to d ≤ 5 (SL(2,p) up to 7). SL(5,ℤ) has n = 1,256,642 variables and m = 1,756,344 constraints and converged in 15 hours (§4).
- [V] Heuristic (§4): on SOut(F₃) (no (T)) and SOut(F₄) the solver stalls at d = 2. The authors read this as suggesting Δ² − λΔ is not decomposable over B₂, and as heuristic support for the belief that Aut(F₄) lacks (T).
- [V] SL(2,19): certified gap 0.245 at d = 5. B₁₄ saturates SL(2,19), so SDP cannot do better (§4).
- [V] Software: Julia + SCS via JuMP, MIT licence, https://git.wmi.amu.edu.pl/kalmar/ (§4).

## Verified quotes
> "We establish a lower bound on the spectral gap of the Laplace operator on special linear groups using conic optimisation."

> "Software for such optimisation for other finitely presented groups is provided."

> "Analogously to κ(G, S ) we define λ(G, S, π) as the spectral gap of π(∆S ); i.e., its first non-zero eigenvalue, and λ(G, S ) as the infimum of λs over all representations π without non-zero invariant vector."

> "The spectral gap is related to Kazhdan constant of (G, S ) by the inequality (see [1, Remark 5.4.7])"

> "It is clear that λ in the theorem is a lower bound for λ(G, S ), and in fact the maximal such λ is equal to λ(G, S ), although we will not use the equality."

> "Lemma 2 (Ozawa). Suppose that r ∈ ω[G ]h . Then r + R ∆ ≥ 0, i.e. admits a sum-of-squares decomposition for R large enough."

> "and χ(S ) = 1 if S contains elements of order 2, or χ(S ) = 2 otherwise."

> "If G has property (T) and V = R[G ], then problem (2) has solutions for all 0 ≤ λ < λ(G, S ) and is thus strictly feasible."

> "Compute Q = Re( P0 ): the real part of square root of P"

> "project the floating-point matrix Q to a close, rationalvalued one"

> "which certifies λ(G, S ) ≥ λ0 − 2m(S ) krk1 ."

> "While steps 2 and 3 must necessarily be performed in exact rational arithmetic to apply Lemma 2 (or its quantitative version), there is no need to continue calculations with rationals afterwards."

> "After making suitable adjustments of Q in rational arithmetic, we turn in step 4 to interval arithmetic"

> "As the the aim of the procedure is to compute the lower bound for λ(G, S ), the left end of the resulting interval can be used as such a bound."

> "Netzer and Thom [14] (as well as Fujiwara and Kabaya [6]) performed the whole validation step in rational (i.e. exact) arithmetic."

> "Constraining λ from above forces the solver to increase accuracy of P rather than over-estimating λ"

> "The certified bound is not stable with respect to δ"

> "0.28174 0.27990 2.1·103 1·10−12 8.6·10−10" — §4 Table 2, SL(3,Z) d=2: λ0, (1−δ)λ0, tSDP, prec, ‖r‖1 (row read with pdftotext -layout)

> "0.21599" — §4 Table 2, SL(3,Z) d=2: certified κ

> "0.54197 0.54050" — §4 Table 2, SL(3,Z) d=3: λ0, (1−δ)λ0

> "0.30014" — §4 Table 2, SL(3,Z) d=3: certified κ

> "1.31686 1.31500" — §4 Table 2, SL(4,Z): λ0, (1−δ)λ0

> "0.3285 0.33103" — §4 Table 2, SL(4,Z): κn (Fujiwara–Kabaya), κ (this paper)

> "2.6877 2.65000 5.5·104 2·10−8 2.0·10−4 0.36400" — §4 Table 2, SL(5,Z): λ0, (1−δ)λ0, tSDP, prec, ‖r‖1, κ

> "The analytical lower bounds for κ(SL(k, •), E (n)) of [10] are: 0.0013268, 0.0013123 and 0.0012999 (for SL(k, p)) and 0.0010721, 0.0010593 and 0.0010483 (for SL(k, Z)) for k = 3, 4, 5, respectively; The upper bounds derived by Żuk ( [18]) are 0.81650, 0.70711 and 0.63246 for k = 3, 4, 5, respectively."

> "κ is a down-rounded numerical approximation of our certified bound – due to numerical accuracy of the solver we certify λ > (1 − δ)λ0 − prec − 2m(S ) krk1 ;"

> "for every d there exists a prime p such that no decomposition ... is attainable for ξ i ∈ 〈B d ( e, S )〉."

> "Thus a decomposition of ∆2 − λ∆ obtained for SL(2, p) would lift to a similar decomposition for SL(2, Z), which is a contradiction."

> "Due to the growth of G , the dimension of V grows exponentially with d , thwarting any attempts of numerical solution, except for small groups. Moreover, the error term grows exponentially with d as well obstructing bound certification, even if the numerical optimisation was successful."

> "While the solver on SL(5, Z) achieved convergence (in 15 hours), on SOut(F3 ) the solver stalled"

> "This suggests that ∆2 − λ∆ is not decomposable (for any λ) into sum of squares of elements in 〈B2 ( e, S )〉."

> "For d = 5 we obtain certified lower bound on the spectral gap of 0.245"

> "The source code used to perform computations is licensed under MIT license and accessible at https://git.wmi.amu.edu.pl/kalmar/."

> "The SDP solver employed is SCS [15] through the J U MP modelling language [5]."

## Methods and evidence
- Data / setting: SL(2,p) (|S| = 4) and SL(3,p), SL(4,p), SL(5,p) for small p. SL(3,ℤ), SL(4,ℤ), SL(5,ℤ) with elementary matrices E(n) (|S| = 12, 24, 40). Support V = span B_d(e,S), d ≤ 5 (7 for SL(2,19)). SOut(F₃) and SOut(F₄) as heuristic stress tests.
- Baselines: Kassabov's analytic bounds; Żuk's upper bounds; Fujiwara–Kabaya numerical bounds (column κ_n); Netzer–Thom.
- Evaluation (metrics, seeds, variance, held-out?): Tables report |B_{2d}|, number of SDP variables and constraints, wall times, solver precision, the ‖r‖₁ bound, and κ. One run per configuration (deterministic solver). Sensitivity to δ is noted but not tabulated.
- Artifacts (code / data / weights): Julia code, MIT, at git.wmi.amu.edu.pl/kalmar (not inspected). Pipeline: (i) ball and multiplication table, which may come from GAP; (ii) SDPs (2)/(3); (iii) certification.

## Limitations and caveats
- The certificate is not formally verified. Its soundness rests on the authors' Julia code and on the interval-arithmetic library being correct; the user must also trust the word-length/support computation that sets m(S).
- The table caption's certified inequality subtracts a solver "prec" term, which the main text does not explain. The κ column is a "down-rounded numerical approximation" of the certified bound, not the interval output itself. The tables never show the certified λ directly. [P] κ = √(2λ/|S|) reproduces each κ from (1−δ)λ₀, e.g. √(2·0.5405/12) = 0.30014 and √(2·2.65/40) = 0.36400, so the residual cost is below table resolution.
- The plain-text extraction scrambles the tables. The numbers here were matched against `pdftotext -layout`.
- The m(S) formula is garbled in the extraction; see Key points.
- Abstract vs results: consistent (n = 3, 4, 5 over ℤ plus finite fields). `claims_exceed_evidence = false`.
- Scope: universal (all-representation) gaps for (T) groups only. The SL(2,p) argument shows that fixed-radius SOS cannot certify gaps that are uniform in p, even though SL(2,p) with E(2) is a known expander family. The certificate inherits SL(2,ℤ)'s lack of (T).

## Relevance to the questions
- **(i) Notion.** λ(G,S) is the infimum over representations without invariant vectors of the first nonzero spectral value of π(Δ_S). For uniform symmetric S this is the one-sided bound ⟨Pf, f⟩ ≤ (1 − λ/|S|)‖f‖² on invariant-free representations: the `EGF.HasBGSpectralGap` shape, uniformly in π. The Kazhdan constant follows from it: κ ≥ √(2λ/|S|), one direction only (cited, BHV Rem. 5.4.7). The −1 end of spec(P), ‖P‖ on L²₀ and the spectral radius are not addressed, and only symmetric S is treated.
- **(ii) Constants.** Effective lower bounds (unnormalised λ; Kazhdan κ). The λ values below are the printed (1−δ)λ₀; the certified bound is this minus prec + 2^m‖r‖₁ (caption of Table 1, quoted above); for SL(3,ℤ) at d = 2 it is 0.279899996 by kaluba2018property §5.1 and Definition 4.8 (corrected 2026-12-23):
  - SL(3,ℤ): λ ≥ 0.27990 (d = 2, κ 0.21599) and 0.54050 (d = 3, κ 0.30014).
  - SL(4,ℤ): λ ≥ 1.31500 (κ 0.33103).
  - SL(5,ℤ): λ ≥ 2.65000 (κ 0.36400).
  - SL(2,19): 0.245 (d = 5).

  None concerns an EGF family.
- **(iii) Computation.** SDP (ADMM/SCS) → exact rational rounding and augmentation-ideal projection → interval-arithmetic residual → Lemma 2 absorption. **Side: a certified LOWER bound on the Laplacian gap** (the left end of an interval), valid in every orthogonal representation. The uncertified SDP value λ₀ can overshoot the best value attainable on V; that is the authors' reading of the δ instability. It is not a bound of either kind until certified.
- **(iv) Lean.** This is the template for a "numerical certificate → rigorous bound" pipeline. A Lean checker could split it the same way, with a cleaner trust boundary. (1) An exact rational part checked in Lean: rational Q, augmentation-ideal columns, Σξ_i*ξ_i SOS by construction. (2) A residual part: an ℓ¹ bound on r = Δ² − λΔ − Σξ_i*ξ_i. In Lean either compute r exactly over ℚ, as Netzer–Thom did, which avoids trusting interval code but costs time and space, or verify an interval/dyadic enclosure with a verified interval library. (3) The algebraic residual lemma, provable from scratch. (4) The analytic transfer SOS ⇒ operator inequality ⇒ one-sided Rayleigh bound, needing Mathlib's positivity of T†T and the C*-order on E →L E (see the ozawa2014noncommutative note). For EGF families the group-ring certificate cannot exist, because the groups lack (T). The SL(2,p) argument is the general obstruction: any bounded-support certificate for one representation family would lift to the free cover. What transfers is the **design**: rational factor, exact projection, interval residual, residual absorbed by a known-positive operator. Applied blockwise (Fourier modes on T^d; Wigner-D blocks ℓ ≤ L on S²), it certifies a lower bound on the gap of I − P per block. The tail ℓ > L still needs a separate analytic argument.

## Contradictions and tensions
- [[fujiwara2017computing]]: independent, near-simultaneous work on the same problems. Where they overlap (SL(3,ℤ) and SL(4,ℤ) at d = 2, SL(n,p)), this paper's κ is equal or slightly higher (0.21599 vs 0.2155; 0.33103 vs 0.3285), consistent with its better residual control. FK could not reach SL(5,ℤ), which this paper does. These are improvements, not a disagreement.
- [[netzer2014kazhdan]]: describes NT's improvement as "three orders of magnitude"; NT says "about 2500". The two agree. The residual-lemma constant here (2^{m(S)}) should match NT's Lemma 2.1; the extraction is garbled, see Key points.
- [[ozawa2014noncommutative]]: consistent. Equality of the supremum of SOS-λ with λ(G,S) is stated correctly, at the level of the supremum.
- [[varju2013random]], [[gamburd1999spectra]], [[bekka2015spectral]]: these agree that a finite, certifiable block computation, e.g. a PSD/LDLᵀ certificate per Wigner-D or Fourier block, certifies a gap for one fixed representation only together with a tail bound. The group-ring SOS route avoids the tail only because it certifies every representation at once, which needs (T). The SL(2,p) lifting argument here is the precise reason the route fails without (T). These are consistent observations, not contradictions.

## Open questions
- What exactly is the "prec" term in the certified inequality, and is it needed if the residual is computed rigorously? This matters for a Lean re-check.
- Would a Lean or verified-interval re-check of the published SL(3,ℤ) d = 3 certificate be feasible? |B₆| = 154,446 support elements, 390,287 SDP variables.
- Is there a relative or representation-specific analogue? For example, certify π(Δ² − λΔ) ≥ 0 for one Koopman representation using SOS plus elements of ker π, or a relative-(T) pair such as (SL₂(ℤ)⋉ℤ², ℤ²). The paper does not consider this.

## Leads for next round
- term: validated numerics / interval arithmetic (Tucker); ADMM first-order SDP solvers (SCS); multiplication table of a word-length ball; Lasserre hierarchy (radius d as filtration level); "certified bound" vs "numerical bound"; spectral gap of SL(n,F_p) Cayley graphs; Kazhdan constants of SOut(F_n)/Aut(F_n).
- cited: [14] Netzer–Thom (Exp. Math. 24(3) 2015); [6] Fujiwara–Kabaya; [16] Ozawa (JIMJ 15(1) 2016); [19] W. Tucker, *Validated Numerics* (Princeton 2011); [15] O'Donoghue–Chu–Parikh–Boyd, SCS (JOTA 2016); [10] Kassabov, Kazhdan constants for SL_n(Z) (2005); [8] Hadad, uniform Kazhdan constants (J. Algebra 2007); [18] Shalom, bounded generation and (T) (IHÉS 1999); [4] Burger, Kazhdan constants for SL(3,Z) (1991); [12] Netzer, *Real Algebraic Geometry and its Applications* (arXiv 1606.07284); [11] Lasserre 2001; [1] BHV Remark 5.4.7.
- author: M. Kaluba, P. W. Nowak, D. Kielak, N. Ozawa, P. Mizerka. Follow-ups not cited here but natural next targets: Kaluba–Nowak–Ozawa "Aut(F5) has property (T)"; Kaluba–Kielak–Nowak "On property (T) for Aut(F_n) and SL_n(Z)"; the Julia package `PropertyT.jl`. Search for these by name.
