# gamburd1999spectra — Spectra of elements in the group ring of SU(2)

Alex Gamburd, Dmitry Jakobson, Peter Sarnak
Journal of the European Mathematical Society 1999 (vol. 1, 51–85) · doi:10.1007/pl00011157 · `pdf/gamburd1999spectra.pdf` (published version)

**Tier: T2** — Peer-reviewed (JEMS). Its character-sum gap method was reused by Bourgain–Gamburd for SU(2) (as [[bourgain2012spectral]] says). Its "explicit gap" is only a bound on lim_{N→∞}, with an ineffective threshold N₀. Its numerics are a single uncertified MATLAB floating-point run, and §5 restates the asymptotic bound as if it held for all N.
**Relevance: 3** — Q2 (explicit gaps and the Ramanujan family on S², the Kesten floor), Q3 (harmonic truncation through the (N+1)-dimensional blocks ẑ(π_N); computing the blocks by matrix exponentials), Q1 (the gap as a two-sided norm bound per block).
**Read:** Full text: §1–§5 and the references.

## Summary
For a self-adjoint z = Σ z_g g in the group ring ℝ[SU(2)], the authors study the spectra of the finite matrices ẑ(π_N) = Σ z_g π_N(g) in the (N+1)-dimensional irreducible representations π_N = Sym^N. They define "z has a gap" as lim_{N→∞} ‖ẑ(π_N)‖ < ‖z‖ = Σ|z_g|.
- **§3 method.** Take the trace of the Chebyshev identity U_n(z/2√p) = p^{−n/2} Σ_{|ω|≤n} ω over reduced words, sum smoothly over N ~ N₀, and apply Poisson summation. This reduces a gap to counting words whose rotation angle is ≤ N₀^{−1+δ}, i.e. trace near ±2.
- **Theorem 1.1.** For generators from integral quaternions of prime norm q, with p = 2k−1 > q^{4/5}, it proves an explicit asymptotic bound. For q = 7 this gives lim ‖ẑ₇(π_N)‖ ≤ 5.83 < 6, a group that is not arithmetic, so automorphic methods (Drinfeld, LPS) do not apply.
- **§4.** The empirical eigenvalue measure of ẑ(π_N) converges to the Kesten spectral measure of the random walk on Γ_z. When Γ_z is free this is the Kesten–McKay law on [−2√(2k−1), 2√(2k−1)]. So 2√(2k−1) is a floor for lim‖ẑ(π_N)‖, and a gap needs non-amenable Γ_z.
- **§5 numerics.** For N ≈ 1000 the blocks are computed via exp(dπ_N(X_j)) with tridiagonal generators. Spacing statistics are GOE/GSE for generic triples and Poisson for the Ramanujan element z₅.

## Key points
- [V] Gap notion (norm, two-sided, asymptotic): for positive z, "has a gap" means lim_{N→∞} ‖ẑ(π_N)‖ < ‖z‖, where ẑ(π_N) is the image in the (N+1)-dimensional irreducible representation (§1, eq. (6)).
- [V] For Γ_z free (hence Zariski dense), every block satisfies spec ẑ(π_N) ⊂ (−2k, 2k) strictly. So a gap for large N upgrades to sup_{N≥1} ‖ẑ(π_N)‖ < 2k (eq. (21)), but the finitely many small N contribute only qualitatively (§3).
- [V] Theorem 1.1: take integral quaternions of prime norm q ≥ 3 satisfying conditions (I)–(II). If p = 2k−1 > q^{4/5}, then z = Σ(g_j + g_j⁻¹) has a gap, with lim_{N→∞} ‖ẑ(π_N)‖ ≤ p^{1/2}(q^{2/3}/p^{1/3} + p^{1/3}/q^{2/3}) < 2k (§1, §3).
- [V] Example: q = 7, with g̃₁ = 2−i+j+k, g̃₂ = 2−i−j+k, g̃₃ = 2+i−j+k (k = 3, six SU(2) elements). Then lim ‖ẑ₇(π_N)‖ ≤ 5.83 (< 6), i.e. normalized ≈ 0.972 (§1).
- [V] Ramanujan elements (Remark 1.2). For q ≡ 1 mod 4 with the maximal set (2k−1 = q), LPS proved ‖ẑ_q(π_N)‖ ≤ 2√q for all N ≥ 1, using Deligne. The authors call this bound optimal. "Ramanujan" means ‖ẑ(π_N)‖ ≤ 2√(2k−1) for every N ≥ 1 (§1).
- [V] z₅ (q = 5, k = 3) is built from A = (1+2i, 0; 0, 1−2i)/√5, B = (1, 2; −2, 1)/√5 and C = (1, 2i; 2i, 1)/√5, i.e. rotations about the three coordinate axes. It has the octahedral group S₄ as its symmetry group (§5).
- [P] The z₅ bound holds for every N ≥ 1, so it is a genuine explicit norm bound on all of L²_0(SU(2)): normalized ‖P‖ ≤ 2√5/6 ≈ 0.745. Through the double cover the six elements are rotations by ±θ about the x, y, z axes, with θ = 2·arctan 2 (cos θ = −3/5 by the reviewer's computation from the displayed matrices; the text says "cos ξ = 3/5", see Limitations) (§1, §5).
- [V] Kesten (§4). When supp z is symmetric, the limiting densities of states are the spectral measures of the random walk on Γ_z. Their support is contained in [−2√(2k−1), 2√(2k−1)] iff Γ_z is free, and in (−2k, 2k) iff Γ_z is not amenable. "Hence it is only for z with Γ_z not amenable that z can have a gap" (§4, eq. (47)).
- [P] Kesten floor (reviewer's consequence of Prop. 4.1 + (47) + Kesten). The empirical spectral measures μ_N(z) converge weakly to ν^{even} (N even) / ν^{odd}. These are spectral measures of the symmetric walk on Γ_z, whose top of support is 2k·ρ(Γ_z). Since return probabilities only increase under quotients of F_k, ρ(Γ_z) ≥ √(2k−1)/k.
  - Hence for every ε > 0 and every large even N, λ_max(ẑ(π_N)) ≥ 2√(2k−1) − ε. This is a bound on the top of the spectrum (one-sided), for any symmetric k-pair family, free or not.
  - Normalized: even the one-sided constant c in ⟨Pf,f⟩ ≤ c‖f‖² on L²_0(S²) must be ≥ √(2k−1)/k. For EGF's six ±π/4 rotations (k = 3) that is c ≥ √5/3 ≈ 0.745 (§1, §4).
- [V] Diophantine property (Def. 4.2, Prop. 4.3). Algebraic entries imply ‖R_m ± e‖ ≥ B^{−m} for words R_m ≠ ±e of length m, with an explicit B = (2M)^d N: N clears the denominators, M bounds all conjugates, d is the degree of the number field. The topologically generic tuple is free but not diophantine (§4).
- [V] Conjectures and open problems: (1) the measure-generic tuple has a gap; (2) possibly any z whose Γ_z acts ergodically on S² has a gap; (4) the measure-generic tuple is diophantine. The authors could not count small-rotation words "for the case of 'generic' z" (§1, §3).
- [V] Numerics (§5): ẑ(π_N) is formed through π(exp X) = exp(dπ(X)). Here dπ_N(X_1) is diagonal and dπ_N(X_2), dπ_N(X_3) are tridiagonal, and the exponentials were taken in MATLAB with Padé scaling-and-squaring. The direct construction was "too time consuming and inaccurate when N is of size 1000" (§5).
- [V] The numerics show that z̃₇ is not Ramanujan: ‖z̃(π_80)‖ = 4.5842… > 4.4721… = 2√5 (§5). This is a floating-point value from one block: a lower bound on sup_N ‖ẑ(π_N)‖, i.e. an upper bound on the gap. It is not certified.
- [V] S² is the integer-spin part: the SO(3) characters are χ_N with N = 2l, and W_{2l+1} has dimension 2l+1. L²(S²) splits into these blocks, one copy per degree l (§5, Table 1).

## Verified quotes
> "A fundamental question for a positive z (i.e. z g ≥ 0 for g ∈ G) is whether it has a gap by which we mean that"

> "Theorem 1.1. Let q ≥ 3, g1 , g2 , . . . , gk ∈ G be as above. If p = 2k − 1 > q 4/5 then z = g1 + g1−1 + . . . + gk + gk−1 has a gap, in fact"

> "satisfy the hypotheses and denoting the corresponding z by z̃ 7 we have lim N→∞ ||zb̃7 (π N )|| ≤ 5.83 (< 6)."

> "For this element it was shown in [LPS] using automorphic forms and in particular Deligne’s proof of the Ramanujan Conjectures that √ ||b z q (π N )|| ≤ 2 q for all N ≥ 1."

> "This bound is optimal (see Sect. 4). We call a general element z of the"

> "The discussion in Sect. 3 reduces the issue of a gap to estimating the number of elements in 0z (ordered suitably with word length) with trace near 2."

> "This estimation can be carried out easily for z’s constructed via integers, on the other hand doing so for the case of “generic” z (see below) has thus far eluded us."

> "it is well known [HW] that the latter has 8(q + 1) elements"

> "such a group (k ≥ 2) being free is Zariski dense in SL2 (C)."

> "So the explicit gap (36) is what we expect to hold for generic (g1 , . . . , gk ) and we now exhibit g’s satisfying (35) (or sufficiently good approximations to it)."

> "spectral measures for the random walk on 0z with respect to the symmetric set of generators g1 , g1−1 , g2 , g2−1 , . . . , gk , gk−1 (see Kesten [Kest])."

> "Moreover Kesten shows that the support of ν even (z) and ν odd (z) are contained in (−2k, 2k) iff 0z is not amenable. Hence it is only for z with 0z not amenable that z can have a gap."

> "Proposition 4.3. Let g1 , . . . , gk ∈ G ∩ M2 (Q). Then g1 , . . . , gk are diophantine."

> "Choose B = (2M)d N, then g1 , . . . , gk is diophantine with this choice of B."

> "That is to say the topologically generic (g1 , . . . , gk ) is free but not diophantine."

> "(2) With our present knowledge it is conceivable that z g has a gap as long as 0z g acts ergodically on S2 (cf. [LW])."

> "A direct computation of the matrix of b z(π N ) using the basis (11) (or variants thereof using orthogonal polynomials) turn out to be too time consuming and inaccurate when N is of size 1000. What is much better is to use matrix exponentiation as follows."

> "Thus dπ N (X j ) is skew-Hermitian with dπ N (X 1 ) diagonal and dπ N (X 2 ), dπ N (X 3 ) tridiagonal. The exponentials of these matrices were computed using MATLAB which appeals to the Pade approximation with scaling and squaring algorithm"

> "note that A, B, C in z 5 are very conveniently expressed as exp(ξX 1 ), exp(ξX 2 ), exp(ξX 3 ) with cos ξ = 3/5"

> "Recall that in Theorem 1.1 we showed that ||z̃(π N )|| ≤ 5.83 < 6. It turns out that z̃ is not a Ramanujan √ element since for example ||z̃(π80 )|| = 4.5842 . . . > 4.4721 . . . = 2 5."

> "The character table together with the character χ N , N = 2l of SO(3) (using the double cover SU(2) → SO(3)) is given in Table 1."

## Methods and evidence
- Data / setting: self-adjoint elements of ℝ[SU(2)], typically z = Σ_{j≤k}(g_j + g_j⁻¹) with Γ_z free, studied in the irreducible representations π_N. Explicit families come from integral quaternions of prime norm q (q = 5 Ramanujan, q = 7 non-arithmetic).
- Baselines: Drinfeld (gap via Jacquet–Langlands and Deligne); LPS (Ramanujan bound 2√q for arithmetic z_q).
- Evaluation: proofs for Theorems 1.1, 1.3, 1.4 and Proposition 2.1. The numerics (§5) use N ≈ 700–1100, with one random z, z₅ and z̃₇. Spacing histograms are compared to the Wigner surmise and to Poisson. There are no error bars, no interval arithmetic, and no repeated random draws beyond the "10 values of N" checks.
- Artifacts: none (MATLAB code not released). The construction of dπ_N(X_j) is given explicitly in (76)–(77), so it can be reproduced.

## Limitations and caveats
- "Explicit gap" means an explicit bound on lim_{N→∞} ‖ẑ(π_N)‖ (definition (6)). The proof holds "for N₀ large enough", with ε-losses (r₃(m) = O_ε(m^{1/2+ε}), Poisson summation with A arbitrary), so no explicit N₀ is given. sup_{N≥1} ‖ẑ(π_N)‖, which is what the norm of P on L²_0 needs, is not made explicit. It is < 2k by (21), but with no number for small N. The abstract's "explicit gap" matches the paper's own definition (6), so claims_exceed_evidence = false. A reader wanting ‖P|L²_0‖ must not read 5.83 as a bound for all N.
- §5 writes "Recall that in Theorem 1.1 we showed that ||z̃(π_N)|| ≤ 5.83 < 6" without the lim. That is stronger than Theorem 1.1 proves.
- The statement "cos ξ = 3/5" for z₅ conflicts with the displayed A = diag(1+2i, 1−2i)/√5. The SU(2) half-angle then has cos ξ = 1/√5, and the SO(3) rotation angle 2ξ has cos 2ξ = −3/5 (reviewer's computation). Recompute the rotation angle before adopting z₅ as an EGF family.
- The numerical values (‖z̃(π_80)‖ = 4.5842…, and the spectra for N ≈ 1000) are floating point with no error control. They are good leads but are not certificates.
- The Ramanujan bound for z_q is cited from LPS and not proved here. It is [V] as a quote of what GJS report, and [S] as mathematics.

## Relevance to the questions
- **(i) Notion.** The gap is a two-sided operator norm per block: lim ‖ẑ(π_N)‖ < ‖z‖, plus sup_N < 2k via strictness on each block for free (Zariski-dense) Γ_z. z is self-adjoint, so per block norm = spectral radius = max |eigenvalue|. For S², only even N = 2l occur (spherical harmonics of degree l, dim 2l+1). Then ‖P|L²_0(S²)‖ = sup_{l≥1} ‖ẑ(π_{2l})‖/2k, exactly the harmonic truncation reduction. Non-symmetric z is not considered. Kesten's theorem gives the necessary condition, non-amenable Γ_z, which shows that abelian families such as rotations about one axis (SO(2)) have no gap.
- **(ii) Constants.** All normalized by 2k.
  - z̃₇ (six SU(2) elements from 2−i+j+k, 2−i−j+k, 2+i−j+k): lim sup ≤ 5.83/6 ≈ 0.972, asymptotic only.
  - z₅ (rotations about the three coordinate axes from 1+2i, 1+2j, 1+2k): ≤ 2√5/6 ≈ 0.745 for all N ≥ 1, cited from LPS. **This is the closest analogue of EGF family (b)** (six rotations about the coordinate axes) with a fully explicit, all-degree norm bound. EGF's own ±π/4 family is not covered.
  - Kesten floor: any symmetric k-pair family has top of spectrum, and so even the one-sided constant c, ≥ √(2k−1)/k on L²_0(S²), in every large degree. For the six ±π/4 rotations that is ≥ √5/3 ≈ 0.745. It is strictly more, since the group has torsion and is not free. So the best possible gap for EGF (b), one-sided or two-sided, is < 0.255 (reviewer's derivation).
  - Theorem 1.1's general bound p^{1/2}(q^{2/3}p^{−1/3} + p^{1/3}q^{−2/3}) needs p > q^{4/5}.
- **(iii) Computation.** Method: assemble ẑ(π_N) from exp(dπ_N(X_j)), with dπ_N(X_1) diagonal and dπ_N(X_2), dπ_N(X_3) tridiagonal (eq. (77)), then diagonalize. For S² use N = 2l, which are exactly the Wigner-D blocks.
  - Side of the bound: computing one block exactly gives ‖ẑ(π_N)‖, a **lower bound on ‖P‖, i.e. an upper bound on the gap** (e.g. the z̃₇, N = 80 value shows z̃₇ is not Ramanujan). A finite set of blocks N ≤ N₀ never gives a lower bound on the gap without a tail bound for N > N₀.
  - GJS's tail bound (Theorem 1.1) is ineffective in N₀. LPS's bound (z₅) is uniform but special to arithmetic generators.
  - None of the computations is certified: plain MATLAB floating point.
  - Certification in Lean would need exact or interval entries of exp(dπ_N(X)) (closed-form Wigner-d via Jacobi polynomials, or rational rotations such as the quaternion families). It would then need a PSD certificate (e.g. LDLᵀ of cI − ẑ(π_N) or of cI + ẑ(π_N)) per block.
- **(iv) Lean.**
  - *Definitions:* π_N on homogeneous polynomials of degree N (or spherical harmonics of degree l for SO(3)); ẑ(π_N) = Σ z_g π_N(g).
  - *Provable from Mathlib:*
    1. A free (or Zariski-dense) Γ_z gives spec ẑ(π_N) ⊂ (−2k, 2k) for each N, by an irreducibility argument (Mathlib representation theory is thin here).
    2. The Chebyshev identity (22) in a group ring is pure algebra on reduced words.
    3. The Kesten floor needs Kesten's theorem, which is not in Mathlib, so carry it as a named cited Prop: for a symmetric random walk on a group generated by k elements, the spectral radius on ℓ² is ≥ √(2k−1)/k.
  - *Named cited Prop (LPS via GJS):* for q ≡ 1 mod 4 prime and the p+1 integral quaternions of norm q (up to units), ‖ẑ_q(π_N)‖ ≤ 2√q for every N ≥ 1. For q = 5 this is a six-rotation family about the coordinate axes on S² with ‖P|L²_0(S²)‖ ≤ √5/3.
  - *Named Prop (GJS Thm 1.1):* asymptotic only, so it cannot feed a certified sup over N without an explicit N₀.

## Contradictions and tensions
- [[bourgain2012spectral]] replaces GJS's character-sum/Poisson method by Littlewood–Paley + flattening, which works for all algebraic dense tuples but gives no constant. GJS give constants, but only for integral-quaternion tuples. Complementary, not contradictory.
- [[benoist2014spectral]] uses spectral radius for possibly non-symmetric μ. GJS restrict to self-adjoint z, where norm = spectral radius per block. Consistent.
- [[varju2013random]] defines the same per-block quantity (gap_r = 1 − max_{0<|v|≤r} ‖π_v(μ)‖). It cites GJS as the origin of the character-based replacement for multiplicity bounds. Consistent.
- [[parzanchevski2017super]] agrees on the z₅ / V-gates constant: the six rotations by ±2·arctan 2 about the coordinate axes have norm ≤ 2√5/6 ≈ 0.745 (LPS). It also agrees on the LPS lower bound 2√(k−1)/k for any symmetric set of k elements, the same as the Kesten floor here with 2k elements. That note leaves open whether the lower bound concerns the top of the spectrum or sup|λ|. The GJS route (weak convergence to the Kesten measure, §4) gives the **top of the spectrum**, so it constrains even the one-sided Rayleigh constant.
- Internal tension: §5's "||z̃(π_N)|| ≤ 5.83" (no lim) vs Theorem 1.1's lim_{N→∞}. Also "cos ξ = 3/5" vs the displayed matrices (see Limitations).

## Open questions
- An explicit N₀ in Theorem 1.1, which would make the q = 7 gap a certified sup_N bound once blocks N < N₀ are certified numerically.
- Is the EGF family of six ±π/4 rotations about the coordinate axes Ramanujan, or at least does it have an explicit gap? Its SO(3) entries lie in ℤ[1/√2]. The group is S-arithmetic-like and related to the Clifford+T gate set. See "golden gates" (Parzanchevski–Sarnak) in Leads.
- Does the measure-generic tuple have a gap (GJS problem (1))? Still open as far as this paper knows.

## Leads for next round
- term: "Ramanujan element"; "density of states" / "Kesten–McKay law"; "Hecke operator on S²"; "Ruziewicz problem"; "diophantine generators (noncommutative)"; "Chebyshev polynomial identity for free groups"; "golden gates" / "super golden gates"; "Wigner-D matrix exponential tridiagonal"; "Clifford+T spectral gap".
- cited: [LPS] Lubotzky–Phillips–Sarnak, Hecke operators and distributing points on S² I, II (CPAM 1986, 1987) — the Ramanujan bound used for z_q; [Dri] Drinfeld, Finitely-additive measures on S², S³ invariant with respect to rotations (1984); [Lub] Lubotzky, Discrete groups, expanding graphs and invariant measures (1994); [CV] Colin de Verdière, Distribution de points sur une sphère (Astérisque 1989); [Kest] Kesten 1959; [Sch] K. Schmidt, Amenability, Kazhdan's property T, strong ergodicity (ETDS 1981); [Sha] Shalom, Random ergodic theorems, invariant means and unitary representations; [LW] Lubotzky–Weiss, Groups and expanders (1993); [MV] Moler–Van Loan, Nineteen dubious ways to compute the exponential of a matrix.
- author: P. Sarnak, A. Gamburd, D. Jakobson; O. Parzanchevski & P. Sarnak ("Super-Golden-Gates for PU(2)", 2018) and Sarnak's letter on golden gates, possibly giving an explicit gap for π/4 (T-gate) rotation families; Carvalho Pinto–Petit or Ross–Selinger for exact synthesis over ℤ[1/√2].
- next round: search for "Lubotzky Phillips Sarnak Hecke operators sphere" (to promote the z₅ bound from [S] to [V]) and for "golden gates Clifford+T Ramanujan".
