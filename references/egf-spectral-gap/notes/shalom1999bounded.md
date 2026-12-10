# shalom1999bounded — Bounded generation and Kazhdan's property (T)

Yehuda Shalom
Publications mathématiques de l'IHÉS 90 (1999) 145–168 · doi:10.1007/bf02698832 · `pdf/shalom1999bounded.pdf`

**Tier: T1** — peer-reviewed at a top venue (Publ. IHÉS) with complete, elementary proofs. The relative-(T) step reproduces Burger's 1991 argument, and the whole scheme (relative (T) plus bounded generation) is restated, reused and sharpened by [[kassabov2005kazhdan]] in this KB. Later certificate papers use it as the baseline. The archive is an OCR of the Numdam scan: displayed formulas are garbled, so several constants are recorded as [P] readings, not [V].
**Relevance: 3** — Q2: the first explicit constants for the relative property (T) of (SL₂(ℤ) ⋉ ℤ², ℤ²) (ε = 1/10) and Kazhdan constants for SL_n(ℤ), n ≥ 3. Q2/Q4: Burger's four-cone lemma, which (reader's derivation) gives an elementary, explicit, formalizable one-sided gap for affine families on 𝕋² with arbitrary translations. Q1: Kazhdan pairs and the "moved by < 1 ⇒ invariant vector" lemma.
**Read:** full text (OCR of the Numdam scan; prose legible, formulas partly garbled).

## Summary
The paper proves property (T) with explicit Kazhdan constants for SL_n(R), n ≥ 3, over any commutative ring R that is boundedly elementary generated and has a finitely generated dense subring. Two ingredients combine. The first is relative property (T) for SL₂(R) ⋉ R² with explicit constants: for R = ℤ (Theorem 2.1, originally Burger's), the eight elements T^±, S^± (elementary matrices with ±1 above and below the diagonal) and (±1, 0), (0, ±1) ∈ ℤ² form a relative Kazhdan set with constant 1/10. The proof restricts the representation to ℤ², takes the spectral measure on the dual torus 𝕋², localises it near 0 using the ℤ² generators, linearises near 0, and contradicts Burger's lemma that no finitely additive probability on ℝ² ∖ {0} is 1/4-almost invariant under T^±, S^± (Lemma 2.2, an eight-cone argument). The second ingredient is bounded generation: every matrix in SL_n(ℤ) is a product of at most ν_n elementary matrices (Carter–Keller), and each elementary matrix sits in a copy of SL₂(ℤ) ⋉ ℤ², which gives the constant (20ν_n)^{−1} (Theorem 2.6) through a "moved by at most 1 ⇒ invariant vector" lemma (Lemma 2.5). Section 3 extends relative (T) to polynomial rings by an induction on a valuation (Lemma 3.3, constant 1/5). Section 4 derives corollaries: finite and compact rings, Laurent series, loop groups SL_n(C(S¹)).

## Key points
- [V] Definition 1.1: v is (K, ε)-invariant if ‖π(g)v − v‖ < ε‖v‖ for all g ∈ K. A pair (K, ε) are Kazhdan constants when every representation with a (K, ε)-invariant vector has a non-zero invariant vector (§1).
- [V] Theorem 2.1 (Burger, re-proved). Let T^± and S^± be the elementary matrices with ±1 above and below the diagonal, and a^± = (±1, 0), b^± = (0, ±1) ∈ ℤ². Let F be these 8 elements of G = SL₂(ℤ) ⋉ ℤ². If π has an (F, 1/10)-invariant unit vector, then π has a non-zero ℤ²-invariant vector (§2). The proof sets ε = 1/10. The OCR renders the threshold in the statement as "1 /' \G", and the proof's "Set £=1/10" fixes the reading.
- [V] Proof structure of Theorem 2.1 (§2). Restrict π to ℤ² and take the projection-valued measure P on 𝕋² = ℤ²^, with SL₂(ℤ) acting through the adjoint. Then: (Claim 1) the ℤ² generators force most of the mass of μ_v into X = (−1/4, 1/4)²; (Claim 2) |μ_v(gB) − μ_v(B)| ≤ 2ε for g ∈ {T^±, S^±}; normalising μ_v|X gives a measure ν on X ∖ {0} with |ν(gB) − ν(B)| ≤ 21/99 < 1/4. Since gX ⊂ (−1/2, 1/2)² for the linear action, ν can be read as a measure on ℝ² ∖ {0}, contradicting Lemma 2.2.
- [V] Lemma 2.2 (Burger, [Bur §4]). For every finitely additive probability ν on the Borel sets of ℝ² ∖ {0} there are a Borel set Y and g ∈ {T^±, S^±} with |ν(gY) − ν(Y)| ≥ 1/4 (§2). Proof: the lines x = ±y, x = 0, y = 0 cut ℝ² ∖ {0} into 8 half-open cones, identified in antipodal pairs A, B, C, D. Four inclusions of the form g(A∪B) ⊂ A, g(A∪B) ⊂ B, g(D∪C) ⊂ D, g(D∪C) ⊂ C force each of ν(A), …, ν(D) below 1/4, contradicting ν(A ∪ B ∪ C ∪ D) = 1.
- [P] Reader's check of Lemma 2.2 (not in the text, which prints the inclusions garbled). With A = {0° ≤ θ < 45°}, B = [45°, 90°), C = [90°, 135°), D = [135°, 180°) (each with its antipode): [[1,1],[0,1]](A∪B) ⊂ A, [[1,0],[1,1]](A∪B) ⊂ B, [[1,−1],[0,1]](C∪D) ⊂ D, [[1,0],[−1,1]](C∪D) ⊂ C. Verified by hand from the linear inequalities x > 0, y ≥ 0 (resp. x ≤ 0, y > 0). Every step is a sign condition on integer or real vectors.
- [V] Corollary 2.3: if v is a unit vector that is (F, ε/20)-invariant, then ‖π(g)v − v‖ ≤ ε for every g ∈ ℤ². Proof: split v = v₀ + v₁ (ℤ²-invariant part and its orthogonal complement, both G-invariant since ℤ² is normal) and apply Theorem 2.1 to v₁ (§2).
- [V] Lemma 2.4: for n ≥ 3, every elementary matrix of SL_n(ℤ) lies in a copy of SL₂(ℤ) ⋉ ℤ² embedded in SL_n(ℤ) (for n = 3, the four maximal parabolics). The same holds over any commutative ring (§2).
- [V] Lemma 2.5: if ‖π(g)v − v‖ ≤ 1 for all g ∈ G for some unit v, there is a non-zero G-invariant vector. The proof is the circumcentre of the orbit (a CAT(0) argument). The text notes the threshold 1 may be replaced by any value below √2 (§2).
- [V] Theorem 2.6: for n ≥ 3, the n² − n elementary matrices with 1 off the diagonal form a Kazhdan set of SL_n(ℤ) with constant (20ν_n)^{−1}, where ν_n is the bounded-generation length. "By [CK]", ν_n ≤ ½(3n² − n) + 51 (§2). [P] numeric reading: n = 3 gives ν₃ ≤ 63 and (20ν₃)^{−1} ≥ 1/1260 ≈ 7.9·10⁻⁴ (reader's arithmetic).
- [V] Corollary 1 (introduction): an explicit constant of the form (33n² − 11n + 1122)^{−1} for SL_n(ℤ) with the elementary matrices with 1 off the diagonal (§1). [P] The OCR prints "(33yz 2 — 1 1 n + 1122)". The reading 33n² − 11n + 1122 = 22·(½(3n² − n) + 51) is consistent with the Main Theorem's factor 22^{−m−1} at m = 0 and with [[kassabov2005kazhdan]]'s restatement (which prints 1152; see Contradictions). Corollary 1's constant is weaker than Theorem 2.6's (20ν_n)^{−1}.
- [V] Upper bound (Żuk, reported here): the optimal Kazhdan constant of SL_n(ℤ) for these generators is at most √(2/n), shown with the natural representation on ℓ²(ℤⁿ ∖ {0}) and the characteristic function of the n standard basis vectors. The paper calls closing the gap between O(n^{−2}) and O(n^{−1/2}) of interest (§1). [P] The radical is garbled ("^ / 2 / n"); [[kassabov2005kazhdan]] prints the same bound.
- [V] The only representation-theoretic tool for SL_n(ℤ) is the spectral theorem for unitary representations of discrete abelian groups; no induced representations appear (§1).
- [V] Theorem 3.1 / Lemma 3.3: relative (T) passes from R to R[t] with explicit constants. The key lemma is a three-region valuation argument with constant 1/5 on the "Laurent" dual of R[t]² (§3). Theorem 3.4 gives constants of the form 2·22^{−m−1} (OCR-garbled, [P]) for ℤ[x₁..x_m].
- [V] Main Theorem: for n ≥ 3, if ν_n(R) < ∞ and m elements generate a dense subring, then SL_n(R) has (T) with an explicit constant built from ν_n(R)^{−1} and 22^{−m}. The OCR of the exact exponent is garbled; [P] reading ν_n(R)^{−1}·22^{−m−1} with α₀ = 1 (Corollary 3.5's normalisation) (§1, §3).
- [P] Nothing about the torus 𝕋², the Koopman representation, averaging operators, spectral radii or non-symmetric measures appears. The paper concerns Kazhdan pairs only (whole text).

## Verified quotes
> "We begin with a detailed analysis of the relative property (T) for the semi-direct"

> "The following result was proven by Burger in"

> "However, our proof does not involve any analysis on an"

> "the elementary matrices with ±1 above and"

> "8 elements, embedded naturally in G=SL2(Z) ix Z2."

> "containing a vector which is (F, 1 /' \G)-invariant (see Definition 1.1). Then ^ contains a non-^ero"

> "Set £=1/10 and let us assume that"

> "For every Borel set B C T2 and g C {T^ S± }, one has:"

> "=21/99 < 1/4"

> "Let v be a finitely additive probability measure defined on the Bore I sets"

> "Then there exists a Borel set Y C R2 - { 0 } and g € { T^ S± }, such that"

> "The result is proved in [Bur, §4]."

> "Consider the disjoint partition of R2 — { 0 } into 8 regions, formed by the lines"

> "However v(A) + v(B) + v(C) + v(D) = v(A U B U C U D) = 1, a contradiction."

> "be the subset of 8 elements as defined in Theorem 2.1. If v e S^S is a unit vector which is"

> "(F, e/20)-invariantfor some £ > 0^, then for every g € Z2 one has"

> "Since Z2 is normal in G, both subspaces are G-invariant."

> "belongs to some copy of a subgroup isomorphic to 7?, contained naturally in the semi-direct"

> "by any value smaller than ^/2), but we include a proof for completeness."

> "Then the group SL^(Z) has property (T), with (20v^-1 as a Ka^hdan"

> "Vn ^ ^{3n2 - n) + 51.;"

> "Corollary 1. — The value £=(33yz 2 — 1 1 n + 1122)"

> "for the set of all elementary matrices with 1 off the diagonal."

> "by A. Zuk, is that the optimal Kazhdan constant for SL^(Z) (with the above generators)"

> "easily by considering the natural representation on ^(Z^ — { 0 } ) , and the action on"

> "the characteristic function of the set of n "standard basis" unit vectors."

> "compact and even infinite dimensional rings, and an explicit lower bound 0(n~2)"

> "No induced representations appear in our approach, and the only"

> "tool used from representation theory is the spectral theorem for representations of"

> "discrete abelian groups (recalled in the proof)."

> "If g is any elementary matrix"

> "||Llo(§B) — |Llo(B)[ < 2 - 1 / 1 0 = 1 / 5 ."

> "Corollary 1 follows from the Main Theorem using the bounds on Vn in [GK]."

## Methods and evidence
- Data / setting: unitary representations of SL₂(R) ⋉ R² and SL_n(R), n ≥ 3, R a commutative (topological) ring; R = ℤ in §2.
- Baselines: Burger [Bur] (relative (T) for SL₂(ℤ) ⋉ ℤ², partial results for SL₃(ℤ)); Shalom [Sh1] = [[shalom2000explicit]] (lattice constants via fundamental domains, called "much less satisfactory" here); Kazhdan (existence only).
- Evaluation: proofs. Tools: the spectral theorem for discrete abelian groups (projection-valued measure on the dual), Burger's cone lemma (Lemma 2.2), a valuation version (Lemma 3.3), bounded elementary generation (Carter–Keller [CK], Adian–Mennicke [AM], Tavgen), and the circumcentre lemma (Lemma 2.5).
- Artifacts: none.

## Limitations and caveats
- OCR quality. Matrices, exponents and some constants are garbled (Theorem 2.1's threshold, Corollary 1, Theorem 3.4, Main Theorem, Corollaries 2 and 4). Only legible runs are quoted. Readings of garbled constants are [P], cross-checked against [[kassabov2005kazhdan]]'s restatement where possible.
- The constants are very small: (20ν_n)^{−1} ≈ 7.9·10⁻⁴ for n = 3 (reader's arithmetic). The author says the O(n^{−2}) bound leaves a gap to Żuk's O(n^{−1/2}); [[kassabov2005kazhdan]] closes it.
- Theorem 2.1 is a relative-(T) statement for the discrete pair (SL₂(ℤ) ⋉ ℤ², ℤ²): its Kazhdan set must contain the ℤ² generators (Claim 1 uses them to localise the spectral measure near 0). It does not by itself say anything about a representation of SL₂(ℤ) alone, such as the Koopman representation on L²₀(𝕋²). See Relevance (i)–(ii) for what transfers and how.
- Abstract vs body: the archived "abstract" field in the KB is Numdam boilerplate, not an abstract. The introduction's claims (Main Theorem, Corollaries 1–5, O(n^{−2})) are all proved in §§2–4. No overstatement found, so `claims_exceed_evidence = false`.
- The paper treats Kazhdan pairs only. Converting to averaging-operator bounds (one-sided, norm, radius) is left to the reader; see Relevance.

## Relevance to the questions
- **(i) Notion.** Kazhdan pairs (K, ε) for property (T) and for relative property (T) of (G, N), where "no (F, ε)-invariant vector" holds on the orthogonal complement of the N-invariant vectors (Theorem 2.1, Corollary 2.3). There is no averaging operator, no norm and no spectral radius in the paper.

  Implications used:
  - Kazhdan pair ⇒ invariant vectors via bounded generation (Theorem 2.6).
  - Orbit moved by ≤ 1 (any value < √2) ⇒ invariant vector (Lemma 2.5).

  Reader's conversion, not in the paper (it agrees with the round-1 [D] identity in the [[conze2013ergodicity]] note): for P = Σ αᵢ π(gᵢ),
  - Re⟨Pf, f⟩ = ‖f‖² − ½ Σ αᵢ ‖π(gᵢ)f − f‖²;
  - so a Kazhdan pair ({gᵢ}, κ) on the invariant-free part gives the one-sided bound Re⟨Pf, f⟩ ≤ (1 − ½ minᵢ αᵢ κ²)‖f‖², i.e. 1 − κ²/(2|S|) for uniform weights.

  This is exactly lean-egf's `HasBGSpectralGap` shape. It holds for non-symmetric families too, because only real parts enter. It says nothing about ‖P‖ or r(P) for periodic families.
- **(ii) Constants.**
  - Relative (T) of (SL₂(ℤ) ⋉ ℤ², ℤ²): set F = {T^±, S^±, (±1, 0), (0, ±1)}, ε = 1/10 [V] (Theorem 2.1). The generator Sᴮᵘʳᵍᵉʳ is the lower unipotent [[1,0],[1,1]], not EGF's rotation S = [[0,−1],[1,0]].
  - Corollary 2.3: (F, ε/20)-invariance ⇒ every element of ℤ² moves v by ≤ ε [V].
  - SL_n(ℤ), n ≥ 3, elementary matrices with 1 off the diagonal: (20ν_n)^{−1} with ν_n ≤ ½(3n² − n) + 51 [V] (Theorem 2.6). Corollary 1's printed form is (33n² − 11n + 1122)^{−1} [P reading].
  - Upper bound √(2/n) (Żuk) [V/P, radical garbled].
  - All constants are effective.

  **What this gives for EGF's torus families. This is the reader's derivation, flagged [P]; it is not in the paper.**
  1. *Relative (T) does not apply as stated.* ℤ² acts trivially on 𝕋² = ℝ²/ℤ². EGF's translations bᵢ are reals mod ℤ², so EGF's affine maps generate a subgroup of SL₂(ℤ) ⋉ 𝕋² (compact translations), not of SL₂(ℤ) ⋉ ℤ². One can make L²(𝕋²) a representation of SL₂(ℤ) ⋉ ℤ² by letting ℤ² act by multiplication by characters e_n. It has no ℤ²-invariant vectors (Lebesgue has no atoms), so Theorem 2.1 says some element of F moves f by ≥ 1/10. But four of the eight elements of F are multiplication operators, which are not EGF moves, so this bounds nothing about P.
  2. *What does transfer is the second half of the proof: the dual picture.* The spectral measure of the full translation group 𝕋² acting on L²(𝕋²) is the Fourier decomposition: P(B) is the projection onto frequencies in B ⊂ ℤ². For any affine Φ(x) = Ax + b, the Koopman operator maps e_k to e^{2πi k·b} e_{Aᵀk}. The phases commute with the frequency projections, so Shalom's Claim 2 holds verbatim: |ν_f(A^{−T}B) − ν_f(B)| ≤ 2‖f∘Φ − f‖ for unit f, where ν_f(B) = Σ_{k∈B}|f̂(k)|². For f ∈ L²₀(𝕋²), ν_f is a probability on ℤ² ∖ {0} ⊂ ℝ² ∖ {0}, on which SL₂(ℤ) acts linearly. So Lemma 2.2 applies directly. Claim 1 (localisation near 0, which costs the ℤ² generators) is not needed, because the dual of the compact translation group is already the lattice ℤ² inside ℝ² with no wrap-around. The set {T^±, S^±} is closed under transpose and inverse.
  3. *Conclusion (reader's derivation).* For any affine maps Φ_g(x) = g x + b_g of 𝕋² with g ∈ {[[1,±1],[0,1]], [[1,0],[±1,1]]} and arbitrary b_g, every unit f ∈ L²₀(𝕋²) satisfies max_g ‖f∘Φ_g − f‖ ≥ 1/8. Equivalently, ({Φ_g}, 1/8) is a Kazhdan pair for the Koopman representation on L²₀. With [[kassabov2005kazhdan]]'s sharper Lemma 4.4 (|μ(gB) − μ(B)| ≤ 2ε√μ(B) + ε²) the constant improves to (√3 − √2)/2 ≈ 0.159 (reader's arithmetic).

     For μ uniform on these four maps, the one-sided gap is 1 − sup Re⟨Pf, f⟩ ≥ (1/8)(1/8)² = 1/512, or ≈ 0.0032 with the sharper constant.
  4. *EGF's own moves {S^{±1}, T^{±1}} with translations.* [[1,0],[1,1]] = S T⁻¹ S⁻¹ and [[1,0],[−1,1]] = S T S⁻¹ (reader's matrix check), words of length 3. Koopman operators are isometries, so the composite with any translation part moves f by at most the sum of the three moves. Hence max over the four EGF moves of ‖f∘Φᵢ − f‖ ≥ 1/24, and the one-sided gap is ≥ (1/8)(1/24)² = 1/4608.

     This is explicit but weak. The weak-containment route of [[pardo2018cone]] gives a two-sided ‖P‖ ≤ 0.98249, i.e. gap ≥ 0.0175. Its interest is that it is elementary (see (iv)).

     Box-truncation numerics (reader, uncertified, lower bounds on the norm only) give a top Rayleigh value ≈ 0.939 for {T^±, [[1,0],[±1,1]]} and ≈ 0.973 for {S^±, T^±} at |k|_∞ ≤ 30. Neither contradicts the bounds above.
  5. *d ≥ 3.* Theorem 2.6 gives (20ν_n)^{−1} for SL_n(ℤ) acting on L²₀(𝕋ⁿ) (no invariant vectors there), for linear maps. Translations need the norm route through [[bekka2015spectral]] Prop. 19 (see [[kassabov2005kazhdan]]). Żuk's test vector, the indicator of {e₁, …, e_n} in ℓ²(ℤⁿ ∖ 0) ≅ L²₀(𝕋ⁿ), is exactly an EGF test function f = Σᵢ e^{2πi xᵢ}: every elementary map moves it by √(2/n). So the uniform linear elementary family on 𝕋ⁿ has one-sided gap ≤ 1/n (reader's computation).
- **(iii) Computation.** No numerics. The method is a certified analytic lower bound on the gap (an upper bound on Re⟨Pf, f⟩), uniform over all frequencies, because Lemma 2.2 is a finite case analysis on cones. Żuk's vector is a test function: it gives the other side (an upper bound on the gap / Kazhdan constant).
- **(iv) Lean.**
  - **Elementary and provable from Mathlib (best Lean target in this note).**
    - Lemma 2.2 on ℤ² ∖ {0} (countably additive suffices) is a statement about sums of a summable nonnegative family over four cones defined by sign conditions. The inclusions are `omega`/`linarith` facts.
    - Claim 2 is an inner-product inequality.
    - The Fourier side needs: Parseval on `UnitAddTorus (Fin 2)` (round-1 inventory: present), and a lemma that the Koopman operator of x ↦ Ax + b maps e_k to e^{2πi⟨k,b⟩} e_{Aᵀk} (absent; short to prove).
    - The conversion Re⟨Pf, f⟩ = ‖f‖² − ½ Σ αᵢ‖Uᵢf − f‖² is pure inner-product algebra.

    Target statement: `HasBGSpectralGap` with c = 1 − 1/512 for any affine family on 𝕋² whose four maps have linear parts [[1,±1],[0,1]], [[1,0],[±1,1]], uniform weights, arbitrary translations. Corollary: c = 1 − 1/4608 for EGF's {S^{±1}, T^{±1}} with arbitrary translations. This needs neither weak containment nor Kesten nor a computer.
  - **Named cited Prop** `Shalom99.thm_2_6`. Hypotheses: n ≥ 3; π a unitary representation of SL_n(ℤ) with no non-zero invariant vector; v a unit vector. Conclusion: ∃ E elementary with ±1 off the diagonal, ‖π(E)v − v‖ ≥ (20ν_n)^{−1}, with ν_n ≤ ½(3n² − n) + 51 itself a cited Prop (Carter–Keller). It is superseded asymptotically by [[kassabov2005kazhdan]]. For n = 3, the certified SOS constants of [[kaluba2018certifying]] are ~270 times larger.
  - Lemma 2.5 (orbit within distance < √2 ⇒ invariant vector) is provable in Mathlib's Hilbert-space API: closed convex hull plus the minimal-norm point.

## Contradictions and tensions
- [[shalom2000explicit]] said explicitly that the relative-(T) constant for the discrete pair (SL₂(ℤ) ⋉ ℤ², ℤ²) was not there and should be in Burger. This paper supplies it: ε = 1/10, with Burger's Lemma 2.2. That closes round-1 gap 5 for d = 2 at the level of Kazhdan pairs. The round-1 hint that this pair is the right one for EGF's 𝕋² is corrected above: the pair that matters is the compact-translation pair (SL₂(ℤ) ⋉ 𝕋², 𝕋²), whose dual is the lattice ℤ² (reader's derivation). Mirrored in spirit in the shalom2000explicit note, whose "Note on the hint" already argued the EGF representation is one of SL₂(ℤ) ⋉ 𝕋².
- [[hoory2006expander]]: its open question asks for an explicit operator bound on L²₀(𝕋²) for the unit-shear pair (x + y, y), (x, x + y) and for EGF's {S, T}, "with or without translations", noting the §8 partial order fails for unit shears. The derivation in (ii) gives one: a one-sided gap ≥ 1/512 for unit shears and ≥ 1/4608 for EGF's four moves, with any translations, from Burger's lemma. This is not an operator norm, and it is weak.
- [[kassabov2005kazhdan]] restates this paper's result as "(33n² − 11n + 1152)^{−1}" and with f(n) = 3(n² − n)/2 + 51 (§7 there). The OCR here prints "1122" and "^{3n2 - n) + 51", and 22·(½(3n² − n) + 51) = 33n² − 11n + 1122. Kassabov's 1152 and his f(n) look like typos. The effect on his Theorem 7.4 is negligible (h(7) changes by 30). Kassabov also confirms the relative constant "at least 1/10" and the "at most 20ε" step (Corollary 2.3). Consistent otherwise.
- [[bekka2015spectral]] proves the gap for affine 𝕋² actions qualitatively (Theorem 5) and calls its proof ineffective (Remark 34). Burger's lemma is an effective version of exactly its step "no H^t-invariant mean on ℤ^d ∖ {0}" for d = 2 and the elementary generators: an almost-invariant mean is quantitatively impossible. Consistent, and complementary.
- [[conze2013ergodicity]] (round-1 [D]: ½ minᵢ αᵢ κ² ≤ 1 − c ≤ ½κ²): the conversion used in (i) is the same identity. Consistent.

## Open questions
- What is the best constant in Lemma 2.2 itself? The 1/4 is from the crude cone partition; finer partitions (more cones) might raise it. Is the optimal "almost-invariance defect" of a probability on ℝ² ∖ {0} under T^±, S^± known?
- Is there a direct cone/potential argument for EGF's {S^{±1}, T^{±1}} (S a rotation by 90°, which permutes the cones), avoiding the word-length-3 loss? S maps A ↦ C, B ↦ D (up to antipodes), so a combined argument might give a constant close to 1/8 directly.
- Can the same "dual of the compact translation group is a lattice" observation give an explicit two-sided bound (norm on L²₀), not only a one-sided one? A Gabber–Galil potential on ℤ² ∖ {0} would (see [[pardo2018cone]] Lemma 4.1 and [[hoory2006expander]] §8).

## Leads for next round
- term: "relative property (T)", "relative Kazhdan constant", "bounded elementary generation", "Burger's lemma" / "invariant means on ℝ² ∖ {0}", "Furstenberg's argument" (Kassabov reports Burger attributing the idea to Furstenberg), "Carter–Keller bound", "uniform Kazhdan constants", "Steinberg group", "universal lattice SL_n(ℤ[x₁..x_m])".
- cited: [Bur] M. Burger, "Kazhdan constants for SL(3, ℤ)", J. reine angew. Math. 413 (1991) 36–67 — Lemma 2.2's source (§4 there). [CK] Carter–Keller, Amer. J. Math. 105 (1983) — ν_n. [AM] Adian–Mennicke, IJAC 2 (1992) — elementary bounded generation of SL_n(ℤ). [HV] de la Harpe–Valette, Astérisque 175 — Ch. 3 Cor. 11 (Lemma 2.5). [Sh1] = shalom2000explicit. Later: Ershov–Jaikin-Zapirain "Property (T) for noncommutative universal lattices" (Invent. 2010); Kassabov "Universal lattices and unbounded rank expanders" (Invent. 2007); Shalom ICM 2006 "The algebraization of Kazhdan's property (T)".
- author: M. Burger; Y. Shalom; M. Kassabov; A. Żuk; M. Ershov; A. Jaikin-Zapirain.
- formal: Burger's cone lemma and Claim 2 on ℤ² ∖ {0} are the smallest end-to-end explicit-gap theorem for an EGF torus family; a candidate first Lean target for the estimator.
