# pardo2018cone — Cone types and asymptotic invariants for the random walk on the modular group

Angel Pardo
arXiv preprint 2018, v3 12 Apr 2023 · doi:10.48550/arxiv.1804.00537 · arXiv:1804.00537 · `pdf/pardo2018cone.pdf`

**Tier: T3** — unreviewed preprint (arXiv v3, 1 citation), but with concrete, checkable methods. The upper bound on the spectral radius is a Gabber–Galil/Nagnibeda certificate: an explicit type function plus 5 printed weights. The reader re-checked it in exact rational arithmetic (max_t f_t(c̄) = 2.92992455011… < 2.929924551, hence ρ < 0.976642); Theorem B.3's certificate has the same form, but **Theorem B.3 is false as printed** (erratum of 2026-12-23 at the end of this note): its type function is wrong, and re-checking the printed weights could not show it. The methods are standard (Nagnibeda 1999 for the upper bound, Gouëzel 2015 for the lower bound). Kept at T3 because no independent source confirms the cone-type classification (Theorem 3.3), on which the certificate's validity rests, and because the lower bounds are floating-point.
**Relevance: 3** — Q2/Q3: the only explicit number in the KB for the walk on EGF's own generators S = [[0,−1],[1,0]], T = [[1,1],[0,1]] (as r, u in PSL₂(ℤ)): 0.976336 < ρ < 0.976642. Through weak containment (reader's chain below) this yields an explicit two-sided bound ‖P|L²₀(𝕋²)‖ ≤ 0.98249 for EGF's four moves {S^{±1}, T^{±1}} with arbitrary translations. Q3/Q4: a Schur-test / Gabber–Galil potential certificate is the Lean-friendly template for certifying the upper side.
**Read:** full text (arXiv v3).

## Summary
The paper studies the simple random walk on PSL₂(ℤ) = ℤ/2 ∗ ℤ/3 with respect to S = {r, u}, r = [[0,−1],[1,0]], u = [[1,1],[0,1]]. It is uniform on S ∪ S̄ = {r, u, ū}, three elements, since r = r⁻¹ in PSL₂(ℤ). The paper computes the six cone types of the Cayley graph (Theorems 1.1, 3.3), the rational growth series (1 + x)(1 + x + x²)/(1 − x − x²) with growth rate the golden ratio (Theorem 1.3), and bounds on the spectral radius ρ(G, S) = sup⟨M_S h, h⟩/⟨h, h⟩ on ℓ²(G): 0.976336 < ρ < 0.976642 (Theorem 1.5). The upper bound comes from Nagnibeda's type-function form of the Gabber–Galil lemma: any L with L(g, s)L(gs, s̄) = 1 and average ≤ δ gives ρ ≤ δ. Here L is built from the cone types and weights c ∈ ℝ₊⁵ found numerically. The lower bound uses Gouëzel's type systems with Perron–Frobenius matrices of up to 303 types (Appendices C, D). Corollaries give the bottom of the Laplace spectrum (bipartite Cayley graph, so μ₀ = 3(1 − ρ)), entropy and drift. Appendices treat S′ = {r, t = ru} (free-product generators; exact spectrum, ρ = 1/6 + √(13 + 8√2)/6 ≈ 0.988482, from McLaughlin/Gutkin) and S″ = {t, u} (ρ < 0.926762 as printed; false, see the erratum).

## Key points
- [V] Generators: r = [[0,−1],[1,0]] and u = [[1,1],[0,1]] in PSL₂(ℤ), with presentation ⟨r, u | r², (ru)³⟩. Because r² = 1, r̄ coincides with r, so S ∪ S̄ = {r, u, ū} (§1, §3). These are EGF's S and T, read modulo ±I.
- [V] The random walk is the right simple symmetric walk with p(g, h) = 1/|S ∪ S̄| if g⁻¹h ∈ S ∪ S̄. M_S is its Markov operator on ℓ²(G), and ρ(G, S) is defined as sup⟨M_S h, h⟩/⟨h, h⟩ (§1.3).
- [V] **Theorem 1.5: 0.976336 < ρ(G, S) < 0.976642** for G = PSL₂(ℤ), S = {r, u} (§1.3.1).
- [V] Remark 1.6: the comparison with the 3-regular tree gives ρ ≥ 2√2/3 ≈ 0.942809, so the lower bound improves the trivial one (§1.3.1).
- [V] The Cayley graph is bipartite, so the Markov spectrum is symmetric and μ₀(G, S) = |S ∪ S⁻¹|(1 − ρ) (formula (1)). Corollary 1.7 gives 0.0700754 < μ₀ < 0.0709903 for the Laplacian Δ_S = Σ_s (h_g − h_{gs}) (§1.3.2).
- [V] Lemma 4.1 (Gabber–Galil, with proof): if L : G × (S ∪ S̄) → ℝ₊ satisfies L(g, s) = 1/L(gs, s̄) and (1/|S ∪ S̄|) Σ_s L(g, s) ≤ δ for every g, then ρ(G, S) ≤ δ. The proof is the AM–GM inequality 2h_g h_{gs} ≤ L(g, s)h_g² + L(gs, s̄)h_{gs}² summed over g and averaged over s (§4.1).
- [P] Reader's remark: the same AM–GM holds with |h_g h_{gs}| on the left, so the lemma bounds |⟨M h, h⟩|, i.e. the operator norm ‖M_S‖ (both ends of the spectrum), not only the top. Choosing L(g, s) = φ(gs)/φ(g) for a positive φ turns it into the Schur test "Mφ ≤ δφ ⇒ ‖M‖ ≤ δ". Pardo's cone-type L^c is of this multiplicative form along geodesics.
- [V] Theorem 4.2 (Nagnibeda): for a compatible type function t, ρ(G, S) ≤ (1/|S ∪ S̄|) sup_k f_k(c) for every c (§4.1).
- [V] Theorem 4.3: ρ(G, S) < 0.976642. The type functions are f₀ = c₁ + 2c₂, f₁ = 2c₃ + 1/c₁, f₂ = c₂ + c₄ + 1/c₂, f₃ = c₂ + c₅ + 1/c₃, f₄ = c₃ + c₅ + 1/c₄, f₅ = c₃ + 2/c₅. The weights are c̄ = (1, 0.732625567, 0.792704707, 0.832345202, 0.935795167), a numerically found "(local) minimun", with max_t f_t(c̄) < 2.929924551 (§4.1).
- [P] Reader's exact re-check (Python `fractions`, the printed decimals taken as exact rationals): f = (2.465251134, 2.585409414, 2.929924498…, 2.929924534…, 2.929924472…, 2.929924550…). The maximum is 2.9299245501… < 2.929924551, and /3 = 0.97664151670… < 0.976642. The certificate is valid. Its validity does not depend on c̄ being optimal, only on the type function (Theorem 3.3) being correct.
- [V] Remark 4.4: by Nagnibeda [Nag04], these upper bounds equal the spectral radius of a random walk on the tree of geodesics, so other type functions cannot improve them (§4.1).
- [V] Theorem 3.3: six types with successor rules: type 0 → one type 1 and two type 2; 1 → two type 3; 2 → one 2 and one 4; 3 → one 2 and one 5; 4 → one 3 and one 5; 5 → one 3 (§3).
- [V] Lower bound (Theorem 4.6, Appendices C, D): Gouëzel's Theorem 4.5 (groups without odd relators; Perron–Frobenius type systems) gives ρ > 0.975180 with 4 types, and 0.976336575 with the 10-suffix types (303 types, Table 11). The dominant eigenvalues are computed "numerically" (§4.2, App. D).
- [V] Appendix A: for S′ = {r, t}, t = ru (free-product generators), the full spectrum is known (McLaughlin 1987; Gutkin 1998), with ρ(G, S′) = 1/6 + √(13 + 8√2)/6 ≈ 0.988482 and μ₀ = 5/2 − √(13 + 8√2)/2 ≈ 0.0345534 (App. A). The radicals are partly dropped in the extraction; the value ≈ 0.988482 is printed. [P] Reader's check: 1/6 + √(13 + 8√2)/6 = 0.98848.
- [V as printed; **FALSE**, see the erratum] Theorem B.3: for S″ = {t, u}, ρ(G, S″) < 0.926762. f₀ = 2c₁ + 2c₂, f₁ = c₁ + c₂ + 1/c₁ + 1, f₂ = 2c₁ + c₂ + 1/c₂, with c̄ = (0.703111830, 0.581687196) and max_t f_t(c̄) < 3.707047889, |S″ ∪ S̄″| = 4 (App. B). [P] Reader's exact re-check: max f = 3.70704788854… < 3.707047889, /4 = 0.926761972… < 0.926762. The arithmetic is right; the type function is not (erratum). Remark B.4: no lower bound (odd relator t³), only the tree bound √3/2 ≈ 0.866025.
- [V] Theorem 1.9: 0.0938046 < h < 0.347676 (entropy) and 0.0579744 < ℓ < 0.214876 (drift), via Guivarc'h's h ≤ vℓ and Gouëzel–Mathéus–Maucourant (§1.3.3, §5).
- [V] The author says the estimates "do not intend to be optimal in any sense", and that he could not find these results in the literature (§1).

## Verified quotes
> "Cayley graph of PSL(2, Z) associated with the standard generators 𝑟 = 01 −1"

> "Since we have the relator 𝑟 2 , we can omit henceforth 𝑟¯, as it coincides with 𝑟 as"

> "The (right, simple symmetric) random walk on 𝐺 relative to 𝑆 is the"

> "We denote 𝜌(𝐺, 𝑆) the spectral radius of the random walk on 𝐺 relative to 𝑆, that is, the"

> "Theorem 1.5 (Spectral radius). Let 𝐺 = PSL(2, Z) and 𝑆 = {𝑟, 𝑢}. Then, the spectral radius of the"

> "0.976336 < 𝜌(𝐺, 𝑆) < 0.976642."

> "yields 𝜌(𝐺, 𝑆) ≥ 2 2/3 ≈ 0.942809."

> "—as is the case for 𝐺 = PSL(2, Z) and 𝑆 = {𝑟, 𝑢}—, the spectrum of the Markov operator is"

> "0.0700754 < 𝜇0 (𝐺, 𝑆) < 0.0709903."

> "Lemma 4.1 (Gabber–Galil). Let 𝐺 be a finitely generated group and 𝑆 a finite system of generators"

> "for some 𝛿 > 0. Then, 𝜌(𝐺, 𝑆) ≤ 𝛿."

> "Theorem 4.3 (Upper bound for the spectral radius). Let 𝐺 = PSL(2, Z) and 𝑆 = {𝑟, 𝑢}. Then,"

> "𝜌(𝐺, 𝑆) < 0.976642."

> "𝑓0 (𝑐) = 𝑐 1 + 2𝑐2 ,"

> "𝑓1 (𝑐) = 2𝑐 3 + 1/𝑐1 ,"

> "𝑓2 (𝑐) = 𝑐 2 + 𝑐4 + 1/𝑐2 ,"

> "𝑓3 (𝑐) = 𝑐 2 + 𝑐5 + 1/𝑐 3 ,"

> "𝑓4 (𝑐) = 𝑐3 + 𝑐5 + 1/𝑐4 ,"

> "𝑓5 (𝑐) = 𝑐 3 + 2/𝑐 5 ."

> "𝑐¯2 ≈ 0.732625567,"

> "𝑐¯3 ≈ 0.792704707,"

> "𝑐¯4 ≈ 0.832345202,"

> "𝑐¯5 ≈ 0.935795167"

> "is a (local) minimun for max𝑡 𝑓𝑡 (𝑐), and max𝑡 𝑓𝑡 ( 𝑐¯) < 2.929924551."

> "It follows that 𝜌(𝐺, 𝑆) ≥ max𝑡 𝑓𝑡 (𝑐)/|𝑆 ∪ ¯"

> "can be reduced to find the optimal such bound. This can be solved numerically: we get that"

> "these upper bounds correspond to the spectral radius of a random walk on the tree of"

> "geodesics of the group and, in particular, do not depend on the choice of the type function."

> "Theorem 4.5 (Gouëzel). Let 𝐺 be a group, finitely generated by 𝑆 ⊂ 𝐺, without relators of odd length."

> "Finally, we compute numerically the dominant eigenvalue of the symmetric matrix 𝑀,"

> "0.976 336 575"

> "• Type 0 elements have one type 1 and two type 2 successors;"

> "• Type 5 elements have one type 3 successor."

> "13 + 8 2 ≈ 0.988482."

> "With considerably more work, it is also possible to describe completely the spectrum of"

> "𝜌(𝐺, 𝑆00) < 0.926762."

> "𝑓1 (𝑐) = 𝑐1 + 𝑐2 + 1/𝑐1 + 1,"

> "𝑓2 (𝑐) = 2𝑐1 + 𝑐2 + 1/𝑐2 ."

> "𝑐¯1 ≈ 0.703111830,"

> "𝑐¯2 ≈ 0.581687196"

> "is a (global) minimun for max𝑡 𝑓𝑡 (𝑐), and max𝑡 𝑓𝑡 ( 𝑐¯) < 3.707047889."

> "Remark B.5. It is also worth to mention that, since in this case the Cayley graph is not bipartite"

> "0.0938046 < ℎ(𝐺, 𝑆) < 0.347676"

> "in the present work do not intend to be optimal in any sense."

> "could not find any clue in the literature."

## Methods and evidence
- Data / setting: the Cayley graph of PSL₂(ℤ) for three generating systems {r, u}, {r, t}, {t, u}; simple symmetric random walks; ℓ²(G).
- Baselines: the regular-tree (Kesten) lower bound 2√(d − 1)/d; the exact free-product case S′ (McLaughlin, Gutkin, Mairesse–Mathéus).
- Evaluation:
  - Upper bound: an explicit certificate (type function plus 5 weights), exactly re-checkable. The reader re-checked both Theorem 4.3 and B.3 in rational arithmetic.
  - Lower bounds: numerical dominant eigenvalues of Perron–Frobenius matrices up to 303 × 303. These are not interval-certified, but irrelevant to the EGF use, which needs the upper side.
- Artifacts: none released. The certificate is fully printed in the paper.

## Limitations and caveats
- **The measure is not EGF's.** Pardo's walk is uniform on {r, u, ū} ⊂ PSL₂(ℤ) (weights 1/3 each). EGF's four moves {S, S⁻¹, T, T⁻¹} ⊂ SL₂(ℤ) with weights 1/4 push forward to PSL₂(ℤ) as ν = ½δ_r + ¼δ_u + ¼δ_ū, because S and S⁻¹ = −S both map to r. The number transfers only through the reader's inequality ν = ¾ν₃ + ¼δ_r, hence ‖λ(ν)‖ ≤ ¾ρ + ¼ (see Relevance).
- **SL₂(ℤ) vs PSL₂(ℤ).** −I acts on 𝕋² as x ↦ −x, non-trivially, so L²₀(𝕋²) is not a PSL₂(ℤ)-representation. Handled in the reader's chain by ‖λ_{SL₂(ℤ)}(μ)‖ = ‖λ_{PSL₂(ℤ)}(p_*μ)‖ (see Relevance).
- **The certificate's soundness rests on Theorem 3.3** (the cone-type classification and successor counts), proved combinatorially in §3 but not independently confirmed. A wrong successor count would invalidate the f_t's.
- **Typos.** The proofs of Theorems 4.3 and B.3 print "ρ(G, S) ≥ max_t f_t(c)/|S ∪ S̄|" where Theorem 4.2 gives ≤. Theorem B.6 says S = {r, u} where S″ is meant. Remark B.5's inequality directions for μ₀ look inverted: an upper bound on sup⟨Mh, h⟩ gives a lower bound on μ₀, which contradicts its "of no use".
- Lower bounds are uncertified floating point. ρ ∈ (0.976336, 0.976642) is an interval of width 3·10⁻⁴, whose upper end is certified.
- Abstract vs body: the abstract promises bounds above and below on the spectral radius plus growth, entropy and drift, and all are delivered. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(i) Notion.** ρ(G, S) is the spectral radius of the symmetric Markov operator on ℓ²(G). It is defined as the top of the Rayleigh quotient, and equals the norm here because the graph is bipartite and the spectrum symmetric. The Laplacian bottom is μ₀ = |S ∪ S̄|(1 − ρ). For self-adjoint operators norm = spectral radius, so no non-symmetric subtlety arises in the paper. For EGF the number is used as a **norm** bound for the regular representation, and transferred to the Koopman representation by weak containment, which gives ‖P|L²₀‖, hence r(P) ≤ ‖P‖. That is the notion correction C-30 needs.
- **(ii) Constants.**
  - **Primary:** ρ(PSL₂(ℤ), {r, u}) < 0.976642 [V, certificate re-checked exactly]; > 0.976336 [V, numerical].
  - **Others:** ρ(PSL₂(ℤ), {r, t}) = 1/6 + √(13 + 8√2)/6 ≈ 0.988482 (exact, cited) [V]; ρ(PSL₂(ℤ), {t, u}) < 0.926762 is printed but false (erratum).

  **The EGF chain (reader's derivation; each link's provenance in brackets).** Let P = ¼ Σ f∘Φᵢ with Φᵢ(x) = Aᵢx + bᵢ, Aᵢ ∈ {S, S⁻¹, T, T⁻¹}, bᵢ ∈ 𝕋² arbitrary.
  1. ‖P|L²₀(𝕋²)‖ ≤ ‖U⁰(μ_lin)‖, where μ_lin is uniform on {S^{±1}, T^{±1}} acting linearly [[[bekka2015spectral]] Prop. 19, V there; arXiv v1 numbering].
  2. U⁰ ≅ ⊕_χ λ_{Γ/Γ_χ} over SL₂(ℤ)-orbits of χ ∈ ℤ² ∖ 0 [[[bekka2015spectral]] decomposition (4), V].
     - Γ_χ = {A : Aᵀχ = χ} is infinite cyclic (a conjugate of a unipotent group), hence amenable [reader]. Note −I ∉ Γ_χ.
     - So λ_{Γ/Γ_χ} = Ind 1 ≺ Ind λ_{Γ_χ} = λ_Γ [standard: amenability plus continuity of induction; BHV, not yet [V] in this KB].
     - By the Dixmier criterion [[[bekka2015spectral]] §4, V], ‖U⁰(μ)‖ ≤ ‖λ_{SL₂(ℤ)}(μ)‖.
  3. ‖λ_{SL₂(ℤ)}(μ)‖ = ‖λ_{PSL₂(ℤ)}(p_*μ)‖ [reader].
     - On functions even under −I, λ_{SL₂(ℤ)}(μ) is λ_{PSL₂(ℤ)}(p_*μ).
     - On odd functions, after choosing a section, it is a ±-signed copy of the same matrix, so it is dominated entrywise and has no larger norm.
     - For EGF's μ the odd part even collapses to ¼(λ(T) + λ(T⁻¹)), norm ≤ ½, because S⁻¹ = −S.
  4. p_*μ = ½δ_r + ¼δ_u + ¼δ_ū = ¾ν₃ + ¼δ_r with ν₃ Pardo's measure, so ‖λ(p_*μ)‖ ≤ ¾ρ(G, S) + ¼ [reader, triangle inequality; ‖λ(r)‖ = 1].
  5. ρ(G, S) < 0.976642 [this paper, Theorem 4.3, V; re-checked].

  ⇒ **‖P|L²₀(𝕋²)‖ ≤ ¾·0.976642 + ¼ = 0.9824815 for any translations.** Hence r(P) < 0.98249, ‖Pⁿ‖ ≤ 0.98249ⁿ on L²₀, and the one-sided gap 1 − sup Re⟨Pf, f⟩/‖f‖² ≥ 0.0175. This is a two-sided, non-symmetric-safe bound. It is about 80 times better than the elementary Burger-lemma route (1/4608, one-sided; see [[shalom1999bounded]]).

  - **Variant family {(ST)^{±1}, T^{±1}}.** ST = t has order 6 in SL₂(ℤ) and 3 in PSL₂(ℤ). Its pushforward is exactly Pardo's S″-walk, so steps 1–3 and Theorem B.3 would give ‖P‖ ≤ 0.926762 for any translations. **Withdrawn**: Theorem B.3 is false (erratum), and ‖P‖ ≥ 79/85 ≈ 0.9294 at zero translations (`EGF.norm_markovOp₀_stSL_ge`).
  - **Solidity.** Links 1 and 5 are [V] in peer-reviewed or re-checked form (5 is a preprint whose certificate the reader re-verified; it rests on Theorem 3.3). Link 2's "amenable stabiliser ⇒ weakly contained" is a textbook fact, but it is carried here without a [V] quote. Links 3–4 are the reader's short arguments. Numerics are consistent: box truncations |k|_∞ ≤ 10, 20, 30 of the b = 0 operator on ℓ²(ℤ² ∖ 0) give top Rayleigh values 0.9671, 0.9711, 0.9725 and bottom −0.938, −0.955, −0.961. These are lower bounds on ‖P‖, all below 0.98248; reader's uncertified float computation.
  - **What it does not give:** a lower bound on ‖P‖ for the Koopman representation (weak containment is one-directional). Pardo's lower bound 0.976336 concerns λ only.
- **(iii) Computation.** The upper bound is a **certificate checked by finitely many rational inequalities**: Gabber–Galil/Nagnibeda, i.e. a Schur test with a cone-type potential. It certifies an **upper bound on the norm, i.e. a lower bound on the gap**. The lower bound on ρ (Gouëzel type systems, numerical Perron eigenvalues) is the other side, an upper bound on the gap of λ, and is uncertified. The method computes nothing about the Koopman representation directly. The same Schur-test idea applied on ℤ² ∖ 0 would (see Leads).
- **(iv) Lean.**
  - **Provable from Mathlib:**
    - The Gabber–Galil / Schur-test lemma: on ℓ²(X) (Mathlib `lp`), a nonnegative symmetric kernel K and positive φ with Σ_y K(x, y)φ(y) ≤ δφ(x) give ‖K‖ ≤ δ. Its proof is AM–GM plus summation.
    - The 6 rational inequalities, by `norm_num`.
    - The convex-combination/triangle step.
    - ‖λ_{SL₂}(μ)‖ = ‖λ_{PSL₂}(p_*μ)‖ by entrywise domination.
  - **Hard in Lean:** Theorem 3.3 (cone types of PSL₂(ℤ) w.r.t. {r, u}) needs the word metric of ℤ/2 ∗ ℤ/3 in these generators. Mathlib has `ModularGroup` and S, T generation, but no free-product normal form for PSL₂(ℤ) (round-1 inventory: absent). Weak containment, induction continuity and Prop. 19 would be **named cited Props**.
  - **Named cited Prop** `Pardo18.thm_4_3`. Hypotheses: G = PSL₂(ℤ), ν₃ uniform on {r, u, u⁻¹}. Conclusion: ‖λ_G(ν₃)‖ ≤ 0.976642.
  - ~~Named cited Prop `Pardo18.thm_B_3`: ‖λ_G(uniform on {t^{±1}, u^{±1}})‖ ≤ 0.926762.~~ Refuted (erratum): never a hypothesis.
  - **Better Lean route (reader's proposal, untested):** a Schur-test potential directly on ℤ² ∖ {0}, where P acts on Fourier coefficients by k ↦ A^{−T}k times phases. A positive φ on ℤ² ∖ 0 with ¼ Σ_A φ(Aᵀk) ≤ δφ(k), made symmetric, would certify ‖P‖ ≤ δ for every choice of translations, since phases have modulus 1 and the Schur test sees only |entries|. This bypasses steps 1–4: no weak containment, no group combinatorics. It is the [[hoory2006expander]] §8 / [[karayel2025derandomization]] template, and Pardo's cone types suggest φ built from the Farey / continued-fraction depth of k₁/k₂.

## Contradictions and tensions
- [[shalom2000explicit]], [[bekka2015spectral]] and [[hoory2006expander]] (round-1 [D]): they derived ‖P‖ ≤ ‖λ_{SL₂(ℤ)}(μ)‖ for 𝕋² and asked for the value of ‖λ‖ for {S^{±1}, T^{±1}}. This paper supplies the needed number up to the weight change: ≤ 0.98249 via steps 3–4. That answers round-1 gap 4 (as an explicit upper bound, not a closed form). Mirrored in spirit; those notes' open questions are answered here.
- [[bekka2015spectral]] (reviewer's observation (c) there): {S^{±1}, T^{±1}} lies in the non-trivial coset of the character χ(S) = χ(T) = −1. This paper confirms the matching fact on the group side: the Cayley graph of PSL₂(ℤ) w.r.t. {r, u} is bipartite, so the spectrum is symmetric. Periodicity does not force ‖P‖ = 1 here: the bound 0.98249 < 1 shows −1 is not in the spectrum on L²₀(𝕋²), consistent with weak containment in λ. This contrasts with the two-element family {S, T}, which has ‖P‖ = 1 (round-1 [D]). Consistent.
- [[shalom1999bounded]]: the Burger-lemma route gives an elementary one-sided gap ≥ 1/4608 for the same four moves. This paper's route gives the much better two-sided 0.0175, but through weak containment plus a group-combinatorial certificate. They are complementary, not in conflict.
- [[gamburd1999spectra]] / [[parzanchevski2017super]] use the Kesten–tree floor 2√(k − 1)/k as the extremal benchmark. Here Remark 1.6 uses the same floor (2√2/3 for d = 3), and the actual ρ (≈ 0.9764) sits well above it because PSL₂(ℤ) is not free on {r, u}. Consistent: the free-group value is a lower bound for every non-free symmetric set ([[shalom2000explicit]]'s optimality remark).

## Open questions
- What is ‖λ_{PSL₂(ℤ)}(½δ_r + ¼δ_u + ¼δ_ū)‖ exactly, or with a direct weighted Nagnibeda certificate (the Gabber–Galil lemma extends to non-uniform symmetric weights)? The triangle-inequality step loses something. Box numerics suggest ‖P‖ ≳ 0.9725.
- Does a finite-type Schur potential exist on ℤ² ∖ {0} (quasi-regular representation on SL₂(ℤ)/⟨T⟩, i.e. on primitive vectors ~ ℚ ∪ {∞} with the Farey tree structure) with δ < 1 for {S^{±1}, T^{±1}}, and how close to 0.976 can it get?
- Independent confirmation of Theorem 3.3's cone types (e.g. by a computer enumeration of the ball of radius 12 in the Cayley graph).

## Leads for next round
- term: "cone types" (Cannon), "Gabber–Galil lemma" / "Schur test", "type function" (Nagnibeda), "Gouëzel type system", "spectral radius of random walks on free products" (Woess, Cartwright–Soardi, McLaughlin), "Markov spectrum of PSL(2,Z)", "bottom of the Laplace spectrum".
- cited: [Nag99] T. Nagnibeda, "An estimate from above of spectral radii of random walks on surface groups", J. Math. Sci. 96 (1999) 3542–3549. [Nag04] Nagnibeda, "Random walks, spectral radii, and Ramanujan graphs" (de Gruyter 2004). [Gou15] S. Gouëzel, "A numerical lower bound for the spectral radius of random walks on surface groups", CPC 24 (2015). [Gut98] E. Gutkin, Nagoya Math. J. 149 (1998) — free-product spectra. [McL87] McLaughlin thesis (1987). [MM07] Mairesse–Mathéus, JLMS 75 (2007). [Col98] Colin de Verdière, *Spectres de graphes*. [Par20] Pardo, Ann. SNS Pisa (2020) — the same method for another Fuchsian group.
- author: T. Nagnibeda; S. Gouëzel; W. Woess; D. Cartwright; P. Soardi; F. Mathéus.
- formal: Lean Schur-test lemma on `lp`; a potential certificate on ℤ² ∖ {0} for the Koopman side; exact rational checking (`norm_num`) of the 6 inequalities of Theorem 4.3.

## Erratum (2026-12-23, T-egf-sg-cited-kesten)
- **Theorem B.3 is false.** For the walk uniform on {t, t̄, u, ū}, t = ru, u = T: ρ ≥ 3595/3878 ≈ 0.92702 > 0.926762, kernel-checked from an integer vector on 88 elements of the ball of radius 6 (`EGF.walkRho_tu_ge`, `EGF.not_pardoTheoremB3Printed`). In exact rational arithmetic outside Lean, a vector on the ball of radius 11 (2178 elements) gives ρ ≥ 0.9617.
- **Where the source errs.** The successor rules of Theorem B.1 (Table 3) are wrong; B.2 and B.3 both use them: B.2 counts 10 elements at distance 2, there are 8, since t̄u = ūt and tū = ut̄. Theorem B.6 is suspect for the same reason and was not examined.
- **Theorem 4.3 is not contradicted.** Sphere sizes agree with the printed series, the type rules hold on finite balls, the printed weights give 0.9766415…, and exact Rayleigh quotients on balls of radius 14, 18, 20 are 0.9637, 0.9680, 0.9693, below 0.976642. This does not prove it: it stays a T3 hypothesis.
