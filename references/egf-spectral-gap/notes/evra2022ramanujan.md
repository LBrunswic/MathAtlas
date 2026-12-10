# evra2022ramanujan — Ramanujan Complexes and Golden Gates in PU(3)

Shai Evra, Ori Parzanchevski
Geometric and Functional Analysis 2022 · doi:10.1007/s00039-022-00593-9 · arXiv:1810.04710 · `pdf/evra2022ramanujan.pdf` (arXiv v3, 13 Jan 2022; the published GAFA version was not compared)

**Tier: T2** — Peer-reviewed (GAFA), by specialists (Parzanchevski co-wrote [[parzanchevski2017super]]), and consistent with LPS and PS17 on every point checked. Its Ramanujan input for PGU₃ is proved from deep cited results (Rogawski's classification, Shin's Ramanujan–Petersson for base change, Ngô). Parts are conditional: Theorem 1.2 needs their Conjecture 5.10, and the super golden gates need temperedness at ramified primes. Not independently reproduced yet; a sequel [BEF+22] is announced.
**Relevance: 2** — It gives the mechanism, not EGF numbers. Q1: Hecke operators from K_p-stable sets are normal even when non-symmetric, so norm = spectral radius; "Ramanujan" is a spectrum-containment notion. Q2: the bound lives on the quotient by the finite vertex stabiliser, unless the lattice is simply transitive; PU(3) constants. Q4: the template of a cited Prop. It has nothing on PU(2) Clifford+T and no S² constant.
**Read:** Full text (arXiv v3, 34 pp.). §1–§4 and §6 read closely. §5 (the Ramanujan-type theorems through Rogawski's endoscopic classification) read for statements; its proofs were skimmed.

## Summary
LPS built golden gates for PU(2) and Ramanujan graphs from two inputs: Ramanujan for GL₂ (Deligne with Jacquet–Langlands), and a p-arithmetic quaternion group acting simply transitively on a Bruhat–Tits tree. This paper does the same for PU(3), where the naive Ramanujan conjecture fails because of endoscopic lifts.
- **The lattice.** They define S_p ⊂ M₃(ℤ[i]) (gg* = p′I, diagonal ≡ 1 mod 2+2i) and prove that Λ_p = ⟨S_p⟩ acts simply transitively on the hyperspecial vertices of the building of PGU₃(ℚ_p). They show that PU₃(ℤ[1/p]) acts transitively, via a class-number-one computation (Tamagawa measure).
- **Spectral analysis.** Through representation theory (§4), with Hecke operators T_S^∞ f(g) = Σ_{s∈S} f(s⁻¹g) on L²(PU(3)) for K_p-stable S, it is reduced to temperedness of automorphic representations. They establish temperedness of the unramified local factors for their level (Theorems 1.4, 1.5) using Rogawski, Shin and Ngô.
- **Conclusions.**
  - S_p is a golden gate set for the 96-fold quotient PU₃(ℤ)\PU(3) unconditionally, and for PU(3) itself under Conjecture 5.10.
  - Explicit Cayley/Schreier quotients are two-dimensional Ramanujan complexes, or Ramanujan bigraphs.
  - A candidate super golden gate set Λ₂ ≅ ℤ/3 ∗ ℤ/3 is conditional on ramified temperedness.
- Covering ("a.o.a.c.") follows from [PS18, Prop. 3.1] once the **norm** of the Hecke operator on L²₀ is bounded. The norm equals the spectral radius because Hecke operators from K_p-stable sets are normal.

## Key points
- [V] The LPS mechanism, as recalled: Ramanujan for GL₂ (Deligne) plus Jacquet–Langlands, applied to arithmetic lattices acting simply transitively on Bruhat–Tits trees of SL₂(ℚ_p), gives Ramanujan graphs and Golden Gates for PU(2). The second input is Jacobi's four-square theorem (Abstract, §1).
- [V] In higher dimension "the naive generalization of the Ramanujan Conjecture fails, due to the phenomenon of endoscopic lifts". They also warn that another family of simply transitive lattices in PU(3) has non-Ramanujan quotients [BEF+22] (Abstract, §1).
- [V] Theorem 1.3: Λ_p = ⟨S_p⟩ acts simply transitively on the hyperspecial vertices of the building of PGU₃(ℚ_p). The footnote: on **trees**, a symmetric set taking a vertex once to each neighbour always generates a simply transitive group; in higher dimensions this is far from true (§1).
- [V] Theorem 1.1(1): S_p is a golden gate set for PU₃(ℤ)\PU(3). Remark 6.2: that is "a 96-fold quotient". Under Conjecture 5.10 it is golden for PU(3) itself, and unconditionally for the 32-fold quotient C\PU(3) (§1, §6). GU₃(ℤ) is the monomial group of order 384 (§3.2).
- [V] Definition 2.8 (golden gate set in PU(d)): almost-optimal almost-covering (a.o.a.c.), efficient navigation, approximation, exponential growth. A golden gate set "on C\G(ℝ)" covers up to an element of a finite C. A super golden gate set consists of finite-order elements (§2.2).
- [V] Remark 2.9:
  - [PS18, Cor. 3.2]: golden gates cover all of G with words of twice the length and radius 2ε_ℓ.
  - In PU(2), deciding whether B(g, ε) ∩ S^{(ℓ)} ≠ ∅ for general g is close to an NP-complete problem [PS18] (§2.2).
- [V] Definition 2.4 (Ramanujan complex): for **every** geometric operator T on B, the nontrivial spectrum of T|_X is contained in the spectrum of T on L²(B). Remark 2.5: the original definition [Li04, LSV05a] considered only vertex operators (§2.1).
- [V] k-regular Ramanujan graph: every nontrivial |λ| ≤ 2√(k−1). For the PGL₃(ℚ_p) building, a Ramanujan quotient has every nontrivial colored-adjacency eigenvalue |λ| ≤ 3p (Theorem 2.6 [KLW10], §2.1).
- [V] A set S is K_p-stable if K_pSK_p = SK_p, equivalently K_pSv₀ = Sv₀. Such S defines a geometric operator on the building and a Hecke operator T_S^∞ on L²(PU(3)) (§4, eq. (4.4)).
- [P] The formula in (4.4) is garbled in extraction. It reads T_S^∞ f(g) = Σ_{s∈S} f(s⁻¹g) for f ∈ L²(PU(3)), as the proof of Cor. 4.3 confirms (Σ_s f(Λ_p(s⁻¹g, 1))) (§4).
- [P] Eqs. (4.2)–(4.3):
  - For Λ transitive on hyperspecial vertices, L²((Λ∩G(ℤ))\G_∞) ≅ L²(Λ\(G_∞×G_p))^{K_p}, where Λ∩G(ℤ) = Λ∩K_p is the finite vertex stabiliser.
  - Only for simply transitive Λ_p is this all of L²(PU(3)).
  - So the automorphic machinery controls Hecke operators **on the quotient by the vertex stabiliser**.
- [V] Corollary 4.3: suppose Λ acts transitively on the hyperspecial vertices, S ⊆ Λ is K_p-stable, and every irreducible spherical G_p-subrepresentation of L²(Λ\(G_∞×G_p)) is trivial or tempered. Then the nontrivial spectrum of T_S^∞ on L²((Λ∩G(ℤ))\PU(3)) is contained in the spectrum of T_S on L²(B^sp) (§4).
- [V] λ_ram(S) = max |λ| over Spec(T_S|L²(B^sp)) bounds the nontrivial eigenvalues on Ramanujan complexes and, under Cor. 4.3's hypotheses, of T_S^∞ on L²(PU(3)) (§4.1).
- [V] Normality (proof of Prop. 4.6). If S is K_p-stable then (T_S^∞)* = T_{S⁻¹}^∞, and all Hecke operators commute. So T_S^∞ is normal and ‖T_S^∞|L²₀(C\G_∞)‖ = max|λ|. The covering criterion [PS18, Prop. 3.1] needs ‖T^∞_{S^{(ℓ)}}|L²₀‖ = O(ℓ^c √λ_triv(S^{(ℓ)})). If that holds only on L²₀(C\G_∞), then S is a.o.a.c. on C\G_∞ (§4.1).
- [P] The normality argument covers the **non-symmetric** colour-one set S′_p (with S_p = S′_p ⊔ S′_p⁻¹). Its operator is normal although not self-adjoint, since A₁* = A₂. So norm = spectral radius for it.
  - Example 3.9: |S′₅| = 31. With |λ| ≤ 3p, the normalised bound is ‖T_{S′_p}|L²₀‖/|S′_p| ≤ 3p/(p²+p+1), i.e. 15/31 ≈ 0.484 for p = 5. This is the reader's normalisation.
  - It holds unconditionally on PU₃(ℤ)\PU(3), and on PU(3) under Conjecture 5.10 (§2.1, §3.2, §4.1).
- [V] "tempered" means weakly contained in L²(G_p) (V ∈ supp μ_pl). Corollary 4.1 needs every spherical constituent to be finite-dimensional or tempered (§4).
- [V] Operators on other cells are encoded in Iwahori-spherical representations ([LLP20]). Every infinite-dimensional irreducible unitary Iwahori-spherical, non-spherical representation of PGL₃(ℚ_p) is tempered. That is why vertex-Ramanujan implies Ramanujan in the strong sense (proof of Cor. 4.1).
- [V] Theorem 1.4: an automorphic representation of PGU₃(E/ℚ), compact at ∞, that is Iwahori-spherical at a prime ramified in E is one-dimensional or has every **unramified** local factor tempered. Remark 5.8: base change says nothing at ramified primes. So the super golden gate set Λ₂ ≅ ℤ/3 ∗ ℤ/3 (Prop. 6.1) remains conditional (§1, §5, §6.1).
- [V] Conjecture 5.10 is needed for Theorem 1.2 in general. For N = 3, 5 it holds unconditionally (Prop. 5.12) (§1 footnote).
- [P] On PU(2), nothing beyond background (LPS, [Sar15a, PS18], Ross–Selinger approximable elements, NP-hardness). **No statement about Clifford+T or the T gate**: "Clifford" occurs only in the title of [RS15] (Clifford+V) (whole text).
- [P] "Non-backtracking" here (p ≡ 3 mod 4) means the vertex operator A^{(1)} summing over non-backtracking 2-walks, i.e. the distance-2 sphere on hyperspecial vertices. That is a self-adjoint Hecke operator, not the non-normal edge operator of [[parzanchevski2017super]] §5.1. Non-normal operators and their norms are not analysed (Def. 2.7, Prop. 3.7, §6).

## Verified quotes
> "In a seminal series of papers from the 80’s, Lubotzky, Phillips and Sarnak applied the Ramanujan-Petersson Conjecture for GL2 (Deligne’s theorem), to a special family of arithmetic lattices, which act simply-transitively on the Bruhat-Tits trees associated with SL2 (Qp )."

> "In higher dimension, the naive generalization of the Ramanujan Conjecture fails, due to the phenomenon of endoscopic lifts."

> "The first is the Ramanujan conjecture (Deligne’s Theorem for P GL2 /Q combined with the Jacquet-Langlands correspondence between GL2 and H× ), and the second is Jacobi’s four-square theorem, which leads to a construction of a p-arithmetic group which acts simply-transitively on a Bruhat-Tits tree."

> "(1) The set Sp is a golden gate set for P U3 (Z)\P U (3)."

> "Theorem 1.3. For any odd prime p, the subgroup Λp generated by the image of Sp in P GU3 (Z [1/p]) acts simply-transitively on the hyperspecial vertices of the Bruhat-Tits building associated with P GU3 (Qp )."

> "Let us point out that this should not to be taken for granted – in the forthcoming [BEF+ 22] we construct another family of simply-transitive lattices in P U (3), whose quotient complexes and graphs are not Ramanujan!"

> "Finally, in applications to quantum computations, it is essential to use gates of finite order."

> "A warning is in order: for trees, a symmetric set which takes a vertex once to each neighbor always generates a group which acts simply-transitively. In higher dimensions this is far from true!"

> "The Alon-Boppana Theorem asserts, roughly, that when trying to minimize the spectrum of a graph, one cannot do better than its universal cover:"

> "A k-regular graph is Ramanujan if every λ ∈ Spec0 (X) satisfies |λ| ≤ 2 k − 1 (see [LPS88])."

> "Definition 2.4. The complex X = Γ\B is a Ramanujan complex if for any geometric operator T on B the nontrivial spectrum of T |X is contained in the spectrum of T |L2 (B) ."

> "The original definition of Ramanujan complexes given in the papers [Li04, LSV05a] is weaker – it considers only geometric operators on vertices."

> "In particular, in this case every nontrivial A1 -eigenvalue satisfies |λ| ≤ 3p."

> "If C is a finite subgroup of G(R), we say that S is a golden gate set on C\G(R) if every element in G(R) is well approximated ... by S up to an element of C."

> "Finally, we say that a golden gate set S is a super golden gate set if every element in S is of finite order."

> "However, [PS18, Cor. 3.2] shows that golden gates satisfy G(R) = B(S (2`) , 2ε` ),"

> "In contrast, deciding whether B (g, ε) ∩ S (`) is nonempty for a general g ∈ P U (2) is closely related to an NP-complete problem [PS18]."

> "Observe that GU3 (Z) is a finite group of order 384, comprised of all monomial matrices with entries in Z [i]× , and for an odd prime p denote"

> "Example 3.9. The set S50 (see (1.2),(3.5)) is of size 52 +5+1 = 31, comprising the matrices"

> "We say that S ⊆ Γp is Kp -stable if Kp SKp = SKp , or equivalently, Kp Sv0 = Sv0 ."

> "Recall that V is called tempered if it is weakly contained in L2 (Gp ), namely, V ∈ supp µpl ."

> "the reason behind this is that operators on other cells can be encoded in Iwahori-spherical representations (see e.g. [LLP20]), and every infinite-dimensional irreducible unitary representation of P GL3 (Qp ) which is Iwahori-spherical but not spherical happens to be tempered"

> "Corollary 4.3. If Λ acts transitively on B sp , S ⊆ Λ is Kp -stable, and every irreducible spherical Gp -subrepresentation of L2 (Λ\ (G∞ × Gp )) is trivial or tempered, then the nontrivial spectrum of TS∞ on L2 ((Λ ∩ G(Z)) \P U (3)) is contained in Spec(TS |L2 (Bsp ) )."

> "By definition, λram (S) bounds the nontrivial eigenvalues of TS on Ramanujan complexes, and if the assumptions in Cor. 4.3 hold, also of TS∞ on L2 (P U (3))."

> "Furthermore, if (4.5) holds with L20 (G∞ ) replaced by L20 (G∞ )C ∼ = L20 (C\G∞ ) for some finite C ≤ G∞ , the same proof shows that S is a.o.a.c. on C\G∞"

> "Next we observe that if S is Kp -stable then (TS∞ )∗ = TS∞−1 , and since all Hecke operators commute with each other (see e.g. [LSV05a]), this implies that TS∞ is normal, so that kTS∞ |L20 (C\G∞ ) k = max{|λ| | λ ∈ Spec TS∞ |L20 (C\G∞ ) }."

> "Theorem 1.4. Let G = P GU3 (E/Q) be a unitary algebraic group, compact at ∞, and let π be an automorphic representation of G which is Iwahori-spherical at some prime which ramifies in E. Then either π is one-dimensional, or every unramified local factor of π is tempered"

> "For N = 3, 5 this holds unconditionally, hence so does Theorem 1.2 with q = 3, 5 (see Prop. 5.12)"

> "However, the spectral analysis of Hecke operators arising from Λ2 corresponds to the 2-factor of the associated automorphic representations, and currently Theorem 1.4 does not give temperedness at ramified primes."

> "a 96-fold quotient of P U (3). Assuming Conjecture 5.10 we showed that it is in fact golden for P U (3) itself, but even unconditionally we can do slightly better, showing it is golden for the 32-fold quotient C\P U (3)"

## Methods and evidence
- Data / setting: the unitary group PGU₃ over ℚ (E = ℚ[i]), compact at ∞ (G_∞ = PU(3)). The p-adic groups are PGL₃(ℚ_p) (p ≡ 1 mod 4, 2-dimensional building) and the rank-one PGU₃(ℚ_p) (p ≡ 3 mod 4, a (p³+1, p+1)-biregular tree). The arithmetic lattices are Γ_p = PGU₃(ℤ[1/p]) ⊇ Λ_p.
- Baselines: LPS (PU(2), Ramanujan graphs); LSV05 (Ramanujan complexes over F_q(t), which give no golden gates); PS18 (super golden gates for PU(2)).
- Evaluation: proofs.
  - Combinatorial and arithmetic: simple transitivity (Prop. 3.4–3.6), class number one via the Tamagawa number with an explicit real-density integral, and a navigation algorithm (§3.3).
  - Representation-theoretic: Cor. 4.1/4.3, Prop. 4.5 (λ_ram through Hall–Littlewood polynomials and the Harish-Chandra Ξ-function), Prop. 4.7.
  - Automorphic: Theorems 1.4/1.5, from Rogawski, Shin and Ngô.
  - Figure 2.1 shows numerically computed spectra of two finite Cayley complexes, as illustration only.
- Artifacts: "code on the author's website" for the real-density volume computation (§3.2), not checked.

## Limitations and caveats
- PU(3) only. For PU(2) the paper recalls LPS and PS18 and adds nothing; there is no Clifford+T statement.
- **Golden only on a quotient** (unconditionally): PU₃(ℤ)\PU(3) or the 32-fold C\PU(3). PU(3) itself needs Conjecture 5.10, except at levels N = 3, 5. The paper says this plainly, so the abstract ("golden gates for PU(3)") slightly outruns the unconditional Theorem 1.1, which is stated for the quotient. The conditional Theorem 1.2 supplies the rest. Mild; claims_exceed_evidence is not set because the introduction states both theorems precisely.
- Super golden gates (Prop. 6.1) are conditional on temperedness at ramified primes (Remark 5.8).
- The Hecke bounds are spectrum containments. Norms follow only through normality (Prop. 4.6), which holds for K_p-stable S. A non-K_p-stable averaging operator built from Λ is not covered.
- The constants λ_ram(S^{(ℓ)}) of Prop. 4.5 are garbled in the extraction. Only |λ| ≤ 3p (ℓ = 1, colour-one operator) is recorded as `[V]`.
- Read from arXiv v3. The GAFA version was not compared.

## Relevance to the questions
- **(i) Notion.**
  - (1) Ramanujan = **spectrum containment** for every geometric operator (Def. 2.4), which may include non-normal operators on cells. For those it bounds only the spectral radius.
  - (2) The operator **norm** on L²₀(C\G_∞) is what covering needs (Prop. 4.6 via [PS18, Prop. 3.1]).
  - Their bridge: K_p-stable ⇒ T* = T_{S⁻¹} and commuting ⇒ **normal** ⇒ ‖T|L²₀‖ = r(T|L²₀). This holds for **non-symmetric** S such as S′_p.
  - For EGF this separates two kinds of non-symmetric families. A non-symmetric family whose operator lies in a commutative *-algebra of Hecke operators has norm = radius. The non-normal examples (PS17 §5.1's semigroup operator, EGF's two-rotation average) do not.
  - Weak containment ("tempered = weakly contained in L²(G_p)") is the notion that carries spectral bounds from the p-adic group to the archimedean one.
- **(ii) Constants.**
  - For PU(3): every nontrivial colour-one eigenvalue satisfies |λ| ≤ 3p, with |S′_p| = p²+p+1 (31 at p = 5). The reader's normalisation is ≤ 3p/(p²+p+1) = 15/31 ≈ 0.484 at p = 5, for a 31-element **non-symmetric** family, on PU₃(ℤ)\PU(3) unconditionally.
  - For k-regular trees, 2√(k−1) (normalised 2√(k−1)/k).
  - **Nothing for S², EGF's families, or PU(2) Clifford+T.** The mechanism transfers, though (reader's derivation, [P]):
    - EGF's six ±π/4 rotations form a K_P-stable subset of the {√2}-arithmetic group Δ of [[anon2015letter]]: they send the base vertex to all 3 neighbours, twice each.
    - Δ acts transitively with stabiliser C ≅ S₄. So the Cor. 4.3 analogue bounds the operator **only on L²₀(C\SO(3))**, i.e. on octahedrally invariant functions on S², where it equals (1/3)·A_tree, giving 2√2/3.
    - It says nothing on the complement. This is the precise reason no Hecke-operator bound covers the plain six-rotation average on all of L²₀(S²).
- **(iii) Computation.**
  - No certified computation. λ_ram is computed exactly from representation theory: the Harish-Chandra Ξ-function and Macdonald's formula with Hall–Littlewood polynomials. That is a closed-form route for Hecke operators on trees and buildings: an exact upper bound on the nontrivial spectrum, given temperedness.
  - Figure 2.1 is floating-point illustration.
  - For EGF the useful lesson concerns sides of the bound: an automorphic bound gives an **upper bound on the norm, i.e. a lower bound on the gap**, but only on the subspace it covers.
- **(iv) Lean.**
  - (1) Provable from Mathlib: for a normal operator on a complex Hilbert space, ‖T‖ = spectral radius (`IsStarNormal.spectralRadius_eq_nnnorm`, in C*-algebras, so over ℂ).
  - (2) Provable: if E is the orthogonal projection onto C-invariant vectors and P commutes with E, then ‖P‖ = max(‖P|ran E‖, ‖P|ker E‖) ≥ ‖P|ran E‖. A Hecke bound on ran E never bounds P from above on ker E (operator norm and orthogonal projections in Mathlib).
  - (3) A named cited Prop template, `HeckeRamanujanOnStabiliserQuotient`:
    - Hypotheses: a lattice Λ ≤ G_∞ × G_p (G_∞ compact) acting transitively on the vertices with stabiliser C = Λ ∩ K_p; S ⊆ Λ K_p-stable; every spherical constituent of L²(Λ\(G_∞ × G_p)) trivial or tempered.
    - Conclusion: for all f ∈ L²₀(G_∞) left-C-invariant, ‖T_S^∞ f‖ ≤ λ_ram(S)‖f‖.
    - Instantiating it for EGF needs the PU(2) analogue (Δ over ℚ(√2), P = (√2), q = 2, λ_ram = 2·2√2 for the six rotations). The temperedness hypothesis must then be cited from a GL₂ source, since this paper covers PU(3) only.
  - Not a Lean target: Theorems 1.4/1.5 (endoscopic classification).

## Contradictions and tensions
- [[parzanchevski2017super]] Consistent. PS17 §3.2 says the Hecke bound for a transitive, non-simply-transitive S-arithmetic group lives on U_Γ-invariant functions. EP's (4.2)–(4.3) and Cor. 4.3 say the same with Λ∩G(ℤ). EP use [PS18, Prop. 3.1] for covering through the norm. This confirms the round-1 limitation recorded in the PS17 note (bounds on all of L²₀ need simple transitivity).
- [[anon2015letter]] Consistent. EP cite the letter as the origin of golden gates ([Sar15a]). EP's "golden gate set on C\G(ℝ)" makes explicit what the letter leaves implicit for the H–T gates, whose vertex stabiliser is the Clifford group.
- [[benoist2014spectral]] Consistent. The counterexamples to Benoist–de Saxcé's Remark 1 (PS17 §5.1 and the two-rotation family) are non-normal. EP's non-symmetric Hecke operators are normal and show no norm/radius split. Neither contradicts the other.
- [[gamburd1999spectra]] Consistent. EP's Alon–Boppana and Kesten-type benchmark (one cannot beat the universal cover) is the graph form of the GJS Kesten floor.

## Open questions
- Is there a PU(2) statement, for Clifford+T over ℚ(√2) at the ramified prime √2, of the Cor. 4.3 type (on L²(C\PU(2))) or of the full-group type (via a torsion-free congruence subgroup or weak containment)? The GL₂ Ramanujan theorem is known over totally real fields, so the obstruction EP face in PU(3) (endoscopy, ramified factors) should not arise. No read source writes it out.
- Does [LLP20] give norm versus spectral-radius bounds for the non-normal geometric operators that Def. 2.4 covers only spectrally? That is the round-1 lead from PS17; still unread.

## Leads for next round
- term: K_p-stable set; geometric operator; hyperspecial vertex; golden gate set on C\G (quotient covering); a.o.a.c.; naive Ramanujan conjecture; endoscopic lift; Harish-Chandra Ξ-function; Hall–Littlewood polynomials (Macdonald's formula for spherical functions); Iwahori-spherical representations.
- cited: [LLP20] Lubetzky–Lubotzky–Parzanchevski, "Random walks on Ramanujan complexes and digraphs", JEMS 22 (2020) 3441–3466 (non-normal operators; norm vs spectral radius); [PS18] Parzanchevski–Sarnak, Super-Golden-Gates for PU(2) (in the KB); [Sar15a] Sarnak's letter (in the KB as anon2015letter); [KLW10] Kang–Li–Wang, Israel J. Math. 177 (2010) (Ramanujan iff A₁ spectrum); [LSV05a] Lubotzky–Samuels–Vishne, Israel J. Math. 149 (2005); [CHH88] Cowling–Haagerup–Howe, "Almost L² matrix coefficients", J. Reine Angew. Math. 387 (1988) (temperedness ⇔ weak containment; Ξ-function bounds); [BL18] Breuillard–Lubotzky, "Expansion in simple groups", arXiv:1807.03879 (survey); [Lub14] Lubotzky, Ramanujan complexes and high dimensional expanders, Jpn. J. Math. 9 (2014); [BEF+22] Ballantine–Evra–Feigon–Maurischat–Parzanchevski (non-Ramanujan simply transitive lattices); [RS15] Ross–Selinger (Clifford+V approximation).
- author: S. Evra; O. Parzanchevski; E. Lubetzky; A. Lubotzky; T. Kaufman.
