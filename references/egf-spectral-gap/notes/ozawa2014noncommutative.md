# ozawa2014noncommutative — NONCOMMUTATIVE REAL ALGEBRAIC GEOMETRY OF KAZHDAN'S PROPERTY (T)

Narutaka Ozawa
Journal of the Institute of Mathematics of Jussieu 2014 (printed 15(1):85–90, 2016, per kaluba2018certifying ref [16]) · doi:10.1017/s1474748014000309 · arXiv:1312.5431 (v3 read) · `pdf/ozawa2014noncommutative.pdf`

**Tier: T1** — peer-reviewed (JIMJ); a short, complete proof; the criterion is the foundation that three independent groups in this KB turned into certified computations (netzer2014kazhdan, fujiwara2017computing, kaluba2018certifying), and no published critique.
**Relevance: 3** — Q1 (spectral gap of Δ in every representation, the Kazhdan pair), Q3 (the basis of every SOS / group-ring certificate), Q4 (which direction is elementary and Lean-checkable).
**Read:** full text (6 pages, arXiv v3).

## Summary
The starting point is the known fact that a finitely generated group Γ has property (T) iff the Laplacian Δ_µ = 1 − Σ µ(x) x (µ finitely supported, symmetric, generating) has a spectral gap κ > 0 in every orthogonal representation. Equivalently, Δ_µ² − κΔ_µ ≥ 0 in the full group C*-algebra. Ozawa proves that this positivity is already witnessed algebraically: (T) holds iff Δ_µ² − κΔ_µ is a finite sum of hermitian squares Σ ξ_i* ξ_i in the real group ring ℝ[Γ] for some κ > 0. If µ and κ are rational and the spectrum avoids (0, κ] strictly, the squares can be taken in ℚ[Γ] with positive rational weights. The proof combines a group-algebra Positivstellensatz (Theorem 1) with two lemmas on the augmentation ideal I[Γ]: Δ_µ is an order unit of I[Γ] (Lemma 2), and the SOS cone of I[Γ] is the trace of that of ℝ[Γ] (Lemma 3, via conditionally negative type functions and Schoenberg's theorem). Consequences: property (T) is semidecidable, and the author suggests looking for certificates by computer. He produces none himself. Example 5 gives a classical explicit certificate (Ballmann–Świątkowski / Żuk link-graph criterion) supported on the generating set.

## Key points
- [V] Main Theorem: Γ has property (T) iff there exist κ > 0 and ξ_1,…,ξ_n ∈ ℝ[Γ] with Δ_µ² − κΔ_µ = Σ_i ξ_i* ξ_i (abstract; §1 Main Theorem). The "if" direction is the easy one: an SOS identity is positive in every representation.
- [V] The analytic background it rests on (cited, [Va84, BHV08]): (T) ⇔ ∃κ > 0 such that for **every orthogonal representation on a real Hilbert space** spec π(Δ_µ) ⊂ {0} ∪ [κ, +∞) ⇔ Δ_µ² − κΔ_µ ≥ 0 in C*Γ (§1).
- [V] Setting: µ is a finitely supported **symmetric** probability measure whose support generates Γ; Δ_µ = ½ Σ µ(x)(1−x)*(1−x) = 1 − Σ µ(x)x is the *normalised* Laplacian (§1). Non-symmetric µ is not covered.
- [V] Rational certificates exist: if µ is rational, κ is rational, and spec(Δ_µ in C*Γ) ⊂ {0} ∪ (κ, +∞) (open at κ), then Δ_µ² − κΔ_µ = Σ r_i ξ_i* ξ_i with r_i ∈ ℚ₊, ξ_i ∈ ℚ[Γ] (§1 Main Theorem, "Moreover"; §3: a positive real solution of the linear system in (r_i) exists iff a positive rational one does).
- [V] Consequences: property (T) is semidecidable (already observed by Silberman); every (T) group is a quotient of a finitely presented (T) group (Shalom's corollary, reproved) (§1).
- [V] Theorem 1 (Positivstellensatz, citing [Oz13, Sc09]): for hermitian ξ, π(ξ) ≥ 0 for every orthogonal representation iff ξ lies in the closure of Σ²ℝ[Γ], i.e. ξ + ε·1 ∈ Σ²ℝ[Γ] for every ε > 0 (§2). The author notes that this form needs infinitely many equations; the Main Theorem removes the ε (§2).
- [V] Lemma 2: Δ_µ is an order unit of the augmentation ideal I[Γ]. The engine is the inequality (1−xy)*(1−xy) ≤ 2(1−x)*(1−x) + 2(1−y)*(1−y) in the SOS order, so the set of x with (1−x)*(1−x) ≤ RΔ_µ is a subgroup (§3). This inequality is what netzer2014kazhdan makes quantitative to absorb numerical residuals.
- [V] Lemma 3 / Proposition 4: Σ²I[Γ] = I[Γ] ∩ closure(Σ²ℝ[Γ]), proved with conditionally negative type functions and Schoenberg's theorem. Hence for ξ ∈ I[Γ]^h: π(ξ) ≥ 0 for all π ⇔ ξ + εΔ_µ ∈ Σ²I[Γ] for all ε > 0 (§3).
- [P] The proof of the "only if" direction is purely existential. A gap κ′ gives Δ² − (κ′−ε)Δ in the interior of Σ²I[Γ], hence in the dense rational sub-cone. There is no bound on the number or support of the ξ_i, nor on how small ε must be (§3). Constants are therefore ineffective, and no algorithm runtime follows.
- [V] Example 5 (from [BŚ97, Żu03]): if the link graph on S (edges (x,y) with x⁻¹y ∈ S) is connected and its Laplacian Λ has spectrum in {0} ∪ [λ, ∞), then Δ_µ² − (2 − λ⁻¹)Δ_µ = Σ_{i∈S} ξ_i*ξ_i with explicit ξ_i supported on S. So Γ has (T) if λ > 1/2 (§3, Example 5). Here µ is the degree measure on S, not the uniform one.
- [V] The paper produces no new property (T) example and no computed certificate. The computer-assisted search is a hope (§1).

## Verified quotes
> "In this paper, we prove that this phenomenon is witnessed in R[Γ]. Namely, Γ has property (T) if and only if there"

> "It is well-known ([Va84, BHV08]) that the group Γ has property (T) if and only if the Laplacian element ∆µ has a spectral gap, i.e., there is κ > 0 such that for every orthogonal Γ-representation π on a real Hilbert space H the spectrum of π(∆µ ) ∈ B(H) is contained in {0} ∪ [κ, +∞)."

> "In turn, this is equivalent to that ∆2µ − κ∆µ ≥ 0 in the full group C∗ -algebra C∗ Γ."

> "µ be a finitely supported symmetric probability measure on Γ whose support generates Γ"

> "Moreover, if Γ has property (T), µ takes rational values, and κ > 0 is a rational number such that the spectrum of ∆µ in C∗ Γ is contained in {0} ∪ (κ, +∞), then"

> "has a positive real solution if and only if it has a positive rational solution."

> "Another consequence of Main Theorem is that property (T) is semidecidable, a fact which is already observed by Silberman [Si11]."

> "Corollary (Shalom [Sh00]). Every property (T) group is a quotient of a finitely presented property (T) group."

> "(1) π(ξ) ≥ 0 for every orthogonal Γ-representation π. (2) ξ ∈ Σ2 R[Γ], i.e., for every ǫ > 0 one has ξ + ǫ1 ∈ Σ2 R[Γ]."

> "However, this characterization is not very satisfactory, because for a given κ > 0 one has to solve infinitely many equations to verify property (T) of Γ."

> "Lemma 2. The Laplacian element ∆µ is an order unit for I[Γ]."

> "≤ 2(1 − x)∗ (1 − x) + 2(1 − y)∗ (1 − y), it forms a subgroup and hence is equal to Γ."

> "We use the theory of conditionally negative type functions"

> "Indeed, this shows that ∆2µ − κ∆µ is an interior point of Σ2 I[Γ] (inside I[Γ]h )."

> "If the link graph is connected and the spectrum of Λ ... is contained in {0} ∪ [λ, +∞), then there are ξi , i ∈ S, such that"

> "Hence, Γ has property (T) if λ > 1/2."

> "At this moment, the author is unable to provide new examples of property (T) groups, but only hopes this result be useful in proving property (T) for some new cases, possibly with an assist of computers."

## Methods and evidence
- Data / setting: Finitely generated discrete Γ. Symmetric finitely supported generating µ. Real group ring with ξ*(x) = ξ(x⁻¹). Orthogonal representations on real Hilbert spaces. Normalised Laplacian Δ_µ.
- Baselines: Not applicable (pure mathematics). Example 5 recovers the known Ballmann–Świątkowski / Żuk certificate.
- Evaluation (metrics, seeds, variance, held-out?): A proof. Convex-geometry tools: algebraic interior and order units, and the Eidelheit–Kakutani separation theorem (§2). Conditionally negative type functions and Schoenberg's theorem (Lemma 3).
- Artifacts (code / data / weights): None. No certificate is computed.

## Limitations and caveats
- The "only if" direction is ineffective. It bounds neither the support radius of the ξ_i nor the loss in κ, and gives no search complexity. fujiwara2017computing (Problem 5) and kaluba2018certifying (§2) both note that the needed support radius is unknown in advance.
- Symmetric µ only, since Δ_µ must be hermitian. The EGF Markov operator P = Σ α_i f∘Φ_i with a non-symmetric family is not of the form 1 − Δ_µ.
- The certificate is **uniform over all orthogonal representations**, so by the Main Theorem it exists only for groups with property (T). The paper gives no relative-(T) variant and no "positive in one representation" or "positive modulo the kernel of π" variant. Theorem 1 holds for any hermitian ξ, but only up to ε-slack.
- The rational "Moreover" clause needs the spectrum to avoid κ itself (open interval (κ, ∞)). At the exact gap value an SOS certificate may not exist; see the tension with fujiwara2017computing below.
- Abstract vs theorem: they agree. The abstract's computational claim is explicitly a "possibility". `claims_exceed_evidence = false`.
- Normalisation: Ozawa uses the normalised Δ_µ. netzer2014kazhdan, fujiwara2017computing and kaluba2018certifying use the unnormalised Δ = |S| − Σ s = |S|·Δ_µ, so their λ equals |S| times Ozawa's κ.

## Relevance to the questions
- **(i) Notion.** The gap is the **spectral gap of the self-adjoint Laplacian in every orthogonal representation**: spec π(Δ_µ) ⊂ {0} ∪ [κ, ∞). For uniform symmetric µ on S, π(µ) = P and Δ_µ = 1 − P. On the orthocomplement of the invariant vectors this is exactly the **one-sided** bound ⟨Pf, f⟩ ≤ (1−κ)‖f‖². That is the form of `EGF.HasBGSpectralGap` with c = 1 − κ, but required uniformly over all representations. The cited equivalences are: (T) ⇔ uniform gap of Δ_µ ⇔ Δ_µ² − κΔ_µ ≥ 0 in C*Γ ⇔ (Main Theorem) exact SOS in ℝ[Γ]. Nothing is said about the bottom of spec(P) (eigenvalues near −1), about ‖P‖ on L²₀, or about the spectral radius. Non-symmetric µ is excluded. The paper therefore does **not** address correction C-30 (one-sided bound vs spectral radius).
- **(ii) Constants.** The Main Theorem gives none: it is existential and ineffective. The only explicit constant is Example 5: κ = 2 − 1/λ (normalised) from the link-graph gap λ, which is positive iff λ > 1/2.
- **(iii) Computation.** No computation in this paper. It supplies the *format* every later certificate uses: an exact identity Δ² − κΔ = Σ ξ_i*ξ_i in ℚ[Γ]. Such an identity certifies a **lower bound** κ on the Laplacian gap (an upper bound 1 − κ on the top of spec P) in every representation. A test vector, by contrast, gives the opposite side: an upper bound on the gap.
- **(iv) Lean.** (a) *Definitions:* the involution on `MonoidAlgebra ℚ Γ` (star(single g a) = single g⁻¹ a); a grep of the hub's Mathlib v4.31.0 checkout found no `Star`/`StarRing` instance on `MonoidAlgebra` and no property (T) or Kazhdan development, so this must be defined. Also needed: the SOS cone as the additive submonoid generated by star x * x, the augmentation ideal, and Δ_S := |S|·1 − Σ_{s∈S} single s 1. (b) *Theorem provable from Mathlib*, the easy direction: if Δ² − κΔ ∈ SOS then for every unitary or orthogonal representation π, π(Δ)² − κπ(Δ) is a positive operator. This uses π(ξ*ξ) = π(ξ)†π(ξ) and `ContinuousLinearMap.isPositive_adjoint_comp_self`. Then ⟨π(Δ)v, v⟩ ≥ κ‖v‖² for v ⊥ ker π(Δ), using the continuous functional calculus or the StarOrderedRing on E →L[𝕜] E (`Mathlib/Analysis/InnerProductSpace/StarOrder.lean`). Also ker π(Δ) = Γ-invariant vectors, because ⟨π(Δ)v,v⟩ = ½Σ‖v − π(s)v‖². (c) *Algebraic lemma provable outright:* the Lemma 2 inequality is the SOS identity 2a*a + 2b*b − (a+b)*(a+b) = (a−b)*(a−b) with a = 1−x, b = x(1−y), using b*b = (1−y)*(1−y). (d) *Named cited Prop, needed only for completeness theorems and not for a checker:* `OzawaMainTheorem`: for Γ finitely generated and µ finitely supported, symmetric and generating, PropertyT Γ → ∃ κ > 0, Δ_µ² − κΔ_µ ∈ SOS(ℝ[Γ]), plus the rational version under spec ⊂ {0} ∪ (κ, ∞). (e) *Application to EGF:* none directly. The groups generated by the families of record lack (T): the torus families map onto subgroups of SL₂(ℤ) containing S and T, i.e. onto SL₂(ℤ), and (T) passes to quotients; translation-only families are infinite abelian; two rotations freely generating a dense subgroup of SO(3) give a free group. So by the "if" direction **no such certificate exists** for them. The (T) status of the six ±π/4 rotations was not checked here. A Koopman-specific certificate would need a variant this paper does not provide.

## Contradictions and tensions
- [[fujiwara2017computing]] states that the spectral condition and the SOS condition are "equivalent for a same constant ε ([Oz])". This paper proves equality only at the level of suprema. Exact (rational) SOS is guaranteed for κ when the spectrum avoids (0, κ] strictly, and the ε-free form holds for every κ < κ′ (§3 proof: κ = κ′ − ε). fujiwara2017computing's own Problem (5) asks whether the supremum is attained, which concedes the point. [[kaluba2018certifying]] states it correctly ("the maximal such λ is equal to λ(G,S)").
- Normalisation mismatch with [[netzer2014kazhdan]], [[fujiwara2017computing]] and [[kaluba2018certifying]]: they use unnormalised Δ, so their λ is |S| times κ here. This is a convention difference, not a disagreement.
- [[schmidt1981amenability]] asks what certifies a gap for a fixed action of a group that is neither amenable nor (T), such as SL(2,ℤ) or a free group on 𝕋² or S². This paper settles one route negatively: an SOS identity in ℝ[Γ] implies (T), so the group-ring certificate is unavailable for such groups. The two notes are complementary, not contradictory.

## Open questions
- Is there an Ozawa-type algebraic characterisation of **relative** property (T) for a pair (G, H), e.g. (SL₂(ℤ) ⋉ ℤ², ℤ²)? Or of a spectral gap in **one fixed representation** π (positivity modulo the kernel of π)? For the Koopman representation of a free dense subgroup of SO(3) on L²₀(S²), every nonzero finitely supported group-ring element acts nontrivially: by Peter–Weyl all irreducibles ℓ ≥ 1 occur, so a finitely supported measure killed by all of them is 0. "Modulo the kernel" therefore buys nothing there (reviewer's inference).
- Can one bound a priori the support radius of the ξ_i, or the size of the rationals, in terms of κ′ − κ? The proof gives nothing. This matters for whether a Lean checker's input size is bounded.
- For non-symmetric µ, does the same machinery certify a norm bound on L²₀ through the hermitian element 1 − µ̌*µ? That is Δ for the symmetric measure µ̌*µ, which requires supp(µ̌*µ) to generate. This would address the EGF radius issue (C-30), but the paper does not discuss it.

## Leads for next round
- term: Positivstellensatz for group algebras; order unit / algebraic interior point; Archimedean closure of the SOS cone; semi-pre-C*-algebra; conditionally negative type function + Schoenberg; semidecidability of property (T); link-graph (Garland / Żuk) spectral criterion "λ₁ > 1/2"; relative property (T) sum of squares; positivity in a quotient of the group algebra.
- cited: [BHV08] Bekka–de la Harpe–Valette, *Kazhdan's property (T)* (Ch. 5, Thm 5.6.1); [BO08] Brown–Ozawa, Ch. 12 (Thm 12.1.15); [Va84] Valette 1984, minimal projections and property (T); [BŚ97] Ballmann–Świątkowski 1997; [Żu03] Żuk 2003, "Property (T) and Kazhdan constants for discrete groups"; [NT13] Netzer–Thom, real closed separation theorems; [Oz13] Ozawa, Connes embedding: algebraic approaches; [Sc09] Schmüdgen, noncommutative real algebraic geometry; [Si11] Silberman lectures (semidecidability); [Sh00] Shalom 2000.
- author: N. Ozawa; T. Netzer; A. Thom; K. Schmüdgen; M. Kaluba; P. Nowak; D. Kielak (later SOS proofs of (T) for Aut(F_n) and SL_n(ℤ), not cited here: search "Kaluba Nowak Ozawa Aut(F5) property (T)" and "Kaluba Kielak Nowak property (T) Aut(F_n)").
