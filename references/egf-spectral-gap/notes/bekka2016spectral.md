# bekka2016spectral — Spectral rigidity of group actions on homogeneous spaces

Bachir Bekka
arXiv 2016 · arXiv:1602.02892 (v2, 11 May 2016) · `pdf/bekka2016spectral.pdf`

**Tier: T2** — invited survey by the author of the standard reference (BHV). Every result the review would reuse is either proved in the text (Prop. 3.4 for discrete groups, Lemma 5.6, Thm 5.7, Prop. 5.14–5.15, Thm 7.1, Cheeger's inequality, Kesten's free-group formula) or attributed to a named peer-reviewed source. It agrees with bekka2015spectral, conze2013ergodicity and schmidt1981amenability (consensus). The KB records only the arXiv version; publication in a handbook is the reader's unverified recollection. Not T1 because the introduction misstates the spectral-radius criterion for probability-preserving actions (see Limitations), and Example 10.8 has two typos.
**Relevance: 3** — Q1: the averaging-operator criteria for the gap, with "adapted" and "strongly adapted" kept apart, and the infinite-measure theory (co-amenability), where radius, norm and gap coincide. Q2: an *exact* norm identity on 𝕋², ‖π_T(μ)‖ = ‖π_Γ(μ)‖, for every μ; and the infinite-measure obstruction that settles EGF family (c). Q3: Kesten's formula with an elementary proof, and Cheeger's inequality. Q4: elementary proofs a Lean development can follow.
**Read:** full text (arXiv v2, 60 pp.).

## Summary
The survey studies the Spectral Gap Property (SGP) of a measurable action G ↷ (X, m): no almost-invariant vectors in L²₀, where L²₀ means the whole of L²(X, m) when m is infinite (case A) and the mean-zero functions when m is an invariant probability (case B). It recasts the SGP through averaging operators π_X(μ). For μ strongly adapted (support in no coset of a proper closed subgroup) and absolutely continuous, the SGP is equivalent to ‖π(μ)‖ < 1. For μ adapted and absolutely continuous, it is equivalent to 1 ∉ σ(π(μ)) (Prop. 3.4). In case A, Guivarc'h's theorem (Thm 5.7) makes "no SGP", co-amenability (an invariant mean on L^∞(X)) and r_spec(π_X(μ)) = 1 equivalent, for one adapted μ or for all μ. Shalom's inequality ‖π_X(μ)‖ ≥ ‖π_G(μ)‖ (Prop. 5.15) then shows that amenable groups never have the SGP, in any measure-class-preserving action. Case B covers del Junco–Rosenblatt (countable amenable ⇒ no SGP), SGP ⇒ strong ergodicity and Schmidt's counterexample to the converse, lattices in locally compact groups (including a full Cheeger-inequality proof for PGL₂ over F_q((t⁻¹))), and the Bekka–Guivarc'h torus and nilmanifold theorems. For d = 2 it gives the exact identity ‖π_T(μ)‖ = ‖π_Γ(μ)‖ for every probability μ on Γ ⊂ GL₂(ℤ) (Example 9.4). Section 6 bounds ‖π(μ)‖ by powers of ‖π_G(μ)‖ through strong L^p decay (Cowling, Moore, Nevo). Section 10 gives two applications: Margulis expanders from property (T), and a lower bound on the Lyapunov exponent from r_spec.

## Key points
- [V] Two settings. (A) m infinite, and "L²₀(X, m)" then denotes the whole of L²(X, m). (B) m an invariant probability, L²₀ = (ℂ1)^⊥ (§1, §3).
- [V] Definition 3.1. The SGP holds iff there are a compact Q ⊂ G and ε > 0 with sup_{s∈Q}‖π_X(s)f − f‖ ≥ ε‖f‖ for every f ∈ L²₀. This is a Kazhdan pair (Q, ε) for the Koopman representation on L²₀. For σ-compact G it is equivalent to "no almost-invariant sequence" (Remark 3.3) (§3).
- [V] μ is *adapted* if supp μ generates a dense subgroup, and *strongly adapted* if supp μ lies in no coset of a proper closed subgroup. Strongly adapted ⇔ μ̌ * μ adapted (§3.1).
- [V] Proposition 3.4. Equivalent: (i) the SGP; (ii) ‖π(μ)‖ < 1 for any (or some) strongly adapted, absolutely continuous μ; (iii) 1 is not a spectral value of π(μ) for any (or some) adapted, absolutely continuous μ. The text proves (i) ⇔ (ii) only for discrete G, through ‖π(μ̌ * μ)‖ = ‖π(μ)‖², and cites BHV G.4.2 for the rest (§3.1).
- [P] For a countable group with the discrete topology every μ is absolutely continuous. So for EGF's countable groups Prop. 3.4 reads: SGP ⇔ ‖P‖ < 1 when μ is strongly adapted, and SGP ⇔ 1 ∉ σ(P) when μ is adapted. Neither form gives r(P|L²₀) < 1 for a merely adapted (periodic) μ (§3.1; reader's reading).
- [C: vs this paper's own Prop. 3.4 and [[conze2013ergodicity]]] The introduction states: for adapted μ, SGP ⇔ r_spec(π_X(μ)) < 1. It names no absolute continuity and no aperiodicity. That is correct in case A (Thm 5.7) and false in case B. Reader's counterexample: ℤ/2 swapping two points, with μ = δ_s. The SGP holds (Q = G, ε = 2), but π(μ) = −1 on L²₀, so r_spec = 1. For a non-discrete compact G (SO(3) acting on S², where the SGP is trivial with Q = G), the sentence would also give r < 1 for every adapted finitely supported μ, which is the open spectral-gap problem (§1 vs §3.1).
- [V] The convergence the survey attaches to the SGP: E f(S_n x) → ∫f dm in L² "with an exponentially fast rate of order λⁿ with λ = ‖π_X(μ)‖". This is a norm rate; it is useful only when ‖π_X(μ)‖ < 1, i.e. for strongly adapted μ (§1).
- [V] Theorem 3.13 (uniform gap). For a group with property (T) and μ strongly adapted and absolutely continuous, there is C < 1 with ‖π(μ)‖ < C for every unitary π without invariant vectors (§3.3). [P] The proof is by contradiction, so C is ineffective.
- [V] Theorem 3.20 (Kesten; Derriennic–Guivarc'h). For strongly adapted μ: G amenable ⇔ ‖π_G(μ)‖ = 1 (§3.4).
- [V] Remark 3.21 (spectral radius versus norm). On F₂ with μ uniform on {a, b}, ‖π_G(μ)‖ = 1 although F₂ is non-amenable and r_spec < 1. The proof: ‖π_G(μ)‖ = ‖π_G(δ_{a⁻¹} * μ)‖, and that measure is supported on the cyclic, hence amenable, ⟨a⁻¹b⟩ (§3.4).
- [P] Kesten's formula: for F_N with μ uniform on {a_i^{±1}}, ρ = ‖π_Γ(μ)‖ = √(2N − 1)/N. On the d-regular tree, ‖M‖ = 2√(d − 1)/d. The upper bound is Friedman's weighted AM–GM inequality over the distance-to-origin function; the lower bound uses radial test functions f_n(v) = (λ_n/√(d−1))^{δ(v)}. The displayed formulas are garbled in the extraction (§4.2).
- [V] Remark 4.1. (ii) For any group generated by N elements, ρ ≥ √(2N − 1)/N, with equality only for the free group (Kesten). (iii) For a specific group and generating set, the spectral radius is "usually difficult to compute or even to find bounds for", with pointers to Gouëzel 2015 (surface groups) and Woess 2000 (§4.2).
- [V] Lemma 5.6. On L²(X, m), r_spec(π_X(μ)) = 1 ⇒ 1 is an approximate eigenvalue of π_X(μ) (§5.1). [P] The proof uses ξ ↦ |ξ|, i.e. positivity of the Koopman operator on all of L²(X). That is why the radius criterion holds in case A and fails on L²₀ of a probability space.
- [V] Theorem 5.7 (Guivarc'h 1980). For any σ-finite quasi-invariant m, on L²(X, m), the following are equivalent: (i) co-amenable; (ii) no SGP; (iii) r_spec(π_X(μ)) = 1 for **every** probability μ; (iv) ‖π_X(μ)‖ = 1 for some strongly adapted μ; (v) r_spec(π_X(μ)) = 1 for some adapted μ (§5.1).
- [V] Proposition 5.15 (Shalom). ‖π_X(μ)‖ ≥ ‖π_G(μ)‖ for every probability μ and every action on a σ-finite measure space (§5.3). Corollary 5.16: every action of an amenable group is co-amenable (§5.3).
- [V] Theorem 5.19. A totally irreducible, non-relatively-compact G ⊂ SL(V) has the SGP on V∖{0} with Lebesgue measure (infinite measure) (§5.4). Example 10.8 adds that SL₂(ℝ) on L²(ℝ²) is weakly contained in the regular representation (§10.2). Linear maps of ℝ² can therefore have a gap where translations cannot.
- [V] §6. Under the SGP and for strongly adapted μ, ‖π_X(μ)‖ < 1, and quantification means an upper bound on it. Corollary 6.6: for G simple with finite centre and π with the SGP, ‖π(μ)‖ ≤ ‖π_G(μ)‖^{1/N} for every μ, with N uniform in π under (T). Remark 6.3: p(SL_n(ℝ)) = 2n − 2 for n ≥ 3 (§6).
- [V] Theorem 7.1 (del Junco–Rosenblatt): a countable amenable group has no SGP on a non-atomic probability space. Remark 7.2: this fails for non-discrete groups, since a compact G acting on itself has the SGP. Corollary 7.3: an amenable non-atomic factor kills the SGP (§7.1).
- [V] Proposition 7.9: SGP ⇒ strongly ergodic. Example 7.10 (Schmidt): an F₃-action that is strongly ergodic without the SGP. Theorem 7.11 (Schmidt): amenable ⇒ never strongly ergodic. Theorem 7.6 (Hjorth–Kechris): the SGP is not an orbit-equivalence invariant (§7.2).
- [V] Theorem 8.4 (Lawler–Sokal; Sinclair–Jerrum), with a complete proof, and Remark 8.7. For an irreducible **reversible** chain on a countable set with finite stationary measure: h(X)²/8 ≤ λ₁ ≤ 2h(X), where λ₁ = inf σ(I − M) on ℓ²₀ and h is the Cheeger constant (§8.3.1).
- [V] Theorem 9.1 (Bekka–Guivarc'h). Γ ⊂ GL_d(ℤ) has the SGP on 𝕋^d iff no non-trivial Γ-invariant torus factor carries an amenable (equivalently virtually abelian) projection of Γ. Corollary 9.2: not virtually abelian and ℚ-irreducible ⇒ SGP (§9).
- [V] Example 9.4. Fourier gives L²₀(𝕋^d) ≅ ℓ²(ℤ^d∖{0}) = ⊕_s ℓ²(Γ/Γ_s), so ‖π_T(μ)‖ = sup_s ‖π_{Γ/Γ_s}(μ)‖ for **every** probability μ on Γ. For d = 2 every stabiliser is amenable, hence ‖π_T(μ)‖ = ‖π_Γ(μ)‖ (equality, no symmetry assumed), and Γ ↷ 𝕋² has the SGP iff Γ is non-amenable (§9).
- [V] Theorem 9.5: SGP on a nilmanifold ⇔ SGP on its maximal torus factor. Example 9.6 (Heisenberg, μ symmetric on SL₂(ℤ)): ‖π_X(μ)‖ ≤ ‖π_Γ(μ)‖^{1/4} (§9).
- [P] Lemma 10.1: λ₁ ≥ ½(1 − ‖π⁰_G(μ)‖)² on a finite Cayley graph. Example 10.4: an expanding constant ε ≈ 10⁻⁶/4 for SL₃(ℤ/p). Both displays are garbled in the extraction (§10.1).
- [V] Example 10.8 uses ‖π_Γ(μ)‖ = √3/2 for the free group generated by the shears by 2 and states λ₁(μ) ≳ 0.015617 (§10.2). [P] Two typos, by the reader's check: b is printed equal to a = [[1,2],[0,1]] (b must be [[1,0],[2,1]]), and 0.015617 equals ¼·log₁₀(2/√3); with natural logarithms the bound is ¼·ln(2/√3) ≈ 0.0360.

## Verified quotes
> "We will deal both with spaces X with an infinite measure as well as with spaces with an invariant probability measure."

> "We say that the action of G on (X, m) has the Spectral Gap Property if the representation πX on L20 (X, m) does not have almost invariant vectors"

> "Here, we have denoted the space L2 (X, m) by L20 (X, m) in the case where m is an infinite measure."

> "Assume that µ is adapted, that is, the support supp(µ) of µ generates a dense subgroup of G. Then the action of G on X has the Spectral Gap Property if and only if rspec (πX (µ)) < 1."

> "with an exponentially fast rate of order λn with λ = kπX (µ)k."

> "The action of G on X has the Spectral Gap Property, if there exists a compact set Q of G and ε > 0 such that"

> "We will also consider the stronger condition that supp(µ) is not contained in the coset of a proper closed subgroup of G. In this case, we say that µ is strongly adapted."

> "(ii) kπ(µ)k < 1 for any (or for some) probability measure µ on G which is strongly adapted and absolutely continuous;"

> "(iii) 1 is not a spectral value of π(µ) for any (or for some) probability measure µ on G which is adapted and absolutely continuous."

> "We just give the proof of the equivalence of (i) and (ii) in the case where G = Γ discrete, and refer to Proposition G.4.2 in [BHV] for the complete proof."

> "Then there exists C < 1 such that kπ(µ)k < C for every unitary representation (π, H) of G without non-zero invariant vectors."

> "and µ a strongly adapted probability measure on G. The following statements are equivalent. 1. the group G is amenable; 2. kπG (µ)k = 1."

> "It may happen that kπG (µ)k = 1 for an adapted probability measure µ even when the group G is non-amenable (of course, we then have rspec (πG (µ)) < 1)."

> "So, kπG (µ)k = 1, although supp(µ) generates F2 and F2 is not amenable."

> "Kesten determined in [Kest59b] the exact value for the spectral radius of simple random walk on a free group."

> "2N − 1 ρ = kπΓ (µ)k ="

> "Kesten (see [Kest59b]) proved that, if one"

> "Given a specific group Γ generated by a finite set S, it is usually difficult to compute or even to find bounds for the spectral radius of the corresponding random walk."

> "Let µ be a probability measure on G with rspec (πX (µ)) = 1. Then 1 belongs to the spectrum σ(πX (µ)) of πX (µ); more precisely, 1 is an approximate eigenvalue of πX (µ)."

> "Let G y X be an action of the separable locally compact group G on the measure space (X, m), where m is a σ-finite quasi-invariant measure on X. The following properties are equivalent:"

> "(ii) the representation πX of G does not have the Spectral Gap Property;"

> "(iii) we have rspec (πX (µ)) = 1 for every probability measure µ on G;"

> "(iv) we have kπX (µ)k = 1 for some strongly adapted probability measure µ on G;"

> "(v) we have rspec (πX (µ)) = 1 for some adapted probability measure µ on G."

> "(Observe that G y X is trivially co-amenable if m is a G-invariant probability measure; so, our interest is in the case where m is either infinite or not invariant.)"

> "For every probability measure µ on G, we have kπX (µ)k ≥ kπG (µ)k."

> "Let G be an amenable separable locally compact group. Then every action G y X on a measure space (X, m) is co-amenable."

> "Let G be a totally irreducible subgroup in SL(V ). Assume that G is not relatively compact in SL(V ). Then G y V \ {0} has the Spectral Gap Property."

> "So, given a strongly adapted probability measure µ on G, we have kπX (µ)k < 1. For various applications (see Section 10), it is important to have an upper bound for kπX (µ)k."

> "Then there exists N ≥ 1 such that, for every probability measure µ on G, we have kπ(µ)k ≤ kπG (µ)k1/N ."

> "For instance, one has p(SLn (R)) = 2n − 2 for n ≥ 3."

> "Let Γ be a countable amenable group with a measure preserving action on a non atomic probability space (X, m). Then Γ y X does not have the Spectral Gap Property."

> "Theorem 7.1 may fail when G is amenable and not discrete. Indeed, when G is a compact infinite group, the action G on itself by left translation has the Spectral Gap Property (as probability measure preserving action)."

> "If Γ y X has the Spectral Gap Property, then Γ y X is strongly ergodic."

> "As we are going to show, the action Γ y X is strongly ergodic and does not have the Spectral Gap Property."

> "Then no measure preserving action Γ y X on a non-atomic probability space (X, m) is strongly ergodic."

> "We also assume that µ is reversible: there exists a stationary measure m for µ"

> "We have h(X)2 ≤ λ1 . 8 Consequently, if h(X) > 0 then λ1 > 0."

> "There is also an upper bound which is almost trivial, namely λ1 ≤ 2h(X)."

> "(ii) There exists no non-trivial Γ-invariant torus factor T such that the projection of Γ on Aut(T ) is amenable."

> "So, Γ y T has the Spectral Gap Property if and only if the action Γ y Zd \ {0} is not co-amenable."

> "kπT (µ)k = sup kπΓ/Γs (µ)k s∈S for every probability measure µ on Γ."

> "Let d = 2. Then every subgroup ... amenable, ... as it is conjugate inside ... GL2 (R) to a subgroup of N ="

> "Hence, kπΓ/Γs (µ)k = ... kπΓ (µ)k and so kπT (µ)k = kπΓ (µ)k. In particular, Γ y T has the Spectral Gap Property if and only if Γ is not amenable."

> "The following theorem reduces the question of the Spectral Gap Property for groups of automorphism of nilmanifolds to the same question for groups acting on tori."

> "Summarizing, we have kπX (µ)k ≤ kπΓ (µ)k1/4 ."

> "Indeed, the subgroup Γ generated by the support of µ is the free group on a and b and is a subgroup (of index 12) of SL2 (Z)."

> "≈ 0.015617 for the corresponding top Lyapunov exponent λ1 (µ)."

> "It can be shown that ε ≈"

## Methods and evidence
- Data / setting: separable locally compact G acting measurably on (X, m), m σ-finite and quasi-invariant. Koopman representation π_X(g)f(x) = c(g⁻¹, x)^{1/2} f(g⁻¹x), and averaging operators π_X(μ) = ∫ π_X(g) dμ(g). Case A (m infinite, on all of L²) and case B (m invariant probability, on L²₀) are treated separately.
- Baselines: not applicable (survey). The results compiled are Kesten 1959, Derriennic–Guivarc'h 1973, Guivarc'h 1980, Eymard 1972, Shalom 2000, del Junco–Rosenblatt 1979, Schmidt 1981, Connes–Weiss 1980, Bekka–Guivarc'h 2015, Bekka–Heu 2011, Bekka–Lubotzky 2011, Bekka–de Cornulier 2008, Cowling 1979, Moore 1987, Nevo 1998.
- Evaluation: proofs. Complete proofs for Prop. 3.4 (discrete case), Thm 3.13, Kesten's free-group formula (Friedman's argument), Lemma 5.6, Thm 5.7, Prop. 5.14–5.15, Thm 5.11 (Følner sets), Thm 5.19, Thm 7.1, Example 7.10, Cheeger's inequality, Prop. 8.8 and Prop. 10.5. Other results are cited.
- Artifacts: none. No computation.

## Limitations and caveats
- **The introduction overstates the radius criterion** (factor `claims_exceed_evidence`). It says that, for adapted μ, the SGP holds iff r_spec(π_X(μ)) < 1. The body proves this only in case A (Thm 5.7), where the Koopman operator acts on all of L²(X) and positivity (Lemma 5.6) turns a unit-modulus spectral value into the approximate eigenvalue 1. In case B, Prop. 3.4 gives only "1 ∉ σ(π(μ))" for adapted μ and "‖π(μ)‖ < 1" for strongly adapted μ, and both need absolute continuity. Reader's counterexample to the introduction in case B: ℤ/2 swapping two points, with μ = δ_s. The correct case-B statement for periodic μ is conze2013ergodicity Cor. 3.12: SGP ⇒ r < 1 iff supp μ avoids the cosets of ker χ for every non-trivial character χ realised by an L² eigenfunction. Since round 1 established that EGF's families of record are periodic, this caveat bears directly on EGF.
- Absolute continuity matters for non-discrete G. For SO(3), "SGP of SO(3) ↷ S²" is trivial (Remark 7.2), and Prop. 3.4 says nothing about finitely supported μ. For EGF, the right reading is the countable group Γ = ⟨Φ_i⟩ with its discrete topology, where every μ is absolutely continuous.
- Prop. 3.4 is proved in the text only for discrete groups, and only (i) ⇔ (ii); the rest is cited to BHV G.4.2.
- Quantification (§6) is via strong L^p decay and needs a simple Lie group, or (T). The integers N in Cor. 6.6 and the C in Thm 3.13 are not computed, except p(SL_n(ℝ)) = 2n − 2 and the exponent 1/4 for the Heisenberg nilmanifold. Remark 4.1(iii) concedes that the spectral radius of a specific walk is usually hard even to bound.
- The survey has nothing on compact groups or spheres (rotations), apart from Remark 7.2 and a citation of Bourgain–Gamburd. There are no explicit constants for SO(3) or S².
- Example 10.8 typos (reader's check against the PDF): b is printed as [[1,2],[0,1]], the same as a. The value 0.015617 is ¼·log₁₀(2/√3); the natural-log value is ≈ 0.0360. The direction of the inequality is unaffected.
- Example 9.4 relies on "λ_{Γ/Γ_s} ≺ λ_Γ for amenable Γ_s" (cited as BHV Thm F.3.5 in Example 5.10) and on Prop. 5.15 for the reverse inequality. Neither step is spelled out at that point of the text.

## Relevance to the questions
- **(i) Notion.** The SGP is "no almost-invariant vectors on L²₀", stated as a Kazhdan pair (Q, ε) (Def. 3.1). Relations proved or cited:
  - Case B (probability), non-symmetric μ allowed. For strongly adapted, absolutely continuous μ: SGP ⇔ ‖π(μ)‖ < 1. For adapted μ: SGP ⇔ 1 ∉ σ(π(μ)) (Prop. 3.4). The radius version holds for strongly adapted μ, since r ≤ ‖·‖ < 1 and conversely r < 1 ⇒ 1 ∉ σ. It fails for periodic μ (the counterexample under Limitations).
  - Case A (infinite measure). SGP ⇔ r(π_X(μ)) < 1 for one, equivalently every, adapted μ ⇔ ‖π_X(μ)‖ < 1 for strongly adapted μ (Thm 5.7). Failure of the SGP forces r = 1 for **every** μ and makes 1 an approximate eigenvalue (Lemma 5.6), so the one-sided Rayleigh bound fails too.
  - Norm versus radius. ‖π_G(μ)‖ = 1 while r < 1, for μ uniform on {a, b} in F₂ (Remark 3.21). This is the group-level form of round 1's {S, T} example.
  - SGP ⇒ strong ergodicity, not conversely (Prop. 7.9, Example 7.10). Amenable ⇒ neither (Thm 7.1, Thm 7.11).
  - (T) ⇒ uniform gap over all representations (Thm 3.13).
  - Which convergence: the survey quotes L² convergence at rate ‖π_X(μ)‖ⁿ, a norm rate (§1).
- **(ii) Constants.**
  - Kesten: ‖π_{F_N}(μ)‖ = √(2N − 1)/N, and ‖M‖ = 2√(d−1)/d on the d-regular tree, with a complete elementary proof (§4.2). Lower bound √(2N − 1)/N for any N-generated group, equality iff free (Remark 4.1).
  - Example 9.4 turns these into **exact** torus norms. For Γ ⊂ GL₂(ℤ) and every probability μ on Γ, ‖P|L²₀(𝕋²)‖ = ‖λ_Γ(μ)‖.
    - Reader's derivation (graded [P]). For the free pair of shears by 2 with uniform weights on a^{±1}, b^{±1} and zero translations, ‖P|L²₀(𝕋²)‖ = √3/2 exactly; the survey itself uses ‖π_Γ(μ)‖ = √3/2 for this group in Example 10.8. With translations, ‖P‖ ≤ √3/2 by bekka2015spectral Prop. 19. This upgrades round 1's [D] "≤ √3/2" to an equality for the linear part.
    - Reader's derivation, {S^{±1}, T^{±1}} uniform. ‖P|L²₀(𝕋²)‖ = ‖λ_{SL₂(ℤ)}(μ)‖, strictly between √3/2 and 1. It is > √3/2 by Kesten's equality case, because S⁴ = 1 and so SL₂(ℤ) is not free on S, T. It is < 1 by Thm 5.7 (v) applied to SL₂(ℤ) acting on itself. The survey gives no value for it.
  - Cheeger: h²/8 ≤ λ₁ ≤ 2h for reversible chains (Thm 8.4, Remark 8.7). Cowling exponent p(SL_n(ℝ)) = 2n − 2. Heisenberg: ‖π_X(μ)‖ ≤ ‖π_Γ(μ)‖^{1/4}.
  - Ineffective: Thm 3.13, Cor. 6.4/6.6 (N unspecified), Thm 9.1, Thm 9.5.
- **(iii) Computation.**
  - No numerics. Two certifying mechanisms, with their sides:
    - Friedman's weighted AM–GM argument certifies an **upper bound on the norm**, i.e. a lower bound on the gap, for tree-like (free) walks. Radial test functions give the matching lower bound on the norm.
    - Cheeger's inequality certifies λ₁ ≥ h²/8 (a lower bound on the one-sided gap) for reversible chains from a combinatorial lower bound on h. The cut S gives λ₁ ≤ 2h (an upper bound on the gap).
  - Example 9.4 reduces the torus to the regular representation of Γ, so certifying ‖λ_Γ(μ)‖ certifies the torus norm. The survey warns this is usually hard for non-free Γ, citing Gouëzel's numerical lower bound for surface groups as one route.
  - Reader's derivation (graded [P]) for EGF tori, any weights, no symmetry. Apply Example 9.4 to μ^{*n}: ‖Pⁿ|L²₀(𝕋²)‖ = ‖λ_Γ(μ)ⁿ‖, so r(P|L²₀(𝕋²)) = r(λ_Γ(μ)). Thm 5.7 (v), applied to Γ acting on itself with counting measure (Remark 5.2(i)), gives r(λ_Γ(μ)) < 1 for adapted μ on a non-amenable Γ. With translations, bekka2015spectral Prop. 19 applied to μ^{*n} gives r(P_aff) ≤ r(P_lin). Hence **r(P|L²₀(𝕋²)) < 1 for every affine family on 𝕋² whose linear parts generate a non-amenable subgroup of GL₂(ℤ)**, with any positive weights and any translations, including the periodic {S, T}, where ‖P‖ = 1 by the Remark 3.21 argument (⟨S⁻¹T⟩ is finite). This agrees with conze2013ergodicity Cor. 3.12 and the round-1 [D]s, by a route that also yields the value r = r(λ_Γ(μ)).
- **(iv) Lean.**
  - Definitions: `SpectralGapProperty` as a Kazhdan pair on L²₀ (Def. 3.1), plus `Adapted` and `StronglyAdapted` predicates on finitely supported μ.
  - Provable from Mathlib, with modest effort:
    - Prop. 3.4 (i) ⇔ (ii) for countable groups (the proof is half a page: C*-identity ‖T*T‖ = ‖T‖², spectrum of a positive self-adjoint operator; Mathlib has `CStarRing` and the spectrum of self-adjoint operators).
    - Lemma 5.6 and Thm 5.7 (ii) ⇒ (iii), for the infinite-measure case (Lp lattice operations, `Lp.compMeasurePreserving`).
    - Cheeger's inequality on a countable reversible chain (co-area formula, Cauchy–Schwarz; finite sums and tsum in Mathlib).
    - Friedman's proof of ‖M‖ ≤ 2√(d−1)/d on a tree (ℓ² on `FreeGroup`; needs `lp` and a distance function).
  - Named cited Props:
    - `Bekka.torus2_norm_eq_regular` (Example 9.4). Hypotheses: Γ ⊂ GL₂(ℤ) a subgroup; μ a finitely supported probability on Γ. Conclusion: ‖π_{𝕋²}(μ)|L²₀‖ = ‖λ_Γ(μ)‖. Its ingredients are weak containment of quasi-regular representations with amenable stabilisers, which is far from Mathlib, and Shalom's Prop. 5.15.
    - `Guivarch.coamenable_iff` (Thm 5.7), carried for the infinite-measure case if not proved.
  - Application to EGF:
    - (a) Tori: torus2_norm_eq_regular + Kesten ⇒ explicit two-sided bound √3/2 for the shears-by-2 family; radius < 1 for {S, T}.
    - (c) ℝ² translations: Cor. 5.16 + Thm 5.7 ⇒ r(P|L²(ℝ²)) = ‖P‖ = 1 and 1 is an approximate eigenvalue. Every spectral-gap notion fails (see Contradictions/[[boutonnet2018local]]).
    - (b) S²: nothing beyond the discrete-group reading of Prop. 3.4.

## Contradictions and tensions
- **Round-2 re-tier link:** Example 9.4 + Thm 5.7 independently reproduce [[conze2013ergodicity]]'s conclusion for the torus families of record, which raised that note from T2 to T1.
- [[bekka2015spectral]]: confirmed and sharpened. BG15 §1 needs aperiodic μ for "gap ⇔ ‖·‖ < 1 ⇔ r < 1". This survey separates "strongly adapted ⇒ ‖·‖ < 1" from "adapted ⇒ 1 ∉ σ". Its Example 9.4 upgrades BG15's Herz inequality (Prop. 17) to an **equality** ‖π_T(μ)‖ = ‖π_Γ(μ)‖ for d = 2. That closes the round-1 reviewer's "if" in that note ("U_tor ≺ λ_Γ") with a citable statement. The survey's introduction, however, drops the aperiodicity that BG15 kept (tension, see Limitations).
- [[conze2013ergodicity]]: contradicts the survey's **introduction** and agrees with its body. CG show that SGP ⇒ r < 1 fails exactly through characters realised by L² eigenfunctions (Cor. 3.12); the ℤ/2 example is the minimal case. Prop. 3.4(iii) ("1 ∉ σ") is the part of CG's picture that survives without the coset condition. CG's (SG) = r < 1 and the survey's SGP coincide only under that condition.
- [[schmidt1981amenability]]: confirmed. Prop. 7.9, Example 7.10 (reproduced in full) and Thm 7.11 restate Schmidt.
- [[shalom2000explicit]]: Prop. 5.15 is Shalom's Lemma 2.3, ‖π_X(μ)‖ ≥ ‖π_G(μ)‖, the reverse of the Kesten upper bound used in round 1. Together they give the equality in Example 9.4. Consistent.
- [[kontoyiannis2011geometric]] and [[roberts1997geometric]]: the survey's rate ‖π_X(μ)‖ⁿ is RR's one-step norm notion. Its radius criterion is KM's δ₂ notion in case A only. Consistent with round 1's "four notions" picture.
- [[chatterjee2025spectral]]: consistent. Cheeger's inequality here, h²/8 ≤ λ₁ ≤ 2h for reversible countable chains, has the same form as Chatterjee's Theorem 1.5 for singular values, ξ²/16 ≤ γ ≤ 32ξ, with different constants because the notions differ.
- [[boutonnet2018local]]: complementary. The survey's case A gives the global obstruction for EGF family (c): amenable ⇒ co-amenable ⇒ r = ‖·‖ = 1. BI address the local notion, which also fails for d ≤ 2.
- [[hoory2006expander]], [[karayel2025derandomization]]: the survey's Lemma 10.1, λ₁ ≥ ½(1 − ‖π⁰(μ)‖)², and Cheeger agree with the expander-survey constants. No conflict.

## Open questions
- The value, or a certified upper bound, of ‖λ_{SL₂(ℤ)}(μ)‖ for μ uniform on {S^{±1}, T^{±1}}. By Example 9.4 this is the exact norm of EGF's symmetric four-move family on L²₀(𝕋²). SL₂(ℤ) ≅ ℤ/4 *_{ℤ/2} ℤ/6, so free-product/amalgam methods (Woess; Cartwright–Soardi) are the lead.
- For d ≥ 3, stabilisers are non-amenable and Example 9.4's equality fails. What replaces it for EGF tori in dimension ≥ 3? The sup over orbits ‖π_{Γ/Γ_s}(μ)‖ remains exact.
- A case-B radius criterion for adapted but periodic μ in the survey's language. Conze–Guivarc'h's character condition is the candidate; the survey does not state it.
- Does Prop. 3.4 hold verbatim for finitely supported μ on a countable dense Γ ⊂ SO(3) regarded as discrete? Yes by the discrete case. Is "strongly adapted" satisfied by EGF's six ±π/4 rotations, or is there a ±1 character with all six generators in the non-trivial coset?

## Leads for next round
- term: co-amenable action / amenable homogeneous space (Eymard); strongly adapted measure; Herz majoration principle; strongly L^p representation; tempered representation; spectral transfer (Nevo); Cheeger constant of a Markov chain; Kesten–Friedman proof; "numerical lower bound for the spectral radius" (Gouëzel)
- cited: [Woes00] W. Woess, *Random walks on infinite graphs and groups* (spectral radius of walks on free products: the SL₂(ℤ) = ℤ/4 *_{ℤ/2} ℤ/6 value); [Goue15] S. Gouëzel, Combin. Probab. Comput. 24 (2015) (certified numerical bounds on spectral radii); [Guiv80] Guivarc'h, LNM 774 (Thm 5.7); [Shal00] Shalom, Ann. Math. 152 (2000), Lemma 2.3 (= Prop. 5.15); [DeGu73] Derriennic–Guivarc'h, CRAS 277 (1973); [BeHe11] Bekka–Heu, ETDS 31 (2011) (Heisenberg exponent 1/4); [Frie91] Friedman, SIAM J. Comput. 20 (1991) (short proof of Kesten); [LaSo88] Lawler–Sokal, TAMS 309 (1988) (Cheeger for Markov chains, also general state spaces); [Guiv15] Guivarc'h, Proc. Symp. Pure Math. 89 (2015) (spectral gap and limit theorems); [GoNe10] Gorodnik–Nevo (quantitative ergodic theorems with explicit rates); [BHV] App. G.4.2 and F.3.5
- author: Y. Guivarc'h; Y. Shalom; S. Gouëzel; W. Woess; A. Nevo
