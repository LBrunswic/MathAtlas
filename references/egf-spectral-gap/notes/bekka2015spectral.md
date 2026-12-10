# bekka2015spectral — On the spectral theory of groups of affine transformations of compact nilmanifolds

Bachir Bekka, Yves Guivarc'h
Annales scientifiques de l'École normale supérieure 48 (2015) · doi:10.24033/asens.2253 · arXiv:1106.2623 · `pdf/bekka2015spectral.pdf`

**Tier: T2** — peer-reviewed at a top venue (Ann. Sci. ENS) with complete proofs. The archived text is arXiv v1 (June 2011), so theorem numbers and details may differ from the published version. Not independently re-proved within this KB, and its abstract slightly overstates the strong-mixing clause (see Limitations).
**Relevance: 3** — Q1: the §1 equivalence "gap ⇔ r(U⁰(μ)) < 1 ⇔ ‖U⁰(μ)‖ < 1 for aperiodic, possibly non-symmetric μ". Q2: the exact characterisation of affine actions on tori and nilmanifolds with a gap. Q3: the Fourier-orbit decomposition and the inequality "translations never increase the norm".
**Read:** full text (arXiv v1).

## Summary
For a countable group H of affine transformations of a compact nilmanifold Λ\N, the paper characterises when the Koopman representation on L²₀ has no almost-invariant vectors (spectral gap). This happens iff there is no non-trivial H-invariant factor torus of the maximal torus factor T on which the linear part p_a(H) projects to a virtually abelian (equivalently, amenable) group (Theorem 1). The torus case is Theorem 5, in group-of-automorphisms form Theorem 8. It is proved in three steps. First, by Fourier duality, no gap gives an H^t-invariant mean on ℤ^d∖{0}. Second, a Furstenberg-type lemma on stabilisers of measures on projective space (Lemma 11, Prop. 13) gives a rational invariant subspace with amenable image. Third, amenable is upgraded to virtually abelian via integrality (Corollary 16). Translations are removed by Proposition 19, ‖U⁰(μ)‖ ≤ ‖U⁰(p_a(μ))‖ for every probability μ on Aff(T), proved by Herz's majoration principle on the orbit decomposition U_tor ≅ ⊕_χ λ_{Γ/Γ_χ}. The nilmanifold case reduces to the torus through decay of metaplectic representations (Howe–Moore) and Nevo's tensor-power norm estimate (Prop. 30, Prop. 31). Corollaries: gap ⇔ strong ergodicity for such actions (Corollary 2), gap ⇒ stable gap (Corollary 3), and ergodicity and mixing lift from T (Theorem 4). The authors state that their proof is not effective (Remark 34). One explicit bound, in terms of the regular representation, is worked out for a free 2-step nilmanifold (Example 35).

## Key points
- [V] Definition: the action has a spectral gap if U⁰ on L²₀ has no almost-invariant vectors (§1).
- [V] §1, for a probability μ on H whose support generates H: ‖U⁰(μ)‖ ≤ 1. If μ is aperiodic (supp μ not contained in a coset of a proper subgroup), then gap ⇔ r(U⁰(μ)) < 1 ⇔ ‖U⁰(μ)‖ < 1. No symmetry of μ is assumed. The underlying fact, credited to [BeHV08, G.4.2], is that for aperiodic μ the trivial representation is weakly contained in π iff ‖π(μ)‖ = 1 (§1, §4).
- [V] Weak-containment criterion used throughout, for discrete G: π ≺ ρ iff ‖π(μ)‖ ≤ ‖ρ(μ)‖ for every finite measure μ (§4, citing Dixmier).
- [V] No action of a countable amenable group on a non-atomic probability space has a spectral gap ([JuRo79, Theorem 2.4] as cited). Hence any non-atomic factor on which H acts amenably kills the gap (§1).
- [V] Theorem 5 (torus T = V/Δ, H countable ⊂ Aff(T)). Equivalent: (i) no spectral gap; (ii) some non-trivial H-invariant factor torus on which the projection of p_a(H) is amenable; (iii) the same with "virtually abelian" in place of "amenable" (§2).
- [V] Corollary 6: if p_a(H) is not virtually abelian and acts ℚ-irreducibly on V, the action on T has a spectral gap. This was proved earlier under ℝ-irreducibility by Furman–Shalom (§2).
- [V] Proposition 19: ‖U⁰(μ)‖ ≤ ‖U⁰(p_a(μ))‖ for every probability measure μ on Aff(T). Adding translations to a family of toral automorphisms never increases the norm of the averaging operator on L²₀ (§7).
- [V] Orbit decomposition (4): U_tor ≅ ⊕_{χ∈S} λ_{Γ/Γ_χ}, the sum over Γ-orbits of non-zero characters, with λ_{Γ/Γ_χ} the quasi-regular representation on ℓ²(Γ/Γ_χ). Affine maps act by V(γ, a)χ = χ(a)χ^γ, that is, a phase times a permutation of frequencies (§7, §13).
- [V] Herz's majoration principle (Prop. 17): ‖(Ind_H^G σ)(μ)‖ ≤ ‖λ_{G/H}(μ)‖ for every probability μ (§6).
- [V] Strong ergodicity: a gap implies strong ergodicity, and the converse fails in general (citing Schmidt's Example 2.7). For subgroups of Aff(Λ\N), gap ⇔ strongly ergodic (Corollary 2, §1).
- [V] Remark 34: the proof of Theorem 1 is not effective. It gives no bound on the norm in terms of the norm on the torus part or the regular representation (§14).
- [V] Example 35 (N = N_{3,2} free 2-step nilpotent, Γ ⊂ SL₃(ℤ)) is the one explicit bound: ‖U⁰(μ)‖ ≤ max{‖λ_Γ(μ)‖^{1/4}, ‖U_tor(μ)‖} (§14).
- [V] Prop. 31 (nilmanifold part): ‖U_π(μ)‖ ≤ ‖U_tor(p_a(μ))‖^{1/2k}, with k depending only on dim N. Remark 32 gives the crude bound k ≤ ¼((dim N)³ + 1)² + 1 (§13). Remark 23 gives p ≤ (dim G_π + 1)² for the L^p exponent (§9).
- [P] No numerical spectral-gap constant appears anywhere for a specific torus family. Every torus result is qualitative except the inequalities Prop. 17, Prop. 19 and the decomposition (4) (whole paper).

## Verified quotes
> "We say that the action of H on X has a spectral gap if the restriction U 0 of U to the H-invariant subspace"

> "does not have almost invariant vectors, that is, there is no sequence of unit vectors ξn in L20 (X, ν) such that limn kU 0 (h)ξn − ξn k = 0 for all h ∈ H."

> "Let µ be a probability measure on H such that the support of µ generates H."

> "Observe that we have kU 0 (µ)k ≤ 1 and hence r(U 0 (µ)) ≤ 1 for the spectral radius r(U 0 (µ)) of U 0 (µ)."

> "Assume that µ is aperiodic, (that is, if supp(µ) is not contained in the coset of a proper subgroup of H). Then the action of H on X has a spectral gap if and only if r(U 0 (µ)) < 1 and this is equivalent to kU 0 (µ)k < 1."

> "Recall also that, given a probability measure µ on G which is aperiodic, the trivial representation 1G is weakly contained in a unitary representation π if and only if kπ(µ)k = 1"

> "then π is weakly contained in ρ if and only if kπ(µ)k ≤ kρ(µ)k for every finite measure µ on G"

> "By a result proved in [JuRo79, Theorem 2.4], no action of a countable amenable group by measure preserving transformations on a non-atomic probability space has a spectral gap."

> "Theorem 5 Let H be a countable subgroup of Aff(T ). The following properties are equivalent."

> "(i) The action of H on T does not have a spectral gap."

> "(ii) There exists a non-trivial H-invariant factor torus T such that the projection of pa (H) on Aut(T ) is amenable."

> "(iii) There exists a non-trivial H-invariant factor torus T 0 such that the projection of pa (H) on Aut(T 0 ) is virtually abelian."

> "Let H be a countable subgroup of Aff(T ) such that pa (H) ⊂ Aut(T ) is not virtually abelian. Assume that the action of H on V is Q-irreducible for the rational structure on V defined by ∆. Then the action of H on T has a spectral gap."

> "Proposition 19 For every probability measure µ on Aff(T ), we have kU0 (µ)k ≤ kU0 (pa (µ))k."

> "where Γχ is the stabilizer of χ in Γ and λΓ/Γχ is the natural representation of Γ on ℓ2 (Γ/Γχ )."

> "Proposition 17 (Herz’s majoration principle) Let H be a closed subgroup of G such that H\G has a G-invariant Borel measure ν and let (σ, K) be a unitary representation of H."

> "It is easy to see that if the action of H on X has a spectral gap, then the action is strongly ergodic"

> "The converse does not hold in general (see Example (2.7) in [Schm81])."

> "The action of a countable subgroup of Aff(Λ\N ) on a compact nilmanifold Λ\N has a spectral gap if and only if it is strongly ergodic."

> "Our results shows, in particular, that the spectral gap property for a countable subgroup H of Aff(Λ\N) is equivalent to the spectral gap property for its automorphism part pa (H)."

> "The proof of Theorem 1 we gave above is not effective: it does not give, for a probability measure µ on Aut(Λ\N), a bound for the norm of µ under U H in terms of the norm of µ under Utor and/or other ”known” representations of the group generated by µ, such as the regular representation."

> "kU 0 (µ)k ≤ max{kλΓ (µ)k1/4 , kUtor (µ)k},"

> "kUπ (µ))k ≤ kUtor (pa (µ))k1/2k ,"

> "(dim (Aut(N) ⋉ N) + 1)2 + 1 ≤ ((dim(N))3 + 1)2 + 1."

> "a crude bound for the number p in Proposition 22 is p ≤ (dim(Gπ ) + 1)2 ."

> "Assume that H is as subgroup of Aut(Λ\N). If the action of H on T is strongly mixing, then its action on Λ\N is strongly mixing."

> "Moreover, we show that the action of H on Λ\N is ergodic (or strongly mixing) if and only if the corresponding action of H on T is ergodic (or strongly mixing)."

## Methods and evidence
- Data / setting: H a countable subgroup of Aff(Λ\N) = Aut(Λ\N) ⋉ N. The Koopman representation on L²₀ with Haar measure. The torus case is T = V/Δ, Aff(T) = Aut(T) ⋉ T. The operators are convolution operators U⁰(μ) = Σ μ(h)U⁰(h) for probability measures μ on H.
- Baselines: they compare with Furman–Shalom [FuSh99, Thm 6.5.ii] (gap under ℝ-irreducibility), del Junco–Rosenblatt [JuRo79] (amenable ⇒ no gap) and Bekka–Heu [BeHe10] (Heisenberg case).
- Evaluation: proofs. Torus: Fourier duality, then an invariant mean on ℤ^d∖{0}, then Furstenberg's lemma (Lemma 11), then the maximal amenable subspace V(H) (Prop. 9, 13, 15), then integrality (Cor. 16). Translations are removed by Herz (Prop. 19). Nilmanifold: Kirillov theory, Mackey extensions, Howe–Moore L^p decay of metaplectic representations (Prop. 22), Nevo's tensor-power estimate (Prop. 30), and induction on dim Zc(Γ).
- Artifacts: none.

## Limitations and caveats
- The authors concede (Remark 34) that the proof is not effective: there are no constants. Only Example 35 (a special nilmanifold) gives an explicit inequality, and that still contains the unknown ‖λ_Γ(μ)‖.
- The §1 link between the gap of the action and ‖P_μ‖ or r(P_μ) is stated for aperiodic μ only, citing [BeHV08, G.4.2] without proof. The authors do not discuss periodic μ.

  Reviewer's observations, not in the paper (they matter for EGF). (a) A two-point support {g, h} always lies in the coset g⟨g⁻¹h⟩, so a two-map family is never aperiodic unless the group is cyclic. (b) For the EGF family {S, T} with uniform weights, f = e_{(1,0)} + e_{(−1,1)} + e_{(0,−1)} ∈ L²₀(𝕋²) satisfies f∘S = f∘T, so ‖P‖_{L²₀} = 1, although ⟨S, T⟩ = SL₂(ℤ) acts with a spectral gap. This was checked by a direct computation on Fourier modes: TS⁻¹ has order 3 and f is its orbit sum. (c) The symmetric family {S^{±1}, T^{±1}} is also periodic. The character χ: SL₂(ℤ) → {±1} with χ(S) = χ(T) = −1 is well defined: S⁴ = 1 and (ST)³ = S² are respected. All four generators lie in the non-trivial coset of ker χ. (d) In general, ‖π(μ)‖ < 1 iff π restricted to H₀ := ⟨g⁻¹h : g, h ∈ supp μ⟩ has no almost-invariant vectors. BG's statement is the case H₀ = H. The lazy measure (δ_e + μ)/2 is always aperiodic.
- Theorem 5 is qualitative: it says whether a gap exists, never how large.
- The text is arXiv v1 (2011). Numbering (Theorem 1 nilmanifold, Theorem 5 torus, Proposition 19) may differ in the 2015 ASENS version. Cross-check before citing numbers in lean-egf docstrings.
- Abstract vs body (claims_exceed_evidence, minor). The abstract says the action on Λ\N is "ergodic (or strongly mixing)" iff the action on T is. Theorem 4(ii) proves the strong-mixing direction only for H ⊂ Aut(Λ\N), automorphisms rather than affine maps. The spectral-gap headline (Theorem 1, Corollary 2) is fully supported.

## Relevance to the questions
- **(i) Notion.** Spectral gap of the action means no almost-invariant vectors of U⁰ on L²₀. Relations stated:
  - For aperiodic μ (non-symmetric allowed): gap ⇔ r(U⁰(μ)) < 1 ⇔ ‖U⁰(μ)‖ < 1 (§1).
  - Gap ⇒ strongly ergodic, with the converse false in general but true for affine nilmanifold actions (Corollary 2).
  - Gap ⇒ stable gap for these actions (Corollary 3).
  - Amenable acting group ⇒ no gap.

  For EGF this is the bridge from "the group acts with a gap" (Theorem 5) to "r(P|L²₀) < 1", which is what correction C-30 needs. It needs aperiodicity, which the EGF families of record do not have; see Limitations (b)–(c). The safe Lean formulation is: gap of the action of H ⇒ r(P_μ) < 1 for every μ whose support generates H as a semigroup, or ⇒ ‖P_{μ'}‖ < 1 for the lazy μ' = (δ_e + μ)/2.

  Reviewer's extension, not in the paper. The spectral radius does not need aperiodicity when U⁰ is weakly contained in the regular representation. Then ‖U⁰(μⁿ)‖ ≤ ‖λ_Γ(p_a μ)ⁿ‖ by Prop. 19 and the Dixmier criterion, so r(P) ≤ r(λ_Γ(p_a μ)). The latter is < 1 iff the subgroup generated by supp p_a(μ) is non-amenable (Derriennic–Guivarc'h, as used in [[shalom2000explicit]] Theorem C). For d = 2, every stabiliser Γ_χ (χ ≠ 0) in SL₂(ℤ) is a subgroup of an infinite cyclic unipotent group, hence amenable. So each λ_{Γ/Γ_χ} ≺ λ_Γ, and U_tor ≺ λ_Γ. This gives r(P) < 1 for the {S, T} family, where ‖P‖ = 1: norm and spectral radius genuinely differ for an EGF family of record.
- **(ii) Constants.** None for any torus family. The result is ineffective (Remark 34). The only quantitative statements are inequalities between norms:
  - ‖U⁰(μ)‖ ≤ ‖U⁰(p_a μ)‖ (Prop. 19);
  - ‖U_π(μ)‖ ≤ ‖U_tor(p_a μ)‖^{1/2k} with k ≤ ¼((dim N)³ + 1)² + 1 (Prop. 31, Remark 32);
  - ‖U⁰(μ)‖ ≤ max{‖λ_Γ(μ)‖^{1/4}, ‖U_tor(μ)‖} for N_{3,2} (Example 35).

  Reviewer's derivation, combining Prop. 19, decomposition (4), amenable stabilisers for d = 2, the Dixmier criterion quoted in §4, and Kesten as quoted in [[shalom2000explicit]]. Suppose the linear parts {A_i^{±1}} of an affine family on 𝕋² form a 2m-element free symmetric set, with uniform weights and arbitrary translations. Then ‖P‖_{L²₀(𝕋²)} ≤ √(2m − 1)/m, which is √3/2 for m = 2 (for example A = [[1,2],[0,1]], B = [[1,0],[2,1]]). For {S^{±1}, T^{±1}} the bound is ‖λ_{SL₂(ℤ)}(μ)‖, which has no closed form here. This needs checking before it becomes a Lean target.
- **(iii) Computation.** The paper computes nothing numerically, but supplies the reduction a torus estimator needs. By Fourier duality, P_μ on L²₀(𝕋^d) is a weighted operator on ℓ²(ℤ^d∖{0}): frequency k is sent to A^t k with phase e^{2πi k·b}, and it splits over Γ-orbits as quasi-regular representations λ_{Γ/Γ_χ}. Prop. 19 says phases (translations) can only lower the norm.
  - Which side each method gives. A finitely supported test vector in ℓ²(ℤ^d∖{0}) gives a lower bound on ‖P‖ or on ⟨Pf, f⟩, hence an upper bound on the gap. A certified lower bound on the gap needs a bound on the full infinite-orbit operator. That comes through comparison with λ_Γ (amenable stabilisers, d = 2) plus a bound on ‖λ_Γ(μ)‖, which is exact for free groups by Kesten. A finite Fourier truncation alone cannot certify a gap.
- **(iv) Lean.**
  - Named cited Prop `BG.torus_gap_iff` (Theorem 5). Hypotheses: T = V/Δ a torus; H a countable subgroup of Aff(T). Conclusion: (no almost-invariant vectors in L²₀(T)) ↔ ¬∃ non-trivial H-invariant factor torus T' (from a rational p_a(H)-invariant subspace) such that the image of p_a(H) in Aut(T') is virtually abelian.
  - Named cited Prop `BG.aperiodic_gap_iff_norm` (§1, citing BHV G.4.2). Hypotheses: H countable; μ a probability on H with generating, aperiodic support; π unitary. Conclusion: (π has almost-invariant vectors) ↔ ‖π(μ)‖ = 1. Probably provable from Mathlib with modest effort: strict convexity of the Hilbert norm plus the identity ‖π(μ)ξ‖² = ⟨π(μ̌ * μ)ξ, ξ⟩.
  - Prop. 19 is provable once the Fourier isometry L²(𝕋^d) ≅ ℓ²(ℤ^d) is available. Mathlib has the circle case (`fourierBasis`, `AddCircle`) and needs the d-torus product. The proof is Jensen/triangle inequality pointwise on orbits, as in Herz.
  - Application to EGF: (a) affine families on 𝕋² whose linear parts generate a non-virtually-abelian subgroup of SL₂(ℤ) have a gap of the action (no rational line is invariant). (b) Translation-only families never do. (c) The norm or spectral-radius conclusion for the families of record must go through the lazy measure, r(P), or the H₀ formulation, because {S, T} and {S^{±1}, T^{±1}} are not aperiodic.
  - lean-egf's docstring for "Bekka–Guivarc'h Theorem 5 (tori/nilmanifolds)" should say Theorem 5 = torus, Theorem 1 = nilmanifold (arXiv v1 numbering).

## Contradictions and tensions
- [[schmidt1981amenability]]: consistent. BG cite Schmidt's Example 2.7 (strong ergodicity does not imply gap) and his amenability theorem, and show the converse does hold for affine nilmanifold actions (Corollary 2). They credit "amenable ⇒ no gap" to del Junco–Rosenblatt, while Schmidt credits the stronger "amenable ⇒ not strongly ergodic" to Connes–Feldman–Weiss. These are compatible attributions.
- [[wang2013criteria]]: same words, different notion. Wang's "spectral gap of P" is the one-sided gap of (P + P*)/2. BG's is the absence of almost-invariant vectors for the group, which for aperiodic μ is ‖U⁰(μ)‖ < 1. For non-symmetric μ, Wang's notion is strictly weaker. lean-egf must keep them apart (its `HasBGSpectralGap` is Wang's notion despite the "BG" name).
- [[hoory2006expander]] (reader's lead there) proposes independently the same route for 𝕋²: L²₀(𝕋²) ≅ ℓ²(ℤ²∖0) is a quasi-regular representation with amenable stabilisers, hence plausibly weakly contained in λ, giving a Kesten bound √3/2 for the shears by 2. That matches the reviewer's derivation here, which closes the "if" via this paper's decomposition (4) and Prop. 19. Consistent.
- [[parzanchevski2017super]] (an explicit non-normal S² example with ‖P‖ = 1 and r(P) < 1) and [[benoist2014spectral]] (μ = ½(δ_a + δ_b) on SO(3) with ‖P‖ = 1) show the same norm/radius split as the reviewer's {S, T} example on 𝕋². All three are instances of the aperiodicity caveat above. Consistent.
- [[kaluba2018certifying]] agrees that a finite Fourier or Wigner-D block computation certifies a gap for one representation only together with a bound on the tail. Here the tail is the infinite Γ-orbits in ℤ^d∖{0}. Consistent.
- BG's r(U⁰(μ)) < 1 is the "spectral radius" meaning of spectral gap, as in [[kontoyiannis2011geometric]] and [[conze2013ergodicity]]. ‖U⁰(μ)‖ < 1 is the "one-step norm" meaning of [[roberts1997geometric]]. BG equate them only under aperiodicity.
- [[shalom2000explicit]]: a tension in the hypotheses. BG need aperiodicity for "gap ⇔ norm < 1 ⇔ r < 1". Shalom's Theorem C gets r_sp π(μ) < 1 for non-symmetric μ under the weaker "μ not supported on a closed amenable subgroup", in the semisimple Lie group setting. The two are compatible because the spectral radius is less demanding than the norm. The {S, T} example (‖P‖ = 1, r(P) < 1, reviewer's computation) illustrates the difference.

## Open questions
- Explicit gap constants for the EGF families on 𝕋²: ‖λ_{SL₂(ℤ)}(μ)‖ for μ uniform on {S^{±1}, T^{±1}}, or on PSL₂(ℤ) ≅ ℤ/2 * ℤ/3. Are there closed forms for free products (Woess; Cartwright–Soardi)?
- For d ≥ 3, stabilisers in SL_d(ℤ) of non-zero frequencies are non-amenable (they contain SL_{d−1}(ℤ) ⋉ ℤ^{d−1}). Is the Koopman representation then still tempered, and if not, what replaces the Kesten comparison?
- Does the published (2015) version add any quantitative statement for tori, or change Theorem 5's numbering or hypotheses?
- Does adding non-zero translations strictly improve the norm in Prop. 19 for the EGF families, and by how much? This matters for the trainable translations.

## Leads for next round
- term: "aperiodic probability measure", "almost invariant vectors", "Herz majoration principle", "weak containment in the regular representation" / "tempered action", "stable spectral gap", "Koopman representation of toral automorphisms", "invariant means on ℤ^d∖{0}", "quasi-regular representation λ_{Γ/Γ_χ}", "random walks on tori / random ergodic theorem rate"
- cited: [FuSh99] A. Furman, Y. Shalom, "Sharp ergodic theorems for group actions and strong ergodicity", ETDS 19 (1999): Thm 6.5.ii (gap for ℝ-irreducible automorphism groups), Thm 6.4 (stable gap), Thm 6.10 (simple Lie groups). The key next read for quantitative ergodic theorems and spectral radius. [BeHV08] Bekka–de la Harpe–Valette, *Kazhdan's Property (T)*, App. G.4.2 (aperiodic μ: ‖π(μ)‖ = 1 iff almost-invariant vectors) and Prop. 6.3.2. [JuRo79] del Junco–Rosenblatt, Math. Ann. 245 (1979). [BeHe10] Bekka–Heu, "Random products of automorphisms of Heisenberg nilmanifolds and Weil's representation" (an explicit bound there, Corollary 3). [CoGu11] Conze–Guivarc'h, "Ergodicity of group actions and spectral gap, application to random walks and Markov shifts" (spectral gap applied to random walks on tori). [BeGu06] Bekka–Guivarc'h, "A spectral gap property for random walks under unitary representations", Geom. Dedicata 118 (2006). [Nevo98] Nevo, spectral transfer. [Herz70] Herz, Kunze–Stein phenomenon. [JoSc87] Jones–Schmidt.
- author: B. Bekka; Y. Guivarc'h; J.-P. Conze; A. Furman; Y. Shalom; A. Nevo
- in KB already, unread or being read: furman1999sharp ([FuSh99]), conze2013ergodicity (likely the published [CoGu11]), rosenblatt1981uniqueness (unique invariant mean for torus automorphisms)
- term (for constants on 𝕋², not cited here): Kesten's theorem, Derriennic–Guivarc'h (spectral radius < 1 for non-amenable support), spectral radius of random walks on free products / PSL₂(ℤ)
