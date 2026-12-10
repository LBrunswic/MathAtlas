# bourgain2012spectral — A spectral gap theorem in SU(d)

Jean Bourgain, Alex Gamburd
Journal of the European Mathematical Society 2012 · doi:10.4171/jems/337 · arXiv:1108.6264 · `pdf/bourgain2012spectral.pdf` (arXiv v1, 31 Aug 2011)

**Tier: T1** — Peer-reviewed (JEMS). Extended to every compact simple Lie group by [[benoist2014spectral]], and cited as the reference result by [[varju2013random]]. The theorem is qualitative only: its constant is not computed anywhere and depends on the generators.
**Relevance: 3** — Q1 (it defines a one-sided gap but proves a two-sided norm bound), Q2 (dense algebraic subgroups of SU(d), hence SO(3) and S²), Q4 (it is the named Prop lean-egf already carries).
**Read:** Full text: introduction, §9–§12 in detail, §1–§8 (the discretized ring theorem) skimmed.

## Summary
Let g_1,…,g_k ∈ SU(d) have algebraic entries and generate a dense subgroup. The paper proves that the symmetric Hecke operator z f(x) = Σ_j (f(g_j x) + f(g_j⁻¹ x)) has a spectral gap on L²(SU(d)) ⊖ constants. The proof is the Bourgain–Gamburd machine. An L²-flattening lemma is proved through the noncommutative Balog–Szemerédi–Gowers lemma and a discretized ring theorem in ℂ^d, and it is iterated to obtain ‖ν^(ℓ) * P_δ‖_∞ < δ^{−τ} for ℓ ~ log(1/δ). Escape from proper subspaces comes from random matrix products over non-archimedean completions, and this step uses algebraicity a second time. The gap (10.2) is then derived by a Littlewood–Paley decomposition of L²(G) and a convolution lemma (Lemma 10.35). That lemma is proved on SU(2) by decomposing into irreducibles and is carried to SU(d) through embedded copies of SU(2). Its argument replaces the character-sum method of [[gamburd1999spectra]]. Every constant is existential: ε depends on Γ through a diophantine constant, an escape exponent, and "δ small enough" thresholds.

## Key points
- [V] Setting: for g_1,…,g_k ∈ SU(d) the Hecke operator is z f(x) = Σ_{j=1}^k (f(g_j x) + f(g_j⁻¹ x)) on L²(SU(d)). It is self-adjoint, and the constant function is an eigenfunction with eigenvalue 2k (§0).
- [V] Notion in the introduction (one-sided): λ_1(z) = sup of the eigenvalues of z on the orthogonal complement of the constants, and "z has a spectral gap if λ_1(z) < 2k" (§0).
- [V] Theorem 1: if g_1,…,g_k ∈ SU(d) ∩ Mat_{d×d}(Q̄) and the group they generate is Zariski dense in SL_d(ℂ), then z has a spectral gap. The PDF text shows "Mat_{d×d}(Q)" because the overline over Q is lost in extraction, but the abstract and §12 say "algebraic". Footnote 1 says Zariski density is equivalent to topological density in SU(d) (§0).
- [V] What §10 actually proves is the stronger two-sided norm form: for the symmetric probability measure ν = (1/2k) Σ (δ_{g_i} + δ_{g_i⁻¹}), ‖f * ν‖₂ ≤ (1 − ε)‖f‖₂ for f ∈ L²_0(G) (eq. (10.2), §10).
- [V] Reduction to two free generators: by Breuillard–Gelander [BrGe] one may assume k = 2 and that {g_1, g_2} generates the free group F_2 (§10).
- [P] Gap from flattening (§10). Assume (10.18) ‖f*ν‖ > 1 − ε for some unit f ∈ L²_0. Since no nonzero vector of L²_0 is Γ-invariant, f → 0 weakly as ε → 0 (10.24), so f lives at high Littlewood–Paley frequencies k ≥ k_0(ε) (10.25). Proposition 11 (‖ν^(ℓ) * P_δ‖_∞ < δ^{−τ}) together with Lemma 10.35 then gives a contradiction. This is a compactness argument, so ε is not produced explicitly.
- [V] The low/high split: the paper does not sum over irreducibles as GJS do. It splits L²(G) by a Littlewood–Paley decomposition (10.20)–(10.22). Low frequencies are handled by the absence of invariant vectors (density), high frequencies by flattening (§10).
- [V] Irreducibles enter only in Lemma 10.35 for SU(2). There they are the spaces W_n of homogeneous polynomials, contained in the induced representations ρ_0 and ρ_1. ρ_0 is "the representation of SO(3) on L²(S²) by rotation", which is how S² sits inside L²(SU(2)) (§10).
- [V] Effectivity. The noncommutative diophantine property (9.2), ‖x − 1‖ > C_1^{−ℓ} for words x ≠ 1 of length ≤ ℓ, holds with a constant depending on Γ. Lemma 11.6's constant comes from the effective Nullstellensatz, and the paper says only that it depends "on the generators g1, g2 of Γ". The ε in §12 is "a sufficiently small constant (depending on Γ and ν)" (§9, §11, §12).
- [P] So the gap depends on the generators: through their heights and degree (Proposition 4.3 of [[gamburd1999spectra]] gives the diophantine constant explicitly from heights), through the random-matrix escape rate ω of Assumption (*), and through the free subgroup chosen by Breuillard–Gelander. No numerical value of ε is computable from the paper (§9–§14).
- [V] Kesten's bound for random walks on F_2 is used as an input in §11 (eq. (11.3)), but nowhere as a lower bound on λ_1.
- [P] Algebraicity is used twice: in §9 to build near-diagonal elements (density is not used there), and in §11–§14 for escape from subspaces via the effective Nullstellensatz and non-archimedean proximal elements. Density is used for escape, through random matrix products, and in (10.24) (§0, §9, §12).

## Verified quotes
> "We associate with them an averaging (or Hecke) operator zg1 ,...,gk , taking L2 (SU (d)) into L2 (SU (d)):"

> "It is clear that zg1 ,...,gk is self-adjoint and that the constant function is an eigenfunction of z with eigenvalue λ0 (z) = 2k."

> "Let λ1 (zg1 ,...,gk ) denote the supremum of the eigenvalues of z on the orthogonal complement of the constant functions in L2 (SU (d)). We say that z has a spectral gap if λ1 (zg1 ,...,gk ) < 2k."

> "Theorem 1. Assume that {g1 , . . . , gk } ∈ SU (d)∩Matd×d (Q), and that the group generated by g1 , . . . , gk is Zariski dense 1 in SLd (C). Then the associated Hecke operator zg1 ,...,gk has a spectral gap."

> "Note that the Zariski density assumption is equivalent to the topological density of the group generated by {g1 , . . . , gk } in SU(d)."

> "which is a symmetric probability measure on G. Our aim is to establish a spectral gap, i.e. kf ∗ νk2 ≤ (1 − ε)kf k2 for f ∈ L20 (G)."

> "Invoking a result of Breuillard and Gelander [BrGe], we may assume k = 2 and {g1 , g2 } generate the free group F2 ."

> "We introduce a Littlewood-Paley decomposition on G (which is standard construction in harmonic analysis, see, for example, Chapter 4 in [S])."

> "Note that from the Zariski-density assumption for Γ, no elements of L20 (G)\{0} are Γ-invariant."

> "In [BG] treating G = SU (2), we relied on [GJS] extension of Sarnak-Xue technique, based on suitable averaging of characters of the irreducible representations on spaces ... of homogeneous polynomials."

> "It suffices to verify (10.38) for the action of T in the irreducible unitary representations of SU (2), that is on the spaces Wn = [z k wn−k ; 0 ≤ k ≤ n] of homogeneous polynomials on the unit sphere of C2 ."

> "Equivalently, ρ0 may be seen as the representation of SO(3) on L2 (S (2) ) by rotation."

> "(9.2) There is a constant c1 > 0 such that kx − 1k > C1−ℓ for x ∈ Wℓ \{1}. (This is noncommutative diophantine property, introduced in [GJS] and used in connection with the spectral gap theorem in [BG])."

> "where C is some constant depending on the generators g1 , g2 of Γ."

> "where in (12.1) we assume ε a sufficiently small constant (depending on Γ and ν) and k large."

> "In particular, recalling Kesten’s bound [K] for random walks on F2"

> "The fact that the generators g1 , . . . , gk have algebraic entries plays a role here, but not the assumption on the Zariski density of hg1 , . . . , gk i."

> "Recalling that g1 , g2 are algebraic, (11.5) implies the following quantitative statement as a consequence of the effective Nullstellensatz"

## Methods and evidence
- Data / setting: pure mathematics. Finitely many algebraic elements of SU(d), d ≥ 2, generating a dense subgroup, with the symmetric uniform measure on the generators and their inverses.
- Baselines: [BG] (Inventiones 2008) for SU(2), which used a product theorem; Drinfeld/LPS for arithmetic generators; the method follows [BG1, BG2] for SL_d(ℤ/p^nℤ).
- Evaluation: complete proof, modulo cited inputs (Tao's noncommutative BSG, Breuillard–Gelander, the effective Nullstellensatz, random matrix products after Furstenberg, Guivarc'h, Goldsheid–Margulis, Aoun). Assumption (*) is proved for d = 3 in §12 and in general in §14.
- Artifacts: none (no numerics).

## Limitations and caveats
- No explicit constant. ε is existential: it comes from a compactness step (10.24), from "δ small enough" thresholds, from the diophantine constant C(Γ) and from the escape exponent ω. A Lean estimator cannot read a number off this paper.
- Hypotheses: algebraic entries and density, with the measure symmetric and uniform on generators and inverses. Non-symmetric or non-uniform measures are not treated. The positive-weight case follows formally from the norm form (10.2) only for symmetric measures.
- The introduction defines the gap one-sidedly (λ_1 < 2k) but proves the norm bound (10.2). Anyone citing "Theorem 1" should cite the stronger (10.2), since the one-sided form loses the bottom of the spectrum.
- Theorem 1 as extracted reads Mat_{d×d}(Q). The overline is lost in extraction; the abstract says "algebraic entries".
- The abstract's headline ("spectral gap property for dense subgroups ... generated by finitely many elements with algebraic entries") matches Theorem 1. No claims_exceed_evidence.

## Relevance to the questions
- **(i) Notion.** Two notions appear. The introduction defines λ_1(z) < 2k, a one-sided supremum of the spectrum of a self-adjoint operator on L²_0, which is the exact analogue of lean-egf's `HasBGSpectralGap` (⟨Pf,f⟩ ≤ c‖f‖² with c = λ_1/2k). §10 proves (10.2), ‖f * ν‖₂ ≤ (1−ε)‖f‖₂ on L²_0. For symmetric ν, P is self-adjoint and this is ‖P|L²_0‖ = r(P|L²_0) ≤ 1−ε, the notion the EGF convergence claim (C-30) needs. *So for the symmetric EGF family, six rotations by ±π/4 about the coordinate axes, the BG named Prop already gives r(P|L²_0) < 1 if it is stated in the (10.2) form.* The paper says nothing about non-symmetric μ. For EGF's non-symmetric two-rotation family, see the reduction in [[benoist2014spectral]] (i): apply (10.2) to the symmetric measure μ^{*n} * μ̌^{*n}.
- **(ii) Constants.** None. The paper is ineffective: ε depends on Γ through C(Γ) of (9.2), which depends on heights and degree, through the escape rate of (*), and through compactness. No number exists for any family.
- **(iii) Computation.** None. The SU(2) step of Lemma 10.35 does decompose L²(SU(2)) into the irreducibles W_n, and L²(S²) is ρ_0, the integer-spin part. That is the harmonic decomposition a truncation estimator would use, but here it serves only a qualitative operator-norm bound for a smooth convolution kernel.
- **(iv) Lean.** Carry Theorem 1 as a named Prop, preferably in the norm form. Hypotheses: d ≥ 2; a finite set S ⊂ SU(d) with every entry of every element algebraic over ℚ; the subgroup generated by S dense in SU(d) (equivalently Zariski dense in SL_d(ℂ)). Conclusion: ∃ ε > 0, ∀ f ∈ L²_0(SU(d)), ‖(1/2|S|) Σ_{g∈S} (f∘L_g + f∘L_{g⁻¹})‖₂ ≤ (1−ε)‖f‖₂.
  Mathlib-provable consequences: the norm form implies the one-sided form, which is trivial. For the self-adjoint operator, norm < 1 implies r < 1, since spectral radius ≤ norm (Mathlib `spectrum.spectralRadius_le_nnnorm`). A gap on a closed invariant subspace transfers to any restriction, which is the SU(2) → SO(3) → L²(S²) step through ρ_0. For SO(3) families, EGF needs lifts to SU(2) with algebraic entries; half-angle formulas keep entries algebraic, and the generated group stays dense. Rather than lifting, [[benoist2014spectral]] states algebraicity on Ad g, i.e. on the SO(3) matrix directly.

## Contradictions and tensions
- [[gamburd1999spectra]] gets gaps for special (integral-quaternion) generators with an explicit asymptotic constant via character sums. BG's method is general but ineffective. No contradiction: different scope.
- [[benoist2014spectral]] defines the gap as spectral radius on L²_0 for arbitrary Borel μ, while BG work only with symmetric ν and prove a norm bound. The notions agree for symmetric measures only.
- [[wang2013criteria]] identifies lean-egf's one-sided `HasBGSpectralGap` with the gap of the symmetrization (P + P*)/2. For BG's symmetric ν, the introduction's λ_1 < 2k is that one-sided notion, but (10.2) is two-sided. [[kontoyiannis2011geometric]] notes that for symmetric families the one-sided bound needs a separate lower bound ⟨Pf,f⟩ ≥ −c′‖f‖² to give δ₂ = 1 − ‖P|L²_0‖ > 0. BG's (10.2) supplies both ends at once. No contradiction: the notions differ.
- [[varju2013random]] cites this result as gap_r(G,S) ≥ c with c depending on G and S. That is consistent with the ineffectivity noted here.

## Open questions
- Can ε be made effective as an explicit function of the heights, degree and the word length at which a free pair appears? Nothing here rules it out, but every step (BSG, discretized ring theorem, escape) would need explicit constants.
- Does Theorem 1 hold without algebraicity? Open, and stated as open in [[varju2013random]].

## Leads for next round
- term: "noncommutative diophantine property"; "L²-flattening lemma"; "escape from subspaces"; "discretized ring theorem"; "Littlewood–Paley decomposition on compact groups"; "Breuillard–Gelander dense free subgroups".
- cited: [BG] Bourgain–Gamburd, On the spectral gap for finitely generated subgroups of SU(2), Invent. Math. 171 (2008) — the SU(2) original; [BG3] Spectral gaps in SU(d), C. R. Acad. Sci. 348 (2010); [BrGe] Breuillard–Gelander, On dense free subgroups of Lie groups, J. Algebra 261 (2003); [K] Kesten 1959; [SX] Sarnak–Xue 1991 (high-multiplicity trick); [BS] Burger–Sarnak, Ramanujan duals II (SU(2)-embedding argument); [DN] Dawson–Nielsen, Solovay–Kitaev; [BY] Bourgain–Yehudayoff, Monotone expansion (effective Nullstellensatz, Thm 5.1); [A] Aoun, random subgroups of linear groups are free.
- author: Bourgain, Gamburd, Breuillard, de Saxcé, Varjú; also Lindenstrauss–de Saxcé (Hausdorff dimension and subgroups of SU(2)) for an effective SU(2) route.
- next round: search for "effective spectral gap SU(2)" or "explicit spectral gap" for dense algebraic subgroups, and for Bourgain–Gamburd constants made explicit (e.g. for quantum gate sets).
