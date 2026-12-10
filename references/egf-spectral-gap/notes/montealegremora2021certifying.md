# montealegremora2021certifying — Certifying Numerical Decompositions of Compact Group Representations

Felipe Montealegre-Mora, Denis Rosset, Jean-Daniel Bancal, David Gross
arXiv 2021 (v2, 27 Aug 2021, math.RT) · arXiv:2101.12244 · `pdf/montealegremora2021certifying.pdf`

**Tier: T3** — unreviewed preprint with complete proofs and released code (RepCert, Python, for RepLAB), by the RepLAB authors. There is no experiment at all: the empirical claims are deferred to a documentation "in preparation". The "rigorous" guarantees are probabilistic and assume exact arithmetic beyond an entrywise input error ε₀. The abstract's "performant" is supported by asymptotic complexity only.
**Relevance: 1** — Q3, mostly as a negative answer to plan row 9. The paper does not give a deterministic or Lean-checkable way to compute or decompose Wigner-D blocks, and EGF does not need one: the decompositions are explicit. Its Remark 1 and Appendix B usefully confirm that no quantitative gap bound for compact-group generating sets is available. Its Prop. 5 (random generators) and Prop. 13 (a gap from ε-density, via Varjú's Lemma 5) are side results relevant to the tail problem.
**Read:** full text (§§I–V, Appendices A–B).

## Summary
In symmetry-reduced semidefinite programming one needs the irreducible decomposition of a unitary representation ρ of a finite or compact group on ℂⁿ. RepLAB finds candidate irreducible subspaces with a fast randomized heuristic. This paper certifies a candidate in two probabilistic tests.
- **Invariance** (Alg. III.2, Thm 1). It samples r = O(log n) Haar-random group elements and computes c̃ = ‖(1/r)Σ ρ̃(g_i)π̃_R ρ̃(g_i)† − π̃_R‖∞. If 2c̃ + f_err ≤ ε′, it certifies (with false-positive probability ≤ p_thr) that π̃_R is ε-close in Frobenius norm to the projector onto an invariant subspace K. The tools are the matrix Hoeffding bound, Weyl's eigenvalue perturbation theorem, and an explicit propagation of the entrywise input error ε₀.
- **Irreducibility** (Alg. IV.1/IV.2, Thms 2–3). It samples a random symmetric set S and estimates tr P_S^{2t} by Monte Carlo over random words. Here P_S is the random-walk operator acting by conjugation on matrices. Because tr P_Haar ≤ tr P_S^{2t} (Prop. 4) and Schur's lemma gives tr P_Haar = 1 exactly for irreducible ρ_K (≥ 2 otherwise), an estimate below 2(1 − θ_m) certifies irreducibility up to the false-positive probability.

The combined cost is O(max{n³ log n, D d² log d}), against O(n⁵) for Babai–Friedl. Appendix B replaces Haar sampling by a fixed generating set that is (δ, k)-dense with a q-bounded representation. It notes that no explicit (δ, k)-dense sets are known for continuous groups, and it bounds the gap of the walk on an irreducible via Varjú's Lemma 5 with a non-explicit universal constant.

## Key points
- [V] Claim (Abstract): "a performant and rigorous algorithm for certifying that a matrix is close to being a projection onto an irreducible subspace of a given group representation", motivated by RepLAB's randomized heuristics.
- [V] **The certificate is probabilistic**: "We provide a probabilistc algorithm for this decision problem." False positives are bounded rigorously by p_thr; false negatives are "only approximated" (§I).
- [V] **Error model**: the user supplies ρ̃ with entrywise error ε₀, "typically of the order of machine precision" (§II). [P] The proofs propagate ε₀ through explicit polynomial terms (f_err = 8nε₀ + 6n²ε₀² + 2n³ε₀³ in Alg. III.2; c₁, c₂ in §IV B). They treat the computed products and the spectral norm in c̃ as exact. No interval arithmetic is used, and no rounding error of the computation itself is bounded.
- [V] Invariance (Prop. 1, Thm 1): if ‖X − P_Haar(X)‖∞ > ε, Alg. III.1 returns True with probability at most p_thr (matrix Hoeffding). Prop. 3 turns closeness to the commutant into closeness to an invariant projector: "there exists an invariant subspace K with projector π_K satisfying ‖π_R − π_K‖_F ≤ ε", via Weyl's perturbation theorem (§III).
- [V] Irreducibility (Prop. 4, Thm 2): tr P_Haar ≤ tr P_S^{2t} for all t. The proof uses that P_S is self-adjoint because S = S⁻¹, and that its +1 eigenspace is exactly the commutant. With Schur's lemma (tr P_Haar = 1 iff irreducible, else ≥ 2), a small Monte-Carlo estimate of tr P_S^{2t} certifies irreducibility (§IV A).
- [V] **Random generators have a gap on a fixed finite-dimensional representation** (Prop. 5): for S = {g_i} ∪ {g_i⁻¹} with r ≥ 8⌈(log(1/p_thr) + 2 log n)⌉ Haar-random g_i, ‖P_Haar − P_S‖∞ ≤ 1/2 except with probability below p_thr, by matrix Hoeffding (§IV A).
  - [P] Reader's note: r grows with log n, so this is a gap for one block, not uniformly over all irreducibles.
- [V] Runtime: Alg. III.2 is O(n³ log n), from r = O(log n) matrix products and one spectral norm. The norm can be replaced by the Frobenius norm in O(n²) (§V). Babai–Friedl needs O(n⁵) with O(n²) diagonalizations (§I).
- [V] Implementation: Python, RepCert (github.com/felimomo/RepCert), interfacing with RepLAB (§I).
- [V] **Remark 1, explicit gaps are unknown**: a gap bound ‖P_S − P_Haar‖∞ "is rarely known without diagonalizing P_S"; existence results [35–37] (Bourgain–Gamburd, Breuillard–Lubotzky, Benoist–de Saxcé) "do not quantify how large it is" (App. B).
- [V] "When G is continuous, to the best of our knowledge there are no explicit generator sets S known to be (δ, k)-dense." Solovay–Kitaev gives only an asymptotic (δ, O(log⁴ δ⁻¹))-density for special unitary groups, with partial progress toward an explicit SU(2) scaling in [34] (App. B).
- [V] **Gap from density** (Prop. 13, from Varjú [39, Lemma 5] "up to some minor technical detail"): there is a universal constant c₀ such that if (G, S, ρ_K) is (δ, k, q)-well conditioned with δ ≤ (c₀q)^{−c₀}, then the norm λ of P_S on the traceless matrices of an irreducible ρ_K satisfies 1 − λ ≥ 1/(|S|k²). The constant c₀ is not given (App. B, proof of Prop. 13; the display is garbled in the .txt, see quotes).
- [P] In Prop. 14, q is at least the maximal weight length w of ρ_K. So for higher irreducibles q grows, δ must shrink, k grows and the bound decays (reader's reading of App. B, consistent with Varjú's log^{−A} r loss).
- [V] The bound on t from Prop. 13 "is too large to be useful in many practical settings". t was instead chosen empirically, in a document "in preparation" (App. B).
- [V] For finite G, one may take k = the Cayley diameter and q = δ = 0 (App. B).

## Verified quotes
> "We present a performant and rigorous algorithm for certifying that a matrix is close to being a projection onto an irreducible subspace of a given group representation." — §Abstract

> "To avoid this performance problem, existing software packages – e.g. RepLAB, which motivated the present work – use randomized heuristics." — §Abstract

> "Here, we provide rigorous guarantees applicable to finite and compact groups, as well as a software implementation that can interface with RepLAB." — §Abstract

> "This means that its runtime scales quite steeply, as O(n5 ), with O(n2 ) matrix diagonalizations." — §I

> "We provide a probabilistc algorithm for this decision problem." — §I

> "This algorithm has been implemented in Python and is available in [28]." — §I

> "There is an asymmetry in the way we treat false positives rates (which are bounded rigorously) and false negative rates (which are only approximated)." — §I

> "however in practice ǫ0 is typically of the order of machine precision." — §II

> "The algorithms are probabilistic." — §II

> "For example it is known that rG ≤ 2 when G is a ﬁnite dimensional connected compact group [29]." — §II

> "Proposition 1. Let X ∈ Cn×n satisfy kX − PHaar (X)k∞ > ǫ. Then, the probability that Alg. III.1 returns True is at most pthr. ." — §III A

> "This way, by the matrix Hoeﬀding bound [31]," — §III A

> "By Weyl’s perturbation theorem (see e.g. [32, Chap. VI])," — §III B

> "Then there exists an invariant subspace K with projector πK satisfying kπR − πK kF ≤ ǫ." — §III B, Prop. 3

> "From the proof above it becomes clear that certifying that R is approximately invariant is, ultimately, just certifying that πR is close enough to the commutant." — §III B

> "Theorem 2. Let ρK be reducible, then the probability that Alg. IV.1 returns True upon this input is at most pthr. ." — §IV A

> "The key for the proof of Thm. 2 is Schur’s lemma —if ρK were irreducible it would hold that tr PHaar = 1 and otherwise it holds that tr PHaar ≥ 2." — §IV A

> "Proposition 4. For any t it holds that tr PHaar ≤ tr PS2t ." — §IV A

> "Together with S = S −1 , this ensures that PS is self-adjoint and that the +1 eigenspace corresponds exactly to the commutant of ρK ." — §IV A, proof of Prop. 4

> "Proposition 5. Let S be sampled as in Alg. IV.1. The probability that kPHaar − PS k∞ > 1/2 is strictly less than" — §IV A

> "Using x = 1/2 and the fact that r ≥ 8⌈(log(1/pthr. ) + 2 log(n))⌉ we recover the claimed statement." — §IV A, proof of Prop. 5

> "Alg. III.2 runs in O(n3 log n) steps: the main sources of complexity are the r = O(log n) matrix products and the spectral norm appearing in line 3." — §V

> "Alternatively, the spectral norm can be bounded by the Frobenius norm in O(n2 ) operations." — §V

> "In the case G is ﬁnite, one may take k to be the Cayley diameter and q = δ = 0." — §App. B

> "When G is continuous, to the best of our knowledge there are no explicit generator sets S known to be (δ, k)-dense." — §App. B

> "For special unitary groups, the Solovay-Kitaev theorem provides an asymptotic result: certain generator sets are (δ, O(log4 δ −1 ))-dense." — §App. B

> "In the case of SU(2), some progress towards an explicit scaling for the Solovay-Kitaev theorem has been made in [34]." — §App. B

> "Remark 1. One can modify the algorithms presented here to use a bound on the spectral gap kPS − PHaar k∞ as an input instead of (δ, k, q). However, such a bound is rarely known without diagonalizing PS . While results stating the existence of a gap exist for a variety of compact groups, these do not quantify how large it is (e.g. [35–37]). Because of this, we do not present such a modification." — §App. B

> "Here, though, the bound on t is too large to be useful in many practical settings." — §App. B 2

> "Rather than using Prop. 13 to choose t, we have instead tested the performance of the algorithm for diﬀerent values of t (see [38])." — §App. B 2

> "This probability is intimately related to the spectral gap of PSK , —the mixing time of random walks in S." — §App. B 2

> "This result follows from Ref. [39, Lemma 5] up to some minor technical detail." — §App. B 2

> "Proposition 13. There exists a constant c0 such that for any compact group G, generator set S ⊂ G and irreducible representation ρK the following holds. If (G, S, ρK ) is (δ, k, q)-well conditioned with δ ≤ (c0 q)−c0 , then for any" — §App. B 2

> "Consider the random walk operator PS associated to ρK and let λ be the spectral norm of the restriction of PS to the traceless subspace, —by the assumption that ρK is irreducible, we know that λ < 1." — §App. B 3, proof of Prop. 13

> "Ref. [39, Lemma 5] implies that there exists a universal constant c0 > 0 such that if δ ≤ (c0 q)−c0 , then" — §App. B 3, proof of Prop. 13

> "1−λ≥ 1 . |S|k 2" — §App. B 3, proof of Prop. 13 (garbled display of 1 − λ ≥ 1/(|S|k²))

> "[38] F. Montealegre-Mora, “RepCert documentation,” 2021. In preparation." — §References

## Methods and evidence
- Data / setting: theory only. Unitary representations of finite or compact groups. Two access models: Haar sampling plus evaluation of ρ̃ (main text), or a fixed (δ, k)-dense generating set with a q-bounded ρ (App. B).
- Baselines: asymptotic comparison with Babai–Friedl (O(n⁵)), Babai–Friedl–Stricker, Maehara–Murota and Cai et al. (§I). No empirical comparison.
- Evaluation: none in the paper. Proofs of false-positive bounds (Thms 1–3), a false-negative bound in the ideal case (Prop. 6), and runtime analysis (§V). Empirical tuning of t is deferred to "[38] … In preparation".
- Artifacts: RepCert (github.com/felimomo/RepCert), Python, interfacing with RepLAB (MATLAB). Not inspected.

## Limitations and caveats
- **Probabilistic, not deterministic.** "True" means "true except with probability ≤ p_thr over the algorithm's own Haar samples". Such a certificate cannot become a proof-assistant theorem without formalising the sampler and accepting a probability-of-error statement (reader's assessment).
- **Arithmetic model.** ε₀ bounds only the input matrices ρ̃ and π̃_R. The matrix products, the spectral norm in line 3 of Alg. III.2, and the Haar sampling itself are treated as exact. So "rigorous" holds in a real-arithmetic model with perturbed inputs, not as validated numerics (reader's reading of the proof of Thm 1).
- Abstract versus body: the abstract calls the algorithm "performant" and its guarantees "rigorous", without saying "probabilistic" (the body does, §I–II), and the paper contains no runtime measurement. The only evidence for performance is asymptotic complexity. Hence `claims_exceed_evidence=true`, mildly.
- Appendix B's quantitative gap (Prop. 13) rests on a universal constant c₀ from Varjú that is not computed, and the authors find its t bound impractical. The fixed-generator variant is therefore not effective either.
- Symmetric generating sets only (S = S⁻¹ throughout), so P_S is self-adjoint. Nothing here addresses non-symmetric μ.
- Not checked for a journal version.

## Relevance to the questions
- **(i) Notion.** The random-walk operator here is P_S(X) = (1/|S|)Σ_{s∈S} ρ(s)Xρ(s)†, acting by conjugation on ℂ^{n×n} (i.e. on ρ ⊗ ρ̄), with S symmetric. The "spectral gap" of Remark 1 is the two-sided norm ‖P_S − P_Haar‖∞. For an irreducible ρ_K, λ is the norm of P_S on the traceless matrices (App. B). This is notion (b) of round 1. For symmetric S, P_S is self-adjoint, so the norm equals the radius (c). It dominates the one-sided quantity (a), λ_max on the complement, and equals it unless |λ_min| > λ_max. No implication between notions is proved, and non-symmetric μ is not treated.
  - Reader's derivation [P]: for SO(3) and a degree-ℓ block V_ℓ, V_ℓ ⊗ V_ℓ ≅ ⊕_{j=0}^{2ℓ} V_j. So the gap governing the false-negative rate of the irreducibility test on V_ℓ is the truncated gap over degrees 1..2ℓ, i.e. varju2013random's gap_{2ℓ}, the quantity EGF needs.
- **(ii) Constants.**
  - Prop. 5: r ≥ 8⌈(log(1/p) + 2 log n)⌉ Haar-random elements (with inverses) give ‖P_Haar − P_S‖∞ ≤ 1/2 with probability ≥ 1 − p, on one n-dimensional representation. This is explicit but probabilistic and not uniform in the representation.
  - Prop. 13: 1 − λ ≥ 1/(|S|k²), conditional on δ ≤ (c₀q)^{−c₀} with c₀ unknown. This is ineffective.
  - Remark 1: no quantitative gap is known for compact-group generating sets.
  - Nothing applies to EGF's ±π/4 family or to the torus families.
- **(iii) Computation.** Monte-Carlo certification (Haar samples, matrix Hoeffding, Chernoff) of two facts:
  - an **upper bound** on the distance from π̃_R to an invariant projector;
  - an **upper bound** on the dimension of the commutant (< 2, hence irreducible), via the overestimate tr P_S^{2t} ≥ tr P_Haar.

  No interval arithmetic is used. It does **not** certify a spectral gap; it consumes one, only in the false-negative analysis. **Could it certify the block decomposition a truncation estimator needs?** Reader's assessment: no, and it is not needed.
  - On S², L²(S²) = ⊕_ℓ H_ℓ with H_ℓ the degree-ℓ spherical harmonics, each irreducible with multiplicity one. The decomposition is analytic, and P = Σ αᵢ U_{gᵢ} preserves each H_ℓ exactly.
  - On T², affine maps permute Fourier modes (by A^{−T}, with phases). The orbit structure is exact combinatorics, though the orbits of hyperbolic A are infinite.
  - What an estimator needs is the *matrix of P on a block with exact or enclosed entries*, not a numerically found subspace. At most, the invariance test could sanity-check a numerically computed Wigner-D basis, and only probabilistically.
- **(iv) Lean.** Nothing here can be reused as a proof. Two things are useful.
  - Lemma shapes. (a) Weyl's perturbation inequality, eigenvalues of Hermitian A and B differ by at most ‖A − B‖. This is absent from Mathlib, since min-max is absent (inventory §1, §5). A one-sided estimator needs only the elementary consequence λ_max(B) ≤ λ_max(B̃) + ‖B − B̃‖, which follows from Rayleigh quotients (`rayleighQuotient_le_norm`) without min-max. (b) Schur's lemma for compact groups (tr P_Haar = dim of the commutant), absent from Mathlib except for finite groups (inventory §4).
  - A design hint, reader's derivation [P]: avoid numerically decomposed representations altogether. On S², use the space of polynomials of degree ≤ L restricted to S², which is rotation-invariant and equals ⊕_{ℓ≤L} H_ℓ. Its monomial Gram matrix is rational (uniform-sphere moments are rational, see [[jeong2026formalizing]] (iv)), and the ±π/4 rotations act with entries in ℚ(√2). Then an exact PSD check as in [[jeong2026formalizing]] certifies the per-block bound, and only the tail ℓ > L remains.
  - Carry as a named cited Prop, if at all: Prop. 13 / Varjú Lemma 5 (hypotheses: G compact Lie, S symmetric and (δ, k)-dense, ρ_K irreducible and q-bounded, δ ≤ (c₀q)^{−c₀}; conclusion: 1 − ‖P_S|traceless‖ ≥ 1/(|S|k²)). It is non-effective (c₀ unknown), so it gives existence only.

## Contradictions and tensions
- **Confirms the round-1 consensus** that the gap theorems for compact groups are ineffective ([[bourgain2012spectral]], [[benoist2014spectral]], [[varju2013random]]). Remark 1 says exactly this, citing Bourgain–Gamburd, Breuillard–Lubotzky and Benoist–de Saxcé, and the authors decline to build on a gap input for that reason.
- **Confirms [[varju2013random]]**: Prop. 13 is Varjú's Lemma 5 (diameter/density at scale δ ⇒ gap), restated with a universal but uncomputed constant c₀, consistent with that note ("constants c, r₀ are existential"; "Lemma 5 relates diameter at scale ε to gap_r"). The authors also confirm that no explicit (δ, k)-dense generating sets are known for continuous groups. That is round-1 Gap 3 again: no effective tail bound for harmonic truncation.
- **Contrast with [[kaluba2018certifying]] and [[martindorel2016reflexive]]**: those certificates are deterministic, with validated or exact arithmetic. This one is probabilistic and models only input error. It is "rigorous" in a weaker sense than the round-1 certification sources.
- No contradiction with any round-1 note.

## Open questions
- Can Prop. 5's random-generator bound be made uniform over all degrees ℓ for a fixed random set? That would be a probabilistic analogue of the uniform finite-truncation question in [[varju2013random]]. It does not apply to EGF's fixed families in any case.
- Is the explicit Solovay–Kitaev scaling of Damelin–Mode [34] strong enough to make Prop. 13 effective for SU(2) or SO(3) if c₀ were computed?

## Leads for next round
- term: symmetry reduction of SDPs; invariant semidefinite programs; commutant projection; matrix Hoeffding bound; (δ, k)-dense generating set; q-bounded representation; maximal weight length; RepLAB; joint block diagonalization.
- cited: [34] Damelin–Mode, "A note on a quantitative form of the Solovay–Kitaev theorem", arXiv:1709.03007 (explicit SU(2) scaling, a candidate for Gap 3); [39] Varjú 2013, Lemma 5 (in KB as varju2013random); [36] Breuillard–Lubotzky, "Expansion in simple groups", arXiv:1807.03879 (survey); [19] Rosset–Montealegre-Mora–Bancal, RepLAB, arXiv:1911.09154; [20] Maehara–Murota, error-controlled simultaneous block-diagonalization (SIMAX 2011); [24] Babai–Friedl 1991; [9] Bachoc–Gijswijt–Schrijver–Vallentin, "Invariant semidefinite programs" (2012); [31] Mackey et al., matrix concentration (Ann. Probab. 2014); [38] RepCert documentation (in preparation in 2021; check whether it appeared).
- author: Denis Rosset, Jean-Daniel Bancal, David Gross (RepLAB / RepCert).
