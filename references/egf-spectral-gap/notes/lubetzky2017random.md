# lubetzky2017random — Random walks on Ramanujan complexes and digraphs

Eyal Lubetzky, Alexander Lubotzky, Ori Parzanchevski
Journal of the European Mathematical Society 22(11) (2020) 3441–3466 (arXiv 2017) · doi:10.4171/jems/990 · arXiv:1702.05452 (v2, 7 Mar 2017, read) · `pdf/lubetzky2017random.pdf`

**Tier: T2** — peer-reviewed (JEMS 2020). The proofs are complete, and the linear-algebra core (the r-normal mechanism, §3) is elementary and re-checkable. For r = 2 it reproduces Lubetzky–Peres's NBRW block decomposition. [[evra2022ramanujan]] uses it for the Iwahori-spherical encoding, and [[parzanchevski2017super]] §5.1 is its 2-normal instance. Not T1: the KB holds only these two citing uses, the arXiv v2 rather than the journal version was read, and its headline theorems (cutoff on Ramanujan complexes) are outside EGF's needs.
**Relevance: 2** — Q1: the precise norm-versus-spectral-radius mechanism for non-normal averaging operators. A spectral ("Ramanujan") bound plus bounded block size (r-normality) gives ‖Pᵗ‖ ≤ poly_{r−1}(t)·ρᵗ; without the block bound, the full L² spectrum can differ drastically from the eigenvalue picture (Example 2.4). Q4: what a radius certificate buys at finite n. No constants for EGF families.
**Read:** full text (arXiv v2, 27 pp., all sections; §5 proofs skimmed).

## Summary
The paper proves total-variation cutoff at time log_k n for random walks driven by "collision-free" k-regular branching operators T on finite Ramanujan quotients of Bruhat–Tits buildings. Examples are non-backtracking walks and higher-dimensional geodesic flows. The reduction goes through Ramanujan digraphs. A k-out-regular digraph is Ramanujan if every eigenvalue satisfies |λ| ≤ √k or |λ| = k, a purely spectral condition. The operators involved are not normal, so the eigenvalue bound alone does not control the walk. The missing ingredient is r-normality: unitary similarity to a block-diagonal matrix with blocks of size ≤ r. Prop. 3.1 then bounds the L² distance by r³b^{r−1}t^{2(r−1)}π(x₀)⁻¹k^{−t}, i.e. the radius √k up to a polynomial factor t^{r−1}. Ramanujan-ness of the quotient digraph comes from temperedness via L^{2+ε} matrix coefficients (Cowling–Haagerup–Howe) and a collision-free counting argument (Prop. 2.3). r-normality comes from the bounded dimension of Iwahori–Hecke modules (Prop. 4.5). The paper also determines when chamber operators are collision-free (Theorem 5.6) and proves the Riemann hypothesis for the associated zeta functions (Corollary 4).

## Key points
- [V] Ramanujan graph (§1): a finite connected k-regular graph whose eigenvalues satisfy |λ| ≤ 2√(k − 1) or |λ| = k (radical lost in the extraction).
- [V] Ramanujan digraph, (1.2): a finite k-out-regular digraph Y "is Ramanujan if" "every eigenvalue λ ∈ C" of its adjacency matrix satisfies |λ| ≤ √k or |λ| = k (radical lost in the extraction). [P] This bounds eigenvalues, i.e. the spectral radius on the non-trivial part, not the norm.
- [V] r-normal (§1): a matrix "unitarily similar to a block-diagonal matrix where each of the blocks has size at most r". §3 uses a variant orthonormal with respect to L²(π).
- [V] Lubetzky–Peres's NBRW analysis used two inputs: Hashimoto's spectral result (the NBRW digraph of a Ramanujan graph is a Ramanujan digraph) and unitary similarity to blocks "of size at most 2 and bounded entries" (§1).
- [V] For SRW the L¹ and L² cutoffs occur at different times, so spectral analysis of SRW does not give L¹ cutoff; for NBRW they coincide (§1).
- [V] Definition 2.1: spectrum, p-point spectrum, 2⁺-point spectrum and approximate point spectrum. All coincide for finite X. "APspec(A) = spec(A) holds for a normal operator A, this may not hold in general" (§2).
- [V] Proposition 2.2: with in- and out-degrees ≤ k, ρ(A) ≤ ‖A‖₂ ≤ k (§2).
- [V] Proposition 2.3: for a collision-free k-branching operator, every λ in the 2⁺-point spectrum satisfies |λ| ≤ √k (radical lost) (§2).
- [V] Example 2.4: a collision-free digraph (N × (ℤ/kℤ)[x]) with ρ(T) = k and k in the approximate point spectrum. "The situation for the full spectrum of a collision-free digraph can be drastically different from the 2⁺-point spectrum" (§2).
- [V] Proposition 3.1: if Y is k-out-regular, strongly connected, with in-degrees ≤ b, period dividing M, ‖π‖_∞/‖π⁻¹‖_∞ ≤ logᵅ n, Ramanujan and r-normal with respect to π, then |t_mix(δ) − log_k n| ≤ (2r − 1 + α + o(1)) log_k log n (§3).
- [V] In the proof, ‖A_Y‖₂² ≤ ‖A_Y‖_∞‖A_Y‖₁ = kb (§3, before (3.5)).
- [P] (3.4)–(3.5), whose display is garbled; reading confirmed by the reader's re-derivation. Each non-trivial block B_l is upper triangular of size s_l ≤ r, with diagonal entries |λ| ≤ √k and |B_l(i, j)| ≤ √(kb). Write B_l = D_l + N_l with N_l nilpotent of index ≤ r. Then max_{i,j}|B_lᵗ(i, j)| ≤ Σ_{h=0}^{r−1} C(t, h) k^{(t−h)/2}(kb)^{h/2} ≤ r·t^{r−1}·b^{(r−1)/2}·k^{t/2}.
- [V] (3.6): ‖ν_t^{x₀}/π − 1‖²_{L²(π)} ≤ r³b^{r−1}t^{2(r−1)}π(x₀)⁻¹k^{−t} (§3).
- [P] Normalised reading (reader's derivation from (3.5)). For P = A_Y/k on the non-trivial part, ‖Pᵗ‖ ≤ r²·b^{(r−1)/2}·t^{r−1}·ρᵗ with ρ = k^{−1/2}, using block norm ≤ r × max entry. So "radius ρ + block size ≤ r + an a-priori entry bound" gives exponential decay at rate ρ with a polynomial prefactor of degree r − 1. Without a block-size bound, no such finite-t control follows from the radius.
- [V] Theorem 3: for T collision-free, G-equivariant and k-regular on a Ramanujan complex quotient, the digraph Y_{T,X} is Ramanujan and r-normal with r = r(G) (§1).
- [V] Remark 1.2: "r cannot be bounded as a function of k". Proposition 5.3: the j-dimensional geodesic flow on PGL_m quotients is (m)_j-normal, (m)_j = m!/(m − j)!. Proposition 5.4: the 1-dimensional geodesic flow is not r-normal for any r < m. For m = 2 the block (5.3) "coincides with the unitary block decomposition" of Lubetzky–Peres's NBRW (§1, §5.1).
- [V] Remark 1.3: SRW on the 1-skeleton or the chambers of a Ramanujan complex is not a Ramanujan (di)graph (§1).
- [V] Proposition 4.1: on a Ramanujan quotient, every non-trivial eigenvalue of T lies in the 2⁺-point spectrum on the building. The input is that tempered matrix coefficients are in L^{2+ε} for all ε > 0 ([6] = Cowling–Haagerup–Howe) (§1, §4).
- [V] Proposition 4.5: A_{Y_{T,X}} is r-normal for some r = r_G, because the representations of the Iwahori–Hecke algebra have bounded dimension (Remark 4.6) (§4).
- [V] Ramanujan versus property (T): in earlier applications "a quantitative version of Kazhdan's Property (T) would suffice"; here "the Ramanujan property is crucial" for sharp analysis (§1).

## Verified quotes
> "eigenvalue λ ∈ R of its adjacency matrix satisfies either |λ| ≤ 2 k − 1 or |λ| = k."

> "We define a finite k-out-regular digraph Y to be Ramanujan if the following holds: every eigenvalue λ ∈ C of"

> "of Y satisfies either |λ| ≤ k or |λ| = k"

> "we call a matrix r-normal if it is unitarily similar to a block-diagonal matrix where each of the blocks has size at most r"

> "the adjacency matrix of YT,G is unitarily similar to a block-diagonal matrix with blocks of size at most 2 and bounded entries."

> "As it turns out, spectral analysis of the SRW does not directly establish L1 -cutoff, as the SRW has L1 and L2 cutoffs at different times."

> "In particular, while APspec (A) = spec (A) holds for a normal operator A, this may not hold in general; in this work we will (mainly) consider operators that are not normal, so this distinction is significant for us."

> "If T : X → 2X is a branching operator with in-degrees and out-degrees bounded by k, then ρ (AYT ) ≤ kAYT k2 ≤ k ."

> "Call a k-branching operator T collision-free if its associated digraph YT,C has at most one (directed) path from x to y for every x, y ∈ C."

> "Let Y = YT for a k-branching collision-free operator T . Then ... every λ ∈ PSpec2+ (AY ) satisfies |λ| ≤ k."

> "the following example shows that the situation for the full spectrum of a collision-free digraph can be drastically different from the 2+ -point spectrum."

> "Example 2.4 (Amenable collision-free digraph)."

> "In fact, k is even in the approximate point spectrum of T"

> "If Y is Ramanujan and its adjacency matrix AY is r-normal w.r.t. π, then"

> "|tmix (δ) − logk n| ≤ (2r − 1 + α + o(1)) log k log n"

> "kAY k22 = ρ AY A∗Y ≤ AY A∗Y ∞ ≤ kAY k∞ A∗Y ∞ = kAY k∞ kAY k1 = kb ."

> "For l ≥ 2, every Bl may be written as Dl + Nl , where Dl = diag(λl,1 , . . . , λl,sl ) and Nl is a nilpotent matrix of"

> "This bound will allow us to bound the L2 -distance of νtx0 from equilibrium."

> "kνtx0 /π − 1k2L2 (π) ≤ r 3 br−1 t2(r−1) π(x0 )−1 k−t ."

> "Then the digraph YT,X is Ramanujan and r-normal for r = r(G)."

> "We stress that r cannot be bounded as a function of k."

> "neither the graphs nor digraphs associated with SRW on the 1-skeleton/chambers of a Ramanujan complex are Ramanujan"

> "every nontrivial eigenvalue of T acting on X = Γ\C is in the 2+ -point spectrum of T acting on C."

> "A general result on semisimple groups in [6] ensures that ϕf is in L2+ε for all ε > 0."

> "AYT,X is r-normal for some r = rG ."

> "The irreducible representations of H are all of bounded dimensions, which ensures that T decomposes (w.r.t. a suitable orthonormal basis) as a sum of blocks of bounded size."

> "The j-dimensional geodesic flow on finite quotients of B (PGLm ) is (m)j -normal, where (m)j = m!/(m − j)!."

> "The one-dimensional geodesic flow on Ramanujan quotients of B (PGLm ) is not r-normal for any r < m."

> "In this case, (5.3) coincides with the unitary block decomposition carried out for this walk in [31]."

> "In all these applications, one could settle for less than the Ramanujan property, and in fact, a quantitative version of Kazhdan's Property (T) would suffice"

> "In this work, on the other hand, the Ramanujan property is crucial for the analysis of the walk operators on the complexes to be sharp."

> "In particular, Yt exhibits worst-case total-variation cutoff at time logk n."

## Methods and evidence
- Data / setting: finite quotients Γ\B of Bruhat–Tits buildings of simple groups over non-archimedean local fields; G-equivariant k-regular branching operators on cells; finite k-out-regular digraphs.
- Baselines: Lubetzky–Peres (cutoff on Ramanujan graphs via NBRW, the r = 2 case); Kang, Li, Wang and others (RH for zeta functions of type Ã_n, C̃₂).
- Evaluation: pure mathematics with complete proofs, no numerics. The key estimate (3.4)–(3.6) is elementary linear algebra (a Schur-form decomposition plus nilpotent expansion).
- Artifacts: none needed.

## Limitations and caveats
- Everything is finite-dimensional at the level of the walk (finite quotients X). The infinite-dimensional statements (Prop. 2.3, Example 2.4) concern point and approximate point spectra on the building, not norms.
- The block-size bound r = r_G comes from the bounded dimension of Iwahori–Hecke modules. That is a feature of p-adic buildings. No analogue holds for Koopman operators of EGF families. On L²₀(S²) the natural blocks are the degree-ℓ spaces of dimension 2ℓ + 1, unbounded. On L²₀(𝕋^d) the Fourier orbits of the linear parts are infinite (reader). So Prop. 3.1's mechanism does not transfer to EGF as a theorem, only as a heuristic.
- The (3.5) display is garbled in the extraction. The note's reading is [P], re-derived by the reader. The constant is immaterial for the cutoff results.
- Abstract vs body: the abstract's claims (cutoff at log_k n, Ramanujan and r-normal digraphs, RH) are all proved as Theorems 1–3 and Corollary 4. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(i) Notion.**
  - **Notions used.** Spectrum (L²); p-point, 2⁺-point and approximate point spectrum; spectral radius ρ(A); operator norm ‖A‖₂; "Ramanujan" for (di)graphs, which is eigenvalue containment, i.e. a radius bound on the non-trivial part; r-normality.
  - **Implications and counterexamples, all for non-normal operators.**
    - (a) ρ(A) ≤ ‖A‖₂ always (Prop. 2.2).
    - (b) APspec = spec for normal A, not in general (§2).
    - (c) The full L²-spectrum can be far larger than the 2⁺-point spectrum (Example 2.4: an amenable collision-free digraph with ρ = k while 2⁺-eigenvalues have |λ| ≤ √k).
    - (d) Ramanujan plus r-normal gives finite-time L² decay at the radius rate up to t^{r−1} ((3.5)–(3.6)).
  - **The EGF question, how much r(P|L²₀) < 1 buys for ‖Pⁿ‖ at finite n.** Reader's synthesis, [P]:
    - With block size ≤ r, ‖Pⁿ‖ ≤ C_r·n^{r−1}·ρⁿ with explicit C_r. That is the LLP mechanism, and r = 2 gives [[parzanchevski2017super]]'s ‖Pʳ‖ ~ r(k − 1)k^{−r/2}.
    - In general (no block structure, infinite dimension), r < 1 gives only ‖Pⁿ‖ ≤ C_ε(r + ε)ⁿ with C_ε non-explicit (Gelfand's formula). The transient ‖Pⁿ‖ can stay ≈ 1 for many steps. The extreme case is ‖P‖ = 1 with r < 1, as for EGF's {S, T} on 𝕋² ([[bekka2015spectral]]) and PS17 §5.1.
    - The finite-n certificate EGF needs is therefore not r < 1 itself but **‖P^m|L²₀‖ ≤ c < 1 for some explicit m**. That gives r ≤ c^{1/m} and ‖Pⁿ‖ ≤ c^{⌊n/m⌋}.
    - Since ‖P^m‖² = ‖(P^m)*P^m‖ and (P^m)*P^m = π(μ̌^{*m} ∗ μ^{*m}) is a positive self-adjoint averaging operator of a **symmetric** measure, a one-sided Rayleigh bound on that symmetric operator is exactly a norm bound. lean-egf's one-sided machinery (`HasBGSpectralGap`) then applies to μ̌^{*m} ∗ μ^{*m}, and C-30 reduces to it.
    - Caveat: for m = 1 the support μ̌ ∗ μ may generate a small group. For EGF's {S, T}, P*P = ½ + ¼(π(TS⁻¹) + π(ST⁻¹)), and TS⁻¹ = [[−1, 1], [−1, 0]] has trace −1, hence order 3. Its invariant functions in L²₀ have ‖Pf‖ = ‖f‖, so ‖P‖ = 1, consistent with [[bekka2015spectral]]. One must take m ≥ 2.
- **(ii) Constants.**
  - Normalised radius bound k^{−1/2} for collision-free operators on Ramanujan complexes; the cutoff window (2r − 1 + α + o(1)) log_k log n; r(G) ≤ |Σ||W_G| (Prop. 4.5's proof); (m)_j for geodesic flows, sharp for j = 1 (Props 5.3, 5.4).
  - Nothing about EGF's families. No explicit C_r appears for the norm. The reader's normalised bound is r²b^{(r−1)/2}t^{r−1}ρᵗ.
- **(iii) Computation.** No numerical method. Side of the bounds:
  - The Ramanujan property is an **upper bound on the spectral radius** of the non-trivial part.
  - (3.5) is an **upper bound on ‖Pᵗ‖ at every finite t**, given radius and block size.
  - Neither is certified by computation here; they come from representation theory (temperedness, Hecke-module dimension).
- **(iv) Lean.**
  - **Provable from Mathlib (pinned version, checked by grep).**
    - r(a) ≤ ‖a‖ (`spectralRadius_le_nnnorm`).
    - r(a) ≤ ‖aⁿ‖^{1/n} (`spectralRadius_le_pow_nnnorm_pow_one_div`). This is the certificate direction: a bound ‖P^m‖ ≤ c < 1 gives r(P) < 1.
    - Gelfand's formula (`pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius`), which gives existence of such an m from r < 1, non-constructively.
    - For self-adjoint T, ‖T‖ = r(T) (`IsSelfAdjoint.spectralRadius_eq_nnnorm`).
  - **Definitions to add to lean-egf** (reader's proposal):
    - `EGF.RadiusGap P := spectralRadius ℂ (P|L²₀) < 1`, the notion C-30 needs.
    - `EGF.PowerNormGap P m c := ‖(P|L²₀)^m‖ ≤ c ∧ c < 1`.
    - Theorems: `PowerNormGap → RadiusGap`, and `PowerNormGap → ‖Pⁿ‖ ≤ c^{⌊n/m⌋}`, using ‖P‖ ≤ 1 and submultiplicativity.
    - `HasBGSpectralGap` for π(μ̌^{*m} ∗ μ^{*m}) gives `PowerNormGap P m √c`, via ‖P^m f‖² = ⟨(P^m)*P^m f, f⟩.
    - All of these are elementary.
  - **Optional, provable.** A finite-dimensional lemma, the abstract content of (3.5): an upper-triangular s × s complex matrix with diagonal entries of modulus ≤ ρ and entries ≤ m satisfies ‖Bᵗ‖ ≤ Σ_{h<s} C(t, h) ρ^{t−h}(s·m)^h (Mathlib `Matrix`, nilpotency of strictly upper-triangular matrices). Useful only if lean-egf certifies finite blocks (degree-ℓ spherical-harmonic blocks), and only for finitely many ℓ.
  - **Nothing here to carry as a named cited Prop for EGF.** The building-theoretic theorems do not apply to Koopman operators.

## Contradictions and tensions
- [[parzanchevski2017super]] §5.1: **confirmed.**
  - There a non-symmetric semigroup operator on L²₀(PU(2)) has radius 1/√k, norm 1, 2 × 2 blocks and ‖Pʳ‖ ~ r(k − 1)k^{−r/2}. That is the r = 2 case of the mechanism here: t^{r−1} = t.
  - The PS17 note's reader-computed numerical radius < 1 with norm 1 is consistent with Prop. 2.2's ρ ≤ ‖·‖ being far from tight for non-normal operators.
- [[evra2022ramanujan]]: its open question was "Does [LLP20] give norm versus spectral-radius bounds for the non-normal geometric operators that Def. 2.4 covers only spectrally?" **Answered (partly).** Yes, through r-normality: (3.5)–(3.6) bound Pᵗ by t^{r−1} times the radius rate, with r = r_G ≤ |Σ||W_G|.
  - "Ramanujan" itself stays a spectrum-containment notion (definition (1.2)), confirming that note's reading.
  - Its [V] claim that operators on other cells are encoded in Iwahori-spherical representations "([LLP20])" matches Remark 4.6 and Prop. 4.5 here.
- [[bekka2015spectral]] / [[benoist2014spectral]]: the round-2 contested claims "adapted ⇒ (gap ⇔ r < 1)" and Remark 1 of benoist2014spectral fail for non-normal operators, the swap and the {S, T} family. That is the norm/radius split analysed here (Example 2.4 and the APspec warning). Consistent, no conflict.
- [[bekka2016spectral]] / [[conze2013ergodicity]] (r(P|L²₀) < 1 for periodic supports on 𝕋²): LLP's "trivial eigenvalues of modulus k" (Prop. 4.3) come from one-dimensional representations, i.e. finite quotient structure, and are removed by the U₀ ∼ Unif{1, …, M} first step. On L²₀(𝕋²) no finite-dimensional subrepresentation occurs, so EGF's periodic supports produce no unimodular eigenvalues there. That is consistent with r < 1 in those notes (reader's comparison).

## Open questions
- For EGF's {S, T} on 𝕋² (‖P‖ = 1, r < 1): what is the smallest m with ‖P^m|L²₀‖ < 1? By [[bekka2016spectral]] Ex. 9.4 and Kesten, this happens iff the support of μ̌^{*m} ∗ μ^{*m} generates a non-amenable subgroup of SL₂(ℤ). It fails at m = 1, where the support generates the order-3 group ⟨TS⁻¹⟩. Is m = 2 enough, and what explicit c follows from a [[pardo2018cone]]-style certificate?
- Is there any "bounded block" structure for Koopman operators of non-symmetric families, e.g. over the group von Neumann algebra, that would give LLP-type n^{r−1}ρⁿ bounds? None is known to this KB.
- Do the transient constants matter for EGF's training claims? If only asymptotic convergence is claimed, r < 1 suffices; any rate claimed at finite n needs the power-norm certificate.

## Leads for next round
- cited: [31] Lubetzky–Peres, "Cutoff on all Ramanujan graphs", GAFA 26 (2016), the NBRW 2 × 2 block decomposition; [19] Hashimoto (1989), the NBRW spectrum; [6] Cowling–Haagerup–Howe, "Almost L² matrix coefficients", J. reine angew. Math. 387 (1988); [21] Kamber, "Lp expander complexes" (arXiv 1701.00154), the converse (RH ⇒ Ramanujan); [16] First, "The Ramanujan property for simplicial complexes" (arXiv 1605.02664); [36] Lubotzky–Samuels–Vishne, Ramanujan complexes of type Ã_d; [29] Levin–Peres–Wilmer.
- term: "r-normal", "approximate point spectrum", "2⁺-point spectrum", "collision-free operator", "non-backtracking operator", "Ihara–Hashimoto zeta", "L¹ vs L² cutoff". Reader's terms, not in the paper: "pseudospectrum", "transient growth", "Kreiss matrix theorem", "numerical radius power inequality" (w(Tⁿ) ≤ w(T)ⁿ, ‖T‖ ≤ 2w(T)).
- author: O. Parzanchevski; S. Evra; A. Kamber; U. First; Y. Peres.
- reader's leads (standard references, not cited by the paper): Trefethen–Embree, *Spectra and Pseudospectra* (2005), for transient bounds of non-normal powers; the Kreiss matrix theorem, which bounds sup ‖Pⁿ‖ by a resolvent condition in finite dimension (dimension-dependent constant).
