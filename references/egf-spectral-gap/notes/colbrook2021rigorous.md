# colbrook2021rigorous — Rigorous data-driven computation of spectral properties of Koopman operators for dynamical systems

Matthew J. Colbrook, Alex Townsend
Communications on Pure and Applied Mathematics 77(1):221–283 (issue 2024, online 27 Jul 2023), doi:10.1002/cpa.22125. The reader confirmed this in Crossref; the record lists only the preprint. · arXiv:2111.14889 (archived: v2, 11 May 2023) · `pdf/colbrook2021rigorous.pdf`

**Tier: T2**
- For:
  - Peer-reviewed in CPAM; the archived v2 thanks "the anonymous referees".
  - Code released.
  - The results this review uses are short, and the reader checked their proofs: Lemma B.1, Theorems B.1, B.2, 4.1, 5.1, C.1.
- Against:
  - The "rigorous error control" holds only for exact Galerkin inner products, the large-data limit M → ∞, as Appendix B concedes.
  - Neither quadrature nor floating-point error is certified, so in the certification sense the abstract says more than the theorems give (claims_exceed_evidence).
  - No independent reproduction is in the KB.

**Relevance: 2**
- Q3: which side residual and pseudospectral computations bound; impossibility (SCI) remarks.
- Q4: a residual certificate that a Lean checker could verify, for the lower bound on ‖P‖ only.
- Q1: isometry against unitary, normal against non-normal Koopman operators, pseudospectra and transients.

It never treats averages of several maps or spectral gaps.

**Read:** Full text, as follows.
- Read in full: §1–§2.
- §3: the setup, Algorithm 1, the statements of Theorems 3.1–3.3, and Examples 3.1–3.2. The proofs of Thms 3.1–3.2 and Prop. 3.1 were skipped.
- §4: EDMD, the residual (4.5)–(4.6), Algorithms 2–3, Theorem 4.1 with its proof. The examples were skimmed.
- §5: the Cauchy transform (5.1)–(5.4) and §5.3 with Theorem 5.1. The rational-kernel construction was skimmed.
- §6: skimmed.
- Appendices B and C: statements and proofs read. Appendix A: statement only.

## Summary
The paper computes spectral information of a Koopman operator K g = g∘F on L²(Ω, ω) from trajectory data. K is assumed only to be closed and densely defined.

**Measure-preserving F.** K is then an isometry. The paper approximates the spectral measure ν_g of an observable g; ν_g is defined through a unitary extension but is determined by the autocorrelations ⟨g, Kⁿg⟩. There are two routes:
- Algorithm 1: Fourier-filtered autocorrelations from long trajectories.
- Algorithm 4: high-order rational kernels evaluated through resolvents (K − z)⁻¹, |z| > 1, from one-step snapshot data.

Both come with convergence rates: pointwise density, weak convergence, and recovery of atoms (Thms 3.1–3.3).

**Residual DMD (ResDMD), for general K.**
- From snapshot pairs (x, F(x)) and quadrature weights, form the EDMD Galerkin matrices plus one more, Ψ_Y*WΨ_Y, a Galerkin approximation of K*K.
- These give the squared relative residual ‖(K − λ)g‖²/‖g‖² of any g in the dictionary span.
- Algorithm 2 discards EDMD eigenpairs whose residual exceeds ε.
- Algorithm 3 minimises the residual over the span, τ_N(λ), on a grid. Its sublevel set lies **inside** the approximate point ε-pseudospectrum and converges to it as N → ∞ (Thm B.1).
- Adding K* (Thm B.2, Cor. B.1) recovers the full pseudospectrum, and the spectrum only through three nested limits.

Examples: the shift, tent map, circle rotation, Gauss map, pendulum, Lorenz, a 20,046-dimensional protein, and a 295,122-dimensional turbulent flow.

## Key points
- [V] Setting: "we only assume that K is a closed and densely defined operator". Measure-preserving F ⇔ K is an isometry on L²(Ω, ω). An isometric K "does not necessarily commute with its adjoint". If F is invertible and measure-preserving, K is unitary (§1, §2.1, §2.1.1).
- [V] The spectral measure ν_g is defined through a unitary extension K′, but "νg is independent of the choice of unitary extension K0", because its Fourier coefficients are the autocorrelations ⟨g, Kⁿg⟩ (§2.1.3, eqs. (2.2)–(2.3)).
- [V] For bijective measure-preserving F on a probability space (§2.1.4):
  - ergodic ⇔ λ = 1 is a simple eigenvalue;
  - weak mixing ⇔ λ = 1 is simple and there are no other eigenvalues;
  - mixing if, in addition, the spectrum on span{1}^⊥ is absolutely continuous.
- [V] Circle rotation x ↦ x + 2πc (Example 3.2): pure point spectrum at the q-th roots of unity if c = p/q, and "dense point spectrum" otherwise.
- [V] Non-normal Koopman operators: transients "can differ greatly from the behavior at large times". Pseudospectra "detect and quantify transients that are not captured by the spectrum" (§2.2).
- [V] ResDMD's novelty is the Galerkin approximation of K*K. It "requires no extra data" and gives residuals of the infinite-dimensional K, not of a finite DMD matrix (§1.1, §4.1.2).
- [V] For normal K the minimal residual over normalised g "is exactly the square distance of λ to the spectrum of K". For non-normal K it is only "a measure of accuracy" (§4.1.2).
- [V] **Which side (Lemma B.1).**
  - With the injection modulus J(T) = inf{‖Tψ‖ : ‖ψ‖ = 1}, the computed τ_N(λ, K) ≥ J(K − λ).
  - τ_N is non-increasing in N and "converges uniformly down to J (K − λ)".
  - Every computed residual is therefore an **upper** bound on J(K − λ).
- [V] **Theorem B.1.** Γ_N^ε(K) ⊂ σ_{ε,ap}(K), with Attouch–Wets convergence to σ_{ε,ap}(K): "we recover the full approximate point pseudospectrum without spectral pollution". Inclusion is guaranteed at every N; exhaustion only in the limit.
- [V] **Theorem 4.1** (Algorithm 2) holds as lim sup_{M→∞}. "In the large data limit, Theorem 4.1 tells us that ResDMD computes eigenvalues inside the [ε-]pseudospectrum". Algorithm 2 may still miss spectrum: the finite section of the shift has spectrum {0} while σ(K) = 𝕋 (§4.2).
- [V] Concession (App. B.2): "Strictly speaking, τNK is only computed as M → ∞". In practice the quadrature accuracy is estimated "by using known convergence rates ... or by comparing answers for different values of M". This is a heuristic, not a bound.
- [V] Lemma B.2 / Thm B.2: the adjoint-side quantity υ_{N1,N2} is "a nondecreasing function of N1" converging **up** to τ_{N2}(λ, K*), which is itself ≥ J(K* − λ). It too bounds the injection modulus from above.
- [V] **Corollary B.1:** σ(K) is reached only as lim_{ε↓0} lim_{N2→∞} lim_{N1→∞}. "These limits do not generally commute, and it may be impossible to rewrite them in fewer limits", a feature that "has given rise to the Solvability Complexity Index" (App. B.3).
- [V] **Impossibility statements, cited, not proved here:**
  - "separating the point spectrum from the rest of the spectrum ... is impossible for any algorithm. This holds even for simple classes of operators" (§3.4).
  - "no algorithm can determine whether a sequence of eigenvectors converges weakly to zero" (footnote 18).
- [V] Resolvent side (§5.3, Thm 5.1, Thm C.1):
  - For |λ| > 1 = ‖K‖, standard Galerkin truncations of (K − λ)⁻¹ converge (Neumann series).
  - Theorem C.1 gives computable a-posteriori error bounds for ⟨g, (K − λ)⁻¹g⟩ via δ₁, δ₂, δ₃, using ‖(K − λ)⁻¹‖ ≤ 1/(|λ| − 1). They need δ₁ = ‖g − g_N‖ to be known.
  - In practice N is increased "until convergence is apparent".
- [V] The application sections call the residuals "an accuracy certificate" for a 295,122-point flow. The matrix accuracy there "is verified by comparing to smaller M″" (§6.3).
- [P] Searched the whole text for "Markov", "stochastic", "spectral gap", "spectral radius" and "Perron". The paper treats a **single** map F only. Perron–Frobenius operators appear in one footnote, as adjoints of K. There are no families, averages Σαᵢ g∘Φᵢ, spectral gaps or spectral radii of averages.
- [P] **Reader's derivation, the residual side for an EGF average P = Σαᵢ Uᵢ on L²₀.**
  - If ‖g‖ = 1 and ‖(P − λ)g‖ ≤ τ, then ‖P|L²₀‖ ≥ ‖Pg‖ ≥ |λ| − τ. So a certified residual is a **lower bound on the norm**, i.e. an **upper bound on any gap**.
  - Only for normal P does it also give dist(λ, σ(P)) ≤ τ, hence r(P|L²₀) ≥ |λ| − τ. Normal P means a symmetric family, which is self-adjoint, or an abelian translation family.
  - For non-normal P an ε-pseudospectral point near the unit circle is compatible with r(P) < 1.
  - No algorithm in the paper certifies exclusion of spectrum from a region, i.e. a lower bound on J(P − λ) for all λ in an annulus, at finite N.

## Verified quotes
<!-- ε is extracted as a control character (\x0f) in text/colbrook2021rigorous.txt; passages containing it are split with "..." around the ε. -->
> "We introduce residual dynamic mode decomposition (ResDMD), which provides the first scheme for computing the spectra and pseudospectra of general Koopman operators from snapshot data without spectral pollution."

> "Since our algorithms come with error control, ResDMD allows aposteri verification of spectral quantities, Koopman mode decompositions, and learned dictionaries."

> "This allows us to compute the spectral measure associated with the dynamics of a protein molecule with a 20,046-dimensional state space and compute nonlinear Koopman modes with error bounds for turbulent flow past aerofoils"

> "that has a 295,122-dimensional state space."

> "Throughout the paper, we only assume that K is a closed ... and densely defined operator, which is an essential assumption before talking about spectral information of K"

> "Equivalently, this means that the Koopman operator K associated with the dynamical system in (1.1) is an isometry"

> "Unfortunately, a Koopman operator that is an isometry does not necessarily commute with its adjoint"

> "If F is invertible and measure-preserving, K is unitary and we can simply take K0 = K and H0 = L2 (Ω, ω)."

> "we find that νg is independent of the choice of unitary extension K0 ."

> "(1) ergodic if and only if λ = 1 is a simple eigenvalue of K, (2) weakly mixing if and only if λ = 1 is a simple eigenvalue of K and there are no other eigenvalues, and (3) mixing if λ = 1 is a simple eigenvalue of K and K has absolutely continuous spectrum on span{1}⊥"

> "Moreover, if the Koopman operator is nonnormal, the system’s transient behavior can differ greatly from the behavior at large times. Pseudospectra can be used to detect and quantify transients that are not captured by the spectrum"

> "If c = p/q is rational, with p and q coprime, then the Koopman operator has pure point spectrum at θ = 0, 2π/q, . . . , 2π(q − 1)/q. Otherwise, the Koopman operator has dense point spectrum."

> "ResDMD constructs Galerkin approximations for not only K but also K∗ K. This key difference (which requires no extra data) allows us to rigorously compute spectra of general Koopman operators (without the measure-preserving assumption) together with residuals."

> "If K is a normal operator, then the minimum of (4.5) over all normalized g ∈ D(K) is exactly the square distance of λ to the spectrum of K; otherwise, for nonnormal K the residual can still provide a measure of accuracy"

> "In the large data limit, Theorem 4.1 tells us that ResDMD computes eigenvalues inside the ... pseudospectrum of K and hence, avoids spectral pollution and returns reasonable eigenvalues."

> "Algorithm 2 may not approximate the whole ... pseudospectrum of K, even as M → ∞ and NK → ∞."

> "corresponds to a finite section of the shift operator and has spectrum {0}, whereas σ(K) = T."

> "we define the injection modulus J (T ) = inf{kT ψk : kψk = 1, ψ ∈ D(T )}."

> "Moreover, τNK (λ, K) is a nonincreasing function of NK and converges uniformly down to J (K − λ) on compact subsets of C as a function of the spectral parameter λ."

> "By definition, we also have that τNK (λ, K) ≥ J (K − λ) for every λ and NK ."

> "In other words, in the large data limit, we can compute τNK (λ, K), which is at least as large as J (K − λ), and converges uniformly as our truncation parameter NK increases."

> "In other words, we recover the full approximate point pseudospectrum without spectral pollution."

> "Strictly speaking, τNK is only computed as M → ∞ (see Lemma B.1). In practice, this is not an issue since we can often estimate the accuracy of the quadrature rule for the computed inner products by using known convergence rates as M → ∞ (see Section 4.1.3) or by comparing answers for different values of M ."

> "is a nondecreasing function of N1 and, for fixed N2 , converges uniformly up to τN2 (λ, K∗ ) on compact subsets of C as a function of λ as N1 → ∞."

> "These limits do not generally commute, and it may be impossible to rewrite them in fewer limits. This is a generic feature of infinite-dimensional spectral problems [29] and has given rise to the Solvability Complexity Index [33, 58]."

> "We do not go into the details but there are many open questions on the foundations of computing spectral properties of Koopman operators."

> "One can prove that, in general, separating the point spectrum from the rest of the spectrum, either in terms of spectral measures or spectral sets, is impossible for any algorithm. This holds even for simple classes of operators [30, 33], unless we know apriori that the spectrum is discrete in a region of interest"

> "Unfortunately, one can prove that no algorithm can determine whether a sequence of eigenvectors converges weakly to zero."

> "Since K is an isometry, we only need to compute (K − z)−1 for |z| > 1 = kKk and so we can achieve our goal with standard Galerkin truncations of K."

> "Since |λ| > 1 and kKk = 1, the arguments in Section 5.2.2 show that k(K−λ)−1 k ≤ 1/(|λ| − 1)."

> "From Theorem C.1 we see that if δ1 (NK ) is known, then we can compute the inner products"

> "In practice, we increase NK , keeping track of the computed inner product until convergence is apparent."

> "It computes residuals as well, thus providing an accuracy certificate."

> "Accuracy of the corresponding matrices in (4.7) is verified by comparing to smaller M"

> "On appropriate spaces, which are often not Hilbert spaces, the Perron–Frobenius operator is the adjoint of the Koopman operator."

> "Code for ResDMD and the examples of this paper is provided at https://github.com/MColbrook/ Residual-Dynamic-Mode-Decomposition."

## Methods and evidence
- Data / setting:
  - Discrete-time F: Ω → Ω with Ω ⊆ ℝ^d, on L²(Ω, ω); ω need not be invariant.
  - Data are trajectory matrices or snapshot pairs (x⁽ʲ⁾, F(x⁽ʲ⁾)).
  - Inner products come from quadrature (Gauss, trapezoidal, sparse grids), Monte Carlo, or ergodic averages; they converge as M → ∞ (eq. (4.7)).
  - Dictionaries: Fourier × Hermite (hyperbolic cross), Legendre, radial basis functions, kernel-EDMD eigenfunctions.
- Baselines: EDMD and DMD (shown with spectral pollution), kernel EDMD, and earlier ergodic-average methods (harmonic averaging, Christoffel–Darboux).
- Evaluation:
  - Convergence plots against N_K, ε and the kernel order m.
  - Pseudospectral plots.
  - In the large examples, accuracy is checked by varying M and against Algorithm 3.
  - No interval arithmetic or verified quadrature. The theorems are convergence and inclusion statements for exact Galerkin matrices.
- Artifacts: MATLAB code and the examples at github.com/MColbrook/Residual-Dynamic-Mode-Decomposition (not run by the reader).

## Limitations and caveats
- **Conceded.**
  - τ_N is "only computed as M → ∞".
  - Algorithm 2 can miss spectrum (spectral inclusion).
  - The full spectrum needs nested, non-commuting limits.
  - Separating point spectrum is impossible in general.
  - The resolvent error bounds of Thm C.1 need δ₁ = ‖g − g_N‖ to be known.
- **Not conceded: the abstract against the theorems** (claims_exceed_evidence, in the certification sense).
  - The abstract's "error control", "aposteri verification" and "error bounds", and §6's "accuracy certificate", are rigorous only for exact inner products. With finite data they are estimates checked by varying M.
  - Floating-point error is never bounded.
  - The theorems themselves are correctly stated, and the convergence claims ("rigorous convergence guarantees") match them.
- **One-sidedness** (reader). Every guaranteed statement is an inclusion: a computed point lies in a pseudospectrum, which for normal K means it lies near the spectrum.
  - All computed residuals are upper bounds on the injection modulus.
  - No statement says that a region is free of spectrum at any finite N.
  - The outer side of σ(K) is reached only in the nested limit.
- **Scope.**
  - One deterministic map; no averages of several maps, no random dynamical systems.
  - Spectral measures need the isometry/unitary-extension structure.
  - An EGF average P = Σαᵢ Uᵢ is a contraction, generally neither an isometry nor normal, so §§3 and 5's spectral measures do not apply to it directly. They would need a unitary dilation (the Sz.-Nagy–Foias theory the paper cites as [94]).
  - Thm 5.1 and C.1 use only |λ| > ‖K‖ and ‖(K − λ)⁻¹‖ ≤ 1/(|λ| − ‖K‖), so they would hold for any contraction (reader). They concern λ outside the closed unit disc, not the annulus where a gap lives.

## Relevance to the questions
- **(i) Notion.**
  - The paper's objects: the spectrum σ(K); the ε-pseudospectrum σ_ε(K) = cl{λ : ‖(K − λ)⁻¹‖ > 1/ε}; the approximate point pseudospectrum σ_{ε,ap}(K) = cl{λ : J(K − λ) < ε}; the injection modulus J; spectral measures ν_g for isometries via unitary extension.
  - Implications stated: for normal K, the minimal residual equals dist(λ, σ(K)); for non-normal K, only pseudospectral inclusion. Pseudospectra capture transients the spectrum misses.
  - No spectral-gap notion of any kind; no averaging operator.
  - Reader's translation for EGF: σ_{ε,ap}(P|L²₀) is the natural object, and the C-30 distinction (‖Pⁿ‖ against r(P)ⁿ for non-normal P) is the transient phenomenon of §2.2. For non-normal P, e.g. a family with r(P|L²₀) < 1 but ‖P|L²₀‖ = 1 (round-2 item 4), pseudospectral output near the unit circle would not contradict r(P) < 1.
- **(ii) Constants.** None for any group or map family relevant to EGF. The examples are numerical (pendulum, Lorenz, MD, turbulence). The circle rotation is treated only qualitatively: pure point / dense point spectrum, no gap (consistent with the SO(2) no-gap result in lean-egf).
- **(iii) Computation.**
  - Method: Galerkin matrices of K and K*K in a dictionary, then a residual minimisation (a generalized SVD) on a grid of λ.
  - **Side.** A computed (λ, g) with residual τ certifies λ ∈ σ_{τ,ap}. For an EGF average this gives:
    - ‖P|L²₀‖ ≥ |λ| − τ always;
    - r(P|L²₀) ≥ |λ| − τ when P is normal.
    - Both are a **lower bound on the norm or radius = an upper bound on the gap**. That is the same side as a test function or a finite harmonic block ([[gamburd1999spectra]], [[anon2015letter]] (iii)).
  - **Nothing certifies the other side.** Exclusion of spectrum from {r < |λ| ≤ 1}, i.e. a lower bound on the gap, appears only in the nested limit, consistent with the SCI remarks.
  - For EGF the "data-driven" part is unnecessary (reader):
    - On T^d, e_ξ∘(x ↦ Ax + b) = e^{2πi⟨ξ,b⟩}·e_{Aᵀξ}. So P maps trigonometric polynomials to trigonometric polynomials, and ‖(P − λ)g‖ is an exact finite sum, certifiable in exact arithmetic, with no quadrature.
    - Finite Fourier boxes are not P-invariant (Aᵀ moves modes outward), so finite-section eigenvalues can be spurious. The exact residual is the right check before reporting a box-truncation value as a lower bound on ‖P‖. Round 2's uncertified values 0.9671 / 0.9711 / 0.9725 could be made certified lower bounds this way.
    - On S², each degree-ℓ harmonic space is P-invariant. Block eigenvectors are exact eigenvectors (residual 0), so ResDMD adds nothing to exact blocks.
- **(iv) Lean.**
  - Definitions:
    - the injection modulus J(T) = ⨅_{‖ψ‖=1} ‖Tψ‖;
    - the residual of a trial vector;
    - optionally σ_{ε,ap}.
  - Provable from Mathlib:
    - (a) the **residual lemma**: ‖g‖ = 1 ∧ ‖(P − λ)g‖ ≤ τ ⇒ ‖P‖ ≥ |λ| − τ, from the triangle inequality and `ContinuousLinearMap.le_opNorm`;
    - (b) the Neumann-series resolvent bound for |λ| > ‖K‖ (Mathlib's `spectrum.subset_closedBall_norm` and `NormedRing` inverse lemmas);
    - (c) for self-adjoint P, dist(λ, σ(P)) ≤ ‖(P − λ)g‖. That needs ‖(P − λ)⁻¹‖ = 1/dist(λ, σ(P)) for normal elements, via the continuous functional calculus; whether Mathlib has this lemma should be checked (mathlib-scout).
  - **Certificate format** (reader's proposal): a triple (g, λ, τ), with g a trigonometric or harmonic polynomial with coefficients in ℚ, ℚ(√2) or ℚ(e^{2πi b}), checked by exact evaluation of ‖(P − λ)g‖². It is sound for **upper bounds on the gap only**. That is useful for "this family is a poor expander" statements, e.g. a finite-degree witness that the ±π/4 family's gap is small. It is useless for the convergence claim behind C-30.
  - **Nothing to carry as a named Prop for the lower side.** The SCI literature the paper cites ([33], [34], [58]) is where the possibility or impossibility of certified exclusion for structured classes would be stated.

## Contradictions and tensions
- [[hsu2019mixing]]: that note's lead (Colbrook–Townsend ResDMD as the Q3 continuation for deterministic maps) is **followed up and answered**.
  - ResDMD's bounds are deterministic, not statistical, but rigorous only for exact inner products (M → ∞).
  - This confirms round 2's row 7: data-driven spectral estimates are not certificates.
  - For EGF's explicit maps the inner products are exact anyway, so "data-driven" is beside the point.
- [[gamburd1999spectra]] and [[anon2015letter]]: **confirmed.** Exact finite blocks and test functions give lower bounds on ‖P‖ (upper bounds on the gap). ResDMD's inclusion side is the same side, and on S² the blocks are invariant, so residuals vanish.
- [[sowik2023calculable]]: **consistent**, with round 2's row 3 ("no theorem turns a finite truncation into a uniform certified gap"). Here the outer approximation of σ(K) is reached only in nested limits, and the paper points to the SCI hierarchy as a structural reason. No contradiction.
- [[parzanchevski2017super]] §5.1 (r(P|L²₀) = 1/√k < 1 while ‖P|L²₀‖ = 1): **consistent.** §2.2's "pseudospectra ... detect and quantify transients that are not captured by the spectrum" is the general operator-theoretic form of that example, and of correction C-30.
- [[bekka2016spectral]] (round 2, item 4, r < 1 with ‖P‖ = 1 for periodic supports on T²): consistent. ResDMD-type pseudospectral evidence cannot distinguish r(P) < 1 from r(P) = 1 for such non-normal P, while the radius criterion can.

## Open questions
- Is there any class of structured operators containing EGF averages, for which certified **exclusion** of spectrum from an annulus is computable at finite size? An SCI Σ₁/Π₁ classification would answer it. Candidates: Koopman operators of hyperbolic toral automorphisms (Fourier modes escape to infinity), or convolution operators λ_Γ(μ) on Cayley graphs. Colbrook–Roman–Hansen (PRL 2019) and Colbrook–Hansen (JEMS 2022) are the places to look; it is not known here which side their "error control" guarantees.
- Could Thm C.1's resolvent error bounds be pushed inside the unit disc for P with r(P) < 1 known a priori? That would be circular for certification. Do they yield anything about ‖Pⁿ‖ via the Cauchy integral once r(P) < 1 is known from a different argument?
- Is the reader's residual lemma, (c) above, available in Mathlib for normal elements of C*-algebras?

## Leads for next round
- term: injection modulus; approximate point pseudospectrum; spectral pollution / spectral inclusion; finite section method; Attouch–Wets metric; Solvability Complexity Index (SCI) hierarchy, Σ₁ / Π₁ towers of algorithms; "spectra with error control"; mpEDMD (measure-preserving EDMD); rigged DMD; Ulam's method; computer-assisted decay of correlations.
- cited:
  - [34] Colbrook–Roman–Hansen, "How to compute spectra with error control", PRL 122 (2019) 250201: which side Σ₁ error control gives.
  - [33] Colbrook–Hansen, "The foundations of spectral computations via the solvability complexity index hierarchy", JEMS 2022.
  - [58] Hansen, "On the solvability complexity index, the n-pseudospectrum and approximations of spectra of operators", JAMS 24 (2011) 81–124.
  - [30] Colbrook, "Computing spectral measures and spectral types", CMP 384 (2021) 433–501.
  - [47] Froyland, "Computer-assisted bounds for the rate of decay of correlations", CMP 189 (1997) 237–257. **The most promising lead for a certified lower-bound side** (rigorous decay rates via Ulam-type discretisation).
  - [48] Froyland, Ulam approximation of isolated spectrum (DCDS-A 2007).
  - [39] Dellnitz–Junge (SINUM 1999).
  - [64] Junge–Koltai, sparse Ulam (SINUM 2009).
  - [77] Korda–Mezić, EDMD convergence (J. Nonlin. Sci. 2018).
  - [127] Trefethen–Embree, *Spectra and Pseudospectra*.
  - [94] Sz.-Nagy–Foias–Bercovici–Kérchy, *Harmonic Analysis of Operators on Hilbert Space*: unitary dilation of contractions, needed to give an EGF average a spectral measure.
- not cited, seen in Crossref while confirming the venue: Colbrook–Drysdale–Horning, "Rigged Dynamic Mode Decomposition", SIAM J. Appl. Dyn. Syst. 24(2) (2025) 1150–1190; and a Cambridge book chapter, "Data-Driven Koopman Spectral Problems for Nonlinear Dynamical Systems", in *Infinite-Dimensional Spectral Computations* (2026). Neither was read.
- author: M. J. Colbrook; A. C. Hansen; G. Froyland; O. Junge; I. Mezić.
