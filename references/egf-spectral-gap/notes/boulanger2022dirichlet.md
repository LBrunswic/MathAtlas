# boulanger2022dirichlet — The Dirichlet random walk

Adrien Boulanger, Olivier Glorieux
Annales Henri Lebesgue 2022 · doi:10.5802/ahl.152 · arXiv:2003.08187 · `pdf/boulanger2022dirichlet.pdf` (the archived text is arXiv v3, 17 Feb 2022; the journal version was not compared)

**Tier: T2** — peer-reviewed (Annales Henri Lebesgue) with complete proofs of the spectral-gap theorem. No other source in this KB reproduces it (cited_by 0). Not T1 because the abstract claims an "if and only if" for the escape rate, but the body proves only one direction (factor `claims_exceed_evidence`). There are also small slips: a "=" for "≤" in two deviation inequalities, and a wrong lemma reference in the proof of Lemma 4.6.
**Relevance: 1** — Q6 only, and indirectly. It is a Kesten-type L² gap theorem for a Markov operator whose kernel depends on the position. But that kernel is **symmetric and absolutely continuous**, it lives on the **infinite-measure cover**, and its invariant measure is the Riemannian volume, known in advance. On the compact quotient the chain is i.i.d. uniform. None of these features holds for EGF's P_α. What transfers is a Dirichlet-form identity in the reversible case (part of F4) and one same-measure kernel-domination step.
**Read:** full text (arXiv v3, 23 pp.; Appendix A was read for statements and structure).

## Summary
Let M → M₀ = M/Γ be a Galois Riemannian covering of a closed manifold. The Dirichlet random walk on the cover M moves from x to a point drawn uniformly from the Dirichlet domain D_x of x. Equivalently, it lifts the broken geodesic through i.i.d. uniform points of M₀. Its transition kernel p(x, y) = 1_{D_x}(y)/µ_g(M₀) depends on x. It is symmetric, because y ∈ D_x ⇔ x ∈ D_y, so the Dirichlet operator O is self-adjoint on L²(M, µ_g). Theorem 1.3 says: Γ is non-amenable ⇔ ‖O‖ < 1. The necessary direction uses Følner sets as test functions. The sufficient direction runs Cheeger's argument on the Dirichlet form of O², through a non-local isoperimetric inequality for p^{∗2}. That inequality follows from p^{∗2}(x, y) ≥ c·1_{B(x,1)}(y), a "self-fat part" decomposition of sets, and the Coulhon–Saloff-Coste transfer of the Følner inequality from Γ to M. Consequences: linear progress with exponential tail; a positive escape rate when Γ is non-amenable (Thm 1.1); convergence to the Gromov boundary; and a CLT when Γ is hyperbolic (Thm 1.2, via Mathieu–Sisto). Appendix A shows that the walk is a group random walk only in essentially flat cases.

## Key points
- [V] Theorem 1.3: for a Galois Riemannian covering of a closed manifold, Γ is non-amenable iff the Dirichlet operator has a spectral gap. The gap means ‖O‖ < 1 on L²(M, µ_g) (§1, §2).
- [V] The kernel depends on the current point. For that reason the walk is generally not the pushforward of a random walk on the isometry group, and Kesten's criterion does not apply to it directly (§1).
- [P] The kernel is p(x, y) = 1_{D_x}(y)/µ_g(M₀) with respect to the Riemannian measure. The displayed formula is garbled in the extraction (§2).
- [V] The kernel is symmetric, p(x, y) = p(y, x), so O is self-adjoint (§2, Def. 2.2).
- [P] The invariant measure is therefore the Riemannian volume µ_g of the cover. It is infinite when Γ is infinite. The gap is a gap on all of L²(M), not on a mean-zero subspace. On the quotient M₀ the projected positions are the i.i.d. uniform increments X_n, so the quotient chain is trivial: its kernel does not depend on the position (§1, §2: Z_n is the lift of X_n in D_{Z_{n−1}}).
- [V] Necessity (amenable ⇒ no gap) follows Kesten: a sequence of normalised L² functions with ‖O f_n‖ → 1 (§2).
- [P] Those test functions are indicators of unions of Dirichlet domains over a Følner set Ω ⊂ Γ, and the Rayleigh quotient of I − O is bounded by C·♯∂Ω/♯Ω (§3.1).
- [V] Sufficiency reduces through self-adjointness to O², and the proof of Lemma 3.1 rests on p^{∗2} being a Markov kernel (§3.2).
- [P] Lemma 3.1 states D(f, f) = ⟨(I − O²)f, f⟩, where D(f, f) = ½∫∫(f(y) − f(x))² p^{∗2}(x, y), for smooth compactly supported f. The displayed formulas are garbled in the extraction (§3.2).
- [P] The norm is then ‖O²‖ = 1 − inf D(f, f)/‖f‖², and Proposition 3.2 (D(f, f) ≥ ε‖f‖²) follows the proof of Cheeger's inequality: co-area for the non-local functional S(f²), then Cauchy–Schwarz giving S(f²)² ≤ D(f, f)‖f‖² (§3.2–3.3).
- [V] Kernel domination: p^{∗2}(x, y) ≥ c·1_{B(x)}(y) for a constant c > 0 (§4.3).
- [P] That bound comes from p(x, y) ≥ 1_{B(x,1)}(y)/µ(M₀), once the metric is rescaled so the injectivity radius is at least 2. It reduces the non-local isoperimetric inequality to one for the ball kernel (§4.3).
- [V] The isoperimetric input is Coulhon–Saloff-Coste [CSC95, Cor. 6.7]: for a covering of a compact manifold, Følner's inequality on Γ is equivalent to a positive Cheeger constant of M (Thm 4.7, §4.3).
- [V] Remark 2.1: the non-local isoperimetric inequality needs neither a covering nor a Markov operator, and it holds for kernels 1_B + η with η any positive symmetric kernel. Symmetric Markov kernels have "not so many natural examples": the uniform-ball walk is not symmetric unless all unit balls have the same volume (§2).
- [P] Remark 2.1's general hypothesis: a complete manifold with Ricci curvature and injectivity radius bounded below, and symmetric positive kernels with mass ≥ C on ε-balls around every point (§2).
- [P] All constants are ineffective (β, α, ε, κ, C₂–C₅). They come from compactness of M₀, the volumes v_±(r) and the constant C₅ of [CSC95]. The paper computes no number (§4).
- [V] Theorem 1.1: if Γ is non-amenable, d(o, Z_n)/n converges a.s. to a positive constant ℓ, and if Γ is also Gromov hyperbolic, Z_n converges to the boundary (§1, §5.2).
- [P] The converse (amenable ⇒ ℓ = 0), which the abstract's "if and only if" asserts, is proved nowhere in the text (whole paper).
- [V] Appendix A: on the universal cover of a flat torus the Dirichlet walk is a sum of i.i.d. steps (Pólya applies). Proposition A.1: if the Dirichlet walk is a standard random walk, then M is a metric product of ℝ^d with a compact homogeneous space (App. A).

## Verified quotes
> "We prove a theorem à la Kesten for such a process: the escape rate of the random walk is positive if and only if the cover is non amenable." — §0 (abstract)

> "Theorem 1.1. Suppose the deck group Γ is non amenable then there exists ... such that the following convergence holds almost surely" — §1

> "Theorem 1.3 (spectral gap). Let M0 be a close Riemannian manifold and M → M0 be a Galoisian Riemannian covering of deck group Γ. The group Γ is not amenable if and only if the Dirichlet operator has a spectral gap." — §1

> "These domains depends on x, which is why one cannot expect in general to realise a Dirichlet random walk as the pushforward of a random walk on the isometry group, that we call standard random walks." — §1

> "As already emphasised, the Dirichlet random walk does not come from any pushforward of a random walk on a group and as such does not fit in the range of Kesten’s criterion [Kes59] for non amenability." — §1

> "Note moreover, by independence of the (Xi ), that the Dirichlet random walk is a Markov chain on M with transition kernel given by" — §2

> "Note that p(x, y) = p(y, x) since Dirichlet domains are symmetric." — §2

> "As any Markov operator, the Dirichlet operator has spectral radius less or equal than one and we denote by ||O|| its operator norm." — §2

> "Moreover, since p(x, y) is symmetric, the operator O is self-adjoint with respect to" — §2

> "The cornerstone of this article is Theorem 1.3 that asserts that the group Γ is not amenable if and only if ||O|| < 1." — §2

> "For the necessary part, the proof is straightforward as in Kesten’s proof: we exhibit a sequence (fn ) of normalised L2 functions for which the norm of (O(fn )) tends to 1 as n → ∞." — §2

> "The proof of the sufficient part, the technical heart of this article, follows the steps of the proof of Cheeger’s inequality. Ultimately, it reduces to the proof of a so-called non-local isoperimetric inequality" — §2

> "The proof of the above proposition does not require to work either with a covering of a compact manifold nor with a Markov operator." — §2, Remark 2.1

> "In particular, Proposition 2.3 holds for kernels of the form ... where η is any positive symmetric kernel." — §2, Remark 2.1

> "There is actually not so many natural examples." — §2, Remark 2.1

> "Note for example that walking by drawing uniformly a point on a ball of radius 1 around where you are does not give rise to a symmetric kernel p(x, y) (unless all the balls of radius 1 have same volume)." — §2, Remark 2.1

> "Indeed, a classical argument, that we will recall in Subsection 5.1, shows that the spectral gap implies the linear progress with exponential tail property of the walk." — §2

> "Since O is self-adjoint, the above inequality is equivalent to" — §3.2

> "Proof. It follows from a simple computation which relies on the fact that p∗2 (x, y) is the kernel of a Markov operator." — §3.2, Lemma 3.1

> "Since O2 is self-adjoint and positive, we have" — §3.2

> "The proof of the above Proposition follows the same lines as Cheeger’s proof of Cheeger’s inequality." — §3.2

> "In particular, there is a constant c > 0 such that for all x, y ∈ M p∗2 (x, y) ≥ c 1B(x) (y) ." — §4.3

> "Theorem 4.7. [CSC95, Corollaire 6.7] Let M → M0 be a Riemannian covering of deck group Γ with M0 compact without boundary." — §4.3

> "Proposition 5.2. Suppose the deck group Γ is non amenable then the sequence Zn has the linear progress with exponential tail property." — §5.1

> "A.1. The flat torus case. We explain in this subsection how the study of the Dirichlet random walk in the case of the universal cover of a flat torus reduces to a simple random walk on Rk ." — §A (appendix)

> "Proposition A.1. Let M be a complete connected Riemannian manifold such that the Dirichlet random walk is a standard random walk. Then M is a metric product of Rd with a compact homogeneous space." — §A (appendix)

## Methods and evidence
- Data / setting: a closed Riemannian manifold M₀ and a Galois cover M with deck group Γ (any Galois cover, the universal cover included). The Markov chain on M has the symmetric density kernel 1_{D_x}(y)/µ_g(M₀). The operator acts on L²(M, µ_g), and µ_g is infinite when Γ is infinite.
- Baselines: none (pure mathematics). The comparison points are Kesten's theorem for group random walks, Cheeger's inequality for the Laplacian, and the CLT for hyperbolic groups ([Bjo10], [BQ16], [Led95]).
- Evaluation: complete proofs of Thm 1.3, Prop. 4.1, Prop. 5.2 and Thm 5.4. Thm 1.2 rests on [MS20] Lemma 3.4 / Thms 4.1–4.2, and Prop. 4.1 on [CSC95] Cor. 6.7. All constants are ineffective.
- Artifacts: none (no computation).

## Limitations and caveats
- **The abstract overstates** (`claims_exceed_evidence`). It says the escape rate is positive *if and only if* the cover is non-amenable. Theorem 1.1 proves only non-amenable ⇒ ℓ > 0. The equivalence the paper proves (Thm 1.3) concerns the spectral gap ‖O‖ < 1, not the escape rate, and "amenable ⇒ ℓ = 0" is never proved.
- The kernel is symmetric with respect to a measure known in advance, and the gap argument uses this throughout: self-adjointness, the reduction to O², and the Markov property of p^{∗2} in both variables in Lemma 3.1 and in (3.7). The authors themselves note that natural symmetric Markov kernels are rare (Remark 2.1).
- The gap is a Kesten-type gap on L² of an **infinite** measure. On the compact quotient M₀ the walk is i.i.d. uniform. So the theorem is about the group (cover) component of the motion, not about mixing on a compact space. In the reader's EGF dictionary, it is a statement about the walk on Γ, not about the environment chain.
- The kernel is absolutely continuous, and the proof needs its density to be bounded below on balls (p^{∗2} ≥ c·1_{B(x)}). Atomic kernels such as Σᵢ αᵢ(x)δ_{Φᵢx} have no such lower bound.
- Small slips: Prop. 5.6 and Prop. 2.4 write "P(...) = ε⁻¹e^{−εt}" where "≤" is meant. The proof of Lemma 4.6 cites "lemma 4.5" where Lemma 4.3 is used. Lemma 3.1 is stated for smooth compactly supported f, and its use on all of L² relies on an unstated density argument.

## Relevance to the questions
- **(v) Q5 invariant measures.** The invariant measure is the Riemannian volume µ_g of the cover, with no work: the kernel is symmetric, hence doubly stochastic. It is infinite, and there is no invariant probability on the cover. On M₀ the chain is i.i.d. with the normalised volume as law. The paper has no existence or uniqueness result for non-symmetric kernels, no density bound and no singular counterexample. Its one relevant remark, the uniform-ball walk is not symmetric for µ_g (Remark 2.1), shows that state dependence breaks reversibility for the natural measure, which is the EGF issue (λ is not P_α-invariant unless Σᵢ αᵢ∘Φᵢ⁻¹ = 1). *Reader, not in the paper:* the ball walk is reversible for vol(B(x, 1))·dµ_g. The EGF analogue is weights of conductance form, αᵢ(x) = c(x, Φᵢx)/Σⱼ c(x, Φⱼx) with c symmetric and the family closed under inverses. For those, Z(x)·λ with Z(x) = Σⱼ c(x, Φⱼx) is reversible, so dλ̂/dλ is bounded above and below whenever c is.
- **(vi) Q6 gaps.** The gap is ‖O‖ < 1 on L²(M, µ_g). Since O is self-adjoint, norm, spectral radius and the two-sided Rayleigh bound coincide. The necessity direction shows that the one-sided Rayleigh quotient sup⟨Of, f⟩/‖f‖² equals 1. The sufficiency direction uses O² (here O*O, the multiplicative reversibilization) and its Dirichlet form, which also controls the bottom of the spectrum. There is no comparison inequality with explicit constants. The one comparison step is a **same-measure kernel domination**: p^{∗2} ≥ c·1_{B(x)} transfers the ball kernel's isoperimetric functional with factor c. That is the special case m = M = 1 of F5's mechanism, used on the isoperimetric functional rather than on Dirichlet forms. There are no perturbation bounds. Constants are ineffective.
- **(vii) Q7 ergodicity / mixing without a gap.** Nothing on weights. The authors stress that the kernel is not even continuous and that the gap proof does not need continuity. It does need symmetry and a density bounded below on balls. The gap's consequences are escape and transience (linear progress, boundary convergence, CLT), not mixing. The method does not survive for atomic kernels of isometries, because the minorisation p^{∗2} ≥ c·1_B is exactly what the atomic kernels of the brief lack.
- **(viii) Q8 / Lean.** Nothing formal. A Lean development could take Lemma 3.1, the Dirichlet-form identity ⟨(I − Q)f, f⟩_µ = ½∫∫(f(y) − f(x))² Q(x, dy) dµ(x) for a Markov kernel Q with µQ = µ. It is provable from Mathlib with `ProbabilityTheory.Kernel`, `Measure.bind` / `Kernel.Invariant`, lintegral/Fubini over `Measure.compProd`, and `Lp` inner products. It is the reversible-case half of F4. It could also take the Følner-indicator test functions of §3.1 as the **upper-bound side** of a gap (a test function shows the gap is small). Theorem 1.3 itself is not useful to EGF as a named Prop. **F-status:** F1 silent. F2 silent: the paper uses only the sufficient condition "symmetric kernel ⇒ µ invariant". F3 silent. **F4 confirmed in the symmetric case** `[V]` (Lemma 3.1 and "Since O2 is self-adjoint and positive"). Because O is self-adjoint, ⟨O²f, f⟩ = ‖Of‖², so this also covers the multiplicative identity in that case. The paper says nothing about the non-reversible case. F5 silent, apart from the same-measure domination step above. F6 silent.

## Contradictions and tensions
- [[bekka2016spectral]] — agreement. Its Theorem 5.7 (Guivarc'h: on L² of an infinite measure, no SGP ⇔ co-amenability ⇔ r_spec = 1) and Theorem 3.20 (Kesten) cover averaging operators π_X(µ) only. Boulanger–Glorieux prove the same dichotomy for an operator that is *not* an averaging operator (Appendix A), so the infinite-measure "gap ⇔ non-amenability" picture extends beyond group convolutions. Their sufficiency proof is a non-local Cheeger argument, in line with bekka2016spectral's Cheeger inequality (Thm 8.4, reversible chains only). Both need reversibility at that step.
- [[conze2013ergodicity]] — complementary, not conflicting. Conze–Guivarc'h study the gap of the *environment* operator on L²₀ of a probability space, plus skew products over it. Here the environment chain is i.i.d. (trivial), and the gap concerns the lift to the cover. This shows that a Kesten-type gap on the cover says nothing about the L²₀ gap EGF needs, and conversely.
- [[shalom2000explicit]] — the "amenable stabilisers ⇒ weak containment in the regular representation ⇒ Kesten" route to norm bounds needs a group representation, so it does not apply to this non-group operator. No conflict.
- [[wang2013criteria]], [[chatterjee2025spectral]] — consistent. The reduction ‖O‖² = ‖O*O‖ = 1 − inf D_{O*O}/‖f‖² is the multiplicative-reversibilization identity in the self-adjoint case. Those papers handle the non-reversible case, which this one does not touch.
- [[kontoyiannis2011geometric]], [[roberts1997geometric]] — consistent. The paper uses only L² (norm) statements, and its consequence (exponential tail of d(o, Z_n)) goes through the pointwise bound |Of(x)| ≤ µ(M₀)^{−1/2}‖f‖₂, i.e. an L² → L^∞ smoothing that atomic kernels do not have.

## Open questions
- Is there a Kesten-type theorem for Γ-equivariant Markov operators on covers with **atomic** kernels, i.e. for the lift of an EGF family with state-dependent weights to X × Γ? *Reader's derivation:* the Dirichlet kernel is Γ-equivariant, since D_{γx} = γD_x for deck transformations γ (Def. 2.1), and the proof of Lemma 5.3 uses this. Such a theorem would bear on the walk on Γ, not on P_α's gap on L²₀.
- Do conductance-form weights give EGF a class of state-dependent weights with an explicit reversible λ̂ ~ λ (reader's remark under (v))? Then one could compare Dirichlet forms with factor m/M = inf Z/sup Z.

## Leads for next round
- term: non-local isoperimetric inequality; non-local Cheeger inequality; Kesten's theorem for Markov operators on covering spaces; Γ-equivariant (Γ-periodic) transition operators on co-compact spaces; conductance-form (reversible) state-dependent weights / random conductance model; multiplicative reversibilization P*P.
- cited: [CSC95] Coulhon–Saloff-Coste, "Variétés riemanniennes isométriques à l'infini", Rev. Mat. Iberoam. 11 (1995) (isoperimetry transfer between Γ and the cover). [CF16] Cozzi–Figalli and [MRT19] Mazón–Rossi–Toledo (non-local perimeters). [Kan85] Kanai (rough isometries). [MS20] Mathieu–Sisto, Duke 2020 (deviation inequalities without independence). [BMSS20] Boulanger–Mathieu–Sert–Sisto (large deviations on hyperbolic spaces). [Kes59] Kesten.
- author: Adrien Boulanger, Olivier Glorieux, Pierre Mathieu, Alessandro Sisto, Laurent Saloff-Coste, Thierry Coulhon.
- not cited here, recalled by the reader, to verify before use: Saloff-Coste & Woess on transition operators on co-compact G-spaces (Kesten-type for group-invariant Markov operators); Ballmann–Matthiesen–Polymerakis on the bottom of the spectrum and amenability of coverings.
