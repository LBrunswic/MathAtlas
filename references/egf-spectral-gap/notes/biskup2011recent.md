# biskup2011recent — Recent progress on the Random Conductance Model

Marek Biskup
Probability Surveys 2011 · doi:10.1214/11-ps190 · arXiv:1112.0104 · `pdf/biskup2011recent.pdf` — the archived text is arXiv v3 (3 Jan 2012) and carries the journal pagination (Vol. 8, pp. 294–373).

**Tier: T1** — peer-reviewed survey (Probability Surveys), heavily cited. The facts used here are classical and reproduced across the literature: the environment chain and its reversible measure (Kozlov 1985, Kipnis–Varadhan 1986), and ergodicity under the "usual conditions" (Berger–Biskup 2007). The reader found two harmless notational slips: the sign in (2.8) and "Ran([id − P]^{−1/2})" in Theorem 2.16.
**Relevance: 2** — Q5: for the detailed-balance (conductance) subclass, the environment chain has an explicit reversible invariant law equivalent to the base measure, with density π_ω(0)/Eπ_ω(0). Q7/F3: ergodicity of the environment chain from ergodicity of the base law. F6: an explicit statement that absolute continuity is the obstacle in the non-reversible case. There is nothing on spectral gaps of the environment chain.
**Read:** §§1.1–1.2, 2 (all), 3.1–3.2 (up to the corrector construction), 4.4, 5.1, 5.3–5.4 read; §§1.3–1.4, 3.3, 4.1–4.3, 5.2, 6 skimmed.

## Summary
The random conductance model (RCM) puts symmetric non-negative weights ω_xy on pairs of sites of a countable set, mostly ℤ^d. The walk is P_ω(x, y) = ω_xy/π_ω(x) with π_ω(x) = Σ_y ω_xy, reversible for π_ω, and ω is drawn from a translation-invariant, usually ergodic, law P. The survey's main subject is the scaling limit of this walk: vanishing speed, the annealed CLT via martingale approximation and Kipnis–Varadhan, and the quenched invariance principle via a harmonic embedding ("corrector") and its sublinearity. It also covers heat-kernel bounds and their failure (anomalous decay), homogenization, Green's functions, gradient fields and effective resistance. For EGF the relevant tool is §2.1, the **environment seen from the particle**: the chain τ_{X_n}ω on Ω with kernel Σ_x P_ω(0, x)δ_{τ_xω}. It has the explicit stationary and reversible law Q = (π_ω(0)/Eπ_ω(0))P, equivalent to P (Lemma 2.1). Under the "usual conditions" it is ergodic (Prop. 2.3). The survey states that, without reversibility, the absolute continuity of the stationary law is the key obstacle and an explicit Q is unusual. It reports no spectral information on the environment generator (Problem 2.18).

## Key points
- [V] Model (§1.1): conductances ω_xy ≥ 0 with π_ω(x) = Σ_y ω_xy ∈ (0, ∞) (1.1), symmetry ω_xy = ω_yx (1.2), kernel P_ω(x, y) = ω_xy/π_ω(x) (1.4). Uniformly elliptic means α < ω_xy < 1/α on edges, for some α ∈ (0, 1) (1.3); the bound is [P], since the display is garbled.
- [V] Lemma 1.1: π_ω is stationary and reversible, by π_ω(x)P_ω(x, y) = ω_xy = ω_yx = π_ω(y)P_ω(y, x) (§1.1).
- [V] P is a translation-invariant law on environments (1.7), ergodic when shift-invariant events are trivial (§1.1).
- [V] Lemma 2.1 (environment seen from the particle). If P is translation invariant, τ_{X_n}ω is a Markov chain on Ω with kernel P(ω, dω′) = Σ_x P_ω(0, x)δ_{τ_xω}(dω′). If Z := Eπ_ω(0) < ∞, then Q(dω) = (π_ω(0)/Z)P(dω) is stationary and reversible. The proof uses only translation invariance of P and the symmetry (1.2), via (τ_{−x}ω)_{0,x} = ω_{0,−x} (§2.1).
- [V] (2.8): ⟨f, (id − P)g⟩ = −(1/2Z)Σ_x E[ω_{0,x}(f(τ_xω) − f(ω))(g(τ_xω) − g(ω))]. Exercise 2.2: L := P − id is self-adjoint and negative semi-definite (§2.1).
- [P] Sign slip in (2.8) (reader). Since id − P ≥ 0, the correct identity is ⟨f, (id − P)f⟩_Q = +(1/2Z)Σ_x E[ω_{0,x}(f∘τ_x − f)²] = ½E_Q[Σ_x P_ω(0, x)(f∘τ_x − f)²]. The PDF (p. 312) prints the same minus, so this is not an extraction artefact. Exercise 2.2 has the right sign.
- [V] "the stationary measure Q and the a priori law P are mutually absolutely continuous; we in fact even have a very explicit expression for Q". In the general (non-reversible) case, existence of a stationary measure is usually "not too hard", but "a key obstacle is the absolute continuity of P with respect to Q", and an explicit handle on Q is "unusual" (§2.1).
- [V] Proposition 2.3 ("usual conditions", Def. 3.1): (1) P(π_ω(0) > 0) = 1 and Eπ_ω(0) < ∞, so Q exists and Q ~ P; (2) irreducibility, P(sup_n Pⁿ_ω(0, x) > 0) = 1 for each x; (3) P ergodic under translations. Then the environment chain started from Q is ergodic. The proof (after Berger–Biskup [11]; Kozlov [89] gives a functional-analytic one) ends with "µ(A) = E_Q(f) … using … Q ∼ P" (§2.1).
- [P] Theorem 2.4 (vanishing speed): under the usual conditions and E Σ_x ω_{0,x}|x| < ∞, X_n/n → 0 a.s. (§2.2).
- [V] Theorem 2.16 (Kipnis–Varadhan [86]): take a chain reversible w.r.t. Q, started from Q, and g ∈ L²(Q) with E_Q g = 0. Then n^{−1/2}Σ_{k<n} g(ω_k) → N(0, σ_g²) iff sup_{ε>0} E_Q g(1 + ε − P)⁻¹g < ∞, and the supremum equals σ_g² = ∫(1 − λ)⁻¹µ_g(dλ). The result concerns the averaged law only (§2.4).
- [P] Notational slip (reader): Theorem 2.16 writes "g ∈ Ran([id − P]^{−1/2})". The intended condition is g ∈ Ran([id − P]^{1/2}), i.e. g in the domain of [id − P]^{−1/2}, which is what (2.47) says. The PDF (p. 322) prints the same.
- [V] Problem 2.18: the connection between the spectral properties of L_ω and of the environment generator L = P − id is open. "we do not have any substantive information to report on" it (§2.4).
- [V] Non-reversible extensions of Kipnis–Varadhan are of two kinds. Sector conditions (Olla [110], Sethuraman–Varadhan–Yau [121], Horváth–Tóth–Vető [80]) "control the antisymmetric ("non-reversible") part of the generator by the symmetric one". Decay-rate conditions on time correlations are the other (Maxwell–Woodroofe [103], Derriennic–Lin [47], Peligrad–Utev [113], Volný [133]). "it does not seem likely that a single condition will eventually cover all cases of interest" (§2.4).
- [V] Kozlov's non-reversible Weyl decomposition [89] needs, besides strong ellipticity, an invariant Q ≪ P with (dQ/dP)⁻¹ ∈ L¹(P). "the absolute continuity of an invariant measure is usually somewhat challenging", and the L¹ condition is "invariably nearly impossible to check directly in any realistic (non-reversible) situation". Kozlov's paper "is known to contain inconsistencies" (§3.2).
- [V] Status of the quenched invariance principle: strongly elliptic ergodic P (Sidoravicius–Sznitman [124]); i.i.d. with Eω < ∞ and P(ω > 0) > p_c; ergodic d = 1, 2 with E ω, E 1/ω < ∞ (the i.i.d. and d = 1, 2 conditions are [P]). Kipnis–Varadhan methods extend to "some deterministic quasiperiodic structures" (Telcs [128], Penrose tilings) (§4.4).
- [V] Heat kernel (§5). Under a CLT and sup π_ω < ∞, the return probability decays no faster than order n^{−d/2} (Lemma 5.1; exponent [P], garbled). Fontes–Mathieu [59] build near-i.i.d. models whose expected diagonal heat kernel decays "arbitrarily slowly". The conclusion is "a CLT without local CLT" (§5.3–5.4).

## Verified quotes
> "What makes this class special is the fact that the corresponding Markov chains are reversible."

> "Such a model is then called uniformly elliptic if there is α ∈ (0, 1) for which"

> "Lemma 1.1. πω is a stationary and reversible measure for the Markov chain."

> "πω (x)Pω (x, y) = ωxy = ωyx = πω (y)Pω (y, x),"

> "We will henceforth assume that P is a probability measure on (Ω, F ) which is translation invariant in the sense that"

> "Lemma 2.1. Suppose P is translation invariant. Then (τXn ω) is a sample from a Markov chain on the space of conductances Ω with the transition kernel"

> "Moreover, whenever Z := Eπω (0) < ∞, this chain has the stationary and reversible measure πω (0) P(dω)."

> "A key property of the environment is its symmetry (1.2) whereby we get (τ−x ω)0,x = ω−x,0 = ω0,−x ."

> "It is not hard to check that, for any bounded f, g, ... E ω0,x f (τx ω) − f (ω) g(τx ω) − g(ω) . f, (id − P)g = −"

> "Show that, whenever Z := Eπω (0) < ∞, the operator L := P − id with domain"

> "is self-adjoint and negative semi-definite."

> "Notice that the stationary measure Q and the a priori law P are mutually absolutely continuous; we in fact even have a very explicit expression for Q. In the studies of general (non-reversible) random walks in random environments it is (usually) not too hard to infer the existence of a stationary measure but a key obstacle is the absolute continuity of P with respect to Q — which we often need to conclude that events that occur Q-a.s. also occur P-a.s. But even in such cases it is unusual to have any sort of explicit handle of Q."

> "(1) P(πω (0) > 0) = 1 and Eπω (0) < ∞ — i.e., Q exists and is equivalent to P."

> "(2) P is irreducible in the sense that, for every x ∈ Zd ,"

> "(3) P is ergodic with respect to the translations of Zd — i.e., P(A) ∈ {0, 1} for any event A such that τx (A) = A for all x. Then the Markov chain (τXn ω) with initial law Q is ergodic."

> "Kozlov [89] proves this by way of a functional theoretical argument; we will follow a probabilistic argument from Berger and Biskup [11]."

> "where we used that the ω0 -marginal of µ is Q and that Q ∼ P."

> "These are exactly the conditions that guarantee the existence and ergodicity of the Markov chain on the space of environments."

> "The advantage of working on L2 (Q) is that, unlike πω , the measure Q is finite."

> "Theorem 2.16. Suppose that a Markov chain on state space Ω with transition kernel P is reversible with respect to Q."

> "if and only if g ∈ Ran([id − P]−1/2 ) or, equivalently,"

> "sup EQ g(ω)(1 + ǫ − P)−1 g(ω) < ∞."

> "Moreover, the supremum equals σg2"

> "Note that the claim concerns the averaged law; no statement about a typical starting point ω0 is made."

> "Notice that the spectrum of P, and thus the support of µg , is contained in [−1, 1]."

> "What is quite puzzling is that we do not have any substantive information to report on:"

> "Problem 2.18. Describe the connection between the spectral properties of the generator Lω of the random walk among conductances ω — many of which, as is well known, are same for a.e. ω — and the generator L := P − id of the Markov chain on environments."

> "The role of these conditions is to control the antisymmetric (“non-reversible”) part of the generator by the symmetric one."

> "However, unlike the reversible situations, it does not seem likely that a single condition will eventually cover all cases of interest."

> "(1) There is an measure Q which is invariant for the Markov chain on environments and absolutely continuous with respect to P."

> "(2) The reciprocal value of the Radon-Nikodym derivative dQ dP is in L (P)."

> "While the absolute continuity of an invariant measure is usually somewhat challenging, it is the second condition that is invariably nearly impossible to check directly in any realistic (non-reversible) situation."

> "We note that although Kozlov’s paper is known to contain inconsistencies"

> "Strongly elliptic, ergodic P: proved by Sidoravicus and Sznitman [124]."

> "The methods of Kipnis and Varadhan can be applied even to some deterministic quasiperiodic structures; see, e.g., Telcs [128] who recently established an annealed invariance principle for the simple random walk on Penrose tilings."

> "in which they design a family of models — not with i.i.d. conductances but close enough — in which the expected diagonal heat kernels, EP2n ω (0, 0), decay arbitrarily slowly with n."

> "we have a CLT without local CLT."

## Methods and evidence
- Data / setting: countable vertex sets, mostly ℤ^d with nearest-neighbour or finite-range conductances. The environment is a translation-invariant (usually ergodic) random field on a product space Ω. The environment chain lives on Ω with the ℤ^d shift action.
- Baselines: classical RWRE theory (Kozlov, Papanicolaou–Varadhan, Kipnis–Varadhan), percolation, homogenization, isoperimetric heat-kernel bounds (Morris–Peres, Nash, Davies).
- Evaluation: proofs (lecture-note style), exercises, and open problems flagged as such.
- Artifacts: none.

## Limitations and caveats
- **Reversible class only.** The explicit Q exists because of detailed balance. Non-reversible environments are discussed only to say that they are hard (§2.1, §3.2).
- **Γ = ℤ^d** (an abelian, amenable shift group). EGF's Γ = ⟨Φᵢ⟩ is often non-amenable (SL₂(ℤ) on 𝕋², dense rotations of S²). The algebra of Lemma 2.1 and Prop. 2.3 does not use commutativity or amenability, only invariance and symmetry (reader). The scaling-limit results do not transfer.
- **No spectral-gap statement for the environment chain.** The survey offers Kipnis–Varadhan as a gap-free substitute and says the spectral side is open (Problem 2.18).
- Two notational slips, both present in the PDF: the sign of (2.8), and "Ran([id − P]^{−1/2})" for Ran([id − P]^{1/2}) in Thm 2.16. Neither affects the conclusions.
- The abstract ("Recent progress … is reviewed and commented") matches the content. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(v) Q5 invariant measures.**
  - *What the paper proves.* For symmetric conductances the environment chain has the explicit reversible invariant law Q = (π_ω(0)/Eπ_ω(0))P, equivalent to P whenever π_ω(0) > 0 a.s. and Eπ_ω(0) < ∞ `[V]` (Lemma 2.1, Prop. 2.3(1)). The hypotheses are translation invariance of P, symmetry (detailed balance) and integrability. No contraction, smoothness or arithmetic condition is used.
  - *EGF translation (reader, `[P]`).* Take a symmetric family (Φ_ī = Φᵢ⁻¹) of λ-preserving maps and conductances cᵢ : X → (0, ∞) with c_ī∘Φᵢ = cᵢ. Set π := Σᵢcᵢ and αᵢ := cᵢ/π. Then λ̂ := (π/∫π dλ)λ is reversible, hence invariant, for P_α. The proof is Lemma 2.1's computation with τ_x replaced by Φᵢ.
  - *Density bounds (reader).* If a ≤ cᵢ ≤ b, then dλ̂/dλ ∈ [a/b, b/a]. Under Biskup's ellipticity α < ω < 1/α this gives (α², α⁻²).
  - *Converse (reader).* If the family is free a.e. and P_α is reversible for λ̂ = ρλ, then cᵢ := ραᵢ is such a conductance. So the detailed-balance subclass is exactly the conductance class.
  - *Condition on α (reader).* α belongs to the subclass iff log αᵢ(x) − log α_ī(Φᵢx) is a coboundary, log ρ∘Φᵢ − log ρ. Equivalently, Kolmogorov's cycle condition holds along every closed word. A generic softmax head fails it, so the subclass is thin.
  - *Uniqueness.* Q is the only invariant law absolutely continuous w.r.t. P once the chain under Q is ergodic (standard; reader). Nothing here gives non-uniqueness or singular examples. For non-reversible environments the survey says only that existence is "usually not too hard" and absolute continuity is the obstacle `[V]`.
- **(vi) Q6 gaps.**
  - *What the paper says.* Nothing on L² gaps, spectral radius or norms of the environment chain. Problem 2.18 says the spectral side is open `[V]`.
  - *Comparison in the conductance subclass (reader, `[P]`).* Dirichlet forms compare directly: E_α(f) = (1/2Z)∫Σᵢcᵢ(f∘Φᵢ − f)² dλ ≥ (a·p/Z)E_w(f) for the uniform w = 1/p. Also var_λ̂ ≤ (p·b/Z)var_λ. Hence one-sided gap(P_α; λ̂) ≥ (a/b)·gap(P_w; λ). That is better than F5's c·m/M = (a/b)² here, because F5 bounds the product ραᵢ factor by factor.
  - *Reversible environment chains.* They are self-adjoint, so the one-sided gap, norm and spectral-radius notions reduce to the two-sided spectrum (cf. [[roberts1997geometric]]). The EGF non-normality problem (C-30) disappears in this subclass, provided λ_min is controlled (e.g. by an identity map in the family).
  - *Perturbation.* Nothing.
- **(vii) Q7 ergodicity / mixing without a gap.**
  - *Positivity and ergodicity.* The "usual conditions" are positivity and integrability of π_ω(0), irreducibility, and ergodicity of the base law. They give ergodicity of the environment chain `[V]` (Prop. 2.3). For EGF, positive αᵢ give irreducibility, and ergodicity of λ under Γ gives (3).
  - *Limit theorems without a gap.* The Kipnis–Varadhan condition sup_ε E_Q g(1 + ε − P)⁻¹g < ∞ yields the CLT for additive functionals `[V]` (Thm 2.16). Sector conditions are the non-reversible route `[V]` (§2.4).
  - *Isometries.* The method survives: the environment moves by shifts, which are isometries of (Ω, P). This is exactly the EGF situation, so no contraction is needed.
  - *Regularity.* Dini, Hölder or BV conditions are not discussed. Measurability and integrability suffice.
  - *Softmax heads.* A smooth softmax head on a compact X is bounded above and below, hence uniformly elliptic. But it satisfies the reversibility (coboundary) condition only exceptionally.
- **(viii) Q8 / Lean.**
  - *Definitions:* a "conductance family" (cᵢ, with c_ī∘Φᵢ = cᵢ) and the derived α = c/Σc.
  - *Provable from Mathlib.*
    - (1) Reversibility: ∫ f·P_α g dλ̂ = ∫ P_α f·g dλ̂ for λ̂ = λ.withDensity(π/Z). This is a change of variables (`MeasurePreserving.integral_comp`, `integral_withDensity_eq_integral_smul`), hence `Kernel.Invariant` for the EGF kernel.
    - (2) F4 first identity in the reversible case.
    - (3) The (a/b) comparison above, by `integral_mono`.
    - (4) Ergodicity transfer, as in lean-egf's existing F3.
  - *Cited Prop (optional):* Kipnis–Varadhan's CLT (Thm 2.16), with hypotheses "P self-adjoint Markov on L²(Q), Q stationary, g ∈ L²₀(Q)" and conclusion "CLT ⇔ sup_ε ⟨g, (1 + ε − P)⁻¹g⟩ < ∞, with variance the sup". It is not needed for C-30.
  - *F status:*
    - F1 silent.
    - F2 consistent, reader: in the conductance class λ is invariant iff π is a.e. constant.
    - **F3 confirmed** `[V]` in the reversible environment setting. Prop. 2.3 derives ergodicity of the chain under Q from ergodicity of P, irreducibility and Q ~ P, and its proof uses "Q ∼ P" explicitly.
    - **F4 first identity confirmed** `[V]`, for the reversible case and up to the sign slip in (2.8).
    - F5 silent, but the reader's sharper (a/b) constant in this subclass is noted above.
    - **F6 supported** `[V]`: absolute continuity of the stationary law is the key obstacle, explicit handles are unusual, and Kozlov's (dQ/dP)⁻¹ ∈ L¹ is "invariably nearly impossible to check" without reversibility. The survey does not address the other half of F6 (a lower bound on α buys ergodicity).

## Contradictions and tensions
- [[conze2013ergodicity]]: CG's open Question 3 (weights µ(x, a) depending on x) is answered here for the **reversible** subclass only, with an explicit λ̂. The general question stays open, consistent with the SYNTHESIS gap 5. This survey confirms the round-4 dictionary "P_α = environment chain" for Γ = ℤ^d shifts. With constant weights, the environment chain is CG's random walk of a group action.
- [[chatterjee2025spectral]], [[kontoyiannis2011geometric]], [[wang2013criteria]]: no conflict. The survey uses no gap notion. Its Kipnis–Varadhan variance ∫(1 − λ)⁻¹µ_g(dλ) is the gap-free analogue of the Poisson-equation bound that the chatterjee note derives from a positive singular-value gap.
- [[roberts1997geometric]]: consistent. The environment chain is Q-reversible, so RR97's Theorem 2 (L² gap ⇔ L²-geometric ergodicity for reversible chains) applies to it in principle. The survey never claims a gap; on amenable ℤ^d one is not expected (reader, not in the text).
- [[dyer2006markov]] (round 4): agrees. Biskup's (2.8) is the DSC Dirichlet form for the environment chain. The length-1 DSC comparison gives the sharper (a/b) constant noted above.
- [[choi2017metropolis]] (round 4): for symmetric EGF families, Choi's Metropolis kernel M₁ of a non-reversible P_α is a random conductance chain in this survey's sense, with conductance min of the forward and backward fluxes.

## Open questions
- Given EGF's non-amenable Γ (SL₂(ℤ), dense SO(3) subgroups), does the reversible conductance chain inherit a gap from the constant-weight walk? By the (a/b) comparison it does whenever P_w has one: the gap degrades at most by a/b. Is there a non-perturbative example, with unbounded or degenerate conductances, where it fails?
- Problem 2.18 (the spectral link between L_ω and the environment generator) is open. Have later works (Mourrat, Gloria–Otto) given polynomial L² decay rates of the environment chain that could serve as gap-free convergence for EGF translation families?
- Can sector conditions (Olla; Sethuraman–Varadhan–Yau) be checked for EGF's non-symmetric P_α, controlling the antisymmetric part by the symmetric one?

## Leads for next round
- term: environment seen from the particle; usual conditions; random conductance model; Kipnis–Varadhan; sector condition / graded sector condition; corrector; harmonic embedding; Weyl decomposition of vector fields; quenched vs annealed invariance principle; Kolmogorov cycle criterion; cohomological equation for reversibility.
- cited: [89] Kozlov, "The averaging method and walks in inhomogeneous environments", Uspekhi Mat. Nauk 40(2) (1985) 61–120 — the non-reversible invariant-measure conditions (KB candidate kozlov1985averaging); [86] Kipnis & Varadhan, Commun. Math. Phys. 104 (1986) 1–19; [11] Berger & Biskup, PTRF 137 (2007) 83–120 (ergodicity proof); [112] Papanicolaou & Varadhan 1982 (diffusions with random coefficients); [110] Olla 2001 (sector conditions, Panoramas et Synthèses 12); [121] Sethuraman, Varadhan & Yau, CPAM 53 (2000) 972–1006; [80] Horváth, Tóth & Vető, PTRF (graded sector condition); [106] Mourrat 2011, arXiv:1105.4485 (quantitative CLT for the RCM); [66] Gloria & Mourrat 2011, arXiv:1103.4591 (quantitative Kipnis–Varadhan); [67] Gloria & Otto, Ann. Probab. 39 (2011) 779–856 (variance estimates); [128] Telcs, J. Stat. Phys. 141 (2010) (Kipnis–Varadhan on quasiperiodic Penrose tilings — deterministic environments as in EGF); [103] Maxwell & Woodroofe, Ann. Probab. 28 (2000); [47] Derriennic & Lin, PTRF 125 (2003); [59] Fontes & Mathieu (arbitrarily slow heat-kernel decay); [91] Künnemann 1983.
- author: M. Biskup; S. M. Kozlov; S. R. S. Varadhan; J.-C. Mourrat; S. Olla; B. Tóth; A. Telcs.
