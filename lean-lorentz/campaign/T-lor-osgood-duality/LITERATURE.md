# Osgood in time, H^1 uniqueness for ∂_i(G^{ij}∂_j w) = 0: is it known?

Search of 2027-01-01. "Read" = I opened the text and the quote is from it. "Secondary" = only a review, an abstract or a citing paper was seen.

## Verdict

1. **The statement (ω Osgood in t; continuous or bounded measurable in x; H^1 weak solutions; local uniqueness across space-like hypersurfaces): NOT FOUND.** It was called an open problem in 2004 (Del Santo–Prizzi, Remark 3). I found no later paper that proves it, refutes it or says it is settled. This is not proof of novelty: see "Not read".
2. **It does not follow at once from a theorem found.** The nearest ones:
   - Colombini–Métivier, Thm 1.4: local uniqueness, every space-like surface, lower order terms. It needs log-Lipschitz in ALL variables. It is weaker in modulus and in x, stronger in the class of solutions (H^s, s > 1-α, below H^1).
   - De Simon–Torelli, Thm 3.3: abstract, A(t) of (negatively) bounded variation. BV and Osgood are not comparable.
   - Colombini–De Giorgi–Spagnolo, Thm 6: coefficients depending on t ONLY. **There uniqueness is known with a_ij merely integrable in t: no modulus is needed.**
3. **Abstract version (V ⊂ H ⊂ V', u'' + A(t)u = 0, A symmetric, coercive, modulus ω Osgood): NOT FOUND.** Known: A Lipschitz (Lions; Dautray–Lions), A of bounded variation (De Simon–Torelli; Arosio, secondary).
4. **Failure below Osgood.**
   - PDE with lower order terms: known according to Del Santo–Prizzi, who cite Colombini–Del Santo 2002.
   - Abstract u'' + A(t)u = 0 with A(t) SYMMETRIC: no counterexample found.
   - If A(t) = c(t)A, or A(t) is a commuting family, uniqueness always holds (diagonalise), so a counterexample must be non-commuting.

Suggested wording: "To our knowledge the sufficiency of Osgood's condition, called an open problem in [Del Santo–Prizzi 2004, Remark 3], has not been settled in print; the log-Lipschitz case is [Colombini–Métivier 2008, Thm 1.4]". Before claiming novelty, ask Del Santo, Colombini or Métivier.

## Sources read

### Del Santo–Prizzi, arXiv math/0402138 (JMPA 2004, doi 10.1016/j.matpur.2004.09.004) — PARABOLIC
https://arxiv.org/abs/math/0402138
- Thm 1: ∂_t + ∂_j(a_jk ∂_k) + lower order; a_jk ∈ C^μ([0,T], C_b^2(R^n)), μ Osgood; backward uniqueness in H^1(0,T;L²) ∩ L²(0,T;H²). By a Carleman estimate, not duality.
- Thm 3: for every μ with ∫1/μ < ∞ a counterexample, l = l(t) ∈ C^μ, lower order terms C_b^∞.
- Remark 3: "An example of non–uniqueness for hyperbolic operators having the coefficients of the principal part in C^µ with µ satisfying the condition (2.2) is given in [6] (see also [7]). It is an open problem, whether (2.1) is sufficient to have the uniqueness in the Cauchy problem for second order hyperbolic operators."
  ((2.1) = Osgood, (2.2) = its failure; [6] = Colombini–Del Santo 2002, [7] = Colombini–Jannelli–Spagnolo 1987.)
- The remark does not fix the x-regularity or the class of solutions.

### Del Santo–Prizzi, arXiv 2009.05659 = s10231-021-01108-3 (Ann. Mat. Pura Appl. 201 (2022), 93–110) — PARABOLIC
https://arxiv.org/abs/2009.05659
- This answers "which equation": the backward parabolic one. "Suitable counterexamples show that Osgood condition is sharp for backward uniqueness in parabolic equations".
- Main theorem: Osgood for t > 0 with constant t^{-β}, 0 < β < 1, Hölder on [0,T], Lipschitz in x. The text contains nothing on hyperbolic uniqueness (the word occurs only in the bibliography).

### Colombini–Métivier, arXiv math/0611426 (Ann. Sci. ENS 2008, doi 10.24033/asens.2066)
https://arxiv.org/abs/math/0611426
- Divergence form ∂_j(a_jk ∂_k u) + b_j∂_j u + ∂_j(c_j u) + du. a_jk ∈ LL in all variables (t,x); b, c ∈ C^α, α ∈ ]1/2,1[; d ∈ L^∞.
- Thm 1.4: "If s > 1 − α and u ∈ H^s(Ω ∩ {ϕ > 0}) satisfies Lu = 0, u|Σ = 0, (X_Σ u)|Σ = 0, then u = 0 on a neighborhood of y in Ω ∩ {ϕ ≥ 0}."
- Remark 1.6: vanishing on {φ < 0} propagates across any space-like hypersurface, hence finite speed.
- Method: paradifferential energy estimates with loss of derivatives. "Osgood" does not occur.
- On Colombini–Lerner: "the local uniqueness of the Cauchy problem and the finite speed of propagation for local solutions are not proved in [5]".

### Colombini–Lerner, seminar version, Sém. EDP 1993–94, exp. XVIII
https://www.numdam.org/item/SEDP_1993-1994____A19_0/ (Duke 77 (1995) 657–698 is the full paper, not read)
- Energy estimates, Thm 2.1, LL in (t,x); then LL in t and C^∞ in x. No Osgood.
- "to get a local well-posedness result would require a local uniqueness theorem which is not a straightforward consequence the previous energy estimates."
- "Some more counterexamples are given in [5] about non uniqueness for the Cauchy problems for strictly hyperbolic equations with C^{1-0} coefficients" (OCR of the exponent uncertain; [5] = Colombini–Jannelli–Spagnolo).
- LL is the threshold for EXISTENCE of distribution solutions. Uniqueness has another threshold.

### Colombini–De Giorgi–Spagnolo, Ann. SNS Pisa (4) 6 (1979) 511–559
https://www.numdam.org/item/ASNSP_1979_4_6_3_511_0/
- Thm 6 ("domaine de dépendence et unicité"): a_ij = a_ij(t), "fonctions réelles et intégrables sur [0, T]", coercive; finite speed and uniqueness for u ∈ H^{2,1}([0,T], analytic functionals), and, part (b), for u in Gevrey ultradistributions D'_s, s > 1, "sans autres hypothèses sur les coefficients".
- It contains local H^1 solutions when a is bounded. So for the pure operator ∂_t² − a_ij(t)∂_i∂_j uniqueness never fails: the counterexamples below Osgood need lower order terms or x-dependence.
- Introduction: coefficients measurable and bounded in x, Lipschitz in t: existence and uniqueness attributed to Lions, Lions–Magenes, Hurd–Sattinger; BV in t with values in L^∞(R^n): De Simon–Torelli.

### De Simon–Torelli, Ann. SNS Pisa (4) 1 (1974) 131–154 — ABSTRACT
https://www.numdam.org/item/ASNSP_1974_4_1_1-2_131_0/
- V ⊂ H ⊂ V', A(t) symmetric, u ∈ L²(0,T;V), u' ∈ L²(0,T;H) (the class of the draft proof).
- Thm 3.3: "If t → A(t) is of N.B.V. on [0, T], then the problem 0.1 has at most one solution." (N.B.V. = negatively bounded variation.)
- Applies to a_ij(t,x) rough in x. No modulus of continuity. I saw no counterexample to uniqueness in the parts read (introduction, §3).

### Dier–Ouhabaz, arXiv 1311.1902 (2013) — ABSTRACT, state of the art of the forms literature
https://arxiv.org/abs/1311.1902
- Thm 5.1: a symmetric and Lipschitz in t; unique u ∈ L²(0,T;V) ∩ H^1(0,T;H) ∩ H²(0,T;V'). "This result is not new and was already proved by Lions [Lio61, p. 150] for the case u0 = 0 and later in [DL88, p. 666]".
- Remark 5.4, on a damping term B(t)u': "The uniqueness of u is however not clear except if the map t → B(t) is Lipschitz." This is about B, not A. Nothing between Lipschitz and BV is discussed for A.

### Colombini–Spagnolo, Ann. Sci. ENS 22 (1989) 109–125
https://www.numdam.org/item/ASENS_1989_4_22_1_109_0/
- Thm 2 in abstract form: "there exists a Hilbert triplet (V, H, V'), a family of symmetric and coercive operators A(t): V → V', Hölder continuous in t, and an element f_0 ∈ V, in such a way that the "hyperbolic" equation u'' + A(t)u = f_0 has no local solution at t = 0." There A(t) = −a(t)∂_x² on periodic functions.
- This is abstract NON-EXISTENCE. Uniqueness holds in that same example (Fourier modes).

### Ghisi–Gobbino, arXiv 2109.00496 (Math. Ann. 386 (2023)) — ABSTRACT, scalar speed
https://arxiv.org/abs/2109.00496
- u'' + c(t)Au = 0: "admits a unique solution for large classes of initial data, even if the coefficient c(t) is just in L^1((0, T0)), without sign conditions." Only the loss of derivatives depends on ω.

### arXiv 2608.24286, "Fifty Years of Wave Equations with Time-Dependent Propagation Speeds"
https://arxiv.org/abs/2608.24286
- "Osgood" occurs nowhere in the text. Uniqueness is not a topic: the speed depends on t only, and the solution "exists and is unique in a suitable large space of ultradistributions". It cites neither Del Santo–Prizzi, nor Colombini–Del Santo 2002, nor the 1987 Annals paper. Its theme is loss of derivatives (log-Lipschitz, Tarama, Zygmund).

### Colombini–Del Santo–Fanelli–Métivier, arXiv 1305.1095 (CPDE 2013)
https://arxiv.org/abs/1305.1095
- Energy estimate with loss; log-Zygmund in t, log-Lipschitz in x. No Osgood. It contains a useful history of the field.

## Secondary (full text not accessible)

- **Colombini–Del Santo, J. Math. Kyoto Univ. 42 (2002) 517–530**, doi 10.1215/kjm/1250283848. The counterexample below Osgood. From the abstract data: u ∈ C², supp u ⊂ {t ≥ 0}, Pu = 0, P strictly hyperbolic with "bounded complex valued coefficients" in the lower order part. zbMATH (https://zbmath.org/1998379): "better pointing out the connection between the regularity of the coefficients in the principal part of the operator and the uniqueness". That it covers every non-Osgood μ is Del Santo–Prizzi's reading; I could not check it.
- **Colombini–Jannelli–Spagnolo, Ann. of Math. 126 (1987) 495–524**, doi 10.2307/1971359. Review (https://portal.mardi4nfdi.de/wiki/Item:Q1105773): u_tt = a(t)u_xx + b(t,x)u, b complex valued, b = 0 for t ≤ 0, no uniqueness at any point of {t = 0}, for C^∞ solutions. zbMATH 1998379 says the principal coefficients are Hölder.
- **Hurd–Sattinger, Trans. AMS 132 (1968)**, doi 10.1090/S0002-9947-1968-0222457-8. The AMS site refuses automated access. Through Colombini–De Giorgi–Spagnolo: measurable bounded in x, Lipschitz in t. Through Haller–Hörmann (https://arxiv.org/abs/0712.1669, Remark 2.5): uniqueness for first order systems in one space variable under a one-sided Lipschitz type condition. Nothing seen suggests Osgood.
- **Arosio, ARMA 86 (1984) 147–180**, doi 10.1007/BF00275732. zbMATH: abstract, A(·) of bounded variation; existence, uniqueness, regularity.
- **Cicognani–Colombini, JDE 221 (2006) 143–157**, doi 10.1016/j.jde.2005.06.019. Abstract: Lipschitz → no loss, intermediate → arbitrarily small loss, log-Lipschitz → finite loss. Not about uniqueness.
- **Cicognani–Colombini, JMAA (2007)**, doi 10.1016/j.jmaa.2006.12.019. Abstract: well-posedness in non-quasianalytic classes of ultradifferentiable functions AND functionals under an integral condition on the modulus in t, of Dini type (∫ω(1/t)dt, modulus tω(1/t)); every Hölder modulus satisfies it although Osgood fails; sharp. So for coefficients very regular in x (the exact x-hypothesis was not seen), uniqueness is expected beyond Osgood. Osgood is the natural threshold only when x-regularity is low or C^∞ non-quasianalytic.
- **Nishitani 1983; Jannelli**, Hölder in t and Gevrey in x: Gevrey well-posedness (quoted in Colombini–Lerner and arXiv 1611.09548).
- **Hu–Yin, CPAA 2019**, doi 10.3934/cpaa.2019088. Abstract: divergence form, log-Lipschitz in all variables, H^{1-θ} data. Not Osgood.
- **Tarama, PRIMS 33 (1997) 167–188**: the ELLIPTIC analogue with Osgood in all variables (quoted by Del Santo–Prizzi).
- **Pivetta 2010**, thermoelastic waves: log-Lipschitz (zbMATH summary). Not Osgood.
- **Kubo–Reissig, Hirosawa–Reissig, Kinoshita–Reissig, Colombini–Del Santo–Reissig 2003**: coefficients singular at one time and loss of derivatives; titles and reviews only, none on Osgood uniqueness.

## Papers citing math/0402138

OpenAlex lists 21 citing items for the journal version; I read the titles of all 21. All concern parabolic, elliptic, Kolmogorov or stochastic parabolic equations; none is hyperbolic. OpenAlex titles of the works citing Colombini–Lerner, Colombini–Métivier, De Simon–Torelli and Colombini–Jannelli–Spagnolo were also filtered for uniqueness, Osgood, modulus, Hilbert, abstract: nothing. Colombini–Del Santo 2002 has 4 citing works there: the 2004 parabolic paper, "Strictly hyperbolic operators and approximate energies" (2003), Del Santo–Jäh 2013, and "Remarks on non-homogeneous Cauchy problems with time-dependent generators" (2025, doi 10.1007/s43036-025-00435-z; see below).

## Remarks on the draft proof (not an audit)

- Mollifying in TIME at a time-dependent width δ(s), δ' = Kω(δ), was not found in any hyperbolic source read. The hyperbolic papers tie the width to the frequency (ε = 1/|ξ|, or 2^{-ν}). The closest relative is the Carleman weight built from ∫1/μ in Tarama and Del Santo–Prizzi.
- For coefficients only measurable in x, mollification in x gives no sup-norm error. It is also unnecessary: G̃ is Lipschitz in t, so Lions' theorem gives the weak dual solution and its energy estimate.
- For terms b(t,x)∂_x w the dual operator contains ∂_x(b ψ), so some x-regularity of b is needed. Terms c(t,x)w with c bounded are harmless. Compare Dier–Ouhabaz, Remark 5.3: a V×H bounded perturbation must also be H×V bounded for uniqueness.
- "Osgood is sharp" must be quoted with the lower order terms, and only through Colombini–Del Santo 2002 (to be read). For the symmetric abstract equation without lower order terms, sharpness is open as far as found.
- The library's Lorentz.RoughWaves example has cross terms and needs ∫ds/ω² < ∞. It is not of the form u'' + A(t)u = 0, so it does not settle abstract sharpness.

## Not read, to be checked before a claim of novelty

**First: Marín-Rubio–Seminario-Huertas, "Remarks on non-homogeneous Cauchy problems with time-dependent generators" (2025), doi 10.1007/s43036-025-00435-z** — abstract, time-dependent generators, "uniqueness arguments" for weak solutions (abstract only seen), and it cites Colombini–Del Santo 2002; the text was not accessible. Nothing in its abstract mentions Osgood.

Then: Colombini–Del Santo 2002; Colombini–Jannelli–Spagnolo 1987; Hurd–Sattinger 1968; Colombini–Lerner (Duke version); Colombini–Del Santo, "Strictly hyperbolic operators and approximate energies" (ISAAC 2001); Del Santo–Jäh 2013 (doi 10.1007/978-3-319-00125-8_2; may comment on the hyperbolic case); Colombini–Spagnolo 1989, "A non-uniqueness result for the operators with principal part ∂_t² + a(t)∂_x²" (doi 10.1007/978-1-4684-9196-8_14). MathSciNet and Google Scholar were not available.

## Queries

Web search:
- uniqueness weak solutions second order hyperbolic equation coefficients Osgood modulus of continuity in time divergence form
- "Osgood" coefficients hyperbolic Cauchy problem uniqueness "loss of derivatives" Del Santo Prizzi "non-Lipschitz" Colombini Lerner backward uniqueness
- abstract second order evolution equation u''+A(t)u=0 Hilbert space uniqueness weak solutions A(t) Osgood modulus of continuity
- Colombini Jannelli Spagnolo "Nonuniqueness in hyperbolic Cauchy problems" ... (two variants)
- De Simon Torelli "Linear second order differential equations with discontinuous coefficients in Hilbert spaces" ...
- Colombini Del Santo "An example of non-uniqueness for a hyperbolic equation ..." (two variants)
- "Osgood" uniqueness Cauchy problem second order hyperbolic operators time-dependent coefficients ... Colombini Del Santo Fanelli Métivier Jäh
- Osgood condition metric regularity wave equation uniqueness of weak solutions ... Lorentzian metrics "Osgood"
- Cicognani Colombini "Modulus of continuity of the coefficients and loss of derivatives ..."
- Arosio "Linear second order differential equations in Hilbert spaces" ... nonuniqueness counterexample Hölder
- hyperbolic operator coefficients "Osgood" in time ... duality mollified coefficients time-dependent regularization parameter
- Colombini Lerner "Hyperbolic operators with non-Lipschitz coefficients" ... Osgood
- Pivetta "Backward uniqueness for the system of thermo-elastic waves ..." Osgood
- non-autonomous second order Cauchy problem governed by forms ... uniqueness ... counterexample Hölder in time; and a variant on Dier Ouhabaz Lions
- first order symmetric hyperbolic systems coefficients "Osgood" in time uniqueness
- Del Santo Jäh "Non-uniqueness and uniqueness in the Cauchy problem ..." Osgood hyperbolic operators open
- Hurd Sattinger "hyperbolic equations with discontinuous coefficients" uniqueness theorem
- Osgood continuous in time coefficients wave equation uniqueness of energy solutions 2024 2025 2026 arXiv
- "condition d'Osgood" unicité problème de Cauchy opérateurs du second ordre non lipschitziens en temps
- "wave equation" operator-valued coefficient A(t) self-adjoint non-uniqueness weak solutions ...

arXiv API: osgood AND hyperbolic; osgood AND "wave equation"; "modulus of continuity" AND "strictly hyperbolic"; "non-Lipschitz" AND hyperbolic AND coefficients; author Del Santo in math.AP; osgood AND uniqueness AND coefficients; abs: osgood AND backward AND uniqueness; "log-Lipschitz" AND hyperbolic; "wave equation" AND "non-Lipschitz"; "wave equation" AND uniqueness AND "modulus of continuity"; "hyperbolic operators" AND Zygmund; "second order hyperbolic" AND uniqueness AND "weak solutions".

zbMATH: "Osgood hyperbolic uniqueness" (8 hits, none relevant except Del Santo–Jäh); uniqueness "Cauchy problem" hyperbolic "non-Lipschitz" (17 hits). OpenAlex: citing lists above; title and abstract search "osgood hyperbolic coefficients", "osgood wave equation uniqueness" (nothing relevant).
