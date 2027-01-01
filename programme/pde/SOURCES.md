# Sources

« Opened » (2026-12-31) means: the PDF was downloaded and the quoted passage was read in it. It does not mean that the whole paper was read. The quotes are verbatim, up to line breaks and formulas.

## 1. Opened

**[LRR]** J. Le Rousseau, J. B. Rauch, *Timelike curves: homotopies and domain of determinacy*, arXiv:2602.03715v2 (10 Nov 2026). https://arxiv.org/pdf/2602.03715
- Theorem 1.12: « If O is an open subset of a Lorentzian manifold L, then h^∞ O = d^∞ O. » Theorem 1.13: under uniqueness at the non-characteristic non-spacelike hypersurfaces, h^∞ O ⊂ Z_O.
- Theorem 1.14 (Robbiano-Tataru): « ... the coefficients of P are real analytic in t, then on Ω there is uniqueness in the Cauchy problem at all noncharacteristic nonspacelike C¹ hypersurfaces. »
- p. 6: « uniqueness in the Cauchy problem at noncharacteristic nonspacelike hypersurfaces can fail for smooth complex lower-order terms. The case of smooth real coefficients is a challenging open problem. »
- p. 3: « Carleman estimates suffice to prove local uniqueness for the Cauchy problem for second-order scalar elliptic operators and arbitrary C¹-hypersurfaces ». Example 1.17 (Minkowski space, a segment of the time axis).
- p. 5, Definition 1.9: the ends of the curves of a homotopy move in O; they are not fixed.
- The version 2 of this paper does not mention [LQZ], which gives a negative answer to its open problem.
- The nearest paper to our subject.

**[LQZ]** Z. Liao, Q. Lü, X. Zhang (v3: and Y. Zheng), *Observability of wave equations with time- and space-dependent potentials*, arXiv:2610.25327. https://arxiv.org/abs/2610.25327 . Three versions: v1 (18 Oct 2026), v2 (27 Oct 2026), v3 (17 Dec 2026). **A preprint; its proof has not been checked by us.**
- v1, p. 5, Theorem 2.2 (Failure of local unique continuation), = v2, Theorem 2.3: « For every Z > 0 there exist Y∗ > 0 and a pair of real-valued functions f, V ∈ C^∞(R × (−Z, Z) × (−Y∗, Y∗)) such that □f + V f = 0, (f, V) = 0 (y ≤ 0), f(0, 0, y) > 0 (y > 0). » v3 does not contain this theorem.
- v3, p. 10, Proposition 4.1: « Let R > 0, ϵ0 > 0 and s > 1. There are real functions u, W ∈ G^s(R × R²) with uniform joint derivative estimates, both 2π-periodic in time, such that (∂_t² − ∆2)u + W u = 0 on R × R², (u, W) = (0, 0) on R × B_R(0), (u, W) = (1, 0) on R × (R² \ K), where K is a compact subset of B_{R+ϵ0}(0). »
- v3, p. 5, Theorem 2.1: counterexamples to observability for every d ≥ 2 and s > 1.

**[AB]** L. Ambrosio, P. Bernard, *Uniqueness of signed measures solving the continuity equation for Osgood vector fields*, arXiv:0807.1592. https://arxiv.org/pdf/0807.1592
- Theorem 1: « If the vectorfield V satisfies (O) and (B), then there is uniqueness for (PDE) in the class of bounded signed measures. » It asks |μ_t|(R^d) ∈ L^∞(0,T); the text after it: « The same proof would give uniqueness in the larger class of measures µt satisfying |µt|(R^d) ∈ L¹(0, T) if conditions (O) and (B) are given in a stronger form with C ∈ L^∞(0, T) ».

**[CJMO]** A. Clop, H. Jylhä, J. Mateu, J. Orobitg, *Well-posedness for the continuity equation for vector fields with suitable modulus of continuity*, arXiv:1701.04603 (opened 2027-01-01). https://arxiv.org/pdf/1701.04603
- Theorem 3: b with a growth bounded by G, ∫^∞ ds/G = ∞, and locally in x a modulus ω with ∫_0 ds/ω = ∞: « for any ρ0 ∈ M(R^n) there exists a unique solution [...] ρ ∈ L¹(0, T; M(R^n)) ». Signed measures, every dimension.
- Section 4: the proof, after Seis, by the optimal transport of the positive part to the negative part for the cost c_δ(r) = ∫_0^r ds/(ω(s) + δ). Near the proof of R13 (1); a scale which depends on the time is not in the parts read.

**[LLT]** K. L. Liss, K. Luan, C. Tan, *Sharpness of the Osgood threshold for anomalous dissipation and non-uniqueness in passive scalar transport*, arXiv:2611.24784. https://arxiv.org/pdf/2611.24784
- Theorem 2: « Let ω be a concave and non-Osgood modulus of continuity. There exists a divergencefree vector field u ∈ L^∞([0, 1]; C^ω(T²)) and f0 ∈ C^∞(T²) such that (5) admits at least two distinct distributional solutions in L^∞([0, 1]×T²) with initial condition f0. »

**[CCS]** M. Colombo, G. Crippa, M. Sorella, *Anomalous dissipation and lack of selection in the Obukhov-Corrsin theory of scalar turbulence*, arXiv:2207.06833. https://arxiv.org/pdf/2207.06833
- Theorem A: velocity in L^p([0,1]; C^α), scalar bounded in L^{p°}([0,1]; C^β) uniformly in the diffusivity, with 1/p + 2/p° = 1 and α + 2β < 1, p ∈ [2,∞], p° ∈ [2,4]. (Their α is our b, their β is our a.)

**[LL]** C. Laurent, M. Léautaud, *Lectures on unique continuation for waves*, arXiv:2307.02155. https://arxiv.org/pdf/2307.02155
- Theorem 1.6 (Holmgren-John): « Assume that S is non characteristic for P at x0. Then, there exists a neighborhood V of x0 so that every u ∈ D'(Ω) satisfying Pu = 0 on Ω and u = 0 in the set S⁺ vanishes identically in V. »
- Theorem 2.24 (Alinhac-Baouendi), d ≥ 2: « there exist q, u ∈ C^∞(U; C) such that Pu + qu = 0 in U, and supp(u) = {x1 ≥ 0} ∩ U. » It cites [AB79, Théorème 2], [AB95, Theorem]; these two were not opened.

**[LLe]** C. Laurent, C. Loyola, *Global propagation of analyticity and unique continuation for semilinear waves*, arXiv:2407.02866. https://arxiv.org/pdf/2407.02866
- p. 5: « He proved that a nonlinear version of the Holmgren theorem fails in general. The operators for which it applies are not wave operators, but a nonlinear Holmgren theorem, even for a more specific class of operators has, up to our knowledge, never been obtained so far, except for scalar operators of order 1. »
- Same page: Gevrey counterexamples G^s, s > 1, for the potential of the wave equation.

**[Kal]** T. Kalmes, *An approximation theorem of Runge type for kernels of certain non-elliptic partial differential operators*, arXiv:1804.08099. https://arxiv.org/pdf/1804.08099
- Section 5: « By Hörmander's result, for P with characteristic vector N there is u ∈ E(R^d) with P(D)u = 0 and supp u = {x ∈ R^d; ⟨x, N⟩ ≤ 0}. » The result is Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 8.6.7. The book itself was not opened.

**[JMR]** J.-L. Joly, G. Métivier, J. Rauch, *Sharp domains of determinacy and Hamilton-Jacobi equations*, Séminaire É.D.P. 2004-2005, exposé V. https://www.numdam.org/item/SEDP_2004-2005____A5_0.pdf
- p. V-3: « in the constant coefficient case the convex hull of the domain of influence of the origin is always equal to Γ₊. » Also, for □ + m²: « the exact domain of influence of the origin [...] is the solid cone |x|² ≤ c²t² when m ≠ 0 or if m = 0 and d ≠ 3, 5, ... »
- p. V-4: « In the constant coefficient hyperbolic case, the convex hull of the support of the forward fundamental solution E [...] is equal to Γ₊ ».

**[CM]** F. Colombini, G. Métivier, *The Cauchy problem for wave equations with non Lipschitz coefficients*, arXiv:math/0611426. https://arxiv.org/pdf/math/0611426
- Abstract: « In particular, we show local existence, local uniqueness and finite speed of propagation for the noncharacteristic Cauchy problem. » Theorem 1.4 (Local uniqueness), under Assumption 1.1: a_jk log-Lipschitz, « b_j and c_j in C^α(Ω), for some α ∈ ]1/2, 1[ and d ∈ L^∞(Ω) »; u ∈ H^s, s > 1 − α.
- Remark 1.6: « if u vanishes on {ϕ < 0}, then u vanishes on a neighborhood of y ».
- p. 2, on Colombini, De Giorgi and Spagnolo, coefficients which depend on t only and are Hölder continuous: the Cauchy problem « is in general ill-posed in C^∞ [...] but is well-posed in appropriate Gevrey spaces ».

**[DSP1]** D. Del Santo, M. Prizzi, *Backward uniqueness for parabolic operators with non-Lipschitz coefficients*, arXiv:math/0402138 (2004). https://arxiv.org/pdf/math/0402138
- Theorem 1 (Osgood, uniqueness), Theorem 3 (failure otherwise). Remark 3, condition (2.1) being Osgood's: « It is an open problem, whether (2.1) is sufficient to have the uniqueness in the Cauchy problem for second order hyperbolic operators. »
- The same remark quotes Tarama, Pliś, Del Santo (elliptic) and Colombini-Del Santo (hyperbolic). These were not opened.

**[CK]** R. Colombo, A. Kumar, *Sharpness of the Osgood criterion for the continuity equation with divergence-free vector fields*, arXiv:2601.12096. https://arxiv.org/pdf/2601.12096
- Abstract: « For any modulus of continuity ω that fails the Osgood condition, we construct a divergence-free velocity field v ∈ C_t C_x^ω for which the associated ODE admits at least two distinct flow maps. »

**[CG]** P. T. Chruściel, J. D. E. Grant, *On Lorentzian causality with continuous metrics*, arXiv:1111.0400. https://arxiv.org/pdf/1111.0400
- Example 1.11 (the metric with |u|^λ), Example 1.12: « Any function f(u, x) such that the equation u' = f(u, x) has nonunique solutions leads to a bubbling metric g ». Corollary 1.17 (Lipschitz metrics are causally plain). Example 2.1: « the sets D_J⁺(S) and D_I⁺(S) are essentially different ».

**[GP]** E. Soultanis, *Generalized products and Lorentzian length spaces*, arXiv:2311.10691. https://arxiv.org/pdf/2311.10691
- Abstract: « We recover the push-up property under a log-Lipschitz condition on the time variable »; Theorem 1.3. This condition is (1.4), |log(d_s/d_s')| ≤ C|s − s'|: « we require that the moduli of continuity ω in (1.2) are linear, corresponding to a Lipschitz-type control on the time-variable ». It is not the modulus s log(1/s).

**[CDK]** E. Chiodaroli, C. De Lellis, O. Kreml, *Global ill-posedness of the isentropic system of gas dynamics*, arXiv:1304.0123. https://arxiv.org/pdf/1304.0123
- Corollary 1.2: « There are Lipschitz initial data (ρ0, v0) for which there are infinitely many bounded admissible solutions (ρ, v) of (1.1) on R² × [0, ∞[ with inf ρ > 0. These solutions are all locally Lipschitz on a finite interval on which they all coincide with the unique classical solution. » (p(ρ) = ρ².)

**[DLS]** C. De Lellis, L. Székelyhidi, *The Euler equations as a differential inclusion*, arXiv:math/0702079. https://arxiv.org/pdf/math/0702079
- Theorem 4.1: « Let Ω ⊂ R^n_x × R_t be a bounded open domain. There exists (v, p) ∈ L^∞(R^n_x × R_t) solving the Euler equations [...] such that |v(x, t)| = 1 for a.e. (x, t) ∈ Ω, v(x, t) = 0 and p(x, t) = 0 for a.e. (x, t) ∈ (R^n_x × R_t) \ Ω. » We use it for one ball, and we sum translated and scaled copies with disjoint supports.

**[Dep]** N. Depauw, *Non unicité des solutions bornées pour un champ de vecteurs BV en dehors d'un hyperplan*, C. R. Acad. Sci. Paris 337 (2003), 249-252. https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/S1631-073X(03)00330-3.pdf
- p. 249: « On propose ici un exemple de champ de vecteurs a conormal BV hors de {0} × R^d et une solution u bornée non nulle de (T), nulle sur {t < 0}. »

**[Ax]** P. Constantin, M. Ignatova, V. Vicol, *Regularity of asymptotically axisymmetric solutions to the 3D Navier-Stokes equations with analytic forcing*, arXiv:2609.20803v2. https://arxiv.org/pdf/2609.20803
- Theorem 2.1 (« Interior spatial analyticity [32, Theorem 1.2] »): « Let R > 0, t1 < t2, and let (u, π) be a solution of (1.2) on the cylinder B(R) × (t1, t2), smooth on compact subsets of that cylinder. » [32] is C. Kahane, Arch. Rational Mech. Anal.; not opened.

**[FLL2]** S. Filippas, C. Laurent, M. Léautaud, *Invisible solutions for Schrödinger and wave equations II. Geometric control*, arXiv:2612.30996. https://arxiv.org/pdf/2612.30996
- Theorem 1.2 (Schrödinger, q ∈ G^{2+ε}(R_t; C^ℓ(Ω; C)), solutions which are 0 on balls), Theorem 1.3 (waves, G^{1+ε}).

**[Rea]** H. S. Reall, *Causality in gravitational theories with second order equations of motion*, arXiv:2101.11623. https://arxiv.org/pdf/2101.11623
- Section 4.6: « if the cones of the two effective metrics have a non-trivial intersection then C_p^± is the convex hull of the union of these two cones. »

**[ERS]** F. C. Eperon, H. S. Reall, J. J. Sbierski, *Predictability of subluminal and superluminal wave equations*, arXiv:1802.03020. https://arxiv.org/pdf/1802.03020
- Abstract, quoted in the entry `born-infeld`.

**[Str]** A. Strohmaier, *On the local structure of the Klein-Gordon field on curved spacetimes*, Lett. Math. Phys. 54 (2000), 249-261 (reference from [LRR]); arXiv:math-ph/0008043v2. https://arxiv.org/pdf/math-ph/0008043
- p. 7, Section 2.4: « We define the envelope E(O) of O to be the smallest set containing O with the following properties: 1. If an open subset U ⊂ M is globally hyperbolic and S is a Cauchy surface for U which is contained in E(O) then U ⊂ E(O). 2. For each timelike curve-segment γ ∈ C(p, q) such that γ([0, 1]) is contained in E(O) the set I0(p, q, γ) is contained in E(O). » I0(p,q,γ) is the set of the points met by the curves of the connected component of γ among the smooth time-like curves from p to q, for a C¹ topology (Section 2.3).
- p. 8: « Our definition follows [34] and [3], where such an envelope was defined for open sets in Minkowski spacetime, instead of lines we use however arbitrary timelike curves. » « Furthermore E(O) is open ».
- p. 9, Theorem 3.2: « Assume that the family of tensors (g, a, V) is locally analytic in the time. If ψ vanishes in an open set O, then it vanishes in the envelope E(O) of this set. »
- [LRR, p. 9] calls this paper « a close cousin ».

**[SW]** A. Strohmaier, E. Witten, *The timelike tube theorem in curved spacetime*, arXiv:2303.16380. https://arxiv.org/pdf/2303.16380
- p. 1: « the timelike envelope E(U) of an open set U, which is defined to consist of all points that can be reached by starting with a timelike curve γ ⊂ U and deforming it through a family of timelike curves, keeping its endpoints fixed. » « The timelike tube theorem can be viewed as a quantum version of the Holmgren uniqueness theorem ».

**[CW]** W. Craig, S. Weinstein, *On determinism and well-posedness in multiple time dimensions*, arXiv:0812.0210. https://arxiv.org/pdf/0812.0210
- Abstract: « This failure is in contrast to a uniqueness result for data given in an arbitrary neighborhood of such initial hypersurfaces ».

**[Ler]** N. Lerner, *Unique continuation through transversal characteristic hypersurfaces*, arXiv:1601.07814. https://arxiv.org/pdf/1601.07814
- p. 5: « Theorem 8.9.2 in [6] displays a construction due to P. Cohen: there exists a smooth non-vanishing complex vector field in two dimensions, C = ∂_t + ib(t, x)∂_x, b ∈ C^∞(R²), and a C^∞ function u in R² with support equal to {t ≥ 0} such that Cu = 0. »
- p. 6: « Another outstanding and still open question is linked to the Alinhac-Baouendi counterexample: is it possible to construct a counterexample (1.9) when V is smooth and real-valued? » (2017).

**[BSS]** M. Benini, A. Schenkel, U. Schreiber, *The stack of Yang-Mills fields on Lorentzian manifolds*, arXiv:1704.01378. https://arxiv.org/pdf/1704.01378
- Section 5, « Stacky Cauchy problem »: « well-posedness of the stacky Cauchy problem is a stronger statement than well-posedness of the ordinary Cauchy problem for gauge equivalence classes of Yang-Mills fields. »

## 2. Abstract only

**[FLL1]** S. Filippas, C. Laurent, M. Léautaud, *Unique continuation for Schrödinger operators with partially Gevrey coefficients*, arXiv:2401.14820 (abstract read through the arXiv interface): « time independent Lipschitz metrics and lower order terms which are Gevrey 2 in time and bounded in space ».

**[QZ]** P. Qu, M. Zhang, *Sharp non-uniqueness of weak solutions to the semilinear wave equation*, arXiv:2609.15442 (abstract read on the arXiv page): « For any Θ1Θ2 < 0, β < 1, we construct infinitely many weak solutions u ∈ C^β_{t,x} with zero initial data. » « Together with the classical local uniqueness theory in C¹_{t,x}, this non-uniqueness result is sharp. »

## 3. Not opened: from memory, or from a citation

No theorem number is given for these. They have to be checked before they are cited in the course.

- [Met\*] G. Métivier, *Counterexamples to Hölmgren's uniqueness for analytic non linear Cauchy problems*, Invent. Math. 112 (1993), 217-222. The file of the author's page did not open. Quoted through [LLe].
- [CJS\*] F. Colombini, E. Jannelli, S. Spagnolo, *Non-uniqueness in hyperbolic Cauchy problems*, Ann. of Math. 126 (1987), 495-524. Reference from [DSP1].
- F. Colombini, D. Del Santo, *An example of non-uniqueness for a hyperbolic equation with non-Lipschitz-continuous coefficients*, J. Math. Kyoto Univ. 42 (2002), 517-530. Reference from [DSP1]. Only its abstract was read, truncated, in OpenAlex: « bounded complex valued coefficients defined in Ω »; uniqueness at the origin: « there exists Ω′ open neighborhood of the origin [...] such that if u ∈ C2(Ω), supp u ⊆ {t ≥ 0} and Pu = 0 in Ω then u = 0 in Ω′ ». The formula of P is missing there.
- F. Colombini, N. Lerner, *Hyperbolic operators having non-Lipschitz coefficients*, Duke Math. J. 77 (1995), 657-698. Reference from [DSP1].
- [SS\*] J.-C. Saut, B. Scheurer, *Unique continuation for some evolution equations*, J. Differential Equations (1987). A review found by the search says: vanishing on an open set implies vanishing on its horizontal component, for parabolic equations of second order. For KdV: from memory.
- [CS\*] F. Colombini, S. Spagnolo, a weakly hyperbolic Cauchy problem not well posed in C^∞, Acta Math. (1982). Memory.
- [Kru\*] S. N. Kružkov, first order quasilinear equations in several variables (1970). Memory.
- [Daf\*] C. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*: local L¹ contraction, local weak-strong uniqueness. Memory; one search did not confirm the numbers.
- [DL\*] R. DiPerna, P.-L. Lions (1989); [Amb\*] L. Ambrosio (2004): renormalised solutions, W^{1,1} and BV. Memory (the first one is described in [Dep]).
- [CL\*] M. Crandall, P.-L. Lions, viscosity solutions, finite speed. Memory.
- [Vaz\*] J. L. Vázquez, *The Porous Medium Equation*. Memory.
- L. Gårding, Atiyah-Bott-Gårding: convexity of the hyperbolicity cone. Memory; the convexity is stated in [JMR].
- V. Scheffer (1993), A. Shnirelman: weak solutions with compact support. Quoted through [DLS].
- Haar, Nagumo, Ważewski, for scalar equations of first order: not used; the proof of the entry `hamilton-jacobi` is direct.

## 4. Searches made

Web: Alinhac-Baouendi; Hörmander 8.6.7; Colombini-Jannelli-Spagnolo; Métivier 1993; Saut-Scheurer; Kahane; Joly-Métivier-Rauch; Hölder transport (2 times); Schrödinger with smooth potentials; log-Lipschitz and causally plain; Depauw; Osgood and hyperbolic operators (2 times); Eperon-Reall-Sbierski; slowest cone and hyperbolicity cone; Colombo-Kumar; Colombini-Del Santo; Cohen; Kružkov-Dafermos; continuous metrics, bubbles and wave equations; Yang-Mills stacks.
arXiv interface (abstracts): « log-Lipschitz » with « hyperbolic » and « uniqueness »; « causal bubbles »; « Osgood » with « Lorentzian » (no result); « Osgood » with « wave », « uniqueness », « coefficients » (no result); « incompressible Euler » with « unique continuation » (1 result); « domain of dependence » with « slowest » (no result); « cone field » with « unique continuation » (no result); « gauge » with « local uniqueness » and « Yang-Mills » (no result).
By the second reader: about ten more web searches and arXiv queries, on Osgood's condition and hyperbolic operators, real potentials, transport thresholds, causal bubbles, propagation cones, and coupled systems with a convex hull. The query on the coupling gave nothing.
On R16 and R17 (2027-01-01), about twenty web searches, the arXiv interface, zbMATH and OpenAlex: `lean-lorentz/campaign/T-lor-osgood-duality/LITERATURE.md`, with what was read, what was seen only in abstract, and what was not accessible.
These are few. « Not found » is not « new ».
