# Attack on PROOF.md (Osgood => uniqueness, second order hyperbolic)

## Verdict
The proof STANDS, with small repairs (none changes the idea). No failing step was found. The Galerkin version (2', 3') also stands, and is the better one:
it needs no finite speed of propagation, no extension of G and no regularity of G in x.
For the class of Colombini-Del Santo (C^2 solutions, bounded lower order terms) the H^1 duality alone is NOT enough; a direct energy estimate
with the same scale delta(s) is (Theorem B below, not found in the literature read). So the problem of Remark 3 would be answered, if the class of solutions is that of Colombini and Del Santo, subject to the novelty caveat in §7.

## 0. Coordinates
- Take x^a linear with dx^a(T) = 0, and t. Then ∂_t = T/(T·t), parallel to T, T·t > 0. ∂_t time-like <=> (G^{ab}) > 0
  (g^{-1} on the annihilator of T); dt time-like <=> G^{00} < 0. So both bounds hold together. The "TO CHECK" is fine.
- New G' = |J|^{-1} J G J^t at y(t,x). t -> y(t,x) runs along a line of T with speed <= L, J Lipschitz: modulus ω_1(r) = C(ω(Lr) + r).
  Needed lemma: ω nondecreasing, ∫_0 dr/ω = ∞ => ∫_0 dr/(ω(r)+r) = ∞. True without concavity:
  on [2^{-k-1},2^{-k}], ∫dr/(ω+r) >= (1/4) min(1, a_k), a_k = 2^{-k}/ω(2^{-k}), and ∫_0 dr/ω <= (1/2)·Σ a_k·(const), so Σ a_k = ∞, hence Σ min(1,a_k) = ∞.
  (For two general monotone moduli the analogous statement is false; it is the modulus r which makes it true.)
  This also removes the case ω = 0 near 0.
- φ + η|y-p|² is good if φ is C². (supp w ∩ {t<=T} in |y-p| <= sqrt(T/η): fix η, then T small.) If φ is only C^1, J is only C^0 and (O) may be lost. Repair:
  l = dφ_p(y-p); near p, supp w is in {l >= -e|y-p|}, e as small as wished. Put t = l + 2e·sqrt(ρ²+|y-p|²), smooth, |dt-l| <= 2e.
  On supp w: t >= sqrt(3)·e·ρ > 0; t(p) = 2eρ; {t <= 3eρ} ∩ supp w is in |y-p| <= 2.64ρ. Take T = 3eρ. Steps 1-3 do not need T small (for a fixed T, δ(T) -> 0 as ε -> 0).

## 1. Scale
- δ' = Kω(δ), δ(0)=ε: ∫_ε^{δ(T)} dr/(Kω) = T, so δ(T) -> 0 for each fixed K, T. Only ω > 0 on (0,a], nondecreasing, used. (Choose ω_0 smooth with ω <= ω_0 <= 2ω if a smooth δ is wanted.)
- G̃(s) = ∫G(r)k(s,r)dr, k = ρ((s-r)/δ)/δ, z=(s-r)/δ.  ∂_s k = ρ'(z)/δ² - (δ'/δ²)(zρ)'(z); its r-integral is 0. Hence
  |∂_sG̃| <= (ω(δ)/δ)·( ||ρ'||_1 + |δ'|·||(zρ)'||_1 ),  |G̃-G| <= ω(δ).
  |δ'| <= Kω(δ(T)) <= 1 for ε small DEPENDING ON K. So C_1 is independent of K in the order: C_1 := with |δ'| <= 1; K := 4C_1 (θ=1/4); then ε -> 0.
  The draft must state this order; its formula "|∂_sG̃| <= Cω(δ)/δ" hides it, without harm.
- Mollification is a convex average: G^{00} <= -c and G^{ab} >= c are preserved exactly. G is needed on [-δ(T), T+δ(T)].

## 2. Energy identity (signs)
E = ½∫(-G̃^{00}ψ_t² + G̃^{ab}ψ_aψ_b) >= (c/2)||∂ψ||².
  ∫ψ_t ∂_i(G̃^{ij}∂_jψ) = -E' + ½∫(∂_tG̃^{ij})∂_iψ∂_jψ.   (cross terms G^{0a}ψ_tψ_a cancel in E)
No ∂_xG̃ anywhere. With y = sqrt(E), ψ = 0 for t>=T, |∂_sG̃| <= Aω(δ)/δ:
  -y' <= (A/2c)(ω(δ)/δ) y + ||h||/sqrt(2c),  so y(s) <= C_h (δ(T)/δ(s))^θ, θ = A/(2cK).
Constants do not depend on ε or on the x-mollification. In version 2: extend by χ(x)G+(1-χ)G(p) (convex; keeps (O)), G̃ smooth, finite speed gives ψ compactly supported in x; then cut ψ off outside supp w∩{t<=T} and for t < 0. Fine.

## 2'. Galerkin (the version to keep)
Equation: for e in V, d/dt∫G̃^{0j}ψ_j e - ∫G̃^{aj}ψ_j e_a = ∫h e. Linear ODE of second order for the coefficients, mass matrix -∫G̃^{00}ee' > 0, coefficients C^1 resp. C^0 in t (dominated convergence): ψ is C² in t.
(G̃ measurable in x: take for a.e. x the representative continuous in t. Hypothesis: (O) for a.e. x.)
- **e = ψ_t(t), G̃^{0a} ≠ 0, G̃ only measurable in x.** Pointwise integrand:
    G̃^{00}ψ_ttψ_t + [G̃^{0a}ψ_atψ_t] + ∂_tG̃^{00}ψ_t² + ∂_tG̃^{0a}ψ_aψ_t  -  [G̃^{a0}ψ_tψ_at] - G̃^{ab}ψ_bψ_at.
  The brackets cancel by symmetry, pointwise; no integration by parts in x. The rest is -d/dt(density of E) + ½∂_tG̃^{ij}ψ_iψ_j. Same identity. ✓
- **Constants**: only c, A, K, ||h||. Independent of V. ✓ (The ODE coefficients do depend on V; not used.)
- **Exactness**: integrate against w_V: [∫G̃^{0j}ψ_j w_V]_0^T - B(w_V,ψ) = ∫∫h w_V. At T: ψ=ψ_t=0 (Cauchy data; h = 0 near T). At 0: w_V(0)=0. So B(w_V,ψ) = -∫∫h w_V. w_V need NOT vanish at T. ✓
- **Density with w_V = 0 for t <= 0**: compatible. w is H^1 on both sides of t=0 and 0 for t<0. Translate to w(t-τ,x), mollify at scale < τ/2: C^∞, zero for t < τ/2, compact in x; multiply by a cut-off in t equal to 1 on [0,T]; approximate in C^1 by Σc_k(t)e_k(x), c_k ∈ C_c^∞(0,T+a), e_k ∈ C_c^∞(box) (Fourier series times cut-offs). Take V_m increasing, spanned by a fixed countable family. ✓
- ψ_m is C^1, compact in x in the box, 0 for t >= T: after a cut-off in t < 0 it is admissible in the weak equation of w (box × (-a,T+a) inside the domain). ✓
- **Limits**: for ε fixed, ||∂ψ_m||_{L²} <= C_ε (up to a power of 1/ε, uniform in m). First m -> ∞: |B(w-w_m,ψ_m)| <= C||w-w_m||_{H^1}C_ε -> 0 and ∫h w_m -> ∫h w. Then ε -> 0. The bound of step 3 is for w itself and is uniform in m. The reverse order would fail. ✓
- The compact x-support of w in {t<=T} IS needed here (step 0 gives it).

## 3. Pairing
-∫wh = ∫(G̃-G)∂w∂ψ (limit m). With ds = dδ/(Kω(δ)):
  ∫_0^T ω(δ)²(δ(T)/δ)^{2θ}ds = K^{-1}δ(T)^{2θ}∫_ε^{δ(T)}ω(r)r^{-2θ}dr <= ω(δ(T))δ(T)/(K(1-2θ)),  θ<1/2.
So |∫wh| <= C||∂w||_{L²}(ω(δ_T)δ_T/(K(1-2θ)))^{1/2} -> 0. (Draft: exponent correct, the factor 1/(K(1-2θ)) omitted.)
Same with ∂w ∈ L^q_tL²_x, every q > 1 (take θq' < 1, q' the conjugate exponent). W^{1,1} is NOT reached (it would need ∂ψ ∈ L^∞).

## 4. Lower order terms for H^1 solutions
∂_i(G^{ij}w_j) + b^iw_i + cw = 0. Dual (weak in x): d/dt∫(G̃^{0j}ψ_j - b̃^0ψ)e - ∫(G̃^{aj}ψ_j - b̃^aψ)e_a + ∫cψe = ∫he.
With e = ψ_t, the only dangerous term is ∫b̃^aψψ_at = d/dt∫b̃^aψψ_a - ∫∂_tb̃^aψψ_a - ∫b̃^aψ_tψ_a.
Energy E - ∫b̃^aψψ_a + Λ||ψ||², Λ large (depends on sup|b|): growth <= C(1+ω(δ)/δ). Error of pairing: ω(δ)||w_i||·||ψ||. So:
**b with modulus Cω in t, only bounded measurable in x; c ∈ L^∞**: covered (the "TO CHECK" is yes, and no regularity in x is needed).
Also b = b_1 + b_2, b_2 bounded with div b_2 bounded: ∂_i(b_2^iψ) is in L². For b merely bounded and w only in H^1: not obtained by this method.

## 5. Solutions with two derivatives: a direct proof, lower order terms only bounded
This is the class of the source [6] (see §7). No duality. u real or complex (take real parts), D = G̃ - G, |D| <= ω(δ), N(s) = ||∂²u(s)||_{L²_x} ∈ L²(0,T). u ∈ H², compact in x, 0 for t<0.
(div)  F = E(u) + ∫D^{0j}u_ju_t + Λ_0||u||²:
   F' = ½∫∂_tG̃^{ij}u_iu_j + ∫D^{ij}u_j∂_iu_t + ∫(b^iu_i+cu)u_t + Λ_0(||u||²)'.
   (the term D^{0j} is treated in the pairing L²_tH^1_x, L²_tH^{-1}_x: ∂_t(G^{0j}u_j) ∈ L²H^{-1}; F(0)=0.)
(nondiv) P̃u = D^{ij}u_ij - b∂u - cu, a^{00} = -1 (divide by it; do it for ã too):
   E' has in addition -∫(∂_aã^{ab})u_bu_t - ∫(∂_aã^{0a})u_t²; mollify also in x at width δ(s), so |∂_xã| <= Cω(δ)/δ.
In both: y = sqrt(F), y' <= (C_1ω(δ)/δ + B)y + Cω(δ)N, so
   y(t0) <= C e^{BT}∫_0^{t0}ω(δ)N(s)(δ(t0)/δ(s))^θ ds <= C||N||_{L²}(ω(δ_{t0})δ_{t0})^{1/2} -> 0.
The left side tends to the energy of u at t0, which does not depend on ε. So u = 0. □

## 6. Against the known examples
- Osgood fails: δ(T) >= Ω^{-1}(KT) > 0 for all ε, Ω(r)=∫_0^r dσ/ω. Step 1 fails, and only step 1; the final bound is a positive constant. All other steps hold for every ω.
- Hölder ω = s^α: δ(T) >= ((1-α)KT)^{1/(1-α)}. No contradiction with Colombini-Jannelli-Spagnolo 1987 or Colombini-Del Santo 2002 (cited by DSP for moduli with ∫_0 ds/ω<∞). I could read neither text, only the citation (and for the second a fragment of its abstract).
- Heuristic: a cascade frequency 1/δ -> 2/δ with coupling ω(δ) takes time δ/ω(δ), i.e. |δ'| ~ ω(δ). It comes from infinite frequency in finite time iff Osgood fails. The method chooses K above that speed. This is consistent with sharpness.
- Example of the draft: null directions (1,f),(1,f-2), f = sgn(x)ω(|x|), u = h(t-Φ(|x|)): for x>0, (∂_t+f∂_x)u = h'(1-f/ω) = 0 ✓. ∂_t is null at x=0; time-like (1,v), -2<v<0, sees modulus ω(|v|s). Consistent.
  But it is in H^1 only if ∫_0 ds/ω² < ∞: for ω = s·log²(1/s) Osgood fails and this example is not H^1. So it does not show sharpness in H^1 for all ω.
- Coefficients of t only: each Fourier mode solves an ODE, global uniqueness holds for every bounded a(t). Theorem consistent, not sharp there. Colombini-Spagnolo 1989 (ENS 22): with a(t) in all C^α, α<1, no distribution solution; this is non-existence, no conflict. The estimate for ψ blows up as ε^{-θ}, so it gives no existence: also no conflict with ill-posedness in C^∞ for moduli between log-Lipschitz and Osgood.
- Coefficients Lipschitz in t, bounded in x: δ is not needed; classical energy. Consistent.

## 7. What is proved, and is it the open problem?
Del Santo-Prizzi, Remark 3, verbatim: "An example of non-uniqueness for hyperbolic operators having the coefficients of the principal part in C^μ with μ satisfying the condition (2.2) is given in [6] (see also [7]). It is an open problem, whether (2.1) is sufficient to have the uniqueness in the Cauchy problem for second order hyperbolic operators."
(2.1): ∫_0^1 ds/μ = +∞; (2.2): < +∞; μ concave, strictly increasing. The remark fixes NO class of solutions, no form, no lower order terms. Their own theorem (parabolic): H^1_tL²∩L²_tH², a_jk ∈ C^μ in t with values in C_b^2(x), b, c bounded.
[6] = Colombini-Del Santo, J. Math. Kyoto Univ. 42 (2002) 517. Its abstract (OpenAlex, truncated, the formula of P is missing): "...with bounded complex valued coefficients defined in Ω. We say that the operator P has the uniqueness in the Cauchy problem with respect to {t = 0} at the origin if there exists Ω′ open neighborhood of the origin [...] such that if u ∈ C2(Ω), supp u ⊆ {t ≥ 0} and Pu = 0 in Ω then u = 0 in Ω′."
So the natural reading is: u ∈ C², lower order terms bounded, principal part C^μ. That is Theorem B, not the H^1 claim of the draft (bounded b is not covered there).

**Theorem A (H^1).** L = ∂_i(G^{ij}∂_j)+b^i∂_i+c near p, G real symmetric, uniformly Lorentzian; T constant time-like; G and b have modulus Cω along T, uniformly (a.e. transversally); b, c bounded; ω nondecreasing, ∫_0 ds/ω=∞. [G continuous, or bounded measurable transversally if the time-like bounds on T and on dφ_p are uniform near p.] φ ∈ C^1, dφ_p positive on the closed future cones. If w ∈ H^1, Lw=0, w=0 on {φ<φ(p)}, then w=0 near p.
(b: also plus a bounded field of bounded divergence. In new coordinates b stays of this type.)

**Theorem B (two derivatives).** Same geometry, b, c ∈ L^∞ complex, u ∈ H²_loc (so C²). Either L in divergence form with G as in A, or P = a^{ij}∂_i∂_j+b^i∂_i+c with a of modulus Cω in all the variables. If Lu=0 (Pu=0) and u=0 on {φ<φ(p)}, then u=0 near p.

Not covered: H^1 solutions with b only bounded; H^s, s<1 (Colombini-Métivier have s>1-α for log-Lipschitz); W^{1,1}; non-divergence with H^1 solutions unless rewritten (a ∈ C^ω_t with ∂_xa bounded and of modulus ω in t, a^{00}=-1: then it is form A with b = -∂_xa + ...; flat time slices).
The "bridge" to the domination by closed cones was not checked.

Novelty: searches (web, arXiv, OpenAlex citations of [6] and of Colombini-Lerner 1995) show no later solution, but this is titles and abstracts only. Not read: Colombini-Lerner 1995; Cicognani-Colombini 2006 ("Modulus of continuity of the coefficients and (non)quasianalytic solutions"); Tarama 2007; Del Santo's 2013 survey chapter on non-uniqueness and uniqueness. Given how short the proof of B is, ask Del Santo or Colombini before writing "open problem solved".

## 8. Repairs to make in PROOF.md
1. Order of choice: c, C_1 (with |δ'|<=1), K, then ε; in 2', V before ε.
2. Lemma ω(r)+r; state step 0 with x^a constant along T; lens for φ of class C^1.
3. Step 3: factor 1/(K(1-2θ)).
4. Keep 2'-3', drop 2; write the density with the translation by τ.
5. Lower order terms as in §4; add Theorem B (§5), by which Remark 3 would be answered, if the class of solutions is that of Colombini and Del Santo [6].
