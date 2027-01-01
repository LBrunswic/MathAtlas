# Claim: Osgood's condition in one time-like direction suffices, in every dimension (UNVERIFIED DRAFT)

Setting. Near p in R^{1+n}, coordinates (t,x). G = (G^{ij}) symmetric, continuous, uniformly Lorentzian, G^{00} ≤ -c, G^{ab} ≥ c (so dt and ∂_t are both time-like). Hypothesis (O): |G(t,x) - G(s,x)| ≤ ω(|t-s|), ω continuous, nondecreasing, ω(0)=0, ∫_0 ds/ω = ∞. In x only continuity (uniform on compacts). For □_g, G = sqrt|g| g^{-1}.
w ∈ H^1 (space-time), weak solution of ∂_i(G^{ij}∂_j w) = 0, w = 0 for φ < φ(p), dφ_p positive on the closed future cones. Claim: w = 0 near p. Then the closed light cones dominate (bridge).

Step 0 (geometry). Take as time t = φ - φ(p) + η|y-p|² near p (dt time-like at p; choose the other coordinates so that ∂_t is time-like: compatible with (O)? (O) is asked along ONE time-like direction T; the coordinates must have ∂_t = T. TO CHECK). Then supp w ∩ {t ≤ T} is compact in the chart for small T, and w = 0 for t < 0. Extend G to all x, same bounds.

Step 1 (scale). Let K > 0 large, δ' = K ω(δ), δ(0) = ε, on [0,T]. By Osgood, sup δ = δ(T) → 0 as ε → 0. δ is C^1, |δ'| ≤ K ω(δ(T)).
G̃(s,x) = mollification of G in t at width δ(s), and in x at a width so small that the error is ≤ ω(ε). Then |G̃ - G| ≤ 2ω(δ(s)), |∂_s G̃| ≤ C ω(δ(s))/δ(s), G̃ smooth (δ regularised if needed), uniformly Lorentzian.

Step 2 (dual problem). h ∈ C_c^∞({t < T}). Let ψ be smooth, ∂_i(G̃^{ij}∂_jψ) = h, ψ = 0 for t ≥ T. Multiply by ∂_tψ: only ∂_t G̃ enters the energy identity. So
‖∂ψ(s)‖_{L²_x} ≤ C ∫_s^T ‖h(r)‖ exp(C_1 ∫_s^r ω(δ)/δ) dr ≤ C_h (δ(T)/δ(s))^{θ}, θ = C_1/K, since ω(δ)/δ = (log δ)'/K.

Step 3 (pairing). 0 = ∫ G^{ij}∂_j w ∂_iψ = ∫ G̃ ∂w ∂ψ + ∫ (G - G̃) ∂w ∂ψ = -∫ w h + ∫ (G - G̃)∂w ∂ψ.
|∫ w h| ≤ C ∫_0^T ω(δ(s)) M(s) (δ(T)/δ(s))^{θ} ds, M(s) = ‖∂w(s)‖_{L²} ∈ L²(0,T).
Cauchy-Schwarz, and ω(δ)ds = dδ/K: ∫ ω(δ)² δ^{-2θ} ds ≤ C ∫_0^{δ(T)} δ^{-2θ} dδ = C δ(T)^{1-2θ} if θ < 1/2. So |∫ w h| ≤ C ‖M‖_{L²} δ(T)^{1/2} → 0. Hence w = 0 for t < T.

Lower order terms: b ∂w + c w with b of modulus ω in t (in divergence form / with the needed regularity in x), c bounded: TO CHECK.

Consistency. Known counterexample in 1+1 (our library, Lorentz.RoughWaves): null directions (1,f), (1,f-2), f = sgn(x) ω(|x|), metric independent of t, solution in H^1 if ∫ ds/ω² < ∞, ω failing Osgood. There ∂_t is null at x = 0, so (O) does not hold along ∂_t as a time-like direction, and along every time-like direction the modulus is ω. Metrics independent of t with ∂_t time-like: result R14 of programme/pde.

## Steps 2' and 3' (replace 2 and 3; no partial differential equation is solved)

Let V be a finite-dimensional space of C^1 functions of x with compact support in the box. G̃ needs only: G̃(·,x) is C^1 in t, |∂_sG̃| ≤ C ω(δ)/δ, |G̃ - G| ≤ 2ω(δ), same bounds of Lorentzian type, measurable in x (so no mollification in x).
Galerkin: ψ(t) ∈ V, C^2 or absolutely continuous derivative, ψ = 0 for t ≥ T, with, for each e ∈ V and each t,
  d/dt ∫ G̃^{0j}∂_jψ e dx - ∫ G̃^{aj}∂_jψ ∂_a e dx = ∫ h e dx.
It is a linear system of ordinary differential equations: the mass matrix ∫(-G̃^{00}) e e' dx is positive definite. Taking e = ∂_tψ(t) ∈ V gives the same energy identity, hence the same bound on ‖∂ψ(s)‖, with constants which do not depend on V.
Let w_V be a function with w_V(t) ∈ V, near w in H^1. With B(v,ψ) = ∫∫ G̃^{ij}∂_jψ ∂_i v: B(w_V,ψ) = -∫∫ h w_V exactly, and |B(w - w_V,ψ)| ≤ C ‖w - w_V‖_{H^1} ‖∂ψ‖_{L²}. For ε fixed, V grows: the error tends to 0. Then ε → 0 as in step 3.
Needed: finite sums Σ c_k(t) e_k(x) are dense, for the H^1 norm, in the H^1 functions with compact support in the box.
An abstract form: Hilbert spaces, u'' + A(t)u = 0.
