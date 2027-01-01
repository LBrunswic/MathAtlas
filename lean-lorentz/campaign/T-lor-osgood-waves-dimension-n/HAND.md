# T-lor-osgood-waves-dimension-n: the geometric half by hand

`E` of finite dimension, `mu` a Haar measure, `G` a continuous field of Lorentzian forms near `p`, `A = sqrt|det G| G^{-1}` (covectors to vectors).
Equation: `int D(A dpsi) dmu = 0` for the test functions `psi`, `u` and its weak derivative `D` in `L^2` near `p`. A function is a class modulo null sets.

## 0. Which hypothesis on the hypersurface

`dphi_p = l` positive on the closed future cone at `p`, `phi` only differentiable at `p`: the chart in which the metric has a modulus is of class `C^1`, so `phi` read in it is
only `C^1`. So the time function of `campaign/T-lor-osgood-duality/HAND-0.md`, `t = phi - phi(p) + eta |y-p|^2`, is not usable (not smooth, and its modulus along `T` is lost: the differential of `phi` is only continuous along `T`).
Use the differential only: `t = l(y-p) + eta |x|^2`, and `phi(y) - phi(p) = l(y-p) + o(|y-p|)`. The error is of first order, so `eta` must depend on the size of the box.

## 1. Coordinates

`T` is the time-like vector of the hypothesis. `l(T) != 0`, as `T` or `-T` is a causal vector of the future. Replace `T` by `-T` (same modulus) and `l` by `l/l(T)` (`phi` by
`phi/l(T)`): `l(T) = 1`. Let `L : R^n -> ker l` be a linear isomorphism, and
  `Phi(s,x) = p + (s - eta |x|^2) T + L x`.
Global diffeomorphism, of constant Jacobian `m`. `dPhi_(s,x) (sigma, xi) = (sigma - 2 eta <x,xi>) T + L xi` **does not depend on `s`**, and `Phi(s,x) - Phi(s',x) = (s-s') T`. So
the new coefficients `A'(s,x) = dPhi^{-1} A(Phi) dPhi^{-T}` have in `s` the modulus `C omega`, with no additional term `|s-s'|`. In `x`: continuous.

Box: `|s| < X`, `|x| < X`, `eta = c/X`, `c <= 1` small, depending only on `G(p), T, l`, not on `X`. Then `|d(eta|x|^2)| <= 2c`.
* `ds` in the coordinates is the covector `l + 2 eta <x, P.>`, `P` the projection on `R^n` along `T`: at distance `C c` of `l`, which is time-like, as `l > 0` on the closed
  cone. So `A'^{00} <= -c_0` for `c` small and then `X` small.
* the covectors `b` with `b(d_s) = 0` are `b o P`: they vanish on `T` time-like, so `G^{-1}(b,b) > 0`; `A'^{ab} b_a b_b >= c_0 |b|^2` for `X` small.

Support. `u = 0` a.e. where `phi < phi(p)`, so where `r < -kappa (|r| + |x|)`, `r = s - eta |x|^2`, in the box, if `X` is small in terms of `kappa`. Take `kappa = c/32`; `|r| + |x| <= 3X`.
* `|x| >= X/2`, `s <= cX/16`: `r <= cX/16 - cX/4 = -3cX/16 < -3cX/32`. So `u = 0`.
* `s <= -X/2`: `r <= -X/2 < -3cX/32`. So `u = 0`.
No circularity: `c`, then `kappa`, then `X`.
With a cut-off, `w` has compact support in `{s > -X/2 } x {|x| < X}`, belongs to `H^1(R x R^n)`, solves the equation against the tests with support in `{s < cX/16}`.
The coefficients are extended to `R x R^n` by `A'(clamp s, clamp x)`; the clamps are 1-Lipschitz, so the modulus is kept.

## 2. Transfer of the weak equation by a `C^1` change of variables `tau`

Not by Piola's identity. `u` is a limit in `H^1` near a compact set of smooth `u_k` (mollification); `u_k o tau` is `C^1`, and integration by parts holds for it; pass to the limit in `L^1(K)`.
The equation: `psi o tau^{-1}` is a `C^1` function with compact support, and the equation extends from `C^oo` to `C^1` test functions, by mollification of `psi`, uniform for `psi` and `dpsi`.
The coefficients become `|det dtau| dtau^{-1} A(tau) dtau^{-T}`; for `A = sqrt|det G| G^{-1}` it is the same expression for `tau^* G`. So the equation does not depend on the chart of the
`C^1` structure: on a manifold it is asked in the charts of the atlas, and it is used in the chart of the hypothesis, which is in the maximal atlas of class `C^1`.

## 3. Density

`w` in `H^1(R x R^n)`, zero off a compact `K`. Kernel `rho(t,x) = rho_1(t) rho_2(x)`. `rho * w` is near `w` in `H^1` (Young, and continuous functions with compact support are dense).
`rho * w (z) = int w(y) rho(z-y) dy` is near `sum_i (int_{Q_i} w) rho(z - y_i)`, `Q_i` a finite partition of `K` into sets of small diameter: uniformly, with its differential, as `rho` and
`d rho` are Lipschitz. Each term is `c(t) e(x)`. No polynomial, no Stone-Weierstrass. The supports are near `K`: if `w = 0` for `t < t_0`, `t_0 > 0`, then `c(0) = 0`.

## 4. The use of `OsgoodDuality.ae_eq_zero`

`H = L^2(R^n; R + R^n)`, `V = C_c^oo(R^n)`, `J e = (e,0)`, `De = (0, grad e)`, `G(t)` = multiplication by `A'(t, .)`. The curve `t -> w(t,.)` in `H` is measurable as an a.e. limit of the sums
of 3. The time is translated so that `w = 0` for `t < t_0`, `t_0 > 0`. Then `w = 0` a.e. for `t <= T'`, and `T'` is after `p`.

## 5. From hypersurfaces to order, modulo null sets

`UniqueAcross.dominates` is for maps. For classes: fix `u`. For a solution `v` on `V` let `w = 0` at the points near which `v = u` a.e., `1` at the others. The maps `w` which are
locally of this form are the solutions of an `Equation M R`, and `v = u` a.e. near `y` iff `w = 0` near `y` (the set of the points near which `v = u` a.e. is open). If the H^1 solutions are
unique across the hypersurfaces modulo null sets, the solution `0` of this equation is unique across them, and the bridge gives determination modulo null sets (`DeterminedByPastAE`).
No choice of representatives, no property of the equation is used.
