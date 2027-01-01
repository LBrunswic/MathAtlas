# T-loc-transport-holder, by hand

`V = R x E`, `E` of finite dimension, `z = (t,x)`. `a, b >= 0` and `2a + b > 1`. `f : V -> E`, `w : V -> R` are continuous near a ball, and for
two points of the ball with the same `t`: `|w(t,x) - w(t,x')| <= A |x-x'|^a`, `|f(t,x) - f(t,x')| <= B |x-x'|^b`.

Weak equations, for tests `chi` of class C^oo with compact support in the ball. There is no metric in them, only `d chi`:

    int w dchi(1,f) = int c w chi          (d_t w + div(fw) + c w = 0)
    int dchi(0,f)   = - int g chi          (div f = g)

`c`, `g` are bounded and measurable. The target is `c = g = 0`. The transport equation `d_t w + f.grad w = 0` is `c = -g`.

## 1. In which variables to mollify

In `(t,x)`, with two widths. Let `k >= 0` be smooth, `int k = 1`, with support in `|s| <= delta, |y| <= eps`, and `int |dk(0,e)| <= C |e| / eps`, `C` independent
of `delta` and `eps`: take `k = K o D^-1 / |det D|`, `D(s,y) = (delta s, eps y)`.

* In `x` only, `w_eps` is not known to be differentiable in `t`; the equation gives it, but this is a further argument, and the choice of test functions is more delicate.
* In `(t,x)` with one width `eps`, the commutator would contain the modulus of continuity in `t`, on which nothing is assumed.
* With two widths: `w` and `f` are uniformly continuous on the ball, so for each `eps` there is `delta(eps) <= eps` with
  `|w(t-s,x) - w(t,x)| <= eps^a`, `|f(t-s,x) - f(t,x)| <= eps^b` for `|s| <= delta`. The derivative in `t` of `k`, of size `1/delta`, is never estimated.

So, on the support of `k`, `|w(z-y) - w(z)| <= (A+1) eps^a` and `|f(z-y) - f(z)| <= (B+1) eps^b`.

## 2. The three estimates

`W = k*w`, `F = k*f`, `G = k*(wf)`, `R = G - W F`. At the points whose distance to the boundary is `> eps`:

* `|W - w| <= (A+1) eps^a`.
* `int dk = 0`, so `dW(0,e) = int dk_y(0,e) (w(z-y) - w(z)) dy`, and `|dW(0,e)| <= C (A+1) eps^(a-1) |e|`.
* `R = int k(y) (w(z-y)-w(z)) (f(z-y)-f(z)) dy - (W-w)(F-f)`, so `|R| <= 2 (A+1)(B+1) eps^(a+b)`.

## 3. The identity

For `chi` of class C^1 with support well inside, `chi~(z) = int k(y) chi(z+y) dy` is a test function, and by Fubini `int dchi(k*X) = int dchi~(X)` for a continuous vector field `X`.
With `X = w(1,f)` and `X = (0,f)`:

    (1)  int W d_t chi + dchi(0,G) = int c w chi~
    (2)  int dchi(0,F) = - int g chi~

Let `psi` be of class C^1. Take `chi = psi W` in (1), `chi = psi W^2` in (2), and (3) `int d_t(psi W^2) = 0`. Then 2(1) - (2) - (3) is

    int W^2 dpsi(1,F) = 2 int c w (psi W)~ + int g (psi W^2)~ - 2 int [ W dpsi(0,R) + psi dW(0,R) ]

The last integral is `O(eps^(a+b)) + O(eps^(a-1) eps^(a+b)) = O(eps^(a+b) + eps^(2a+b-1))`. It tends to 0, as `2a+b > 1` (then `a+b > 0`). In the limit

    int w^2 dpsi(1,f) = int (2c + g) w^2 psi .                       (*)

`psi` is only C^1: no smoothness of `psi` was used, since `chi~` is smooth. No divergence of a product is computed pointwise.

## 4. Uniqueness across

`phi` smooth near `p`, `dphi_p(1,f(p)) != 0` (of sign `s`), `w = 0` where `phi < phi(p)`. Let `s dphi(1,f) >= 2m > 0` and `|2c+g| <= L` on the ball of radius `2 rho`.
`beta` a bump, 1 near `p`, 0 off the ball of radius `rho`. `Psi = phi - phi(p) + eta (1 - beta)`, `eta` so small that `s dPsi(1,f) >= m`. (`1 - beta` in place of `|y-p|^2`: no norm is differentiated.)
`e(x) = exp(-1/x)` for `x > 0`, 0 for `x <= 0`; `e' = e/x^2`. `psi = beta_2 e(s0 - Psi)` with `0 < s0 < eta`, `beta_2 = 1` on the ball of radius `3 rho/2`, 0 off `2 rho`.
Where `w != 0`: `Psi >= eta(1-beta) >= 0`; so `x = s0 - Psi <= s0`, and `x > 0` only in the ball of radius `rho`. There `dpsi(1,f) = - e'(x) dPsi(1,f)`. By (*)

    0 = s int w^2 [ e'(x) dPsi(1,f) + (2c+g) psi ] >= int w^2 e(x) (m/s0^2 - L) ,

so if `s0^2 (L+1) <= m`, `w^2 e(s0 - Psi) = 0` everywhere. Near `p`, `s0 - Psi > 0`: `w = 0`. QED. `UniqueAcross` is the cases `phi` and `-phi`; then the bridge.

So « without divergence » can be replaced by « with a locally bounded divergence », and a term `c u`, `c` locally bounded and measurable, is allowed.

## 5. Remarks

* `a + b > 1` is a smaller region (if `a >= 0`, `a+b > 1` implies `2a+b > 1`), and there more is true: for `c = g = 0`, with the test `k(z - .)`,
  `dW_z(1,f(z)) = int dk_y(0, f(z) - f(z-y)) (w(z-y) - w(z)) dy = O(eps^(a+b-1))`: `w` is constant along every curve of Peano, and Causal.dominatesEquation_halfLine_invariants is enough.
* `a + b = 1` : this fails. In the plane, `r = |x|`, let
  `f = r^(-7/2) (2 x^4 + x^2 y^2 + y^4, -x^3 y - 3 x y^3)`, `f(0) = 0`, `T = x r^(-1/2)`, `u = t - T`.
  `f = (H_y, -H_x)` with `H = r^(-3/2) (2 x^2 y + (2/3) y^3)`, so `div f = 0`; `f.grad T = 1`. Both `f` and `u` are C^{0,1/2} in x: `a + b = 1`, `2a + b = 3/2`.
  (`T = r^(1/2) cos`, `H = 2 r^(3/2) (sin - (2/3) sin^3)`; for `T = r^(1/2) tau`, `H = r^(3/2) h`, `{T,H} = (tau h')/2 - (3/2) tau' h = 1`.)
  The constant curve `x = 0` is a solution of `x' = f(x)`, and `u(t,0) = t`. So `u` is a solution which is not constant along a causal curve of (1,f), and the half-lines dominate at `u`.
* `u` of class C^1, `div f = 0`: the weak equation is `du(1,f) = 0` : this is `ConePair.annihilated`.
* `2a + b = 1`: nothing is proved by this argument (the error is O(1)); it still works if one of the two moduli is `o`. Not in Lean.
