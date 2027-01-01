# T-lor-waves-lipschitz: the hand proof, read a second time

**Statement.** `g` a continuous Lorentzian metric on a surface, `u` locally Lipschitz, `d * du = 0` in the weak sense. Let `u = 0` where `φ < φ(p)`, near `p`, with `l = dφ_p > 0` on the closed light cone at
`p`. Then `u = 0` near `p`. By `Causal.UniqueAcross.dominates` the closed light cones dominate.

**Verdict on the planner's proof.** It is correct. Two of its steps are not needed (the limit of `w` by Ascoli; the null curves by Peano), and the sign convention it leaves open is fixed below.

1. *Algebra.* Coefficients `a, b, c`, `δ² = b² - ac > 0`. Let `S e₁ = (-b, a)/δ`, `S e₂ = (-c, b)/δ`. Then `*α = α ∘ S`, `S² = 1`, `g(z, Sz) = 0`, and
   `√|g| g⁻¹(α, β) = α(S e₂) β(e₁) - α(S e₁) β(e₂)`. For `T` timelike and `σ = ±1` let `V_σ = T + σ S T`. Then `σ S V_σ = V_σ`, so `g(V_σ, V_σ) = 0`, and `g(T, V_σ) = g(T, T) < 0`: `V_σ ≠ 0`, null, on the side of `T`.
   It is continuous, with no choice of null fields. (Planner: « V± w± = 0 up to the sign convention ». With `dw = du ∘ S` it is `(du - σ dw)(V_σ) = 0`.)
2. *Mollify.* `U = u * ρ_ε`; the form `(du ∘ S) * ρ_ε` is smooth, and closed: this is the weak equation with the test function `ρ_ε(x - ·)`. Let `w` be a primitive on a ball. Then
   `dU_x(V) - σ dw_x(V) = ∫ du_y(V - σ S_y V) ρ_ε(x - y) dy`, and for `V = V_σ(x)` it is at most `η(ε) = Lip(u) |V| sup |S_y - S_x|`, which tends to `0` uniformly.
   This is the only use of « Lipschitz ».
3. *The cap.* Let `c, κ > 0` with `l(V_σ) ≥ c + κ |V_σ|` near `p`, and `K = {l(x-p) + κ|x-p| ≤ m, l(x-p) ≥ -k}`, `m = k/2`, `k` small. At the bottom `F = {l(x-p) = -k}` of `K`, `κ|x-p| ≤ 3k/2`, so `l(x-p) + (κ/2)|x-p| ≤ -k/4`: `F` is
   convex, and `u = 0` in a neighbourhood of `F` of a fixed size. So `U = 0` and `dw = 0` on `F`; normalise `w = 0` on `F`. (Planner: « `{φ < φ(p)}` is connected in a small box »; the convex `F` replaces it.)
4. *Maximum principle.* `f = ±(U - σ w)`, `λ c > η(ε)`. Let `x` be a maximum of `f - λ l` on `K`. If `x` is not in `F`, then `x - s V_σ(x)` is in `K` for small `s > 0`, so `df_x(V_σ) ≥ λ l(V_σ) ≥ λ c > η(ε)`, a
   contradiction. So `f ≤ λ (m + k)` on `K`.
5. `2U = f₁ + f₋₁`, so `|U| ≤ λ (m + k)` on `K`, for all `λ > 0` if `ε` is small. Hence `u = 0` on `K`, which is a neighbourhood of `p`. ∎

The past and the future: `φ`, then `-φ` with `-T`.
