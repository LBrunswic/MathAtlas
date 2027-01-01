# T-lor-waves-below-osgood: the hand proof

`ω` a concave modulus with `∫₀ ds/ω < ∞`. `f(x) = sgn(x) min(ω(|x|), 1)`; `g = -dt² + (dx - (f - 1) dt)²`, with the null directions `(1, f)` and `(1, f - 2)` and `|det g| = 1`.

1. *Modulus.* `|f(x) - f(y)| ≤ 2 ω(|x - y|)`: if `x` and `y` have the same sign it is `ω(|x - y|)`; if not, `|x|, |y| ≤ |x - y|`. The coefficients are polynomials in `f ∈ [-1, 1]`.
2. *The solution.* `Φ(r) = ∫₀^r ds/min(ω, 1)`, `h(s) = e^{-1/s}` for `s > 0`, `0` for `s ≤ 0`, `u = h(t - Φ(|x|))`. Off `{x = 0}`, `du = h' (dt - dx/f)`, which is zero on `(1, f)`, so `*du = du`.
3. *Weak derivative.* `|1/f| = 1/min(ω(|x|), 1)` is locally integrable. On each line `t = const`, `ψ u` is continuous with compact support and differentiable off `x = 0`, so its derivative has integral `0`; Fubini.
   The roadmap says `|u_x| ≤ C/ω(|x|)`: this holds where `ω(|x|) ≤ 1`; in general it is `C/min(ω(|x|), 1)`.
4. *Equation.* `∫ √|g| g⁻¹(du, dψ) = ∫ (∂_x u ∂_t ψ - ∂_t u ∂_x ψ) = -∫ u (∂_x ∂_t ψ - ∂_t ∂_x ψ) = 0`: the definition of the weak derivative, with the test functions `∂_t ψ` and `∂_x ψ`. No integration by parts is done again.
5. `u = 0` for `t ≤ 0`, and `u(t, 0) = h(t) > 0` for `t > 0`. If `y ≤ 0`, `y ≠ 0` implies `t(y) < 0`, then `u = 0` near each such `y`, and `u` is not `0` near the origin. On the light cones `t` increases strictly.
6. `u` is not Lipschitz near the origin: if it were, the local theorem of T-lor-waves-lipschitz with `φ = t` would give `u = 0` near the origin.
7. `H¹`: `min(ω, 1)² = min(ω², 1)`, and `ω²` is a modulus; so if `∫₀ ds/ω² < ∞`, `1/f` is in `L²_loc`. And `1/ω ≤ 1 + 1/ω²`, so this hypothesis implies the first one. ∎
