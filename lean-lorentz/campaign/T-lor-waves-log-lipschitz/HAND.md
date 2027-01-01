# T-lor-waves-log-lipschitz: the proof by hand

## 0. The planner's proof, read again

The equation near `p`: `u` continuous, `D` its weak derivative in `L¹`, `D∘S` weakly closed, `S² = 1`, `S` of modulus `Cω`. For `σ = ±1`, `α_σ = D - σ D∘S` is weakly
closed and zero on the null field `V_σ = T + σ S T`. In coordinates with `l = dt`, `V_σ ∥ (1, f)`, and `Q = α_σ(∂_x)` satisfies `∂_t Q + ∂_x(fQ) = 0`.

The planner's argument (transport a test function by the mollified velocity `f_ε`, `|f - f_ε| ≤ Cω(ε)`, `Lip f_ε ≤ Cω(ε)/ε`) is correct:
`|∫θQ(T)| ≤ Cω(ε) exp(CTω(ε)/ε) ‖θ'‖ ‖Q‖₁`. Three points which it leaves open.

* **The choice of `T`.** The constant `C` of the metric multiplies `T`. « For some `T` » is enough: uniqueness across a curve is local, so the height of the box may be taken small, and
  `C · height ≤ T`. The dependence on `C` is absorbed, and « for some `T > 0` » is the condition after all the restarts at small times. A restart with one scale `ε` gives no more: for
  `ω = s log(1/s) log log(1/s)`, `ω(ε)/ε = L log L` with `L = log(1/ε)`, and `ω(ε) exp(T L log L) → ∞` for every `T > 0`.
* **The support.** `ψ` does not have a compact support in the past direction; one multiplies by a cut-off in the region where `Q = 0`. The box has to be chosen before the slope
  `κ₀` of the region `{l(x-p) < -κ₀|x-p|}` where `u = 0`, or after it, and not in a circle: see 3.
* **The test function depends on `ε`, and is not `C^∞`.** One more mollification.

## 1. What is better: the scale depends on the time

The scale need not be the same at all times. Let the quantity to be bounded be `E(t) ≥ 0`, in `L¹` in `x`. At each time `t`, *for every* `δ > 0`,

    E'(t) ≤ C (ω(δ)/δ) E(t) + C ω(δ) m(t),     m ∈ L¹(dt).

The two sides are at the same time `t`, and `δ` is not differentiated. Take `δ = E(t)`:

    E' ≤ C ω(E) (1 + m(t)),   E = 0 at the beginning.

By Osgood's lemma, with the time `∫(1 + m)`, `E = 0`. **So every modulus with `∫₀ ds/ω = ∞` is reached**, with no theorem on measures (Ambrosio-Bernard), no flow, no restart, and no
concavity. `s log(1/s) log log(1/s)` is reached. This is (i) ⇒ (ii) of R13 in full; with the counterexample which is in Lean, R13 is an equivalence. The target `T-lor-waves-osgood` is done by it.

## 2. The estimate for a smooth function

`w` of class `C¹` near the box, `β(s) = s²/(1+s²)`: `0 ≤ β ≤ 1`, `|β'| ≤ 1`, `β(s) = 0` iff `s = 0`. Let `P ≥ 0` be continuous, `∫∫P ≤ M`, `|∂_x w| ≤ P`, `|∂_t w + f ∂_x w| ≤ ηP`, and `f(t,·)` have the modulus `Cω`.
Let `χ(t,x) = g(k - t - μx²)`, `g(s) = e^{-1/s}` for `s > 0`, `0` for `s ≤ 0`: `χ ≥ 0`, and `(∂_t + f∂_x)χ = -g'·(1 + 2μxf) ≤ 0` if `2μ|x||f| ≤ 1`. `G = χβ(w)`, `E(t) = ∫G dx` on `[-X, X]`, `G = 0` at the ends if `μX² ≥ 2k`, `|t| ≤ k`.

* `∂_tG = ∂_tχ β + χβ' ∂_t w ≤ -f ∂_xG + ηP`.
* **Lemma A.** `f` of modulus `Cω` on the line, `G` of class `C¹` on `[-X,X]`, zero at the ends. Then `|∫ f G'| ≤ C ω(‖G‖₁)(1 + ‖G'‖₁)`. Proof: `f_δ(x) = δ⁻¹∫_x^{x+δ} f`; `|f - f_δ| ≤ Cω(δ)`,
  `|f_δ'| = |f(x+δ) - f(x)|/δ ≤ Cω(δ)/δ`; so `|∫fG'| ≤ Cω(δ)‖G'‖₁ + C(ω(δ)/δ)‖G‖₁`; `δ = ‖G‖₁`, or `δ → 0` if it is zero.
* `|∂_xG| ≤ |∂_xχ| + P`. So with `p(t) = ∫P dx`, `E' ≤ Cω(E)(1 + A + p) + ηp ≤ (2 + A + p)(Cω(E) + η)`.
* `H(r) = ∫₀^r ds/(Cω(s) + η)`: `H(E(t)) ≤ (2 + A)2k + M`, a bound which does not depend on `η`, and `H(r₀) → ∞` when `η → 0`. So `E ≤ r₀` for `η` small.

That `β` is bounded avoids every bound of `w` itself, which is only in `W^{1,1}`.

## 3. The reduction

* `l = dφ_p`, `e₁` with `l(e₁) = 1`, `e₂ ∈ ker l` with `|e₂| ≤ 1`, `A(t,x) = p + t e₁ + x e₂`. `V_σ = l(V_σ)(e₁ + f_σ e₂)`, `f_σ` continuous near `p`, a Lipschitz function of `S`, so of modulus `C'ω`; only the increments along
  `e₂` are used. `|f_σ| ≤ F` near `p`.
* **No circle**: `μ = κ/r`, `k = κr/8`, `X = r/2`. Then `μX² = κr/4 = 2k`, and `2μXF = κF ≤ 1` if `κ ≤ 1/F`. `κ` is chosen first, from `F`. The bottom `t = -k`, `|x| ≤ r/2` is at distance `≤ c r` of `p`, and `l = -κr/8` there, so `u = 0` near it if `κ₀ c < κ/8`.
  This `κ₀` does not depend on `r`; then `r` is chosen.
* Mollify as in `RoughWaves.Mollify`: `U = u * ρ_ε`, `dw = (D∘S) * ρ_ε` (Poincaré on a ball), `P = (1 + sup|S|) |D| * ρ_ε`. For `W_σ = U - σw`:
  `|dW_σ| ≤ P`, and `|dW_σ(V)| ≤ osc_ε(S) |V| P` if `σ S V = V`, as in the Lipschitz case, with the density `|D|*ρ_ε` in place of the constant. And `∫P = (1 + sup|S|)‖D‖₁` for each `ε`. So no convergence in `L¹` is used.
* `dW_σ = 0` near the bottom, which is connected: `w` is constant there, `0` after normalisation.
* 2 gives `∫χβ(W_σ) dx ≤ r₀` at each time, for `σ = ±1`. `2U = W₁ + W₋₁`, `β((a+b)/2) ≤ β(a) + β(b)`, `U → u` uniformly (here `u` continuous is used), so `∫χβ(u) dx = 0`, and `u = 0` where `χ > 0`, which is a neighbourhood of `p`.

The weak equation is used only with `ρ_ε(x - ·)` as a test function: no test function depends on a flow.

## 4. The predicate of the dispatch

`ExpSmall ω`: for some `T > 0`, `liminf_{ε → 0} ω(ε) exp(Tω(ε)/ε) = 0`.

* `s` : `ε e^T → 0`. `s log(1/s)`: `ε^{1-T} log(1/ε) → 0` for `T < 1`.
* **For a concave `ω` it implies Osgood.** `λ = ω(ε)/ε`. For `s ≥ ε`, `ω(s) ≤ (s/ε)ω(ε) = λs`, so `∫_ε^r ds/ω ≥ log(r/ε)/λ`. The predicate gives, for infinitely many `ε`, `ελe^{Tλ} ≤ 1`, so `λ ≤ max(1, log(1/ε)/T)`. So
  `∫₀^r ds/ω ≥ T` or so for every `r`: `1/ω` is not integrable.
* **For a modulus which is not concave it does not.** `ω(ε_n) = ε_n log(1/ε_n)/(2T)` for `ε_n = exp(-2^n)`, `ω = √s` but for the plateaus which this forces: the plateau of height `ε_nλ_n`, `λ_n = 2^n/(2T)`, is over an interval in `[0, ε_n]` and adds at most `1/λ_n = 2T/2^n` to `∫ds/ω`; then `ω` goes back to `√s` on `[ε_n, 2ε_n]`, which adds at most `1/λ_n`. The sum is finite. (By hand, not in Lean.)
  But a *function* of modulus `ω` has also the modulus `s + 2ω*`, `ω*(s) = inf_t (1 + s/t) ω(t)` (cut a segment in pieces of length `≤ t`), which is concave, and the same computation shows that `s + ω*` satisfies Osgood. So the theorem holds for each modulus with this predicate.
* `s log(1/s) log log(1/s)` satisfies Osgood and not the predicate.

## 5. The instance

`modulusMetric`, `-(du + (1-φ(u))dx)² + dx²`, `φ = min(ω(|u|),1)`: a null field is `φ∂_u + ∂_x`. `v(u,x) = e^{-x}Ψ(u)`, `Ψ(u) = exp(-∫_u^1 ds/φ)` for `u > 0`, `0` for `u ≤ 0`. `φΨ' = Ψ`, so `v` is a wave in one direction. `Ψ` is continuous at `0`
*because of* Osgood's condition, and increasing, so `Ψ' ≥ 0` is integrable. For `ω = s log(1/s)`, `Ψ(u) ~ c/log(1/u)`. If `ω(s)/s → ∞`, `φ ≥ 2s` near `0`, `Ψ(u) ≥ c√u`: `v` is not Lipschitz near `(0,x)`.
