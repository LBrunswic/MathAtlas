# T-loc-coupling-hull: the hand proof, redone

System (S), on ℝ × ℝ, c₁ < c₂: (∂ₜ + c₁∂ₓ)u = αv, (∂ₜ + c₂∂ₓ)v = βu. k = αβ, c_θ = c₁ + θ(c₂ - c₁).
The *feet* of p = (t,x): F(p) = the closed interval between x - c₁t and x - c₂t (t of any sign).

## 0. The planner's proof, checked

With t = ξ + η, x = c₂ξ + c₁η: ∂_η = ∂ₜ + c₁∂ₓ, ∂_ξ = ∂ₜ + c₂∂ₓ, so ∂_η u = αv, ∂_ξ v = βu: right. R(ξ,η) = Σ (kξη)^j/(j!)²
satisfies ∂_ξ∂_ηR = kR: the coefficient is j²/(j!)² = 1/((j-1)!)²: right. U = ∫∫R ψ solves ∂_ξ∂_ηU - kU = ψ, and the choice
v = U, u = ∂_ξU/β (β ≠ 0) solves (S) off supp ψ: right. So the proof is right. It gives a solution with a source in the disc.
I take another form, without source, which is stronger and has one integral in place of two.

## 1. The solution, without source

Φ_m(z) = Σ_j z^j/(j!(j+m)!). Φ_m' = Φ_{m+1}, and Φ₁ + zΦ₂ = Φ₀ (coefficient: 1/(j!(j+1)!) + 1/((j-1)!(j+1)!) = (1+j)/(j!(j+1)!)).
For h smooth on ℝ, with z = kt²θ(1-θ), which is kξη at the foot of parameter θ:

    W(t,x) = ∫₀¹ t Φ₀(z) h(x - t c_θ) dθ,      V(t,x) = h(x - c₂t) + k ∫₀¹ t²θ Φ₁(z) h(x - t c_θ) dθ.

Let H = h(x - t c_θ). (∂ₜ + c₁∂ₓ)H = -θ(c₂-c₁)h', ∂_θH = -t(c₂-c₁)h', (∂ₜ + c₂∂ₓ)H = (1-θ)(c₂-c₁)h'.

* (∂ₜ+c₁∂ₓ)(tΦ₀H) = Φ₀H + 2zΦ₁H + Φ₀θ∂_θH = kt²θΦ₁H + ∂_θ(θΦ₀H), since ∂_θ(θΦ₀) = Φ₀ + θ(1-2θ)kt²Φ₁ and
  2z - θ(1-2θ)kt² = kt²θ. So (∂ₜ+c₁∂ₓ)W = V.
* (∂ₜ+c₂∂ₓ)(t²θΦ₁H) = 2tθ(Φ₁+zΦ₂)H - tθ(1-θ)Φ₁∂_θH = t(Φ₁+zΦ₂)H - ∂_θ(tθ(1-θ)Φ₁H) = tΦ₀H - ∂_θ(…), since
  ∂_θ(θ(1-θ)Φ₁) = (1-2θ)(Φ₁+zΦ₂). The boundary terms are 0. So (∂ₜ+c₂∂ₓ)V = kW.

Hence (αW, V) solves (S) on the whole of ℝ × ℝ, for all α, β; its initial condition is (0, h). W does not change when c₁ and c₂ are exchanged
(θ ↦ 1-θ), so (V*, βW) solves (S) too, V* being V with the speeds exchanged; its initial condition is (h, 0).
If supp h ∩ F(p) = ∅, both are 0 at p.

## 2. Not 0 at a given event

Let t ≠ 0, O ⊂ ℝ open, and let O meet the interior of F(p). θ ↦ Φ₀(kt²θ(1-θ)) is analytic and is 1 at θ = 0: its zeros are isolated (k < 0
included). So there is θ₁ ∈ ]0,1[ with s = x - t c_{θ₁} ∈ O and Φ₀ ≠ 0 at θ₁, hence of constant sign near θ₁. As t(c₂-c₁) ≠ 0, take h ≥ 0 a hump
with h(s) = 1 and support in O and so near s that the sign of Φ₀ is constant where H ≠ 0: then W(p) ≠ 0. If α ≠ 0 use the first pair, if
β ≠ 0 the second one. So the solution is not 0 *at* p itself: better than « near p ».

## 3. Finite speed

Let T be the triangle {p - r(1,c_θ): 0 ≤ r ≤ s, θ ∈ [0,1]}, w a C¹ solution near T, 0 on the base r = s. Then w(p) = 0: T is stable when one goes back along
(1,c₁) and (1,c₂) down to the base. Let M be the maximum of max(|u|,|v|)e^{-λ(time above the base)} on T. Integrating along the two lines,
M ≤ M max(|α|,|β|)/λ ≤ M/2 for λ = 2max(|α|,|β|)+1. So M = 0. The same for t < 0, by (t,x) ↦ (-t,-x), which changes (α,β) to (-α,-β).

*Consequence.* S ⊂ ℝ closed. Every solution which is 0 on {0}×S is 0 at p iff
* F(p) ⊂ S, if (α,β) ≠ 0 (if F(p) ⊄ S, the open set ℝ\S meets the interior of F(p), or t = 0: 2);
* the two end points of F(p) are in S, if α = β = 0 (u = f(x-c₁t), v = g(x-c₂t)).

And the influence of the origin is {p : 0 ∈ F(p)} (the hull, past and future) in the first case, and the two lines in the second one.

## 4. Domination

Let P be a closed cone field on ℝ × ℝ, constant or not, and w₀ any solution.
* *If (1,c₁), (1,c₂) ∈ C(p) for all p, its causality dominates at w₀.* C(p) contains the hull. On a ball U around p, the y ≤_U p for the hull are the points of the
  past triangles. If the difference D is 0 near each of these y ≠ p, it is 0 near the base of a small triangle at p (compact), so on the bases of the triangles of
  the q near p, hence at q by 3.
* *If w₀ is determined by the past and t increases along C(p), then (1,c₁), (1,c₂) ∈ C(p).* Assume (1,c₁) ∉ C(p). As C(p) is a convex cone, all its vectors have a
  slope > c₁, or all < c₁ (two slopes on both sides give (1,c₁)). Take h(s) = exp(-1/s) for s > 0, 0 elsewhere. The pair (V*,βW) is 0 for t ≥ 0, x ≤ c₁t, and at
  (t₀, c₁t₀ + s), s > 0, its first member is h(s) + k∫t₀²(1-θ)Φ₁h(s - t₀(c₂-c₁)θ)dθ ≥ h(s)(1 - |k|t₀² sup|Φ₁|) > 0 for t₀ small, as h is increasing. Translated to p, it
  crosses the hypersurface x - c₁t = const, which is a strict time function of C(p) in the first case. By (t,x) ↦ (-t,-x), the same for the second case. By
  x ↦ -x and the exchange of u and v, the same for c₂.

No coupling is used. So: **with or without coupling, the causality of P dominates iff each cone contains (1,c₁) and (1,c₂), hence the (1,c), c₁ ≤ c ≤ c₂.** The slowest
causality does not see the coupling: a cone is convex, and the two half-lines already generate the hull.

## 5. So what does « coupling fills the hull » say?

It is about the influence and the domains, in 3: the domain on which the data on {0}×S determine the solution is {F(p) ⊂ S}, which is the
domain D⁺ ∪ D⁻ of the hull, iff there is a coupling; otherwise it is the intersection of the two domains, which can be larger if S is not convex (S = {-1,1}, speeds -1 and 1, the event (1,0)). For S an interval the two are equal.
D⁺ ∪ D⁻ of {0}×S for the hull is {F(p) ⊂ S}: ⊃ because the slice is a Cauchy surface of the hull, and ⊂ by domination, applied to a coupled system, and 3.
