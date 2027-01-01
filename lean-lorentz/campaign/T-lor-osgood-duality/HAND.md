# T-lor-osgood-duality: the proof redone by hand

Written before the Lean proofs. Steps 1, 2', 3' of HAND-0.md are correct; the precise form which goes to Lean is below.

Setting. H real Hilbert, V a real vector space, J, D : V → H linear, J injective. G(t) ∈ L(H), t ∈ [0,T], symmetric,
|G(t) - G(s)| ≤ ω(|t-s|), ⟨G Je, Je⟩ ≤ -c|Je|², ⟨G De, De⟩ ≥ c|De|². Waves: H = L²(B; R^{1+n}), V = C_c^∞(B), Je = (e,0), De = (0,∇e).

## 1. Scale
f' = Kω(f) + ε, f(0) = 0 on [0,T+1] (library), f ≤ r. Put δ(t) = f(t+1) on [0,T]. Then 0 < δ ≤ r, Kω(δ) ≤ δ' ≤ Kω(r) + ε. The inequality
δ' ≥ Kω(δ) is enough in steps 2 and 3. Extend to R as δ(0) exp ∫_0^t (δ'/δ)(clamp s) ds: C¹ and positive.

## 2. Mean in time
A(t) = δ^{-1} ∫_{t-δ/2}^{t+δ/2} G (G clamped to [0,T]). A is C¹, |A - G| ≤ ω(δ), and
A' = δ^{-1}[G(t+δ/2) - G(t-δ/2)] + (δ'/2δ)[(G(t+δ/2) - A) + (G(t-δ/2) - A)], so |A'| ≤ (1+δ')ω(δ)/δ ≤ 2ω(δ)/δ if δ' ≤ 1.
No smooth kernel; no property ω(2s) ≤ Cω(s). The constant 2 does not depend on K, if r is small (depending on K): order c, K, r.
Symmetry and the two signs are kept: they are closed convex conditions.

## 3. Galerkin
U ⊂ V of finite dimension. q = J*A(Jψ' + Dψ), m = -J*AJ > 0. First order system
ψ' = m^{-1}(J*ADψ - q),  q' = D*A(Jψ' + Dψ) + J*h,  (ψ,q) = 0 for t ≥ T. Linear, continuous coefficients. m^{-1}, J*AD are C¹ so ψ is C².
It says: (d/dt)⟨Ap, Je⟩ = ⟨Ap, De⟩ + ⟨h, Je⟩ for each e ∈ U, p = Jψ' + Dψ.
Energy: a = Jψ', b = Dψ, E = ½(-⟨Aa,a⟩ + ⟨Ab,b⟩). With e = ψ'(t): E' = ½⟨A'p,p⟩ - ⟨h,a⟩; the mixed terms ⟨Aa,Dψ'⟩ and ⟨AD ψ',a⟩ cancel by symmetry.
|p|² ≤ 2(|a|²+|b|²) ≤ (4/c)E. If |A'| ≤ (c/4)δ'/δ, which is K = 8/c: E' ≥ -½(δ'/δ)E - E - |h|²/(2c).
So e^t δ^{1/2} E has derivative ≥ -e^T r^{1/2} B²/(2c), and is 0 at T: |p(s)|² ≤ C_0 (r/δ(s))^{1/2}, C_0 = 2T e^T B²/c². No dependence on U.

## 4. Pairing
v = Σ c_i(t) e_i, c_i(0) = 0, P = gradient of v. Integrate d/dt⟨Ap, Jv⟩: ∫⟨Ap, P⟩ = -∫⟨h, Jv⟩ (at T, p = 0; at 0, v = 0).
Weak equation with the test function ψ cut off for t < 0: ∫⟨GW, p⟩ = 0. Hence
∫⟨h,w⟩ = ∫⟨h, w - Jv⟩ + ∫⟨Ap, W - P⟩ + ∫⟨(G - A)W, p⟩.
The first two tend to 0 when v → w, δ being fixed, as |p| ≤ C independent of U. The third:
∫ω(δ)²|p|² ≤ C_0 r^{1/2} ∫ (ω(r)/K) δ' δ^{-1/2} ≤ (2C_0/K) r ω(r), and Cauchy-Schwarz. Then r → 0. So ∫⟨h,w⟩ = 0 for each
continuous h with h = 0 for t ≥ T, and w = 0 a.e. T is not small.

## 5. Terms of lower order
Equation ∂_i(G^{ij}∂_j w) + b^i∂_i w + kw = 0: weak form ∫⟨GW,∇φ⟩ - ⟨W,BJφ⟩ - ⟨Cw,Jφ⟩ = 0; B of modulus ω in time, |C| ≤ γ, C only measurable in time.
Dual: (d/dt)(⟨Ap,Je⟩ - ⟨Je,B̃z⟩) = ⟨Ap,De⟩ - ⟨De,B̃z⟩ - ⟨C₁Je,z⟩ + ⟨h,Je⟩, z = Jψ, B̃ the mean of B at the scale δ, C₁ continuous in t, |C₁| ≤ γ.
F = E - ⟨b,B̃z⟩ + Λ|z|², Λ = β²/c + c/4, β = sup|B|. Then F ≥ (c/4)(|a|²+|b|²+|z|²) and
F' = ½⟨A'p,p⟩ - ⟨h,a⟩ - ⟨p,B̃'z⟩ - ⟨p,B̃a⟩ + ⟨C₁a,z⟩ + 2Λ⟨z,a⟩: only A', B̃' are large, both ≤ 2ω(δ)/δ; K = 32/c absorbs them.
The term C: for δ fixed, C₁ is chosen with ∫|(C - C₁)w|² as small as wished (means on [t,t+η], Lebesgue); then the bound of z at fixed δ is enough.
This is what the Lean proves; sections 3 and 4 are the case B = C = 0 (there K = 8/c would do).

## Remarks
* Order of the limits: V first, δ after. The bounds on |A|, |p| at fixed δ need not be uniform in δ.
* Change of time in step 0 (not done here): the modulus becomes C(ω(Ls) + s). Osgood's condition for ω(s) + s follows from that of ω when ω is nondecreasing.
* Agrees with the adversarial reading (ATTACK.md of this directory), written at the same time and read after the computation.
