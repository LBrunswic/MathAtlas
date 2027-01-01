# T-lor-osgood-classical: the proof by hand, with the constants

Theorem B of `T-lor-osgood-duality/ATTACK.md`, non-divergence form, redone. Every step holds. The proof below is not the one of ATTACK.md, §5, line by line:
it has no coordinates, no function √F, no derivative under an integral and no Grönwall.

## The proof in one page (by the auditor, AUDIT-1)

Statement. a^{ij} symmetric, |a(x)-a(y)| <= Cω(|x-y|) near p, ∫_0 ds/ω = ∞, φ in C^1, a(p)(dφ_p,dφ_p) < 0, a(p)(q,q) > 0 for q ≠ 0 orthogonal to dφ_p. w in C^2, |a^{ij}w_ij| <= B(|dw|+|w|), w = 0 where φ < φ(p). Then w = 0 near p.
1. s = φ-φ(p)+|x-p|^2, ds_p = dφ_p. u = χw, χ = 1 near p, χ of small compact support. On supp u: φ >= φ(p), so s >= |x-p|^2 >= 0, and there is σ > 0 such that u = w near each point of supp u with s < σ. So |a^{ij}u_ij| <= B(|du|+|u|) where s < σ; elsewhere a^{ij}u_ij is only bounded. U = (du,u), N = sup|d²u|.
2. Scale. δ' = Kω(δ)+ε, δ(0) = ε. Osgood: for K and T fixed, δ -> 0 uniformly on [0,T] as ε -> 0. Take ε small enough, depending on K, for δ' <= 1.
3. ã(x) = mean value of a at the scale d = δ(s(x)) around x. Then |ã-a| <= Cω(d), and |dã| <= C'ω(d)/d: the kernel has total mass 1, so a may be replaced by a-a(x) under the integral; the derivative in d and in x costs 1/d; and |d(δ∘s)| <= sup|ds|. So C' does not depend on K.
4. Energy. X = a(p)dφ_p; A(U,U) = 2(Xu)ã∇u - (ã(du,du)+u^2)X. Near p, ds(A(U,U)) >= c|U|^2: this is the signature at p, and continuity in (ã,ds). Also
   div A(U,U) = 2(Xu)ã^{ij}u_ij + O(|dã||U|^2) + O(|U|^2): the second derivatives enter only by ã^{ij}u_ij, by the symmetry of ã and of d²u.
5. J = e^{-Λs}δ(s)^{-1}A(U,U), of class C^1, with compact support. Where s < σ, ã^{ij}u_ij = a^{ij}u_ij + O(ω(d)|d²u|), so
   div J <= e^{-Λs}d^{-1}{ -(Kω(d)/d + Λ)c|U|^2 + C'(ω(d)/d)|U|^2 + C_1|U|^2 + C_2 ω(d)|d²u||U| }.
   C_2 ω(d)|d²u||U| <= (ω(d)/d)|U|^2 + (C_2^2/4)ω(d) d |d²u|^2. Choose Kc >= C'+1, then Λc >= C_1+1:
   div J <= -e^{-Λs}d^{-1}|U|^2 + (C_2^2/4)e^{-Λs}ω(d)|d²u|^2.   (1)
   The factor d cancels the weight 1/d: this is the whole point. d²u bounded (or only in L²) is used here only.
6. Where s >= σ: the good terms keep their sign, and d >= δ(σ), so div J <= E e^{-Λσ}/δ(σ), with E independent of K, Λ, ε.   (2)
7. ∫div J = 0. Multiply by δ(σ)e^{Λσ}; for s < σ, δ(σ)/d >= 1:  ∫_{s<σ} e^{Λ(σ-s)}|U|^2 <= E vol(supp u) + C_3 e^{Λσ}ω(δ(T))N^2 vol(supp u).
   ε -> 0 with Λ fixed: the last term goes. Then Λ -> ∞: U = 0 where s < σ, a neighbourhood of p. QED
Order of the constants: u, σ, N, c, C, C', C_1, C_2, E; K; Λ; ε. No Grönwall: the loss exp(C'∫ω(δ)/δ) <= (δ(T)/δ(0))^{C'/Kc} is paid by the weight 1/δ itself, since δ' >= Kω(δ). For ω(s) = s it is the usual proof.
If Osgood's condition fails, only step 2 fails: δ(σ) keeps a positive lower bound, and C_3 e^{Λσ}ω(δ) does not go to 0.

**One neighbourhood for all the solutions.** Near p each point satisfies the hypotheses with s = φ-φ(p)+|x-p|². Let σ = min |x-p|² on the sphere |x-p| = r, r small. If w(x) ≠ 0, |x-p| < r and s(x) < σ,
let q be a minimum of s on supp w ∩ B̄(p,r). Then s(q) < σ, so |q-p| < r, and w = 0 near q where s < s(q). The theorem at q gives w = 0 near q: contradiction. So Ω' = {s < σ} ∩ B(p,r).

**The Cauchy problem on one side.** w ∈ C² on H = {t ≥ 0}, up to t = 0; a, and the inequality, on H only; w = ∂_t w = 0 on {t = 0}. There dw = 0, and the tangential derivatives of dw vanish, so
∂²w = ζ dt⊗dt by symmetry, and a^{00}ζ = 0. So the extension of w by 0 is C². Extend a by the projection on H along ∂_t: it is Lipschitz, with a constant K, so the modulus is Cω(Kr), and ω(Kr) satisfies Osgood's
condition. Apply the theorem. (Lean: `OneSided`.)

The rest of this file is the same proof in more detail, with all the constants.

## Statement

V real normed, dim V < ∞; Z real normed, dim Z < ∞. G : V → (V* → V), symmetric near p, |G(x) - G(y)| ≤ C ω(|x-y|) near p (all directions), ω a modulus (continuous, nondecreasing,
ω(0) = 0, ω > 0 after) with ∫₀ ds/ω = ∞. φ of class C¹ near p, σ := dφ_p, σ(G(p)σ) < 0, and q(G(p)q) > 0 for q ≠ 0 with q(G(p)σ) = 0.
w : V → Z of class C² near p, |∑ G^{ij}∂_i∂_j w| ≤ B (|dw| + |w|) near p, w = 0 where φ < φ(p), near p. **Then w = 0 near p.**

No step 0: the mollification is isotropic in V, so no coordinates are needed, and φ may be C¹ only (ATTACK.md needed a lens).

## 1. The weight function and the cut-off

ρ(x) = |x-p|² (Euclidean norm), s = φ - φ(p) + ρ. ds_p = σ. X := G(p)σ. U := (du, u).
For a symmetric tensor H let A_H(U,U) ∈ V be the energy current 2 (du X) H du - (H(du,du) + u²) X (sum over the components of u).
- Coercivity: there are c, ρ₀ > 0 and a ball Q = B(p,R) with ds_x(A_H(U,U)) ≥ c|U|² for x ∈ Q, |H - G(p)| < ρ₀. (At p it is the signature; then continuity in (x,H).)
- R small: on Q all the hypotheses hold, and |G - G(p)| ≤ ρ₀/2.
- χ = 1 on B(p,R/4), support B̄(p,R/3). u := χ w, C² with compact support, u = 0 where φ < φ(p), so s ≥ 0 on supp u.
  σ₀ := min of ρ on B̄(p,R/3) \ B(p,R/4), > 0. So at a point of supp u, either s ≥ σ₀, or u = w near the point and the inequality holds.
Let N₁ = sup|U|, N₂ = sup|∂²u|: finite, since u ∈ C² has compact support.

## 2. Scale and mollification

T ≥ σ₀, T ≥ sup_{supp u} s. For K > 0 and r > 0, Osgood's lemma gives δ ∈ C¹, δ > 0, and on [0,T]: δ ≤ r, Kω(δ) ≤ δ' ≤ Kω(δ) + r.
For r ≤ r₀(K): δ' ≤ 1. δ is nondecreasing on [0,T].
η ≥ 0 smooth, ∫η = 1, support in B(0,1/2). H(d,x) = ∫ d^{-N} η((x-y)/d) G(y) dy. It is C¹ for 0 < d < 1. If |G - G(x)| ≤ M on B(x,d):
  |H(d,x) - G(x)| ≤ M, |DH(d,x)| ≤ C_M M/d (D in (d,x) together).
[H(d',x') - H(d,x) = ∫ (k_{d'}(x'-y) - k_d(x-y)) (G(y) - G(x)) dy; for (d',x') near (d,x) the integrand lives in B(x,d); k_{d'}(u') = d^{-N} k_{d'/d}(u'/d), and k is Lipschitz
 with a constant L on [1/2,2] × B̄(0,2). So the difference is ≤ L d^{-N} (|(d',x')-(d,x)|/d) M vol B(x,d). C_M = L vol B(0,1), which depends on V and η only.]
G̃(x) := H(δ(s(x)), x). With d = δ(s(x)), ϖ = ω(d), M₁ = sup|ds|:
  |G̃ - G| ≤ Cϖ,   |DG̃| ≤ C_M C (1 + M₁) ϖ/d   (because |δ'| ≤ 1).
This constant does not depend on K: this is the order of choice of ATTACK.md, §1. G̃ is symmetric. For Cω(r) < ρ₀/2, |G̃ - G(p)| < ρ₀.

## 3. The inequality at each point

A := A_{G̃}. For a weight W = e^{-S}, div(W A(U,U)) = W·Br,
  Br = - dS(A(U,U)) + 2 tr(A(U, ∂U)) + tr(∂A)(U,U),    S = log δ(s) + Λs,   dS = (δ'/δ + Λ) ds.
- dS(A(U,U)) ≥ (Kϖ/d + Λ) c|U|².
- tr(∂A)(U,U) ≤ C₁ (ϖ/d)|U|², C₁ = |tr| C_Φ C_M C (1+M₁), C_Φ the derivative of H ↦ A_H. **C₁ depends neither on K, nor on Λ, nor on r.**
- 2 tr(A(U,∂U)) = 2∑(du X · ∑G̃^{ij}u_ij - u · du X): the second derivatives enter by ∑G̃^{ij}u_ij only, which is ∑G^{ij}u_ij + ∑(G̃-G)^{ij}u_ij. So
  where s < σ₀: ≤ C₄|U|² + bϖ|U|, with b = 2Λ_Z|X|K_c C N₂, C₄ = 2Λ_Z|X|(2B+1);  on supp u: ≤ E, with E = 2Λ_Z|X|N₁(K_c(|G(p)|+ρ₀)N₂ + N₁).
K := (C₁+1)/c, Λ ≥ (C₄+1)/c. Since (ϖ/d)|U|² - bϖ|U| + (b²/4)ϖd = (ϖ/d)(|U| - bd/2)² ≥ 0:
  **where s < σ₀: Br ≤ -|U|² + (b²/4) ϖ d;   on supp u: Br ≤ E.**

## 4. The end

d₀ := δ(σ₀) ≤ r ≤ 1. Multiply by e^{Λσ₀}d₀: W = (d₀/d) e^{Λ(σ₀-s)}. Where s ≥ σ₀: d ≥ d₀, W ≤ 1. Where s < σ₀: W ≥ e^{Λ(σ₀-s)}, and W (b²/4)ϖd ≤ (b²/4) ω(r) e^{Λσ₀} ≤ 1 for r ≤ r₁(Λ).
Hence div(W A(U,U)) ≤ (E+1) 1_{supp u} - e^{Λ(σ₀-s)}|U|² 1_{s<σ₀}. The integral of the left side is 0. So
  ∫_{s<σ₀} e^{Λ(σ₀-s)} |U|² ≤ (E+1) vol(supp u),  for every Λ large. Λ → ∞: U = 0 where s < σ₀, a neighbourhood of p. □

Order of the constants: c, ρ₀, Q; u, σ₀, N₁, N₂, M₁, T; C₁; K; C₄, b, E; Λ; r; δ.

## What is different from ATTACK.md, §5

- There: y = √F, exponent θ = A/(2cK) < 1/2, and ∫ω(δ)²(δ_T/δ)^{2θ} by Cauchy-Schwarz. Here the weight is 1/δ on the energy (θ = 1/2 for √F), and it is enough, for u ∈ C² and also for u ∈ H²:
  ω(δ)|∂²u||U|/δ ≤ (ω(δ)/δ²)|U|² + ω(δ)|∂²u|²/4. The first term is absorbed, and ∫ω(δ)|∂²u|² ≤ ω(δ(T))‖∂²u‖² → 0. So the same argument gives the theorem for u ∈ H²_loc, by hand only: the current is
  then in W^{1,1} with compact support, and its divergence still has integral 0. The Lean is for u ∈ C². (An earlier version of this file said that H² needs θ < 1/2: that was wrong.)
- The modulus is used in all directions (the operator is not in divergence form: ∂_xG̃ enters). Divergence form with a modulus along one direction: not here; it is the theorem of the other closers.

## The quasilinear equation

∑G^{ij}(x,u,du)u_ij = F(x,u,du), u, v two C² solutions, h = v - u: ∑G^{ij}(x,u,du)h_ij = [F(v) - F(u)] - ∑[G(x,v,dv) - G(x,u,du)]^{ij} v_ij = O(|dh| + |h|), v_ij bounded near p.
Coefficients of u: x ↦ G(x,(u,du)(x)) has the modulus C(ω(r) + r), since (u,du) ∈ C¹. Needed: **ω Osgood ⟹ ω(r) + r Osgood.**
Proof: suppose 1/(ω+r) integrable at 0. If ω(r₀) ≤ r₀, then on [r₀/2,r₀], ω + r ≤ 2r₀, so ∫_{r₀/2}^{r₀} dr/(ω+r) ≥ 1/4; this is impossible for r₀ small. So ω(r) > r near 0, 1/ω ≤ 2/(ω+r), integrable. Contradiction. □

## The contrast below Osgood's condition

`Lorentz.RoughWaves.exists_wave_not_dominated`: n = 1, divergence form `d*du = 0`, and u ∈ W^{1,1} (H¹ under a stronger condition), not Lipschitz; for the same metric the cones do dominate among the C¹ solutions
(`coneCausality_dominates_contDiff`). So it is **not** a counterexample for C² solutions, and it says nothing of the sharpness of the theorem above.
