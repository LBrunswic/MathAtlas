# rudolf2018perturbation — Perturbation theory for Markov chains via Wasserstein distance

Daniel Rudolf, Nikolaus Schweizer
Bernoulli 24 (4A) (2018) · doi:10.3150/17-bej938 · arXiv:1503.04123 · `pdf/rudolf2018perturbation.pdf` — **the archived file is arXiv v3 (23 Feb 2017, "Submitted to Bernoulli")**; the journal version was not compared.

**Tier: T2** — peer-reviewed (Bernoulli) with complete short proofs and a sharpness example. It is widely cited in approximate-MCMC work (148 citations per metadata), but nothing in this KB reproduces it. The archived text is the preprint, and it has two theorem-number slips (see Limitations).
**Relevance: 1** — Q6 (perturbation when α is near constant): the result is **negative for EGF**. Every theorem assumes a contraction coefficient τ(Pⁿ) ≤ Cρⁿ (Wasserstein) or V-uniform ergodicity (total variation). EGF's atomic, λ-preserving kernels violate both for every n (reader's derivation below). There is no L² version. The paper's value here is its perturbation identity, which the reader transcribes into L²(λ) below.
**Read:** full text (arXiv v3, 31 pp.; §4.3, the noisy Langevin application, skimmed)

## Summary
The paper bounds the distance between the n-step laws of an ideal chain P and a perturbed chain P̃. It assumes only that the ideal chain is **Wasserstein ergodic**: τ(Pⁿ) ≤ Cρⁿ with ρ < 1, where τ(P) = sup_{x≠y} W(δ_xP, δ_yP)/d(x, y) is the generalised Dobrushin coefficient. It also assumes that the **perturbed** chain has a Lyapunov function, P̃Ṽ ≤ δṼ + L. Theorem 3.1 gives W(p_n, p̃_n) ≤ C(ρⁿW(p₀, p̃₀) + (1 − ρⁿ)γκ/(1 − ρ)), with γ = sup_x W(δ_xP, δ_xP̃)/Ṽ(x) and κ = max{p̃₀(Ṽ), L/(1 − δ)}. Corollary 3.1 bounds the distance between stationary laws. Corollary 3.2 is the case Ṽ ≡ 1, which reduces to Mitrophanov's total-variation bound under the trivial metric. Section 3.2 transfers these results to V-uniformly ergodic chains: Corollaries 3.3–3.4 via the identity ‖µ − ν‖_V = W_{d_V}(µ, ν). Theorem 3.2 handles a perturbation controlled only in total variation, at the price of a γ log(1/γ) rate. Applications: an AR(1) model, where the |α − α̃| dependence is shown sharp, approximate Metropolis–Hastings and noisy Langevin.

## Key points
- [V] Setting: G Polish. d is a lower semi-continuous metric, possibly different from the Polish one. W is the 1-Wasserstein distance with Kantorovich–Rubinstein duality (2.1). τ(P) = sup_{x≠y} W(δ_xP, δ_yP)/d(x, y) is the "generalized ergodicity coefficient", a generalised Dobrushin coefficient, and it lower-bounds Ollivier's coarse Ricci curvature (§2).
- [V] Proposition 2.1: τ is submultiplicative, and W(νP, µP) ≤ τ(P)W(ν, µ). If τ(P^{n₀}) < 1 for some n₀, τ(Pⁿ) decays exponentially (§2).
- [V] Remark 2.1, trivial metric d = 2·1_{x≠y}: W is the TV norm and τ₁(P) = ½ sup_{x≠y}‖δ_xP − δ_yP‖_tv ≤ sup_x‖δ_xP − π‖_tv. If π is atom-free, ‖δ_y − π‖_tv = 2 and ½ sup_x‖δ_xP − π‖_tv ≤ τ₁(P). Uniform ergodicity gives τ₁(Pⁿ) ≤ Cρⁿ (§2).
- [V] Assumption 2.1 (Wasserstein ergodicity): τ(Pⁿ) ≤ Cρⁿ with ρ ∈ [0, 1) and C ∈ (0, ∞). Under it, W(p_n, π) ≤ CρⁿW(p₀, π) (§2).
- [V] Theorem 3.1 (Wasserstein perturbation bound). Assume Assumption 2.1 and a Lyapunov function Ṽ ≥ 1 of P̃ with P̃Ṽ ≤ δṼ + L. Then W(p_n, p̃_n) ≤ C[ρⁿW(p₀, p̃₀) + (1 − ρⁿ)γκ/(1 − ρ)]. The proof rests on the telescoping identity p̃_n − p_n = (p̃₀ − p₀)Pⁿ + Σ_{i<n} p̃_i(P̃ − P)P^{n−i−1} (§3.1).
- [V] Corollary 3.1 (stationary laws): W(π, π̃) ≤ (γC/(1 − ρ))·(L/(1 − δ)), if W(π, π̃) < ∞, which holds for a bounded metric. Corollary 3.2 (Ṽ ≡ 1): W(p_n, p̃_n) ≤ C[ρⁿW(p₀, p̃₀) + (1 − ρⁿ)γ/(1 − ρ)] with γ = sup_x W(δ_xP, δ_xP̃). With the trivial metric this is essentially Mitrophanov's [33, Thm 3.1] (§3.1).
- [V] Section 3.2. Geometric ergodicity is ‖Pⁿ(x, ·) − π‖_tv ≤ C(x)ρⁿ for π-a.e. x. V-uniform ergodicity is ‖Pⁿ(x, ·) − π‖_V ≤ CV(x)ρⁿ. By Lemma 3.1 (Hairer–Mattingly), ‖µ − ν‖_V = W_{d_V}(µ, ν) with d_V(x, y) = (V(x) + V(y))1_{x≠y}. Corollaries 3.3–3.4 rerun Theorem 3.1 in V-norm; Corollary 3.4 needs γ + δ < 1 (§3.2).
- [V] Theorem 3.2 (TV-controlled perturbation of a V-uniformly ergodic chain). For γ ∈ (0, e⁻¹), ‖p_n − p̃_n‖_tv ≤ Cρⁿ‖p₀ − p̃₀‖_Ṽ + (κ e/(1 − ρ))(2C(L + 1))^{1/log(γ⁻¹)}γ log(γ⁻¹). The proof interpolates with exponents r = 1 + 1/log γ and s = 1/log(γ⁻¹) (§3.2). [P] The exponent layout is garbled in the extraction; the quoted fragments match this reading.
- [V] Remark 3.9: the quantity γ = ‖P − P̃‖_{B₁→B_Ṽ} is the Keller–Liverani-type perturbation assumption (ref. [22]) (§3.2).
- [V] AR(1) model X_n = αX_{n−1} + Z_n: W(δ_xP_α, δ_yP_α) ≤ |α|d(x, y), so τ(P_αⁿ) ≤ |α|ⁿ. The stationary bound (4.4) has a |α − α̃| dependence that "cannot be improved in general" (§4.1).
- [V] Motivation: exponential convergence implies robustness to perturbations ("fast convergence to stationarity implies insensitivity to perturbations"). The uniformly ergodic setting of Mitrophanov is too restrictive on non-compact spaces (§1).
- [P] **For EGF, Assumption 2.1, uniform ergodicity and V-uniform ergodicity all fail, for every n** (reader's derivation; the paper does not discuss deterministic or isometric moves).
  - (a) Trivial metric: δ_xPⁿ lives on the countable orbit Γx. Choosing y ∉ Γx gives disjoint supports, so τ₁(Pⁿ) = 1. Equivalently, by Remark 2.1 with an atom-free stationary law, ‖δ_xPⁿ − π‖_tv = 2.
  - (b) V-norms: ‖Pⁿ(x, ·) − π‖_V ≥ ‖Pⁿ(x, ·) − π‖_tv = 2 for atom-free π, so CV(x)ρⁿ ≥ 2 for every n, which is impossible. Geometric ergodicity fails everywhere.
  - (c) Any metric d for which every Φ_i is an isometry: W(δ_xP_αⁿ, δ_yP_αⁿ) ≥ d(x, y) for y close to x, so τ(P_αⁿ) ≥ 1. This covers rotations of S² with the geodesic metric and translations of 𝕋^d with the flat metric, for constant or place-dependent α. The test-function proof is under Relevance (vi).

## Verified quotes
> "arXiv:1503.04123v3 [stat.CO] 23 Feb 2017" — p.1

> "We prove powerful and flexible bounds on the distance of the nth step distributions of two Markov chains when one of them satisfies a Wasserstein ergodicity condition." — p.1, abstract

> "The focus on uniformly ergodic Markov chains is rather restrictive, especially for high-dimensional, non-compact state spaces such as Rm ." — §1

> "Our perturbation bounds, and earlier ones in [32, 33], establish a direct connection between an exponential convergence property for Markov chains and their robustness to perturbations." — §1

> "In particular, fast convergence to stationarity implies insensitivity to perturbations in the transition probabilities." — §1

> "Let d be a metric, possibly different from the one which makes the space Polish, which is assumed to be lower semi-continuous with respect to the product topology of G." — §2

> "we define the generalized ergodicity coefficient of transition kernel P . This coefficient can be understood as a generalized Dobrushin ergodicity coefficient, see [8, 9]." — §2

> "Finally, τ (P ) also provides a lower bound of the coarse Ricci curvature of P introduced in [34]." — §2

> "W (νP, µP ) ≤ τ (P ) W (ν, µ)" — §2, Prop. 2.1

> "By applying the triangle inequality of the total variation norm we obtain τ1 (P ) ≤ supx∈G kδx P − πktv ." — §2, Remark 2.1

> "If additionally π is atom-free, i.e., π({y}) = 0 for all y ∈ G, we have kδy − πktv = 2." — §2, Remark 2.1

> "An immediate consequence of the uniform ergodicity is that τ1 (P n ) ≤ Cρn ." — §2, Remark 2.1

> "Also note that if there is an n0 ∈ N for which τ (P n0 ) < 1 we have by the submultiplicativity, see Proposition 2.1, that τ (P n ) converges exponentially to zero." — §2

> "Assumption 2.1 (Wasserstein ergodicity)." — §2

> "W (pn , π) ≤ Cρn W (p0 , π)." — §2

> "Theorem 3.1 (Wasserstein perturbation bound). Let Assumption 2.1 be satisfied with the numbers C ∈ (0, ∞) and ρ ∈ [0, 1), i.e., τ (P n ) ≤ Cρn . Assume that there are numbers" — §3.1

> "δ ∈ (0, 1) and L ∈ (0, ∞) and a measurable Lyapunov function Ve : G → [1, ∞) of Pe such that" — §3.1, Thm 3.1

> "(PeVe )(x) ≤ δ Ve (x) + L." — §3.1, (3.1)

> "W (pn , pen ) ≤ C ρn W (p0 , pe0 ) + (1 − ρn )" — §3.1, (3.2)

> "By induction one can show that" — §3.1, proof of Thm 3.1

> "pei (Pe − P )P n−i−1 ," — §3.1, (3.3)

> "Notice that the existence of a Lyapunov function satisfying (3.1) is weaker than assuming Ve -uniform ergodicity of Pe since it is not associated with a small set condition." — §3.1, Remark 3.1

> "In particular, the condition is satisfied for any Pe with the trivial choice Ve (x) = 1 for all x ∈ G, see Corollary 3.2." — §3.1, Remark 3.1

> "Corollary 3.1. Let the assumptions of Theorem 3.2 be satisfied." — §3.1

> "W (π, π e) ≤ L γC · . 1−ρ 1−δ" — §3.1, (3.5)

> "which leads to κ ≤ L/(1 − δ) and finishes the proof." — §3.1, proof of Cor. 3.1

> "It may seem artificial to assume W (π, π e) < ∞ but this is needed for the limit argument in the proof." — §3.1, Remark 3.2

> "γ := sup W (δx P, δx Pe)." — §3.1, Cor. 3.2

> "For the trivial metric d(x, y) = 2·1x6=y the last corollary states essentially the result of [33, Theorem 3.1], where instead of the general Wasserstein distance the total variation distance is used." — §3.1, Remark 3.3

> "A transition kernel P with stationary distribution π is called geometrically ergodic if there is a constant ρ ∈ [0, 1) and a measurable function C : G → (0, ∞) such that for π-a.e. x ∈ G we have" — §3.2

> "kµ − νkV = WdV (µ, ν)," — §3.2, Lemma 3.1

> "kP n (x, ·) − πkV ≤ CV (x)ρn ," — §3.2, Cor. 3.3

> "If γ + δ < 1, then" — §3.2, Cor. 3.4

> "Then, for γ ∈ (0, exp(−1)) we have" — §3.2, Thm 3.2

> "(2C(L + 1))log(γ ) γ log(γ −1 )." — §3.2, Thm 3.2, (3.18)

> "From the proof of Theorem 3.2 we know that" — §3.2, proof of Thm 3.2

> "For γ ∈ (0, exp(−1)), we can choose the numbers r = 1 + log(γ)−1 and s = log(γ −1 )−1 ." — §3.2, proof of Thm 3.2

> "This condition appears in [13, Theorem 1, condition (2)] and is an assumption introduced by Keller and Liverani, see [22]." — §3.2, Remark 3.9

> "|αx − z − αy + z| dµ(z) ≤ |α| |x − y| = |α| d(x, y)," — §4.1

> "W (πα , παe ) ≤ |α − α e| (1 − |α|)(1 − |e α|)" — §4.1, (4.4)

> "The dependence on |α − α e| in the previous inequality cannot be improved in general." — §4.1

## Methods and evidence
- Data / setting: general Polish state spaces. The applications are AR(1) on ℝ, Metropolis–Hastings with approximate acceptance probabilities, and noisy Langevin for Gibbs random fields.
- Baselines: Mitrophanov 2005 (uniformly ergodic, TV, ref. [33]); Pillai–Smith (Wasserstein with exit sets, ref. [35], compared in Table 1); Shardlow–Stuart 2000 (ref. [41]); Ferré–Hervé–Ledoux 2013 (ref. [13]); Keller–Liverani 1999 (ref. [22]).
- Evaluation: proofs. Sharpness is shown only for the AR(1) dependence on |α − α̃|. Constants are explicit throughout.
- Artifacts: none.

## Limitations and caveats
- **Hypotheses never hold for deterministic moves of a non-atomic space.** Both routes need a contraction coefficient below 1 for some power of P: τ(Pⁿ) ≤ Cρⁿ, or V-uniform ergodicity. EGF's kernels Kⁿ(x, ·) are finitely supported on the orbit of x, so τ₁(Pⁿ) = 1 and ‖Pⁿ(x, ·) − π‖_V ≥ 2. For isometries, τ(Pⁿ) ≥ 1 in the invariant metric. The paper does not consider such chains.
- No L² or spectral statement. The paper never mentions L², reversibility or the spectral gap except through references (e.g. ref. [18], Hairer–Stuart–Vollmer).
- Theorem-number slips in the arXiv v3 text (quoted). Corollary 3.1 says "Let the assumptions of Theorem 3.2 be satisfied", but it rests on Theorem 3.1: its bound is in W and uses Ṽ and κ. The proof of Theorem 3.2 opens with "From the proof of Theorem 3.2", meaning Theorem 3.1. Neither affects a result.
- The abstract's claims (bounds under Wasserstein ergodicity, geometric ergodicity under weak assumptions, sharpness for AR(1)) match Theorems 3.1–3.2 and §4.1. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(v) Q5 invariant measures.** In the paper: only Cor. 3.1 and Remark 3.7, which bound the distance between two stationary laws when **both exist**. No existence or absolute-continuity statement. For EGF the hypotheses fail; see (vi).
- **(vi) Q6 gaps and perturbation.**
  - *What applies*: nothing directly. Assumption 2.1 fails for EGF.
  - **Test-function proof (reader) that τ(P_αⁿ) ≥ 1 when every Φ_i is a d-isometry.**
    - Fix n and x, and let S_x = {Φ_w x : |w| = n} and η = the minimum distance between distinct points of S_x.
    - For y with ε = d(x, y) < η/2, put S_y = {Φ_w y : |w| = n} and f(z) = min(d(z, S_y), ε). Then f is 1-Lipschitz, vanishes on supp δ_yP_αⁿ ⊂ S_y, and equals ε on supp δ_xP_αⁿ ⊂ S_x.
    - To see the last claim, take words w, w′. Either Φ_{w′}x = Φ_w x, and then d(Φ_w x, Φ_{w′}y) = d(Φ_{w′}x, Φ_{w′}y) = ε. Or d(Φ_w x, Φ_{w′}y) ≥ η − ε > ε.
    - By duality (2.1), W(δ_xP_αⁿ, δ_yP_αⁿ) ≥ ε = d(x, y).
  - *Reach of that proof*: it holds for constant and place-dependent α. For SL_d(ℤ) moves with the flat metric the maps expand, so τ is not smaller either (not checked in detail).
  - **L² transcription (reader's derivation; not in the paper; for the Lean plan).** Let w be a constant probability vector, Q f = λ(f)·1, and assume ‖P_wⁿ(I − Q)‖_{L²(λ)} ≤ Cρⁿ with ρ < 1: the spectral-radius gap of correction C-30. Set ε := Σ_i‖α_i − w_i‖_∞, so ‖P_α − P_w‖_{L²(λ)} ≤ ε. L_α is the L²(λ)-adjoint of P_α, L_w 1 = 1, and L_α − L_w maps L²(λ) into L²₀(λ).
    - (1) If Cε < 1 − ρ, the map h ↦ 1 + (I − L_w)|_{L²₀}⁻¹(L_α − L_w)h is a contraction of L²(λ) with constant Cε/(1 − ρ). Its fixed point h solves L_α h = h with ∫h dλ = 1.
    - (2) The fixed point is non-negative: L_α|h| ≥ |h| and both have the same integral, so L_α|h| = |h|, and |h|/∫|h| is also a fixed point; uniqueness gives h = |h|/∫|h| ≥ 0. With α_i > 0 and Γ ergodic, {h = 0} is Γ-invariant, so h > 0 a.e. Thus **λ̂ = hλ ~ λ exists**, with **‖dλ̂/dλ − 1‖_{L²(λ)} ≤ Cε/(1 − ρ − Cε)**. This is the L² analogue of Cor. 3.1/3.2's Cγ/(1 − ρ).
    - (3) With the resolvent bound ‖(z − P_w)⁻¹‖ ≤ 1/|z − 1| + C/(|z| − ρ), a Kato / Keller–Liverani argument applies. If ε(1/δ′ + C/(ρ′ − ρ)) < 1 with ρ < ρ′ < 1 − δ′, then 1 is a simple isolated eigenvalue of P_α on L²(λ), with spectral projection f ↦ λ̂(f)·1, and the rest of the spectrum lies in |z| ≤ ρ′. So ‖P_αⁿf − λ̂(f)‖_{L²(λ)} ≤ C″ρ″ⁿ‖f‖_{L²(λ)} for every ρ″ > ρ′.
    - *What it buys*: this is exponential convergence measured in L²(**λ**). It needs no bound m ≤ dλ̂/dλ ≤ M, but it is only as effective as the constants C, ρ of P_w, which the gap theorems of rounds 1–3 do not supply.
- **(vii) Q7 ergodicity / mixing without a gap.** Nothing. The paper's convergence notions (W, TV, V-norm) all fail for atomic kernels. Weak convergence would be the only survivor, and the paper does not treat it.
- **(viii) Q8 / Lean.**
  - *Provable from Mathlib*: the telescoping identity (3.3), as pure algebra of operators: P̃ⁿ − Pⁿ = Σ_{i<n} P̃ⁱ(P̃ − P)P^{n−1−i}. The L²(λ) bound ‖P_α − P_w‖ ≤ Σ_i‖α_i − w_i‖_∞, via `Lp.compMeasurePreserving` isometries and the triangle inequality. Steps (1)–(2) of the L² transcription use the Banach fixed point (`ContractingWith.fixedPoint`) on `Lp ℝ 2 λ` and positivity of L_α. Step (3) needs Riesz projections and holomorphic functional calculus, absent per the KB's Mathlib inventory, so carry it as a named Kato/Keller–Liverani Prop. A direct norm-bound proof from (3.3) is not immediate: P_α need not be a contraction of L²(λ), because ‖P_α‖² ≤ ‖Σ_i α_i∘Φ_i⁻¹‖_∞. The reader has not attempted one.
  - *Named cited Prop (Cor. 3.2, trivial metric = Mitrophanov)*: P with τ₁(Pⁿ) ≤ Cρⁿ and γ = sup_x‖δ_xP − δ_xP̃‖_tv ⇒ ‖p_n − p̃_n‖_tv ≤ C[ρⁿ‖p₀ − p̃₀‖_tv + (1 − ρⁿ)γ/(1 − ρ)] (up to the normalisation d = 2·1_{x≠y}). Not usable for EGF.
  - *F-status*: F1–F5 silent. **F6 consistent** [P]: the reader's L² transcription controls dλ̂/dλ only in L²(λ) and only for near-constant α (ε small), not through a lower bound on α. It gives no L^∞ bounds m, M.

## Contradictions and tensions
- [[szarek2003invariant]] — agreement. Both theories run on a Lipschitz/Wasserstein contraction coefficient (here τ < 1; there r(t) < t), and both are unavailable for λ-preserving moves (the reader's lemma in that note, and (vi) here).
- [[bahsoun2005position]] — Remark 3.9 ties γ to Keller–Liverani stability. That is the natural perturbation theory for Bahsoun–Góra's quasi-compact BV transfer operators, which needs expansion.
- [[kontoyiannis2011geometric]] — consistent. Their geometric-ergodicity ⇔ L^V_∞-gap equivalence is exactly why Section 3.2 can use V-norms. Their note records that the V-framework is vacuous for EGF, as derived here. Their L² resolvent argument is the one the reader's step (3) uses.
- [[roberts1997geometric]] — Rudolf–Schweizer cite it (ref. [36]) for V-uniform/geometric ergodicity, and their Section 3.2 rests on that equivalence. The same atomic-kernel obstruction applies.
- [[chatterjee2025spectral]], [[wang2013criteria]] — no overlap. This paper has no L² notion. The reader's L² transcription uses the spectral-radius gap, not their one-sided or singular-value gaps.
- [[conze2013ergodicity]] — its Prop. 2.1 / Cor. 3.12 supply the hypothesis r(P_w|L²₀) < 1 the L² transcription needs, but ineffectively, so C and ρ are unknown.
- [[bekka2016spectral]] — the norm form of that hypothesis. When ‖P_w|L²₀‖ = ρ < 1, the transcription holds with C = 1 and reads ‖dλ̂/dλ − 1‖_{L²(λ)} ≤ ε/(1 − ρ − ε). For SL₂(ℤ)-generated families on 𝕋², that note's exact identity ‖π_T(µ)‖ = ‖π_Γ(µ)‖ makes ρ a Kesten-type norm on ℓ²(Γ). This is the one route in the KB to an effective near-constant-α bound (reader's combination; not in either paper).
- [[conze2000marches]], [[czudek2025simple]] — consistent with the reader's L² transcription, and they show why its gap hypothesis is needed. For circle rotations and translations of 𝕋^d, P_w has **no** L² spectral-radius gap: abelian group, SO(2) fails, as rounds 1–3 record. There, weights near ½ can already produce singular λ̂ (conze2000marches Example 5.2: p = ½ + t sin 2πx, small t, Liouville angle) or several stationary laws (czudek Thm 1(2)). The transcription predicts λ̂ ~ λ with an L² density only when P_w has a gap (dense algebraic rotations of S², SL₂(ℤ) on 𝕋²) and α is uniformly close to w.
- [[dyer2006markov]] — different tool. It does comparison, not perturbation: Dirichlet-form comparison with different stationary laws, without the F5 constant. The reader's L² transcription avoids F5's m ≤ dλ̂/dλ ≤ M altogether by working in L²(λ).
- [[rudolf2012explicit]] (round 5, same first author): explicit MSE bounds under an L² norm gap from an L² initial density, no reversibility needed in its Theorem 3.41 — the L² route this note's reader recommends for EGF, now with constants (variance factor (1+c)/(1−c) ≈ 228.6 on 𝕋², `[D]`).

## Open questions
- Is there a published L² (or L^p) perturbation bound for the invariant density of a Markov operator under a sup-norm perturbation of its weights, of the form ‖h − 1‖ ≤ Cε/(1 − ρ − Cε)? It is the operator analogue of Mitrophanov / Kartashov. Keller–Liverani handle a weak–strong norm pair, and EGF has only L².
- Can C and ρ for P_w (constant weights) be certified on 𝕋² or S², so that the near-constant-α bound becomes effective? This links back to Q3 of rounds 1–3.

## Leads for next round
- cited: ref. [22] Keller–Liverani, "Stability of the spectrum for transfer operators", Ann. Sc. Norm. Super. Pisa 28 (1999). Ref. [33] Mitrophanov 2005, "Sensitivity and convergence of uniformly ergodic Markov chains". Ref. [13] Ferré–Hervé–Ledoux 2013, "Regular perturbation of V-geometrically ergodic Markov chains". Ref. [20] Kartashov 1986, stability inequalities. Ref. [41] Shardlow–Stuart 2000. Ref. [34] Ollivier 2009, coarse Ricci curvature (τ < 1 ⇔ positive curvature; zero curvature for isometric kernels). Ref. [25] Madras–Sezer 2010. Ref. [18] Hairer–Stuart–Vollmer 2014, spectral gaps for MH in infinite dimensions.
- term: "perturbation of the invariant density" L²; "Kato perturbation" Markov operator; "stability of the spectrum" quasi-compact; "coarse Ricci curvature" zero; "Dobrushin coefficient".
- author: D. Rudolf; N. Schweizer; A. Mitrophanov; L. Hervé; C. Liverani.
