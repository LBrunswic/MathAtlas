# choi2017metropolis — Metropolis-Hastings reversiblizations of non-reversible Markov chains

Michael C. H. Choi
Stochastic Processes and their Applications 130(2) (2020) 1041–1073 · 2017 (arXiv) · doi:10.1016/j.spa.2019.04.006 · arXiv:1706.00068 · `pdf/choi2017metropolis.pdf` — the archived file is **arXiv v3 (11 Apr 2019)**; the journal version was not compared.

**Tier: T3** — peer-reviewed (SPA) and the structural lemmas (§3.1) are correct, but there is a notable weakness. The paper equates its *spectral* right gap (Def. 2.2) with the gap of (P + P*)/2 on finite spaces. That is false for non-normal P, and the reader checked a counterexample on the paper's own Example 5.1. So "Weyl's inequality for the spectral gap of P" holds only for the numerical-range (Dirichlet) gap. The numerical comparisons in §5.3 rest on truncations the author says he cannot prove.
**Relevance: 2** — Q6: exact (constant-1) quadratic-form comparisons between a non-reversible P and the two Metropolis–Hastings kernels M₁, M₂. M₁ is a reversible comparison chain whose gap lower-bounds P's one-sided gap. Additive and multiplicative reversibilizations are recalled. It is silent on different stationary laws, on Q5 and on Q7.
**Read:** full text (32 pp.; §4 pseudospectral expansion and §7 proofs skimmed).

## Summary
Let P be a φ-irreducible kernel with stationary law π on a general state space, where P(x, ·), P*(x, ·) and π have densities w.r.t. a common µ. Choi takes the first MH kernel M₁ to be the Metropolis chain of P with target π, with off-diagonal density min{p, p*}. He introduces a second kernel M₂ with density max{p, p*} and diagonal P(x, {x}) − r₁(x); M₂ is self-adjoint but not always Markov. The basic identities are P + P* = M₁ + M₂ (Lemma 3.1) and the Peskun ordering ⟨M₂f, f⟩ ≤ ⟨Pf, f⟩ ≤ ⟨M₁f, f⟩ (Lemma 3.2, Cor. 3.1). On a finite space, Weyl's inequality then brackets the eigenvalues of P + P* by those of M₁ and M₂ (Thm 3.1, Cor. 3.2). The bracket is sharp for the asymmetric walk on the n-cycle and on a discrete torus. Choi defines an "MH-spectral gap" γ_MH from the spectra of M₁(Pⁿ), M₂(Pⁿ) and shows it implies geometric ergodicity of P and P* (Thm 5.3). He gives a mixing bound (Cor. 5.1), variance bounds (Thm 6.1) and metastability/Cheeger bounds (§7). The numerical examples compare γ_MH with Paulin's pseudo-spectral gap.

## Key points
- [V] Definition 2.1: absolute L² gap γ* = 1 − ‖P‖_{L²₀→L²₀}. Definition 2.2: right spectral gap γ(P) = 1 − sup{Re α : α ∈ σ(P|L²₀)} (§2).
- [V] Claim (after Def. 2.2): "In the finite state space setting, it can be shown that γ(P) = γ((P + P*)/2)", citing Saloff-Coste 1997, "where we can consider λ therein to be our γ(P)" (§2).
- [P] **That claim is false for Definition 2.2 when P is not normal** (reader's computation, numpy). Choi's Example 5.1 chain on {0, 1, 2} has π = (0.2, 0.4, 0.4) and eigenvalues 1, (−1 ± i)/2, so Def. 2.2 gives γ(P) = 1.5. But (P + P*)/2 on ℓ²(π) has eigenvalues 1, −0.25, −0.75, so γ((P + P*)/2) = 1.25. In general sup Re σ(P) ≤ sup Re W(P) = Λ((P + P*)/2), so γ(P) ≥ γ((P + P*)/2). The equality holds for normal P, and always for the Dirichlet-form gap, which is Saloff-Coste's λ and what Example 3.3 uses.
- [P] Consequence for Corollary 3.2 (reader). The same chain gives L = U = −0.5, so Cor. 3.2 reads 1.25 ≤ γ(P) ≤ 1.25. The lower bound holds for the spectral γ; the upper bound fails for it (true value 1.5) and holds only for γ((P + P*)/2) (§3.2).
- [V] Remark 2.1: following Fill (1991), the discrete-time bound involves γ(PP*) (multiplicative reversiblization) and the continuous-time bound involves γ((P + P*)/2) (additive). Remark 2.2: Paulin's pseudo-spectral gap is γ_ps = max_{k≥1} γ(P*ᵏPᵏ)/k (§2).
- [V] Standing assumptions from §3: φ-irreducible P, possibly non-reversible; P(x, ·), P*(x, ·) and π dominated by a common µ with densities p, p*, π; {π = 0} µ-null (§3).
- [V] Definitions 3.1–3.2: m₁(x, y) = min{p*(x, y), p(x, y)} and m₂(x, y) = max{p*(x, y), p(x, y)}, with M₂(x, dy) = m₂(x, y)µ(dy) − r₁(x)δₓ(dy). M₂ may fail to be Markov, since its diagonal can be negative (§3).
- [V] Lemma 3.1: (i) P + P* = M₁ + M₂; (ii) M₁, M₂ self-adjoint on L²(π); (iii) M₁ = M₂ = P iff P is reversible; (iv) Mᵢ(P) = Mᵢ(P*). Remark 3.1: πM₂ = π (§3).
- [V] Lemma 3.2(ii) and Corollary 3.1: P − M₂, M₁ − P and M₁ − M₂ are positive semidefinite, i.e. ⟨M₂f, f⟩_π ≤ ⟨Pf, f⟩_π ≤ ⟨M₁f, f⟩_π, on a general state space. This adapts Tierney 1998, Lemma 3 (§3.1). The comparison constant is exactly 1.
- [V] Theorem 3.1 (finite n): λᵢ(P + P*) ≤ λⱼ(M₁) + λₖ(M₂) for i + 1 = j + k, and ≥ λₗ(M₁) + λₘ(M₂) for i + n = l + m. Corollary 3.2: 1 − U/2 ≤ γ(P) ≤ 1 − L/2, with L := max_{l+m=2+n}{λₗ(M₁) + λₘ(M₂)} and U := min_{j+k=3}{λⱼ(M₁) + λₖ(M₂)} (§3.2). Read γ here as γ((P + P*)/2); see above.
- [V] Example 3.1, asymmetric walk on the n-cycle with steps +1 w.p. p and −1 w.p. q, l = min{p, q}, r = max{p, q}. M₁ is the lazy symmetric walk with weight l, and M₂ has weight r with diagonal 1 − 2r. Cor. 3.2 gives r(1 − cos(2π/n)) ≤ γ(P) = 1 − cos(2π/n): "the upper bound is exactly attained and the lower bound is sharp in n". Example 3.2 gives the same on (ℤ/n)^d with a factor 1/d (§3.3). Reader: this is a translation family, hence normal, so here both readings of γ agree.
- [V] Example 3.3 (generators with cyclic vortices) defines γ(G) := −sup⟨Gf, f⟩_π = γ((G + G*)/2), "where we used ⟨Gf, f⟩_π = ⟨((G + G*)/2)f, f⟩_π", and gets γ(G_BD) ≤ γ(G) ≤ γ(G_BD) + 2(1 − cos(2π/n))/min π (the bound is [P], the display is garbled) (§3.3).
- [V] Definition 5.3: C := {n : |λ(M₂(Pⁿ))| < 1, Λ(M₁(Pⁿ)) < 1} and β_MH := sup_{n∈C}{|λ(M₂(Pⁿ))|^{1/n}, Λ(M₁(Pⁿ))^{1/n}} (1 if C = ∅). The MH-spectral gap is γ_MH := 1 − β_MH, which equals the L² gap for reversible P (§5.1).
- [V] Theorem 5.2: if P is finite, lazy and ergodic, then |λ(M₂(P))| ≤ 1. Theorem 5.3: if P is φ-irreducible and aperiodic on a countably generated space, |Cᶜ| < ∞ and γ_MH > 0, then P and P* are geometrically ergodic. Theorem 5.4 (partial converse): if P and P* are uniformly ergodic, then Mᵢ(Pⁿ) are uniformly ergodic for large n (§5.1).
- [V] Lemma 5.1: TV comparisons with constants 3/2, 2 and 3 between Pⁿ, P*ⁿ and Mᵢ(Pⁿ). The proof of Thm 5.3 runs Roberts–Rosenthal 1997 Thm 2.1 on the possibly non-Markov M₂ (§5.2).
- [V] Numerical examples, conditional on the unproven truncations (5.3)–(5.4) and, for Ex. 5.1, on an assumed bound (5.5):
  - Triangle (Ex. 5.1): γ_ps = 0.25 and γ_MH = 0.151.
  - Diaconis–Holmes–Neal sampler, m = 3 (Ex. 5.2): γ_ps = 0.315 and γ_MH = 0.270.
  - Same sampler, m = 100: β_MH = 0.999914 and γ_ps = 0.008671.
  - Winning streak, m = 4 (Ex. 5.3): γ_ps = 0.5 and γ_MH = 0.138.
  - Winning streak, m = 50: β_MH = 0.9999 and γ_ps = 0.4961.
  - The MH gap gives the better rate in 2 of these 5 cases (§5.3).
- [P] Lemma 6.1 bounds ‖P‖_{L²₀} by ‖M₁‖ + ‖M₂‖ + |λ(M₁(P²))|^{1/2} + |λ(M₂(P²))|^{1/2}. Theorem 6.1 gives variance bounds of the form nV_f(|Cᶜ| + 2/γ_MH) (§6). Theorem 7.4: Cheeger for finite non-reversible chains through M₁ (lower) and M₂ (upper) (§7).

## Verified quotes
> "They also give an example in which a non-reversible Markov chain is geometrically ergodic yet it fails to have a L2 (π) spectral gap."

> "We carry out some numerical examples that reveal that our MH-spectral gap is, for non-reversible chains, a better estimate than the existing bounds found in the literature."

> "If β = ||P ||L20 →L20 < 1, then the (absolute) L2 -spectral gap is γ ∗ = γ ∗ (P ) = 1 − β."

> "γ = γ(P ) := 1 − sup{Re(α) : α ∈ σ(P |L20 )}."

> "In the finite state space setting, it can be shown that γ(P ) = γ((P + P ∗ )/2) (see e.g. (Saloff-Coste, 1997, discussion after Definition 2.1.3, where we can consider λ therein to be our γ(P )))"

> "In the discrete-time setting, the upper bound involves γ(P P ∗ ), while for continuous-time Markov chains, the upper bound depends on γ((P + P ∗ )/2)."

> "γ ps = γ ps (P ) := max{γ(P ∗k P k )/k}."

> "From now on, unless otherwise stated, we assume X is a φ-irreducible Markov chain, which may not be reversible, with Markov kernel P and stationary distribution π. We also assume that P (x, ·), P ∗ (x, ·) and π share a common dominating reference measure µ on (X , F), with density denoted by p(x, ·), p∗ (x, ·) and π(·), respectively."

> "m1 (x, y) = α1 (x, y)p(x, y) = min{p∗ (x, y), p(x, y)},"

> "m2 (x, y) = max{p∗ (x, y), p(x, y)},"

> "Note that M2 in general may not be a Markov kernel, since there is no guarantee that M2 (x, {x}) = P (x, {x})−r1 (x) ⩾ 0."

> "(i) P + P ∗ = M1 + M2 . In particular, M2 (x, X ) = 1, for x ∈ X ."

> "(ii) M1 and M2 are self-adjoint operators on L2 (π)."

> "(iii) M1 = M2 = P if and only if P is reversible with respect to π."

> "operator in L2 (π) and satisfies πM2 = π(P + P ∗ − M1 ) = π."

> "(ii) P − M2 , M1 − P and M1 − M2 are positive semidefinite operators."

> "hM2 f, f iπ ⩽ hP f, f iπ ⩽ hM1 f, f iπ ."

> "λi (P + P ∗ ) ⩽ λj (M1 ) + λk (M2 )."

> "where L := maxl+m=2+n {λl (M1 ) + λm (M2 )} and U := minj+k=3 {λj (M1 ) + λk (M2 )}."

> "r(1 − cos(2π/n)) = 1 − U ⩽ γ(P ) = 1 − cos(2π/n) = 1 − L,"

> "that is, the upper bound is exactly attained and the lower bound is sharp in n."

> "γ(G) := − sup hGf, f iπ = γ((G + G∗ )/2),"

> "where we used hGf, f iπ = h((G + G∗ )/2)f, f iπ in the equality above."

> "C := {n ∈ N : |λ(M2 (P n ))| < 1, Λ(M1 (P n )) < 1},"

> "Note that for reversible P , the L2 -spectral gap is equal to the MH-spectral gap."

> "Theorem 5.2. If P is a finite-state lazy and ergodic Markov kernel, then |λ(M2 (P ))| ⩽ 1."

> "If |C c | < ∞ and P admits a MH-spectral gap, i.e. γ M H = 1 − β M H > 0, then P and P ∗ are geometrically ergodic (and π-a.e. geometrically ergodic)."

> "||M1 (P n )(x, ·) − π||T V ⩽ 2||P n (x, ·) − π||T V + 2||P ∗n (x, ·) − π||T V ,"

> "||M2 (P n )(x, ·) − π||T V ⩽ 3||P n (x, ·) − π||T V + 3||P ∗n (x, ·) − π||T V ."

> "The stationary distribution is π(0) = 0.2, π(1) = π(2) = 0.4."

> "if this is true, we have γ ps = γ(P ∗3 P 3 )/3 = 0.25, while γ M H = 1 − Λ(M1 (P 6 ))1/6 = 0.151."

> "Note that however we are not able to prove these two equations (5.3) and (5.4) or give bounds on N0 in general."

> "For multiplicative reversiblization, it has been noted in Montenegro and Tetali (2006) that γ(P P ∗ ) = 0, and the conductance bound does not work in this example as well."

> "have γ ps = γ(P ∗3 P 3 )/3 = 0.315, and γ M H = 1 − |λ(M2 (P 4 ))|1/4 = 0.270."

> "see that β M H = 0.999914 and γ ps = 0.008671."

> "is true, we have γ ps = γ(P P ∗ ) = 0.5 and γ M H = 0.138"

> "The performance of γ M H is poor in this example, due to the fact that P ∗ has a much slower mixing time when compared to P ."

> "By computation, we see that β M H = 0.9999 and γ ps = 0.4961."

## Methods and evidence
- Data / setting: a general measurable state space for §§3.1, 4, 5.1 (Thm 5.3), 6 and 7.1 (Thms 7.2–7.3), under a common dominating measure with densities. Finite state space for Thm 3.1, Cor. 3.2, Cor. 4.2, Thm 5.2, Cor. 5.1 and Thm 7.4.
- Baselines: Fill's additive and multiplicative reversibilizations, Paulin's pseudo-spectral gap γ_ps, Roberts–Rosenthal 1997 (reversible: L² gap ⇔ geometric ergodicity), Kontoyiannis–Meyn, Tierney's Peskun ordering.
- Evaluation: proofs. The numerical examples (finite chains of 3 to 200 states) compute γ_ps and γ_MH over k ≤ N₀ = 100 or 500. The truncation is "suggested" by finite calculations and is not proved. Figures only, no error bars (deterministic linear algebra).
- Artifacts: none.

## Limitations and caveats
- **Definitional slip (reader).** The identity γ(P) = γ((P + P*)/2) is claimed for Def. 2.2's spectral right gap and is false for non-normal P. The paper's own triangle chain is a counterexample (1.5 vs 1.25). The abstract's "Weyl's inequality for the spectral gap of P (and hence its additive reversiblization)" is valid for the numerical-range gap only. The lower bound of Cor. 3.2 survives for the spectral gap; the upper bound does not. For EGF this is exactly correction C-30's distinction between the one-sided (numerical-range) bound and the spectrum.
- **Claims exceed evidence (intro).** The introduction says the numerical examples "reveal that our MH-spectral gap is, for non-reversible chains, a better estimate than the existing bounds". In §5.3 the MH gap wins in 2 of 5 reported cases. It is "poor" for the winning streak and worse than γ_ps for m = 100 and m = 50. All values are conditional on unproven truncations. `claims_exceed_evidence = true`.
- **Densities w.r.t. a common µ** (author's standing assumption). EGF kernels Σᵢαᵢ(x)δ_{Φᵢx} on a non-atomic X admit no σ-finite µ dominating λ̂ and every P(x, ·). So §3 does not apply literally (reader). The construction can be rephrased with the measures λ̂(dx)P(x, dy) and λ̂(dy)P(y, dx) on X × X and their lattice minimum, as in Tierney 1998, but the paper does not do this.
- **φ-irreducibility and total variation.** Theorems 5.3–5.4 and Cor. 5.1 need φ-irreducibility and TV convergence. An EGF kernel is never φ-irreducible for a non-atomic φ when Γ is countable (reader): the complement of the countable orbit Γx has full measure and is never reached from x. Those results are inapplicable to EGF.
- No result here compares chains with **different** stationary laws.

## Relevance to the questions
- **(v) Q5 invariant measures.** Nothing. π is given. M₁, M₂ are defined from P and π, and M₂ preserves π (Remark 3.1).
- **(vi) Q6 gaps.**
  - *Comparisons.* The exact quadratic-form inequalities ⟨M₂f, f⟩ ≤ ⟨Pf, f⟩ ≤ ⟨M₁f, f⟩ have constant 1 `[V]` (Cor. 3.1). Since ⟨Pf, f⟩ = ⟨((P + P*)/2)f, f⟩ for real f, the one-sided gap of P satisfies 1 − Λ(M₁) ≤ 1 − Λ((P + P*)/2). The Weyl bracket of Cor. 3.2 applies on finite spaces.
  - *Reversibilizations.* Additive (P + P*)/2 = (M₁ + M₂)/2 `[V]` (Lemma 3.1(i)). Multiplicative PP* is used only via Fill's and Paulin's bounds (Rem. 2.1–2.2). Metropolis M₁ and dual M₂ are the new ones.
  - *EGF translation (reader, `[P]`).* Take a **symmetric** family (Φ_ī = Φᵢ⁻¹) that is free a.e. (Φᵢx ≠ Φⱼx for i ≠ j), and ρ = dλ̂/dλ. The forward flux on the edge x → Φᵢx is ρ(x)αᵢ(x)λ(dx), the backward flux is ρ(Φᵢx)α_ī(Φᵢx)λ(dx). M₁ is then the reversible random-conductance chain with conductance cᵢ(x) = min{ρ(x)αᵢ(x), ρ(Φᵢx)α_ī(Φᵢx)} (cf. [[biskup2011recent]]). Peskun gives one-sided gap(P_α; λ̂) ≥ gap(M₁; λ̂), so a gap for a reversible conductance chain certifies P_α's one-sided gap. For a non-symmetric family such as {S, T} the backward flux runs along different maps. Then the min vanishes a.e., M₁ = I, and the comparison is empty.
  - *Perturbation.* Nothing.
- **(vii) Q7 ergodicity / mixing without a gap.** Nothing on weight regularity. The geometric-ergodicity results need φ-irreducibility and TV, which atomic EGF kernels never satisfy (see Limitations). The only part that survives isometries is the L² quadratic-form algebra of §3.1.
- **(viii) Q8 / Lean.**
  - *Definitions:* the EGF M₁ as a finite sum with conductances min{ραᵢ, (ρα_ī)∘Φᵢ}. This needs a freeness hypothesis to identify edges.
  - *Provable from Mathlib:* the Peskun inequality for EGF sums. The Dirichlet form of P_α can be symmetrised over pairs (i, ī) by measure preservation (`MeasurePreserving.integral_comp`), which gives ¼∫Σᵢ(ρ(x)αᵢ(x) + ρ(Φᵢx)α_ī(Φᵢx))(f∘Φᵢ − f)² dλ. Then `min_le_left`/`min_le_right` and `integral_mono` give E_{P_α} ≥ E_{M₁}. No Weyl inequality is needed. Mathlib's Hermitian-matrix eigenvalue API would be required only for Cor. 3.2, which EGF does not need.
  - *Cited Prop:* none worth carrying.
  - *F status:*
    - F1 silent.
    - F2 silent.
    - F3 silent.
    - **F4 partially confirmed** `[V]`: the additive half in abstract form, "⟨Gf, f⟩_π = ⟨((G + G*)/2)f, f⟩_π" (Ex. 3.3), and P + P* = M₁ + M₂. There is no explicit integral formula, and the multiplicative half is not stated.
    - F5 silent (same π throughout).
    - F6 silent.

## Contradictions and tensions
- **Tension (internal, reader-checked):** Choi's Def. 2.2 reading of γ contradicts the identity he asserts after it. [[chatterjee2025spectral]] keeps three objects apart: the singular-value gap γ, the additive gap γ_A, and the spectrum. [[kontoyiannis2011geometric]] uses the spectral notion. Choi's results are correct when γ is read as the additive (Dirichlet) gap, which is [[wang2013criteria]]'s notion and [[dyer2006markov]]'s λ₁.
- [[kontoyiannis2011geometric]]: agrees. Choi cites KM's geometrically ergodic non-reversible chain without an L²(π) gap (§1).
- [[roberts1997geometric]]: agrees and extends. Choi's Theorem 5.1 is RR97's reversible equivalence. His proof of Thm 5.3 reruns RR97 Thm 2.1 for the self-adjoint but non-Markov M₂.
- [[chatterjee2025spectral]]: agrees on the reversibilizations and on Paulin's γ_ps (Chatterjee: γ ≥ ½γ_ps). Choi's asymmetric n-cycle is circulant, hence normal, with eigenvalues λ_j = p e^{2πij/n} + q e^{−2πij/n}. Its spectral right gap and γ_A both equal 1 − cos(2π/n) ~ 2π²/n². Chatterjee's Thm 1.7 gives its singular-value gap min_j|1 − λ_j| ≈ 2π|p − q|/n, of order 1/n (reader's computation). On one translation family, the numerical-range gap and the singular-value gap thus differ in order. Chatterjee's lazy biased walk shows the same separation.
- [[dyer2006markov]] (round 4): the same additive and multiplicative reversibilizations. Dyer's Mihail identity supplies the multiplicative half of F4 that Choi omits.
- [[biskup2011recent]] (round 4): for symmetric EGF families, Choi's M₁ is a random conductance model, so Biskup's reversible environment-chain machinery applies to the comparison chain.

## Open questions
- Is there a published general-state-space version of the M₁/M₂ construction using measures on X × X (Tierney 1998 style)? That is what atomic EGF kernels need.
- For symmetric EGF families with a softmax head, how much is lost between the one-sided gap of P_α and gap(M₁), i.e. by replacing the average of forward and backward flux by their minimum?

## Leads for next round
- term: Metropolis–Hastings reversiblization; Peskun ordering; Tierney ordering for general state spaces; pseudo-spectral gap; MH-spectral gap; Weyl's inequality; non-reversible chains with vortices; skip-free chains; intertwining / Markovian similarity.
- cited: Fill (1991), Ann. Appl. Probab. 1(1) 62–87 (fill1991eigenvalue, in KB, unread); Paulin (2015), Electron. J. Probab. 20 no. 79 (pseudo-spectral gap); Tierney (1998), Ann. Appl. Probab. 8(1) 1–9 (MH kernels on general state spaces, Lemma 3); Saloff-Coste (1997), Saint-Flour lectures LNM 1665 (Def. 2.1.3, the Dirichlet-form gap); Montenegro & Tetali (2006), Found. Trends Theor. Comput. Sci. 1(3) (montenegro2006mathematical, KB candidate); Jerison (2013), arXiv:1310.8021 (absolute spectral gap, non-reversible); Miclo (2016), "On the Markovian similarity"; Choi & Patie (2019), Trans. AMS 371 (skip-free chains); Bierkens (2016) and Sun–Gomez–Schmidhuber (2010) (non-reversible MH, vortices); Hairer–Stuart–Vollmer (2014) (Wasserstein spectral gaps for MH in infinite dimensions).
- author: M. C. H. Choi; P. Patie; D. Paulin; L. Tierney; L. Miclo.
