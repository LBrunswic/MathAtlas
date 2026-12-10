# berkes2023random — Random walks on the circle and Diophantine approximation

István Berkes, Bence Borda
Journal of the London Mathematical Society 2023 · doi:10.1112/jlms.12749 · arXiv:2204.00274 · `pdf/berkes2023random.pdf` — **the archived file is arXiv v1 (1 Apr 2022)**; the JLMS version was not compared. The JLMS abstract in the KB metadata says "phase transition" where v1 says "surprising transition", so the versions differ at least cosmetically.

**Tier: T2** — peer-reviewed (JLMS), complete proofs, authors with a track record on {nα} discrepancy and Berry–Esseen bounds on the circle. Results are not reproduced elsewhere in the KB. Only arXiv v1 was read.
**Relevance: 1** — **off target for round 4**. The walk has **constant (i.i.d.) weights**: it is the constant-weight operator P_w for translations of the circle by multiples of α, not P_α. **The paper does not mention Sinai, Kaloshin–Sinai, Conze–Guivarc'h, random environments, place-dependent probabilities, or any invariant density.** It bears only on the constant-weight base case P_w for Γ = ℤ (no L² gap; polynomial weak convergence; no TV convergence), i.e. the comparison operator in F1/F5, and on round-1 Q3 (Fourier computation per mode).
**Read:** full text (arXiv v1, 36 pp.; the proofs of Theorems 2–3 in §3 read for structure only)

## Summary
Let X₁, X₂, … be i.i.d. non-degenerate integer variables and Sₖ = X₁ + … + Xₖ. The paper studies the random walk Sₖα mod 1 on ℝ/ℤ, irrational α, and its rational analogue Sₖp/q on ℤ_q. In EGF terms this is the constant-weight operator P_w f(x) = Σⱼ wⱼ f(x + jα), wⱼ = Pr(X₁ = j), started at x = 0.
- Theorem 1: for rationals p/q with bounded partial quotients, the discrete Kolmogorov distance to uniform decays like k^{−1/2} up to ≈ q² steps, then exponentially like |ϕ(2π/(Dq))|ᵏ/q. The total-variation distance decays like |ϕ(2π/(Dq))|ᵏ for all k (formula (2)).
- Theorems 2–3: for irrational α with Diophantine type γ < (3+√5)/4 ≈ 1.309 and X₁ > 0 integrable, additive functionals of bounded-variation f satisfy the CLT, the LIL and a Wiener approximation when started from the point 0, not from stationarity.
- In the irrational case the walk does **not** converge to uniform in total variation, and the Kolmogorov rate is polynomial (k^{−1/2} for badly approximable α, k^{−1/(2γ)} under a type-γ condition, from their earlier paper [6]).

## Key points
- [V] Setting: i.i.d. integer steps, the walk Sₖα mod ℤ on ℝ/ℤ. The chain is irreversible and its terms are polynomially weakly dependent (§1). The weights do not depend on the position, so this is P_w, not P_α.
- [V] Irrational case, from the authors' earlier work [6]: for badly approximable α and E X₁² < ∞, k^{−1/2} ≪ ψ(k) ≪ k^{−1/2}. Under inf_h |h|^γ‖hα‖ > 0, ψ(k) ≪ k^{−1/(2γ)}, sharp (§1). [P] The "≪" constants are not explicit.
- [V] In the irrational setting Sₖα mod ℤ does not converge to uniform in total variation (§1).
- [V] Theorem 1 (rational p/q, q ≥ q₀, gcd(D, q) = 1, min_{0<|h|≤q/2} |h|‖hp/q‖ ≥ A > 0): k^{−1/2} ≪ ψ_disc(k) ≪ k^{−1/2} for k ≤ q², and |ϕ(2π/(Dq))|ᵏ/q ≪ ψ_disc(k) ≪ |ϕ(2π/(Dq))|ᵏ/q for k > q² (§1). |ϕ(2π/(Dq))|ᵏ is roughly exp(−ck/q²) with c = 2π²(Var X₁)/D².
- [V] Formula (2): ψ_TV(k) ≍ |ϕ(2π/(Dq))|ᵏ for all k ≥ 1, independent of the Diophantine properties of p/q. Special cases are due to Chung–Diaconis–Graham [15] (§1). The proof (§4.3) uses the Diaconis "upper bound lemma" (Plancherel on ℤ_q) to bound ψ_TV(k)² by a constant times Σ_{h=1}^{q−1} |ϕ(2πh/q)|^{2k} ([P]: the display is garbled in the extraction, so the constant is not reused). The lower bound uses the test function e(hx/q). So the per-mode eigenvalue ϕ(2πh/q) of P_w gives an upper bound, and one character gives a matching lower bound.
- [V] Lemma 1 and (10): with D the maximal span, 1 − |ϕ(2πx)| ≫ ‖Dx‖², and |1 − ϕ(2πx)| ≫ ‖dx‖ (§3.1). [P] Reader's remark: since P_w e_h = ϕ(2πhα) e_h on the circle, this is a per-Fourier-mode gap bound 1 − |λ_h| ≫ ‖Dhα‖². It tends to 0 along best approximations, so P_w has **no** L² spectral gap on L²₀(𝕋) for irrational α.
- [V] Theorem 2 (CLT and LIL from x = 0): X₁ > 0 a.s., E X₁ < ∞, and α with inf_h |h|^γ‖hα‖ > 0 for some 1 ≤ γ < (3+√5)/4 ≈ 1.309. Then for every BV f the variance C(α, f) converges, is ≥ 0, and is 0 iff f̄ = 0 a.e. (§1). [P] The "√" in (3+√5)/4 is lost in extraction; the printed value 1.309 confirms it.
- [V] The authors conjecture that Theorems 2 and 3 hold for all 1 ≤ γ < 2 (§1).
- [V] The authors do not know whether their methods generalize to other compact groups (§2).
- [V] Classical background (§2): by Lévy, Zₖ converges in distribution to uniform iff ζ₁ is not supported on a translate of a finite cyclic subgroup. By Robbins, the ergodic theorem (8) holds iff ζ₁ is not supported on a finite cyclic subgroup.

## Verified quotes
> "arXiv:2204.00274v1 [math.PR] 1 Apr 2022" — p. 1

> "Given an irrational α, the sequence Sk α (mod Z) is a random walk on R/Z whose asymptotic behavior depends sensitively on the Diophantine approximation properties of α." — §1

> "Note that the chain is irreversible, and, as we will see, its terms are polynomially weakly dependent." — §1

> "we proved that k −1/2 ≪ ψ(k) ≪ k −1/2 ." — §1

> "assuming that inf h∈Z\{0} |h|γ khαk > 0 with some γ ≥ 1, we have ψ(k) ≪ k −1/(2γ) , and this is also sharp." — §1

> "k −1/2 ≪ ψdisc (k) ≪ k −1/2 if k ≤ q 2 ," — §1, Thm 1

> "Note that |ϕ(2π/(Dq))|k is roughly exp(−ck/q 2 ) with c = 2π 2 (Var X1 )/D 2 ." — §1

> "In contrast, for any q ≥ q0 the distance ψTV (k) of the distribution of {Sk p/q} from uniformity in the total variation metric satisfies" — §1, (2)

> "The rate does not depend on the Diophantine properties of the fraction p/q;" — §1

> "Note that in the irrational setting Sk α (mod Z) does not converge to the uniform distribution on R/Z in total variation." — §1

> "Special cases of (2) were first proved by Chung, Diaconis and Graham [15]" — §1

> "with some constant 1 ≤ γ < (3 + 5)/4 ≈ 1.309." — §1, Thm 2

> "For this reason we conjecture that Theorems 2 and 3 in fact hold for all 1 ≤ γ < 2." — §1

> "We do not know whether these methods generalize to other compact groups." — §2

> "A classical result of Lévy [19] states that Zk converges in distribution to the uniform distribution on R/Z if and only if the distribution of ζ1 is not supported on a translate of a finite cyclic subgroup." — §2

> "In particular, for any x ∈ R we have |1 − ϕ(2πx)| ≫ kdxk." — §3.1, Lemma 1(i)

> "1 − |ϕ(2πx)| ≫ kDxk2 ." — §3.1, (10)

> "By the so-called “upper bound lemma” in [15]," — §4.3

> "this seems to be a new phenomenon in the theory of random walks on compact groups." — p. 1, Abstract

## Methods and evidence
- Data / setting: i.i.d. integer steps times α on ℝ/ℤ (constant weights); a finite cyclic analogue ℤ_q.
- Method: Fourier analysis on ℝ/ℤ and ℤ_q, i.e. the characteristic function ϕ evaluated at hα per mode. Continued fractions and Diophantine type; Erdős–Turán-type discrepancy bounds; Diaconis's upper bound lemma for TV on ℤ_q; martingale/blocking approximation by independent variables for the CLT/LIL; Strassen's Wiener approximation.
- Baselines / evaluation: n/a (pure mathematics).
- Artifacts: none.

## Limitations and caveats
- Constant weights only. Nothing on state-dependent weights, invariant measures other than Lebesgue/uniform, densities, or environments. **The task premise that this paper "restates Sinai's 1999 theorem" is false for the archived v1: Sinai, Kaloshin–Sinai and Conze–Guivarc'h are absent from the text and the 29 references.** It entered the KB through a web query on position-dependent probabilities (found_by), presumably a false positive of that search. The JLMS version was not checked for added references.
- One generator direction α (Γ = ℤ). Constants are implicit ("≪").
- Abstract vs. theorems: the abstract's "polynomial to exponential decay after ≈ q² steps" matches Thm 1, and "purely exponential" TV matches (2). No overclaim.

## Relevance to the questions
- **(v) Q5 invariant measures.** Nothing for P_α. For P_w the invariant measure is Lebesgue (rotations). No density question arises.
- **(vi) Q6 gaps.** Indirect only. The constant-weight comparison operator P_w for a circle rotation has per-mode eigenvalues ϕ(2πhα) with 1 − |ϕ(2πhα)| ≫ ‖Dhα‖² ((10), Lemma 1). These approach 1, so P_w has **no** L² spectral gap on L²₀(𝕋) (reader's derivation from (10) and the Fourier action; the paper does not state it in operator terms). F5's comparison "gap(P_α) ≥ (c m/M) gap(P_w)" is therefore vacuous for Γ = ℤ rotation families: there is no gap to transfer. On ℤ_q, Plancherel gives a two-sided TV rate from the second-largest |ϕ(2πh/q)|. This is a certified two-sided bound in a finite model (round-1 Q3 template).
- **(vii) Q7 ergodicity / mixing without a gap.** For constant weights: equidistribution (Lévy/Robbins), polynomial Kolmogorov rates under Diophantine conditions, a CLT/LIL from a fixed point, and no TV convergence. This is the "mixing without a gap" baseline that the place-dependent results of [[czudek2025simple]] generalise. Nothing on place-dependent regularity conditions.
- **(viii) Q8 / Lean.**
  - Provable from Mathlib (`AddCircle`, `fourier`, `Lp` and Parseval):
    - the per-mode identity P_w e_h = ϕ(2πhα) e_h;
    - hence "no L² gap for an irrational rotation family" from Dirichlet approximation. lean-egf already proves the SO(2) failure.
  - Carry as a named Prop: Lemma 1/(10) (1 − |ϕ(2πx)| ≥ c‖Dx‖² for a non-degenerate integer law with finite second moment). Its proof is elementary and could even be proved directly.
  - F1–F6: all silent. P_w is F1's P_w, but the paper says nothing about P_α.

## Contradictions and tensions
- [[czudek2025simple]] and [[conze2000marches]] treat the same rotation of the circle/torus with **place-dependent** weights. This paper is their constant-weight special case p ≡ const (symmetric iff p = ½). No contradiction; it shows the absence of a gap in the base case.
- [[chatterjee2025spectral]] (exact Fourier computation for abelian/normal chains): same template here (Plancherel on ℤ_q gives the TV rate). Agreement.
- [[conze2013ergodicity]]: rotations of the circle fail (SG) (characters give eigenvalues of modulus → 1). Consistent with (10).

## Open questions
- Does the JLMS version add any reference to place-dependent walks? Not checked.

## Leads for next round
- term: "upper bound lemma" (Diaconis), "Kolmogorov metric" rates, "Diophantine type γ", "random subsequences of {nα}".
- cited: [29] F. Su, "Convergence of random walks on the circle generated by an irrational rotation", Trans. AMS 350 (1998) (constant weights; rates). [15] Chung–Diaconis–Graham 1987 (TV on ℤ_q, affine chain x ↦ 2x + b, cf. [[chatterjee2025spectral]]). [12], [13] B. Borda, "Equidistribution of random walks on compact groups" I–II (2021) (Wasserstein/TV rates on compact groups: possibly relevant to S² rotation families with constant weights). [6] Berkes–Borda, Acta Arith. 2019 (the Kolmogorov rates cited above).
- author: B. Borda (random walks on compact groups, Wasserstein metric); F. Su.
- search correction: this hit came from "position-dependent probabilities ... Sinai". Searches should require "random environment" / "place-dependent" / "environment viewed from the particle" to avoid constant-weight circle walks.
