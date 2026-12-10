# czudek2025simple — Simple Random Walks on Higher Dimensional Tori are Mixing and Not Uniquely Ergodic

Klaudiusz Czudek
Communications in Mathematical Physics 2025 · doi:10.1007/s00220-025-05501-4 · arXiv:2412.10790 · `pdf/czudek2025simple.pdf` — **the archived file is arXiv v1 (14 Dec 2024)**; the CMP version was not compared.

**Tier: T2** — peer-reviewed (CMP), short with complete proofs that rest on cited results: Conze–Guivarc'h Thm 3.1, Chevallier's generic uniqueness, Moshchevitin's recurrence of Birkhoff sums, Czudek–Dolgopyat's "uniquely ergodic ⇒ stable". Its restatement of [[conze2000marches]] checks out against that paper (consensus). Not yet reproduced. Read in arXiv v1, which has small slips (see Limitations).
**Relevance: 3** — Q5: non-uniqueness of the stationary measure for **analytic**, symmetric, positive weights on 𝕋^d, d ≥ 2 (so at least one stationary measure is singular); generic uniqueness for C^∞ weights; atomlessness for C^s weights. Q7: mixing of every ergodic stationary measure under C^s smoothness, with no gap and no Doeblin. It is also the KB's best secondary source on what Sinai 1999 and Kaloshin–Sinai 2000 proved.
**Read:** full text (arXiv v1, 15 pp.; the analytic construction of §5.2 read for structure only)

## Summary
The object is the "EVP process" on 𝕋^d with kernel p(z)δ_{z+α} + q(z)δ_{z−α}, p, q > 0 continuous, p + q = 1. That is EGF's two-map operator with Φ₁ = R_α, Φ₂ = R_α⁻¹ (translations of the torus) and state-dependent weights. Call p **symmetric** if ∫log(p/q) = 0. Known results, as restated: Sinai (Diophantine α, smooth p: uniquely ergodic and stable); Kaloshin–Sinai (asymmetric p: same, without Diophantine conditions, any dimension); Conze–Guivarc'h (d = 1, BV: uniquely ergodic); Czudek–Dolgopyat (uniquely ergodic ⇒ stable; mixing rates and CLT under Diophantine conditions); Brémont and Chevallier (continuous or Lipschitz symmetric p with atomic stationary measures, non-uniqueness).
Theorem 1:
1. for smooth symmetric p, unique ergodicity and stability hold on a dense G_δ;
2. for every d ≥ 2 there are an irrational α and **analytic** symmetric p with **at least two ergodic stationary measures**, necessarily atomless;
3. for p ∈ C^s(𝕋^d), s = s(d), every stationary measure is atomless and every ergodic stationary measure is **mixing**.

The method goes through the quasi-invariance equation R*₋α µ = hµ of [[conze2000marches]] and ratio ergodic theorems. Higher-dimensional recurrence of Birkhoff sums (Moshchevitin) replaces Denjoy–Koksma.

## Key points
- [V] Setting: kernel p(z, ·) = p(z)δ_{R_α z} + q(z)δ_{R₋α z} on 𝕋^d, with p, q strictly positive continuous and p + q = 1. The dual operator is Uϕ(z) = p(z)ϕ(R_α z) + q(z)ϕ(R_α⁻¹ z) (§1.1). This is P_α with Φ₁ = R_α, Φ₂ = R_α⁻¹.
- [V] A stationary measure exists by Krylov–Bogoliubov. If α₁, …, α_d, 1 are rationally dependent there are infinitely many stationary measures with disjoint topological supports (§1.1).
- [V] Definitions: uniquely ergodic means exactly one stationary measure. Stable means uniquely ergodic with Pⁿν → µ weak-* for every ν. Mixing (for an ergodic stationary µ) means ∫Uⁿϕ ψ dµ → ∫ϕ dµ ∫ψ dµ for ϕ, ψ ∈ C(𝕋^d). Stable ⇒ mixing, not conversely (§1.1).
- [S: as restated by czudek2025simple] Sinai [18] (J. Stat. Phys. 94, 1999): if α is Diophantine and p is sufficiently smooth, the EVP process is uniquely ergodic and stable (§1.2).
- [S: as restated by czudek2025simple] Kaloshin–Sinai [11] (AMS Transl. 198, 2000): if p is asymmetric, the same holds without the Diophantine assumption. Both results hold in arbitrary dimension (§1.2).
- [V] Conze–Guivarc'h [5] (d = 1): if log p(z)/q(R_α z) is continuous of bounded variation and α irrational, the EVP process is uniquely ergodic (§1.2). Checked against [[conze2000marches]] Cor. 5.8: consistent (CG also allow non-continuous BV h).
- [S: as restated by czudek2025simple] Czudek–Dolgopyat [6] (ALEA 21, 2024): in any dimension every uniquely ergodic EVP process is stable. They also give mixing rates and a CLT for a Diophantine environment (§1.2).
- [S: as restated by czudek2025simple] Brémont [2]: d = 1, a continuous symmetric p with infinitely many ergodic stationary measures. Chevallier [4]: for every α a continuous symmetric p with a non-uniquely-ergodic process, Lipschitz if α is Diophantine. Both constructions have **atomic** stationary measures (§1.2).
- [V] Theorem 1(1): for every α, the set of smooth symmetric p (C^∞ topology) for which the walk is uniquely ergodic and stable contains a dense G_δ (§1.3). The proof transfers Chevallier's generic uniqueness for (E) through Ξ(h) = h/(1 + h) and then applies Czudek–Dolgopyat for stability (§5.1).
- [V] Theorem 1(2): for every d ≥ 2 there exist α with α₁, …, α_d, 1 rationally independent and **analytic** symmetric p, q with at least two different ergodic stationary measures (§1.3). The abstract says these are necessarily atomless (by Thm 1(3)).
- [V] Theorem 1(3): there is s = s(d) < ∞ such that for p, q ∈ C^s(𝕋^d) every stationary measure is atomless and every ergodic stationary measure is mixing (§1.3).
- [V] Section 2: for µ quasi-invariant (R*₋α µ = hµ), the Perron–Frobenius operator is P*ϕ(z) = q(R_α z)h(z)ϕ(R_α z) + p(R₋α z)h⁻¹(R₋α z)ϕ(R₋α z). If h = p/(q∘R_α) and µ solves (5), then P*1 = 1 and µ is stationary. The converse fails in general (see [5] Thm 3.1). With h ≡ 1 (µ = Lebesgue) this gives P*1 = q∘R_α + p∘R₋α, i.e. **F2** for two maps.
- [V] Ellipticity: p separated from 0 and 1, so δ ≤ pⱼ ≤ 1 − δ. For symmetric p the walk on ℤ is recurrent (annealed and quenched), and the strong ratio limit property holds (Lemma 5), with explicit ratios ρₙ(z) of products of p/q along the orbit (§3).
- [V] The proof of Thm 1(1) uses Conze–Guivarc'h Thm 3.1: for symmetric p, atomless ergodic stationary measures solve (E) (§5.1).
- [P] Proof of Thm 1(3) (§5.3), as read: for symmetric p, the operator T² (with Tϕ = h·(ϕ∘R_α)) is conservative and ergodic on L¹(µ) for any ergodic stationary µ, and the Chacon–Ornstein ratio theorem, the strong ratio limit property and a hitting-time decomposition give ∫U^{2n}ϕ ψ dµ → 0 for ∫ϕ dµ = 0. The intermediate bound seems to control ∫|U^{2n}ϕ| dµ, i.e. L¹(µ) convergence, but the absolute-value bars are lost in extraction and even in the layout rendering. Check against the journal version before relying on the stronger reading.

## Verified quotes
> "arXiv:2412.10790v1 [math.DS] 14 Dec 2024" — p. 1

> "Here we construct an analytic quasi periodic environment on higher dimensional torus such that the EVP process is not uniquely ergodic. The stationary measures in this counterexample are necessarily atomless." — p. 1, Abstract

> "where Rα denotes the rotation of angle α, will be referred to as the EVP process of a random walk in quasi periodic environment" — §1.1

> "Uϕ(z) = p(z)ϕ(Rα z) + q(z)ϕ(Rα−1 z)." — §1.1, (3)

> "We say that the process (1) is uniquely ergodic if there exists exactly one stationary measure. The process is called stable if it is uniquely ergodic and P n ν converges in the weak-∗ topology to the unique stationary measure for every ν ∈ M(Td ). Obviously the unique stationary measure of a stable process is necessarily mixing but not vice versa." — §1.1

> "Since Td is compact and p, q are continuous, the Krylov-Bogoliubov technique ensures the existence of a stationary measure for (1). If α1 , · · · , αd , 1 are not rationally independent then obviously the Markov chain (1) possesses infinitely many stationary measures with disjoint topological supports." — §1.1

> "A function p is called symmetric if" — §1.2

> "Sinai proved [18] that if ... is Diophantine and p is sufficiently smooth then the EVP process (1) is uniquely ergodic and stable." — §1.2

> "Later Kaloshin and Sinai [11] proved that if p is asymmetric then the same assertion holds even without the assumption that ... is Diophantine. Both of these results hold in arbitrary dimension." — §1.2

> "In dimension one Conze and Guivarc’h [5] showed ... is continuous of bounded variation, ... is irrational then the EVP process" — §1.2

> "More recently the author in collaboration with D. Dolgopyat [6] proved that (no matter what the dimension is) every uniquely ergodic EVP process (1) is necessarily stable and obtained rates of mixing and the Central Limit Theorem in the case of Diophantine random environment." — §1.2

> "In dimension one Bremont [2] constructed a continuous symmetric p with infinitely many ergodic stationary measures. In higher dimension Chevallier [4] showed that for every α there exists a continuous symmetric p giving rise to a non uniquely ergodic process. He proved also that if ... is assumed to be Diophantine then p can be made Lipschitz." — §1.2

> "It is important to note that in both [2] and [4] the authors construct the EVP processes with atomic stationary measures." — §1.2

> "The result below says that the unique ergodicity is not implied even if p is analytic. Moreover, if p is sufficiently smooth then every stationary measure is mixing and atomless. This answers Question 2.8 in [7] in dimension d ≥ 2." — §1.3

> "Then G0 contains a dense Gδ set." — §1.3, Thm 1(1)

> "For every d ≥ 2 there exist α = (α1 , · · · , αd ) and p, q ∈ C ω (Td ) (symmetric) such that α1 , · · · , αd , 1 are rationally independent and the random walk in (1) possesses at least two different ergodic stationary measures." — §1.3, Thm 1(2)

> "For every d ≥ 1 there exists s = s(d) < ∞ such that if p, q ∈ C s (Td ) then every stationary measure of (1) is atomless. Moreover, every ergodic stationary measure µ is mixing" — §1.3, Thm 1(3)

> "As observed in [5] the study of stationary measures of (1) is related to the study of quasiinvariance equation below." — §2

> "P ∗ ϕ(z) = q(Rα z)h(z)ϕ(Rα z) + p(R−α z)h−1 (R−α (z))ϕ(R−α (z))." — §2

> "Indeed, it is easy to check that in that case P ∗1 = 1. Let us note the converse is not true anymore (however, see Theorem 3.1 in [5])." — §2

> "A solution of (5) is atomless if and only if" — §2, proof of Lemma 3

> "It can be shown that if p is symmetric then (ξn ) is recurrent with respect to both the annealed and quenched law" — §3

> "Since p is separated from 0 and 1, there exists δ > 0 such that δ ≤ pj ≤ 1 − δ for every j, z ∈ Td ." — §3

> "are atomless, thus Theorem 3.1 [5] and the fact that p is symmetric imply that both µ1 , µ2" — §5.1

> "Let us fix α1 , α2 , · · · , αd , d > 2, such that α1 , · · · , αd , 1 is rationally independent." — §5.2

> "Fix d ≥ 1, p ∈ C s (Td ) symmetric, where s = s(d) is given by Corollary ... to Theorem 61 [15]." — §5.3

> "[6] K. Czudek and D. Dolgopyat. The central limit theorem and rate of mixing for simple random walks on the circle. ALEA Lat. Am. J. Probab. Math. Stat., 21(2):1853–, 2024." — p. 15, references

> "[11] V. Yu. Kaloshin and Ya. G. Sinai. Nonsymmetric simple random walks along orbits of ergodic automorphisms. In On Dobrushin’s way. From probability theory to statistical physics, volume 198 of Amer. Math. Soc. Transl. Ser. 2, pages 109–115." — p. 15, references

> "[18] Ya. G. Sinai. Simple random walks on tori. J. Statist. Phys., 94(3-4):695–708, 1999." — p. 15, references

> "[8] D. Dolgopyat and I. Goldsheid. Invariant measure for random walks on ergodic environments on a strip. Ann. Probab., 47(4):2494–2528, 2019." — p. 15, references

## Methods and evidence
- Data / setting: Γ = ℤ acting on 𝕋^d by one translation R_α. Weights p continuous, C^s, C^∞ or analytic (C^ω), always strictly between 0 and 1.
- Method:
  - reduction of stationarity to the quasi-invariance equation (Conze–Guivarc'h);
  - the Chacon–Ornstein ratio ergodic theorem for the L¹(µ)-contraction ϕ ↦ h·(ϕ∘R_α);
  - Moshchevitin's theorem: zero-mean C^s functions over any irrational rotation have Birkhoff sums with finite lim inf |Sⱼf(z)| at every z. This gives divergence of Σ exp(Sⱼf) and atomlessness, replacing Denjoy–Koksma;
  - a diagonal/inductive construction of an analytic f and a Liouville-type α (limit of rationals aⱼ/qⱼ) with two different limits of Cesàro ratios;
  - the strong ratio limit property for the recurrent walk on ℤ.

  **No spectral gap, no Doeblin/Harris, no TV**: all arguments are orbitwise and weak-*.
- Baselines / evaluation: n/a (pure mathematics).
- Artifacts: none.

## Limitations and caveats
- Γ = ℤ (a single translation and its inverse) on 𝕋^d. Several translations (ℤ^k) and non-abelian families (SL₂(ℤ), S² rotations) are not treated.
- Mixing is qualitative, with no rate. Rates exist only under Diophantine conditions in Czudek–Dolgopyat [6], not read here.
- The proof of Thm 1(3) (§5.3) is written for **symmetric** p. Theorem 1(3) is stated without that word, and the asymmetric case presumably relies on Kaloshin–Sinai's stability [S], which is not spelled out.
- Slips in arXiv v1:
  - Lemma 3's proof says a solution of (5) is "atomless if and only if Σ exp(Sₙf(z₀)) < ∞ for some z₀". By [[conze2000marches]] Prop. 3.3, that summability is the condition for an **atomic** solution, so "atomless" should read "has an atom". The lemma's conclusion, and how it is used, are consistent with the corrected reading.
  - §5.2 says "d > 2" where the theorem and the reduction need d ≥ 2.
- The CG paper is restated accurately, but CG's own hypothesis is h of bounded variation (not necessarily continuous).
- The paper does not discuss absolute continuity of the stationary measures w.r.t. Lebesgue. Singularity in the counterexample is a reader's deduction (see Relevance).
- Abstract vs. theorem: "mixing with respect to any ergodic stationary measure under some smoothness assumption" matches Thm 1(3), and "not uniquely ergodic ... analytic" matches Thm 1(2). No overclaim.

## Relevance to the questions
- **(v) Q5 invariant measures.** For two maps (a translation of 𝕋^d and its inverse) with positive weights:
  - existence of a stationary probability always holds (Krylov–Bogoliubov);
  - uniqueness is generic for smooth symmetric weights (Thm 1(1)), holds for asymmetric weights [S: Kaloshin–Sinai, any d] and under Diophantine α with smooth p [S: Sinai 1999], and **fails for some analytic symmetric weights when d ≥ 2** (Thm 1(2));
  - atomless for C^s weights (Thm 1(3)).

  No density formula and no bound on dλ̂/dλ in this paper. Reader's deduction, not in the paper: in the Thm 1(2) example at most one stationary measure can be ≪ Lebesgue, since an a.c. one is equivalent to λ and unique by [[conze2000marches]] Prop. 2.3 / Kozlov in [[dolgopyat2019invariant]]. So at least one ergodic stationary measure is **singular and atomless**, for analytic weights bounded away from 0 and 1.
- **(vi) Q6 gaps.** Nothing: no L² gap, no spectral radius, no comparison. Rates of mixing are only cited (Czudek–Dolgopyat [6], Diophantine case).
- **(vii) Q7 ergodicity / mixing without a gap.**
  - Positivity plus continuity gives existence only.
  - BV gives uniqueness in d = 1 (CG); C^s gives atomlessness and mixing of each ergodic stationary measure, in any d.
  - Analyticity does **not** give uniqueness in d ≥ 2 (symmetric case).
  - Asymmetry gives uniqueness and stability in any d (Kaloshin–Sinai [S]).

  A softmax head on 𝕋^d is analytic and bounded away from 0 and 1:
  - generically it is asymmetric (∫log(α₁/α₂) ≠ 0), so it falls under Kaloshin–Sinai;
  - when symmetric, Thm 1(3) still gives atomless mixing ergodic components, but not uniqueness.

  The method is designed for isometries (translations).
- **(viii) Q8 / Lean.**
  - Definitions: the EVP kernel as `ProbabilityTheory.Kernel`; "stationary", "uniquely ergodic", "stable" (weak-* convergence), "mixing" (correlations against continuous functions).
  - Provable from Mathlib:
    - the Section 2 computation of P* (F2 at h ≡ 1) with `Measure.map`, `withDensity`, `lintegral_map`;
    - Krylov–Bogoliubov existence (Mathlib has weak-* compactness of probability measures on compact metric spaces, but a packaged Krylov–Bogoliubov for Markov kernels may need writing);
    - "rationally dependent ⇒ non-unique" from invariant subtori.
  - Carry as named cited Props:
    - Thm 1(2): d ≥ 2 ⇒ ∃ α irrational and p ∈ C^ω(𝕋^d, (0,1)) symmetric with ≥ 2 ergodic stationary measures. This is useful as a **refutation witness** that "positive smooth weights ⇒ unique λ̂ ~ λ" is false beyond Γ = ℤ acting on the circle;
    - Thm 1(3): p ∈ C^{s(d)} ⇒ every ergodic stationary measure is mixing;
    - Kaloshin–Sinai [S]: asymmetric ⇒ uniquely ergodic and stable. Cite only through a primary text.
  - F-status:
    - **F2 confirmed** [V] (§2, P* formula with h ≡ 1, plus P*1 = 1 for solutions of (E));
    - **F6 confirmed and strengthened** [V]+deduction: analytic weights bounded below do not even give uniqueness of the stationary measure on 𝕋^d, d ≥ 2;
    - F1, F3, F4 and F5: silent (F3 only through the cited CG Thm 3.1).

## Contradictions and tensions
- [[conze2000marches]]: restated accurately (Cor. 5.8) and used (Thm 3.1). It shows that CG's one-dimensional uniqueness (BV) does **not** extend to d ≥ 2 even for analytic weights. Agreement on the mechanism (quasi-invariance equation); a dimension-dependent difference in outcome. There is also a small inconsistency with CG Prop. 3.3 in Lemma 3's proof wording (see Limitations).
- [[dolgopyat2019invariant]] (cited as [8]): consistent. The Thm 1(2) example is symmetric (recurrent), where DG's Cor. 6.5 makes an a.c. measure hinge on a homological equation. By the reader's deduction under Relevance (v), at least one ergodic component is singular.
- [[berkes2023random]]: the constant-weight case p ≡ const of the same walk. No interaction; it does not cite these works.
- [[conze2013ergodicity]] Open Question 3: this paper is the most recent partial answer for Γ = ℤ on tori. Its non-uniqueness result is a warning that positivity plus analyticity is not enough without either a drift, a Diophantine condition, or (untested here) a spectral gap of the constant-weight operator, which Γ = ℤ never has.
- Round-4 IFS notes [[barnsley1988invariant]], [[szarek2003invariant]], [[diaconis1999iterated]]: their Dini/positivity conditions on the weights give uniqueness only together with contraction on average. Thm 1(2) shows concretely that for isometries (translations of 𝕋^d, d ≥ 2) even **analytic** positive weights do not give uniqueness. Consistent with their warnings and sharper for EGF.

## Open questions
- Does Thm 1(3)'s proof actually give L¹(µ) (hence L²(µ)) convergence of Uⁿϕ, not just weak mixing? (absolute-value bars lost in extraction.) This matters for EGF's convergence claim without a gap.
- Do the counterexamples survive when the constant-weight operator has a spectral gap (non-amenable Γ on 𝕋² or S²)? Nothing here.
- Primary text of Sinai 1999 and Kaloshin–Sinai 2000: needed before any [S] claim is promoted.

## Leads for next round
- term: "EVP process", "quasi periodic environment", "symmetric / asymmetric environment", "stable Markov chain (weak-* convergence)", "strong ratio limit property", "Khintchine singular Diophantine systems".
- cited:
  - [6] Czudek–Dolgopyat, "The central limit theorem and rate of mixing for simple random walks on the circle", ALEA 21 (2024) (rates of mixing for P_α on the circle: closest thing to a quantitative Q6/Q7 answer for Γ = ℤ);
  - [4] N. Chevallier, "Mesures quasi-invariantes sur le tore T^d", J. Anal. Math. 92 (2004) (generic uniqueness, Lipschitz counterexamples);
  - [7] Dolgopyat–Fayad–Saprykina, "Erratic behavior for 1-dimensional random walks in a Liouville quasi-periodic environment", EJP 26 (2021) (Question 2.8);
  - [11] Kaloshin–Sinai 2000 (asymmetric ⇒ uniquely ergodic, stable);
  - [18] Sinai 1999 (sinai1999simple);
  - [15] Moshchevitin, Russian Math. Surveys 65 (2010) (recurrence of Birkhoff sums, the C^s condition);
  - [3] Brémont, Stoch. Dyn. 9 (2009), "Random walk in quasi-periodic random environment".
- KB candidates to promote: czudek2023unique, czudek2023mixing ("Unique ergodicity / Mixing of a generic simple symmetric random walk on the circle").
- author: K. Czudek; D. Dolgopyat; N. Chevallier; B. Fayad.
