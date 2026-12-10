# bahsoun2005position — Position dependent random maps in one and higher dimensions

Wael Bahsoun, Paweł Góra
Studia Mathematica 166 (3) (2005) 271–286 · doi:10.4064/sm166-3-5 · `pdf/bahsoun2005position.pdf` (journal typeset version; received 19 Dec 2003, revised 23 Aug 2004)

**Tier: T2** — peer-reviewed (Studia Math.), short and complete, built on the standard Lasota–Yorke / Boyarsky–Góra bounded-variation technique; not reproduced inside this KB. Two cross-reference slips in the proof of Thm 6.3 and a 10⁻⁴ rounding slip in Example 7.1 do not affect the results.
**Relevance: 2** — Q5: the a.c.i.m. theorem for transfer operators with position-dependent probabilities. Its expansion hypothesis Σ p_k/|τ_k′| < 1 holds with value exactly 1 for isometries, so isometries are the excluded borderline, for every iterate. It also gives the general density formula from which F2 follows. Q7: it names the regularity used on the weights (BV, piecewise C¹).
**Read:** full text (16 pp.)

## Summary
A random map picks τ_k with probability p_k(x), which depends on the current point. The paper studies its Perron–Frobenius (transfer) operator P_T f = Σ_k P_{τ_k}(p_k f) acting on densities (§2), where P_{τ_k} is the transfer operator of τ_k. It proves that P_T keeps the usual properties: it is linear, positive and an L¹ contraction, its fixed densities are the invariant a.c. measures, and it composes (Lemma 3.1). On an interval, the maps are piecewise monotone and differentiable. Set g_k = p_k/|τ_k′|. Condition (A) asks Σ_k g_k < α < 1 and Condition (B) asks g_k ∈ BV. Under them a Lasota–Yorke inequality in BV holds for an iterate (Lemmas 4.2–4.4), so Theorem 4.5 gives an absolutely continuous invariant measure (a.c.i.m.) and quasi-compactness of P_T on BV(I). This relaxes Góra–Boyarsky 2003, which needed every τ_k to be C² expanding. Example 5.1 includes an identity branch and a translation branch. On a bounded domain of ℝⁿ, Condition (C) asks Σ_k p_k‖Dτ_{k,i}⁻¹‖ < σ < 1, and Theorem 6.4 adds σ(1 + 1/a) < 1, with a a geometric constant of the partition. Under these, a multidimensional-BV Lasota–Yorke inequality gives an a.c.i.m. (Thms 6.3–6.4). Example 7.1 checks this for a 2-D Markov map with explicitly computed densities.

## Key points
- [V] Setting: τ_1…τ_K piecewise one-to-one, non-singular on a common partition. The probabilities p_k(x) ≥ 0 are measurable with Σ_k p_k(x) = 1. The transition function is P(x, A) = Σ_k p_k(x)χ_A(τ_k x) (§2). This is exactly EGF's kernel K(x, ·) = Σ_i α_i(x)δ_{Φ_i x}.
- [V] The density of P*µ for µ = f·λ is P_T f = Σ_k P_{τ_k}(p_k f), and the paper calls P_T "the Perron–Frobenius operator of the random map T". In branch form it is (P_T f)(x) = Σ_{k,i} p_k(τ_{k,i}⁻¹x) f(τ_{k,i}⁻¹x) / J_{k,i}(τ_{k,i}⁻¹x) · χ_{τ_k(I_i)}(x), with J_{k,i} the Jacobian of τ_{k,i} w.r.t. λ (§2). [P] The branch formula is garbled in the text extraction; the sentence defining J and P_T is quoted.
- [V] Lemma 3.1: P_T is linear, non-negative and an L¹ contraction, and P_T f = f ⇔ µ = f·λ is T-invariant. Item (v): P_{T∘R} = P_R∘P_T, in particular P_{T^N} = P_T^N (§3).
- [V] Condition (A): Σ_k g_k(x) < α < 1 with g_k = p_k/|τ_k′|. Condition (B): g_k ∈ BV(I) (§4).
- [V] Lemma 4.2, a Lasota–Yorke inequality: V_I P_T f ≤ A V_I f + B‖f‖₁ with A = 3α + max_i Σ_k V_{I_i} g_k and B = 2βα + β max_i Σ_k V_{I_i} g_k, where β = max_i λ(I_i)⁻¹. Lemma 4.3: Condition (A) propagates to iterates, Σ_w p_w/|T_w′| < α^N. Lemma 4.4: W_n ≤ nα^{n−1}W_1. The proof of Thm 4.5 chooses N with A_N = 3α^N + W_N < 1 (§4).
- [V] Theorem 4.5: (A) and (B) ⇒ T preserves an a.c.i.m., and P_T is quasi-compact on BV(I). Remark 4.6: (A) for some iterate T^m suffices (§4).
- [P] **Isometries are the excluded borderline.** If |τ_k′| ≡ 1 for all k, then Σ_k g_k = Σ_k p_k = 1, so (A) fails. By Lemma 4.3's computation, Σ_w p_w/|T_w′| = Σ_w p_w = 1 for every N, so Remark 4.6 cannot rescue it. In dimension n, Condition (C) with ‖Dτ⁻¹‖ = 1 again sums to 1 (reader's check; the paper never discusses isometries).
- [V] Example 5.1: τ_1 is the doubling map on [0, ½] and the **identity** on (½, 1], with p_1 = 2/3 on [0, ½] and 1/3 on (½, 1]. τ_2 is the **translation** x + ½ on [0, ½] and doubling on (½, 1], with p_2 = 1/3 and 2/3. Then Σ_k g_k = 2/3 < 1. The invariant density is f = (2/3, 4/3) on the two halves, so it is **not** Lebesgue (§5). [P] Isometric branches are allowed when, at every point, enough probability sits on expanding branches. The weights then decide which density is invariant.
- [S: via this paper] Góra–Boyarsky 2003 (ref. [5], `gora2003absolutely`, J. Math. Anal. Appl. 278, 225–242) began the study of position-dependent random maps, gave sufficient conditions for an a.c.i.m., and provided the definition of P_T followed in §2. Its conditions apply only when all τ_k are C² expanding. Example 5.1 is outside them (§1, §2, §5).
- [S: via this paper] Stenflo 2002 (ref. [10]) is cited for the "rich literature" on position-dependent random maps whose τ_k are **continuous contracting** transformations (§1).
- [V] §6 setting: S ⊂ ℝⁿ bounded; τ_k piecewise C² and non-singular on a partition into closed domains with piecewise C² boundary whose faces meet at angles bounded away from 0; p_k piecewise C¹. Condition (C): max_i Σ_k p_k(x)‖Dτ_{k,i}⁻¹(τ_{k,i}x)‖ < σ < 1 (§6).
- [V] Theorem 6.3: V(P_T f) ≤ σ(1 + 1/a)V(f) + (M + σ/(aδ))‖f‖₁, with M = max_i Σ_k sup_{S_i} |Dp_k − p_k DJ_{k,i}/J_{k,i}|. Theorem 6.4: if also σ(1 + 1/a) < 1, there is an a.c.i.m. and P_T is quasi-compact on BV(S) (§6).
- [V] Example 7.1: two piecewise-linear Markov maps of I², with weights 0.215/0.216 and 0.785/0.784 and a = 1, give σ(1 + 1/a) ≈ 0.9998 < 1. The "Euclidean matrix norm" values √2/3 and √13/6 are Frobenius norms. The invariant density is piecewise constant and non-uniform: f_1 = … = f_6 = 9/6.29739 and f_7 = f_8 = f_9 = (0.29739/3)f_1 (§7). [P] The reader recomputes 2(0.216·√13/6 + 0.785·√2/3) = 0.99970, not 0.9998; the conclusion is unaffected.
- [V] Remark 4.7: the graph-theoretic bound on the **number** of a.c.i.m.'s of Góra 1992 (ref. [4]) carries over to position-dependent probabilities. Nothing else is said about uniqueness, ergodicity, mixing or rates (§4).

## Verified quotes
> "There is a rich literature on random maps with position dependent probabilities with τ1 , . . . , τK being continuous contracting transformations (see [10])." — §1

> "We point out that studying such dynamical systems was begun in [5], where sufficient conditions for the existence of an absolutely continuous invariant measure were given." — §1

> "The conditions in [5] are applicable only when τ1 , . . . , τK are C 2 expanding transformations (see [5] for details)." — §1

> "In Section 2, following the ideas of [5], we formulate the definition of a random map T with position dependent probabilities and introduce its Perron–Frobenius operator." — §1

> "is a set of position dependent ... measurable probabilities, i.e., k=1 pk (x) = 1, pk (x) ≥ 0 for any x ∈ X" — §2

> "We say that the measure µ is T -invariant iff P∗ µ = µ, i.e.," — §2

> "If µ has density f with respect to λ, then P∗ µ also has a density which we denote by PT f ." — §2

> "where Jk,i is the Jacobian of τk,i with respect to λ." — §2

> "where Pτk is the Perron–Frobenius operator corresponding to the transformation τk (see [1] for details). We call PT the Perron–Frobenius operator of the random map T ." — §2

> "(iii) PT f = f ⇔ µ = f · λ is T -invariant;" — §3, Lemma 3.1

> "(v) PT ◦R = PR ◦ PT . In particular , PTN f = PT N f ." — §3, Lemma 3.1

> "Let gk (x) = pk (x)/|τk0 (x)|, k = 1, . . . , K. We assume the following conditions:" — §4

> "Condition (A). ... gk (x) < α < 1, x ∈ I." — §4

> "Condition (B). gk ∈ BV(I), k = 1, . . . , K." — §4

> "The inequality (4.1) guarantees the existence of a T -invariant measure absolutely continuous with respect to Lebesgue measure and the quasi-compactness of the operator PT with all the consequences of this fact (see [1])." — §4

> "A = 3α + max" — §4, Lemma 4.2

> "B = 2βα + β max" — §4, Lemma 4.2

> "Wn ≤ nαn−1 W1 ," — §4, Lemma 4.4

> "Let N be such that AN = 3αN + WN < 1." — §4, proof of Thm 4.5

> "Theorem 4.5. Let T be a random map which satisfies conditions (A) and (B). Then T preserves a measure which is absolutely continuous with respect to Lebesgue measure. The operator PT is quasi-compact on BV(I) (see [1])." — §4

> "Remark 4.6. It is enough to assume that condition (A) is satisfied for some iterate T m , m ≥ 1." — §4

> "The proof of [4], which uses graph theoretic methods, goes through analogously in our case, i.e., when T is a random map with position dependent probabilities." — §4, Remark 4.7

> "We present an example of a random map T which does not satisfy the conditions of [5], yet it preserves an absolutely continuous invariant measure under conditions (A) and (B)." — §5

> "2x for 0 ≤ x ≤ 1/2, 2/3 for 0 ≤ x ≤ 1/2," — §5, Example 5.1 (τ1 and p1 on the left half)

> "x for 1/2 < x ≤ 1, 1/3 for 1/2 < x ≤ 1," — §5, Example 5.1 (τ1 and p1 on the right half)

> "1/3 for 0 ≤ x ≤ 1/2, 2/3 for 1/2 < x ≤ 1." — §5, Example 5.1 (p2)

> "x + 1/2 for 0 ≤ x ≤ 1/2," — §5, Example 5.1 (τ2 on the left half)

> "gk (x) = 2/3 < 1. Therefore, T satisfies conditions (A) and (B)." — §5, Example 5.1

> "If the invariant density of T is f = [f1 , f2 ], normalized by f1 + f2 = 2 and satisfying the equation f PT = f , then f1 = 2/3 and f2 = 4/3." — §5, Example 5.1

> "Let τk : S → S, k = 1, . . . , K, be piecewise one-to-one and C 2 , non-singular transformations on a partition P of S" — §6

> "We will also assume that the probabilities pk (x) are piecewise C 1 functions" — §6

> "Condition (C). ... (τk,i (x))k < σ < 1." — §6

> "Theorem 6.4. Let T be a random map which satisfies condition (C). If σ(1 + 1/a) < 1, then T preserves a measure which is absolutely continuous with respect to Lebesgue measure. The operator PT is quasi-compact on BV(S) (see [1])." — §6

> "By Lemma 4.3, Jk,i" — §6, proof of Thm 6.3 (should read Lemma 6.1)

> "k is 2/3. Then" — §7, Example 7.1 (‖Dτ2,i⁻¹‖ = √2/3)

> "13/6, and the" — §7, Example 7.1 (‖Dτ1,i⁻¹‖ = √2/3 or √13/6)

> "(τk,i (x))k ≤ 0.216" — §7, Example 7.1

> "p1 = (0.215, 0.216, 0.216, 0.216, 0.215, 0.216, 0.216, 0.216, 0.215)," — §7, Example 7.1

> "p2 = (0.785, 0.784, 0.784, 0.784, 0.785, 0.784, 0.784, 0.784, 0.785)," — §7, Example 7.1

> "For this partition P, we have a = 1, which implies" — §7, Example 7.1

> "≈ 0.9998 < 1." — §7, Example 7.1

> "Euclidean matrix norm kDτ2,i" — §7, Example 7.1

> "f1 = f 2 = f 3 = f 4 = f 5 = f 6 =" — §7, Example 7.1

> "9 , 6.29739" — §7, Example 7.1

> "0.29739 f1 ." — §7, Example 7.1

## Methods and evidence
- Data / setting: piecewise monotone differentiable maps of [a, b]; piecewise C² maps of a bounded domain of ℝⁿ with piecewise C² partition boundaries. The probabilities are position-dependent, in BV (1-D) or piecewise C¹ (n-D).
- Baselines: Góra–Boyarsky 2003 (C² expanding maps only); Pelikan 1984 and Morita 1985 for constant probabilities; Boyarsky–Góra, *Laws of Chaos*, for the "standard technique" (Ionescu-Tulcea–Marinescu quasi-compactness from a Lasota–Yorke inequality).
- Evaluation: proofs. The two examples are piecewise-linear Markov maps whose transfer operators reduce to matrices, so the invariant densities are computed exactly.
- Artifacts: none.

## Limitations and caveats
- **Expansion is essential.** Both main theorems need the weighted inverse derivative averaged by p_k to be < 1 at every point: strict expansion on average, pointwise. Isometries give exactly 1 for every iterate, so they are excluded (see Key points). Hyperbolic toral automorphisms fail (C) as well: they have a contracting direction, so ‖Dτ⁻¹‖ > 1. The 1-D theory does not apply to them at all.
- Quasi-compactness on BV is stated, but no peripheral-spectrum analysis, uniqueness, mixing or rate is drawn from it. Uniqueness is deferred to Remark 4.7 (a count of a.c.i.m.'s).
- The density is in BV, hence bounded **above**, but no lower bound on the density is given or claimed.
- Slips. The proof of Thm 6.3 cites "Lemma 4.3" and "Lemma 4.2" where Lemmas 6.1 and 6.2 are meant. Example 7.1's 0.9998 should be 0.9997 by the reader's recomputation. Example 7.1's matrix norm is the Frobenius norm, which the paper calls "Euclidean". None affects a conclusion.
- The text extraction garbles the displayed formulas (the branch form of P_T, Condition (A), Condition (C)). Those are recorded as [P] or quoted only in fragments.
- The abstract's headline (sufficient conditions for an a.c.i.m. on the interval and in ℝⁿ) matches Theorems 4.5 and 6.4. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(v) Q5 invariant measures.** *Existence and absolute continuity*: yes, under pointwise average expansion ((A)+(B), or (C) with σ(1 + 1/a) < 1), with a BV density. *Uniqueness*: not addressed beyond Remark 4.7. *Density bounds*: BV ⇒ an upper bound on dλ̂/dλ; no lower bound. *Hypotheses*: expansion on average, plus regularity of the weights (BV in 1-D, piecewise C¹ in n-D). No arithmetic, reversibility or cohomological condition is used. *For EGF*: the theorems never apply, because every Φ_i preserves λ and has unit Jacobian. The sum in (A) is identically 1, and (C) fails (= 1 for rotations; > 1 for hyperbolic SL_d(ℤ) maps). *Counterexamples*: none. Example 5.1 is a useful positive model: isometric branches (identity, translation) plus position-dependent weights yield a non-uniform invariant density (2/3, 4/3). Weights alone already move λ̂ away from λ.
- **(vi) Q6 gaps.** Nothing in L². The only spectral statement is quasi-compactness of P_T on BV, the Ionescu-Tulcea–Marinescu route, which for isometries has Lasota–Yorke constant A ≥ 1 and so gives nothing.
- **(vii) Q7 ergodicity / mixing without a gap.** The regularity asked of the weights is mild: g_k ∈ BV (1-D); p_k piecewise C¹ with bounded Dp_k − p_k DJ/J (n-D). A smooth softmax head on a compact X meets it. What fails for EGF is the expansion side, not the regularity side. The method does not survive for isometries: the Lasota–Yorke contraction factor is the sum in (A) or (C), which is 1.
- **(viii) Q8 / Lean.**
  - *Definition*: the transfer operator L_α h = Σ_i (α_i h)∘Φ_i⁻¹, which is this paper's P_T with J ≡ 1 and one branch per map.
  - *Provable from Mathlib*: (1) For invertible λ-preserving Φ_i, the duality ∫(L_α h) f dλ = ∫ h (P_α f) dλ, via `MeasurePreserving.integral_comp` on each term. (2) Hence the density of λP_α w.r.t. λ is L_α 1 = Σ_i α_i∘Φ_i⁻¹ (`withDensity`, `Measure.bind` with the kernel x ↦ Σ_i α_i(x)δ_{Φ_i x}). (3) Lemma 3.1(iii) in this setting: λ̂ = hλ is invariant iff L_α h = h.
  - *F-status*:
    - **F2 confirmed** as a specialisation [P]. The paper proves P_T f = f ⇔ fλ invariant (Lemma 3.1(iii), quoted) and gives P_T in terms of P_{τ_k}(p_k f) and the Jacobian (quoted). With J ≡ 1 and invertible τ_k, P_{τ_k}g = g∘τ_k⁻¹, so P_T 1 = Σ_k p_k∘τ_k⁻¹. The paper does not state this specialisation itself.
    - **F6 consistent** [P]. Every density bound here comes from expansion, never from a lower bound on p_k. Example 5.1 has p_k ≥ 1/3 everywhere, and its density is not 1.
    - F1, F3, F4, F5: silent.

## Contradictions and tensions
- [[szarek2003invariant]] — complementary, and both exclude EGF. Szarek's place-dependent IFS theorems need **contraction** on average (r(t) < t). This paper needs **expansion** on average (Σ p_k/|τ_k′| < 1). Isometries sit exactly on the boundary between the two regimes, and neither theory covers them.
- [[rudolf2018perturbation]] — no conflict. Its Wasserstein/TV framework needs a contraction coefficient < 1 that isometric atomic kernels lack. The Keller–Liverani stability it cites (its ref. [22]) is the perturbation theory of exactly this paper's quasi-compact BV transfer operators.
- [[kontoyiannis2011geometric]], [[roberts1997geometric]] — their TV/Lyapunov frameworks are vacuous for EGF's atomic kernels (their notes). This paper works with densities instead and so is not vacuous, but it needs expansion.
- [[conze2013ergodicity]] — its §5 Question 3 (state-dependent weights µ(x, a)) is open there. This paper answers the a.c.i.m. half of it only for expanding maps.
- [[conze2000marches]] — the **isometric counterpart**, and the sharpest contrast in the KB.
  - Its Example 5.3 takes an irrational rotation with weights 2/3 on one half of the circle and 1/3 on the other, the same two-valued weights as Example 5.1 here. It proves the invariant measure **singular for every irrational angle**.
  - Here, expanding branches with the same weights give the density (2/3, 4/3).
  - With isometric moves, absolute continuity is decided by a cohomological condition on h = p/(q∘T) (its Thm 3.1, Cor. 5.8), not by any Lasota–Yorke estimate.
  - Both papers confirm F2: its (3.1.1) for two maps, this paper's P_T in general.
- [[czudek2025simple]] — same lesson on 𝕋^d. For translations with analytic positive weights there can be two ergodic stationary measures, at least one singular. Positivity and smoothness of the weights, everything this paper asks of p_k, do not give an a.c.i.m. once expansion is gone.
- [[diaconis1999iterated]] — consistent. Its Example 6.1 (identity and doubling, weights ½) satisfies Condition (A) here, Σg_k = ½·1 + ½·½ = 3/4 < 1 (reader's check). So Thm 4.5 gives an a.c.i.m. (Lebesgue), while DF show infinitely many stationary probabilities. An a.c.i.m. does not mean a unique stationary law, which is why Remark 4.7 only counts a.c.i.m.'s.
- [[barnsley1988invariant]] — consistent. Its Lemma 4.2 (density equation for an a.c. invariant measure, the 1-D form of F2) is this paper's P_T f = f. Its Thm 4.3 builds weights that make a given density invariant, the same mechanism as Example 5.1, where the weights select the density.
- [[gelfert2017random]], [[abrams2025iterated]] — the circle-isometry and Lipschitz-one cases. Both use constant weights and both are outside this paper's expansion regime.

## Open questions
- Is there any a.c.i.m. theorem for random maps with position-dependent probabilities where **all** maps preserve λ? Then λ̂ ≪ λ must come from the weights alone, e.g. via a cohomological condition. Example 5.1 suggests weights can force a non-uniform density, but there expansion carries the proof.
- For EGF's isometric families, does P_α (or L_α) satisfy a Lasota–Yorke inequality on some anisotropic or negative-order space? That is the Blank–Keller–Liverani / Gouëzel–Liverani route for hyperbolic maps. It is plausible for SL_d(ℤ) moves, which are hyperbolic, but not for rotations of S².

## Leads for next round
- cited: ref. [5] Góra–Boyarsky, "Absolutely continuous invariant measures for random maps with position dependent probabilities", J. Math. Anal. Appl. 278 (2003) 225–242 (`gora2003absolutely`, no open copy). Ref. [4] Góra, "Graph-theoretic bound on number of a.c.i.m. for random transformations", Proc. AMS 116 (1992). Ref. [10] Stenflo, "Uniqueness of invariant measures for place-dependent random iterations of functions", IMA Vol. 132 (2002), the contracting-IFS uniqueness survey. Ref. [8] Morita 1985 and ref. [9] Pelikan 1984 (constant-probability random maps). Ref. [6] Góra–Boyarsky 1989 (multidimensional BV).
- term: "random map" + "position dependent probabilities"; "Perron–Frobenius operator of a random map"; "quasi-compact" + "bounded variation"; Lasota–Yorke inequality; Ionescu-Tulcea–Marinescu.
- author: W. Bahsoun (later position-dependent random-map papers, e.g. with Bose, Góra, Islam; reader's background, unverified here); P. Góra; A. Boyarsky.
- adversarial: anisotropic Banach spaces for **hyperbolic** toral automorphisms with position-dependent weights (Blank–Keller–Liverani; Gouëzel–Liverani; Baladi), the only transfer-operator route that could reach EGF family (a). Rotations of S² have no hyperbolicity to exploit.
