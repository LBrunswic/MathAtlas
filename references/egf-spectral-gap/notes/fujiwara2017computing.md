# fujiwara2017computing — Computing Kazhdan Constants by Semidefinite Programming

Koji Fujiwara, Yuichi Kabaya
Experimental Mathematics 2017 (online; doi year 2017) · doi:10.1080/10586458.2017.1396509 · arXiv:1703.04555 (v2 read) · `pdf/fujiwara2017computing.pdf`

**Tier: T2** — peer-reviewed (Exp. Math.). Its overlapping SL(3,ℤ), SL(4,ℤ) and SL(n,F_p) bounds are independently matched (slightly improved) by kaluba2018certifying. Strong internal validation: numerical bounds reproduce the known exact constants of Ã₂-groups and finite Coxeter groups. Held below T1 by thin method detail (no solver named, no code or certificate released) and an internally inconsistent Theorem 3.4.
**Relevance: 2** — Q1 (the gap-to-Kazhdan-constant inequality and when it is sharp), Q2 (constants for SL(3,ℤ), SL(4,ℤ), St₃(ℤ), Ã₂ lattices, Coxeter groups), Q3 (evidence that low-radius SOS lower bounds are near-sharp). Largely overlaps with netzer2014kazhdan and kaluba2018certifying on method.
**Read:** full text (22 pages, arXiv v2).

## Summary
The paper applies the Ozawa / Netzer–Thom SOS method to compute lower bounds on the spectral gap ε of the unnormalised Laplacian Δ = |S| − Σ s, and through √(2ε/|S|) ≤ κ(Γ,S) (BHV Prop. 5.4.5 and Rem. 5.4.7) lower bounds on Kazhdan constants. A numerical SDP solution with support radius d is certified by the Netzer–Thom residual lemma: ε − 2^{2D−1}‖c‖₁ is a spectral gap, with 2d ≤ 2^D. Unlike NT, the authors work from finite presentations, rewriting words with relators without solving the word problem.
- **Ã₂-groups (q = 2, 3), where the Kazhdan constant is known (Cartwright–Młotkowski–Steger):** the numerical bounds coincide with the exact values and the certified ones are within ~2·10⁻⁵. They show the gap is attained by an SOS supported on S (Ozawa's Example 5), and that √(2ε/|S|) = κ there.
- **Ronan's triangle groups G₁–G₄:** the numerical gap is 0.171573 ≈ (√2−1)².
- **SL(3,ℤ), SL(4,ℤ):** certified Kazhdan bounds 0.2155 and 0.3285 (SL(5,ℤ) out of reach).
- **St₃(ℤ):** 0.171028.
- **Finite groups:** Coxeter groups (matching Kassabov's exact gaps) and complex reflection groups.

## Key points
- [V] Theorem 2.1 (from BHV): if ⟨π(Δ)ξ, ξ⟩ ≥ ε⟨ξ, ξ⟩ for every unitary representation with no nonzero invariant vector, then √(2ε/|S|) ≤ κ(Γ,S) (§2). This is the one-sided Rayleigh form. BHV use the normalised Laplacian, hence no 1/|S| there (§2).
- [V] Theorem 2.2 (Ozawa) and Definition 2.3: ε(Γ,S), "the spectral gap in the sense of Ozawa", is the supremum of ε admitting Δ² − εΔ = Σ b_i*b_i. The authors assert that the spectral and SOS conditions are "equivalent for a same constant ε" by the spectral mapping theorem (§2.1). See the tension below.
- [V] Lemma 2.5 (implicit in NT): if b_1..b_m have Σ b_i*b_i in the augmentation ideal, c = Δ² − εΔ − Σ b_i*b_i is supported on products of ≤ 2^D generators, and ε − 2^{2D−1}‖c‖₁ > 0, then Γ is Kazhdan and ε − 2^{2D−1}‖c‖₁ is a spectral gap (§2.2). The `.txt` prints 2^D as "2D".
- [V] The numerical SDP value is not itself a bound: "maybe the equation does not have any 'exact' solutions with ε > 0" (§2.2). The procedure yields a "numerical (lower) bound" and a "certified (lower) bound" of κ (§2.4).
- [V] A fixed radius d can fail for three reasons: Γ not Kazhdan; no solution at that radius; insufficient computing power. A larger d can give a larger ε, so a computed ε can be below the true gap (§2.3).
- [V] Ã₂-groups: q = 2 has |S| = 14 and known κ = 0.465175…; the certified bound is 0.465164… for A1, all nine presentations certified in 0.465164–0.465167 (Table 1). q = 3 has known κ = 0.687447…, certified 0.687429–0.687433 (Table 2, §3.3).
- [V] Corollary 3.3: for these Ã₂-groups the Ozawa gap ε(G,S) is attained, by an SOS with b_i supported on S, and equality holds in √(2ε/|S|) ≤ κ (§3.2).
- [V] Ronan's groups G₁–G₄ (|S| = 6, d = 2): numerical ε = 0.171573, numerical κ-bound 0.239146…, certified κ-bounds from 0.238405 (G₃) to 0.239014 (G₁) (Table 3). Theorem 3.4 states "the spectral gap … is at least 0.238". [P] This is inconsistent with the paper's own numbers: 0.238 bounds √(2ε/|S|), not ε, whose numerical value is 0.1716. See Limitations.
- [V] SL(3,ℤ), E₃, d = 2: certified ε = 0.278648…, numerical 0.2804…, against NT's 0.1905. Certified κ ≥ 0.2155, vs NT 0.1783 and Kassabov 0.001072…; Żuk's upper bound is 0.8164…. SL(4,ℤ): certified ε = 1.29562…, numerical 1.313…, κ ≥ 0.3285 (§4, Table 4). There are 121 elements of length ≤ 2 in SL(3,ℤ) and 433 in SL(4,ℤ).
- [V] SL(5,ℤ): no positive bound, for lack of computing power (§1, §4).
- [V] Steinberg group St₃(ℤ): certified 0.171028… ≤ κ, obtained from a finite presentation alone. The authors call this a new proof of (T) (§4).
- [V] Finite Coxeter groups: the numerical bounds for √(2ε/|S|) equal the exact values from Kassabov's spectral gaps; certified bounds are slightly lower (§5.1, Tables 5–8). For G(m,1,n) their bounds stay below Bagno's κ̂, so they suspect equality in (2.1) fails (§5.2).
- [V] SL(2,F₇) at d = 2: numerical bound close to 0, no certified bound (Table 12).
- [V] Open problems posed: is the supremum ε(G,S) attained? Can the support range d be estimated in advance, and is it universally bounded (§7(5))?
- [V] No new Kazhdan groups were found (§1).

## Verified quotes
> "For SL(3, Z) and SL(4, Z) we obtain lower bounds of the Kazhdan constants, 0.2155 and 0.3285, respectively, which are better than any other known bounds."

> "We also obtain 0.1710 as a lower bound of the Kazhdan constant of the Steinberg group St3 (Z)."

> "They obtain a lower bound, 0.1783, for the Kazhdan constant of SL(3, Z) with respect to the set of elementary matrices, which is much better than any other known bounds."

> "Suppose there exists ε > 0 such that for any unitary representation π : Γ → H with no non-zero invariant vector,"

> "We remark [BdlHV] uses the normalized Laplacian, therefore the factor 1/|S| does not appear in their setting. We call ε a spectral gap and the supremum of ε the spectral gap of ∆."

> "By the spectral mapping theorem, the condition in Theorem 2.1 and the condition in Theorem 2.2 are equivalent for a same constant ε ([Oz])."

> "Also a number ε we obtain gives a lower bound of the spectral gap, which will give a lower bound of the Kazhdan constant by the inequality (2.1)."

> "A computer can find only a numerical solution, so that even if we find a solution with some ε > 0, maybe the equation does not have any “exact” solutions with ε > 0."

> "Assume ε − 22D−1 ||c||1 > 0. Then, Γ is a Kazhdan group and ε − 22D−1 ||c||1 is a spectral gap."

> "If the support range of {bi } is d, then we choose D such that 2d ≤ 2D ."

> "There are three reasons why the algorithm for a given d does not stop: (i) a group is not a Kazhdan group; (ii) it is a Kazhdan group but a solution with the support range ≤ d does not exist with ε > 0; or (iii) a solution exists in that support range but the computer does not have enough power to find a solution."

> "Also, even if the algorithm stops for some d and gives a positive ε, maybe there is a solution for bigger d that gives a larger ε, so that our ε is smaller than the spectral gap."

> "But we do not use/need the solution of the word problem of the group."

> "We know κ = 0.465175... by letting q = 2 in Theorem 3.2. We observe that our numerical bound is (almost) identical to the actual value, and the certiﬁed bound is also very close."

> "certiﬁed bound numerical solution κ by [CMS] A1 0.465164"

> "0.465167" — §3.3 Table 1 (q = 2), largest certified value (A2, A3, B2, B3, C1; read with pdftotext -layout)

> "certiﬁed bound numerical bound κ by [CMS] 1.1 0.687430"

> "0.687429" — §3.3 Table 2 (q = 3), smallest certified value (group 1.4; read with pdftotext -layout)

> "0.687433" — §3.3 Table 2 (q = 3), largest certified value (group 1.6; read with pdftotext -layout)

> "certiﬁed bound numerical bound G1 0.239014"

> "0.238405" — §3.4 Table 3, certified lower bound of sqrt(2ε/|S|) for G3, the smallest of the four (read with pdftotext -layout)

> "We know κ = 0.687447... by letting q = 3 in Theorem 3.2."

> "Then the spectral gap, ε(G, S), (in the sense of Ozawa) is achieved, ie, there is a solution bi , i ∈ S for the equation 2.2 for the ε(G, S)."

> "Also, for the S and ε(G, S), the equality holds in the inequality 2.1 in Theorem 2.1."

> "The spectral gap of Gi with respect to a, b, c and their inverses is at least 0.238."

> "Our numerical lower bound 0.239146... is obtained from a numerical lower bound of ε, which is 0.171573."

> "Lower bounds of 2ε/|S|, where |S| = 6, of Ronan’s groups (3.1)."

> "There are 121 group elements with the word length ≤ 2 in SL(3, Z) and 433 in SL(4, Z)."

> "For d = 2, the certiﬁed bound ε is 0.278648... for SL(3, Z) (0.1905 in [NT] . Our numerical bound is 0.2804"

> "and 1.29562... for SL(4, Z) (the numerical bound is 1.313"

> "Kassabov Netzer-Thom Certiﬁed bound Upper bound by Zuk SL(3, Z) 0.001072"

> "SL(3, Z) 0.001072... 0.1783... 0.2155... 0.8164"

> "with q = 2. |S| = 14."

> "SL(3, Fp ) 0.6716"

> "We were not able to obtain a positive bound for SL(5, Z) because of the lack of the power of the computer."

> "0.171028... ≤ κ(St3 (Z), {xij })."

> "Our numerical bounds for 2ε/|S| are identical to the actual value (ie. our numerical bound for ε is identical to the actual constant by Kassabov)."

> "For G(m, 1, n) there is a gap between our certiﬁed/numerical bound and ... so that we suspect the equality does not hold in inequality 2.1, at least for those families."

> "Our numerical bound for SL(2, F7 ) is close to 0, so that we could not get a positive number as a certiﬁed bound"

> "For a given ε < ε(G, S), the equation 2.2 has solutions bi ([Oz]). But is there a solution for ε(G, S)?"

> "Is it possible to estimate the support range d of the solutions in advance? Is there a universal upper bound of d for all ε?"

> "Also, unfortunately, we did not ﬁnd any new examples of Kazhdan groups by our method."

## Methods and evidence
- Data / setting: Ã₂-groups from triangle presentations (q = 2: 9 groups; q = 3: groups 1.1–1.8). Ronan's G₁–G₄. SL(3,ℤ), SL(4,ℤ) with E_n. St₃(ℤ). Finite real and complex reflection groups G(m,p,n). SL(n,F_p) for small n, p.
- Baselines: The exact Kazhdan constants of Ã₂-groups (CMS) and finite Coxeter groups (Kassabov, Bacher–de la Harpe, Bagno); Netzer–Thom for SL(3,ℤ); Kassabov's analytic lower bounds; Żuk's upper bounds.
- Evaluation (metrics, seeds, variance, held-out?): Numerical vs certified bounds side by side, against known exact values where they exist. This is a genuine held-out check: Ã₂ and Coxeter values were not used to tune anything. No timings or problem sizes beyond the counts of basis elements.
- Artifacts (code / data / weights): None mentioned in the text. The SDP solver is not named; a Master's thesis (Kawakami 2015, Kyoto) is acknowledged as the base. kaluba2018certifying reports that the validation was done in exact rational arithmetic; this paper says only that "only integer matrices and rational numbers appear" for SL(3,ℤ).

## Limitations and caveats
- **Theorem 3.4 is false as written, or at least mislabelled.** It says "the spectral gap of G_i … is at least 0.238", but the 0.238 figures in Table 3 are lower bounds of √(2ε/|S|) (Kazhdan-constant proxies). The paper's own numerical spectral gap is ε = 0.171573, and it conjectures ε = (√2−1)² ≈ 0.1716 < 0.238. [P] The certified gap implied by Table 3 is ε ≈ 3·0.238405² ≈ 0.1705 (derived). Reuse 0.238 only as a Kazhdan-constant bound.
- §2.1 asserts the spectral condition and the SOS condition are "equivalent for a same constant ε ([Oz])". Ozawa proves equality of suprema, and exact SOS when the spectrum avoids (0, ε] strictly. The paper's own Problem 7(5) asks whether the supremum is attained, so the sentence overstates. It is harmless for the bounds, which only use SOS ⇒ gap.
- Method detail is thin: no solver, no tolerances, no certificate files, no code. Reproducibility rests on kaluba2018certifying's independent agreement.
- Lemma 2.4/2.5 exponents are garbled in the extracted text ("2D" for 2^D). The 2d ≤ 2^D relation in §2.4 confirms the reading.
- Abstract vs body: the abstract's numbers (0.2155, 0.3285, 0.1710, (√2−1)² conjecture, Ã₂ agreement) match the tables. The "better than any other known bounds" claims were true at submission and superseded within months by kaluba2018certifying (SL(3,ℤ) κ ≥ 0.30014). `claims_exceed_evidence = false`. The defect is Theorem 3.4, not the abstract.
- Scope: universal gaps for (T) groups only. The SL(2,F₇) failure at d = 2 is the same bounded-radius obstruction that kaluba2018certifying explains through SL(2,ℤ).

## Relevance to the questions
- **(i) Notion.** One-sided: ⟨π(Δ)ξ, ξ⟩ ≥ ε‖ξ‖² for every unitary representation without invariant vectors (Theorem 2.1). With P = 1 − Δ/|S| for uniform symmetric S this is ⟨Pξ, ξ⟩ ≤ (1 − ε/|S|)‖ξ‖², the `EGF.HasBGSpectralGap` shape, uniformly in π. The Kazhdan pair (S, κ) is a consequence, κ ≥ √(2ε/|S|), with equality for Ã₂-groups (Corollary 3.3) and suspected strict inequality for G(m,1,n). The paper defines a second notion, ε(Γ,S) as the SOS supremum, and identifies it with the operator gap; see the tension. Nothing on ‖P‖, the −1 end, the radius, or non-symmetric µ.
- **(ii) Constants.** Certified Kazhdan constants κ:
  - SL(3,ℤ): κ ≥ 0.2155 (ε ≥ 0.278648).
  - SL(4,ℤ): κ ≥ 0.3285 (ε ≥ 1.29562).
  - St₃(ℤ): κ ≥ 0.171028.
  - Ã₂-groups, q = 2: κ ≥ 0.465164 (exact 0.465175); q = 3: κ ≥ 0.687429 (exact 0.687447).
  - Ronan's groups: κ ≥ 0.238405.
  - Coxeter groups: see Tables 5–8.

  All are effective, all for (T) groups or finite groups, none for EGF families.
- **(iii) Computation.** SDP at fixed support radius d → numerical ε → Lemma 2.5 certification. **Side: a certified LOWER bound** on the gap, and hence on κ. The empirical message for the estimator: at small radius (d = 1–3) the certified lower bound is within about 10⁻⁵ relative of the true value where the truth is known (Ã₂, Coxeter). Low-degree SOS lower bounds can be sharp. Upper bounds on κ come from test vectors (Prop. 5.4 exhibits an explicit η), the opposite side.
- **(iv) Lean.** Theorem 2.1, κ ≥ √(2ε/|S|), is elementary: if max_s ‖π(s)ξ − ξ‖ < δ then ⟨π(Δ)ξ, ξ⟩ = ½Σ_s‖π(s)ξ − ξ‖² < |S|δ²/2. It is provable in Lean with only `inner_self`/norm algebra and would give a Kazhdan pair from a certified gap. Lemma 2.5 is the same algebraic residual lemma as netzer2014kazhdan's Lemma 2.1. Presentation-based rewriting is a further caveat: a Lean checker must verify every relator-based identification, i.e. that two words are equal in Γ. For matrix groups this is a computation; for presented groups a checker would need either the word problem or an explicit derivation from relators. For EGF families the universal certificate does not exist (no (T)). The constants here are useful only as sanity checks for a Lean SOS checker, e.g. re-verifying ε ≥ 0.27 for SL(3,ℤ).

## Contradictions and tensions
- [[ozawa2014noncommutative]]: the §2.1 sentence that the spectral and SOS conditions are "equivalent for a same constant ε" overstates Ozawa, who gives equality of suprema plus exact SOS for any ε strictly below a spectral gap. The paper's own Problem 7(5) and its Corollary 3.3, which shows attainment in one class, acknowledge this. [[kaluba2018certifying]] states it correctly.
- [[kaluba2018certifying]]: independent and near-simultaneous. On overlapping cases its certified κ is equal or slightly higher (SL(3,ℤ) d = 2: 0.21599 vs 0.2155; SL(4,ℤ): 0.33103 vs 0.3285; SL(3,F₃): 0.67181 vs 0.6716). It also reaches SL(5,ℤ), which this paper could not. These are improvements, not a disagreement.
- [[netzer2014kazhdan]]: this paper records NT's certified ε as 0.1905 and κ as 0.1783, while NT's abstract states 1/6. NT's §2 indeed certifies ≥ 0.19, so the two are consistent.
- Internal: Theorem 3.4 (gap ≥ 0.238) vs Table 3 and §3.4 (ε ≈ 0.1716). See Limitations.

## Open questions
- Is the supremum ε(G,S) attained in general (Problem 7(5))? For a Lean estimator this decides whether "the" gap can be certified exactly or only approached.
- Can the support radius d needed for a given ε be bounded a priori?
- Does equality κ = √(2ε/|S|) fail for complex reflection groups (Problem 7(3))?

## Leads for next round
- term: Kazhdan constant vs spectral gap inequality (BHV Prop. 5.4.5, Rem. 5.4.7); "spectral gap in the sense of Ozawa"; Ã₂-buildings / triangle presentations; Garland's method / link condition (λ > 1/2); Steinberg groups St_n(ℤ); exact Kazhdan constants of finite groups (Bacher–de la Harpe; Kassabov's subspace arrangements).
- cited: [BdlHV] Bekka–de la Harpe–Valette (Prop. 5.4.5, Rem. 5.4.7, Thm 5.7.7, Prop. 5.7.6); [Oz] Ozawa; [NT] Netzer–Thom; [CMS] Cartwright–Młotkowski–Steger, "Property (T) and Ã₂ groups" (Ann. Inst. Fourier 1994); [Kas1] Kassabov, "Kazhdan constants for SL_n(Z)" (2005); [Kas2] Kassabov, "Subspace arrangements and property T" (GGD 2011) — exact spectral gaps of finite Coxeter groups; [BH] Bacher–de la Harpe, exact Kazhdan constants of finite groups (J. Algebra 1994); [Bag] Bagno; [Sha] Shalom 1999; [Ka] Kawakami, Master's thesis, Kyoto 2015; [Sp] Speyer, MathOverflow answer on proving (T) by computer; [Zuk] Żuk 1996; [Pan] Pansu 1998.
- author: K. Fujiwara, Y. Kabaya, M. Kassabov, A. Żuk.
