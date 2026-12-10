# abrams2025iterated — An iterated random function with Lipschitz number one

Aaron Abrams, Henry J. Landau, Zeph A. Landau, James Pommersheim, Eric Zaslow
Theory of Probability and Its Applications 47, no. 2 (2003) · doi:10.1137/tprbau000047000002000190000001 · arXiv:2506.22420 · `pdf/abrams2025iterated.pdf` — **the archived file is arXiv v1 of 27 June 2025, a re-posting of the 2003 journal article.** Its header says the article was published in TPA vol. 47 no. 2 (2003), pp. 286–300; the KB DOI encodes page 190, presumably the English translation's pagination. Not reconciled. The KB year 2025 is the arXiv date, not the publication date. The arXiv and journal texts were not compared.

**Tier: T2** — peer-reviewed (TPA), short complete proofs. The authors report that Mattingly [M] independently obtained similar results (not in this KB). The general Letac principle is quoted, not proved. The KB's zero citation count reflects the 2025 arXiv record, not the 2003 article.
**Relevance: 1** — Q7 only, and mostly negatively. It is the standard "Lipschitz number one" example, but the maps fold intervals (they are not injective), and folding is what replaces contraction. Nothing of the method transfers to EGF's **bijective** isometries. Weights are constant. Side interest: its convergence rate depends on a Diophantine property (bounded continued-fraction partial quotients), as rotation-type rates do.
**Read:** full text (arXiv v1, 14 pp.).

## Summary
Letac's chain on ℝ₊ is x_{k+1} = |θ_{k+1} − x_k| with θ i.i.d. from a fixed distribution µ. Every map has Lipschitz number 1, so the contraction-on-average theorem of [[diaconis1999iterated]] does not apply. For µ with bounded support and not supported on a lattice, the paper proves Letac's conjecture: the explicit law π_µ is the unique stationary distribution and every initial law converges to it weak-* (Thm 3.5). The tool is a general criterion (Thm 2.2): if forward images of an invariant set S have diameter → 0 a.s., then backward iterates converge to a limit independent of the start, and Letac's principle concludes. Diameters shrink because f_θ "folds" any interval containing θ, and orbits are dense when two support points are irrationally related. For µ uniform on {α, 1} with α irrational there is a second, orbit-graph proof of uniqueness (Thm 4.2) and a rate (Thm 5.4): N = 8q_k³ log₂ q_k steps give ε-accuracy when 8/q_k < ε, with q_k the continued-fraction denominators of α. Hence the rate is O(ε⁻³ log(1/ε)) for badly approximable α.

## Key points
- [V] Publication: the archived arXiv text states it was published in Theory of Probability and Its Applications, vol. 47 no. 2 (2003), pp. 286–300 (p. 1 footnote); arXiv:2506.22420v1 is dated 27 Jun 2025 (p. 1).
- [V] Main theorem (Thm 3.5): for µ on a bounded interval Y ⊂ ℝ₊, not supported on a lattice, π_µ is the unique stationary distribution of x_{k+1} = |θ_{k+1} − x_k|, and the laws π_n converge to π_µ in the weak-* topology from any initial law π₀ (§3, p. 6).
- [V] Why DF does not apply: Letac's conjectures would follow from DF's Theorem 1 if the f_θ had Lipschitz numbers less than one on average (§1, p. 2). The paper proves the conjecture only for compactly supported µ (§1, p. 2).
- [P] The stationary law is explicit: π_µ(x) = (1/E θ) ∫₀ˣ Pr{θ > y} dy, quoted as known (Feller) for µ with finite mean (§1, eq. (2), p. 1–2; garbled in extraction).
- [V] Letac's principle (quoted from [L], not proved here): if backward iterates converge a.s. to a limit independent of the start, its law is the unique stationary distribution and all initial laws converge to it weak-* (§1, p. 2).
- [V] Theorem 2.2 (general): if fθ(S) ⊂ S a.s. and lim diam(F_n(Θ, S)) = 0 a.s., then backward iterates from S converge a.s. to a limit independent of the starting point in S. The proof uses only exchangeability of the i.i.d. sequence (Lemma 2.1) (§2, p. 3).
- [V] Mechanism: an interval I is translated by f_θ if θ ∉ I and **folded** (hence shrunk) if θ ∈ I; the key fact is density of orbits (§3, p. 4). For two support points α < β, the orbit of x is {nα + εx mod β} (Lemma 3.1), dense when α/β is irrational (Cor. 3.2, p. 5). The orbit dynamics is that of a rotation by α mod β (reader).
- [P] Reader: the folding step is essential. For a **bijective** isometry family, diam F_n(Θ, S) = diam S for all n, so hypothesis (ii) of Thm 2.2 fails for every S with more than one point. Backward compositions are isometries, so they cannot converge to a constant either. The paper's method gives nothing for EGF's invertible maps, with constant or state-dependent weights.
- [V] Atom exclusion (Lemma 4.1, two-point case): a stationary π has no atom at 0 and is continuous at every ⟨nα⟩. Proof: an atom of mass m at 0 forces atoms of mass ≥ m along the infinite orbit graph G₀, which is incompatible with total mass 1 (§4.2, p. 9). [P] Same pattern as the atom arguments in [[barnsley1988invariant]] (Thm 2.9) and [[gelfert2017random]] (Lemma 2).
- [P] Theorem 4.2: µ uniform on {α, 1}, α irrational ⇒ every stationary π equals π_µ. Proof: stationarity is a functional equation for the distribution function, solved along the dense orbit O₀ = {⟨nα⟩}, with equidistribution of ⟨nα⟩ fixing the free parameter z = 2α/(1 + α) (§4.2, pp. 9–10).
- [V] Rate (Thm 5.4): for α irrational and small ε, choose k with 8/q_k < ε and N = 8q_k³ log₂ q_k. Then with probability larger than 1 − e^{−c/ε}, |B_n(Θ, x) − B(Θ)| < ε for all n ≥ N and all x ∈ [0, 1] (§5.3, p. 12).
- [V] For α with bounded partial quotients (e.g. any quadratic irrational) this gives n ≥ Cε⁻³ log(1/ε) (§5.3, p. 13). [P] Reader: since B_n(Θ, x) has the law of x_n, this yields a Prokhorov-distance rate of order n^{−1/3} up to logs between π_n and π_µ, polynomial rather than geometric, with constants depending on Diophantine properties of α.
- [P] The rate proof maps the orbit to a graph on which each step is a simple random walk on ℤ (ρ(f_θ x) = ρ(x) ± 1 w.p. 1/2, §5.2). It uses that a walk of length n³ leaves an n-window except with probability e^{−c₀n} (Lemma 5.3, credited to D. Aldous) (§5.2, pp. 11–12).

## Verified quotes
> "arXiv:2506.22420v1 [math.PR] 27 Jun 2025" — p. 1

> "THIS ARTICLE WAS PUBLISHED IN THEORY OF PROBABILITY AND ITS APPLICATIONS, VOL. 47 NO. 2 (2003), PP. 286–300." — p. 1, footnote

> "We prove the conjecture of G. Letac that if µ is not supported on a lattice, then this process has a unique stationary distribution πµ and any distribution converges under iteration to πµ (in the weak-∗ topology)." — p. 1, Abstract

> "We hope that the techniques will be useful for the study of other Markov processes where the transition functions have Lipschitz number one." — p. 1, Abstract

> "Both these conjectures would follow from Theorem 1 of [D-F] if the fθ ’s had Lipschitz numbers less than one (on average)." — §1, p. 2

> "In this paper we prove Letac’s conjecture for compactly supported µ." — §1, p. 2

> "After completing this work the authors learned of a paper by J. Mattingly [M] addressing related questions; that paper obtains results similar to ours." — §1, p. 2

> "If the backward iterates Bn (Θ, x) converge for almost all Θ to a limit B(Θ) which is independent of the starting point x ∈ X, then the distribution πµ on X" — §1, p. 2, Letac's Principle

> "(ii) limn→∞ diam(Fn (Θ, S)) = 0 for almost every Θ picked from µ∞ . Then for all x ∈ S, the backward iterates Bn (Θ, x) converge for almost all Θ, and the limit is independent of x (in S)." — §2, Theorem 2.2, p. 3

> "then fθ translates and “folds” (and in particular shrinks) I." — §3, p. 4

> "The key fact we will use is that the orbit of a point is dense." — §3, p. 4

> "If α/β is irrational then the orbit of any point under iteration of the functions fα , fβ is dense in [0, β]." — §3.1, Corollary 3.2, p. 5

> "Theorem 3.5. Let µ be a distribution on a bounded interval Y ⊂ R+ , with µ not supported on a lattice. Then πµ is the unique stationary distribution for the process (1)." — §3, p. 6

> "As the fθ ’s do not lengthen intervals" — §3, proof of Theorem 3.5, p. 6

> "Then π(0) = 0 and π is continuous at x = hnαi, n = ±1, ±2, . . . ." — §4.2, Lemma 4.1, p. 9

> "As the total mass of a distribution must be 1, it is impossible to have m > 0." — §4.2, proof of Lemma 4.1, p. 9

> "the corresponding limiting argument again shows that z = 2α/(1 + α)." — §4.2, p. 10

> "a simple random walk of length n3 on a line remains within n units of its starting point with probability less than or equal to e−c0 n ." — §5.2, Lemma 5.3, p. 12

> "Find k such that 8/qk < ǫ (where qk is as in Section 5.1), and let N = 8qk3 log2 qk ." — §5.3, Theorem 5.4, p. 12

> "The content of the following theorem is essentially that with high probability, the entire interval [0, 1] gets within ǫ of its limit under backward iteration after O((1/ǫ)3 log(1/ǫ)) steps." — §5.3, p. 12

> "The theorem implies in this case that there are constants c and C such that for n ≥ Cǫ−3 log(1/ǫ), and for all x ∈ [0, 1], the nth backward iterate is within ǫ of its limit with probability at least 1 − e−c/ǫ ." — §5.3, p. 13

> "The same statement holds for any α for which the set of ai ’s (see (7)) is bounded; in particular this holds for any quadratic irrational α." — §5.3, p. 13

## Methods and evidence
- Data / setting: one explicit Markov chain on ℝ₊ (Letac's |θ − x|), with a fixed θ-law µ; constant weights; maps 1-Lipschitz, not injective, not measure-preserving.
- Baselines: Diaconis–Freedman's Theorem 1 (contraction on average), Letac's backward-iteration principle [L], Feller for the explicit π_µ, Mattingly [M] for independent similar results.
- Evaluation: proofs. Thm 2.2 and Thm 3.5 are proved (modulo Letac's principle, quoted); Thm 4.2 and Thm 5.4 are proved for the two-point case.
- Artifacts: none.

## Limitations and caveats
- Version: arXiv 2025 re-posting of a 2003 article; the KB year and the DOI pagination do not match the header (see header line).
- Letac's principle is used as a black box (quoted from [L]).
- Only compactly supported µ; the finite-mean case of Letac's conjecture is not covered (the authors say so, p. 2).
- **Constant weights.** No place-dependent probabilities appear.
- **Folding replaces contraction.** The paper's hope that the techniques help "other Markov processes where the transition functions have Lipschitz number one" applies to non-injective maps. For bijective isometries Thm 2.2's hypothesis cannot hold (reader), so the abstract's hope should not be read as covering EGF.
- The rate (Thm 5.4) is for backward iterates in probability; its translation into a distance between π_n and π_µ is immediate but not written out. It is polynomial in ε and Diophantine-dependent.
- The abstract matches Theorems 3.5 and 5.4 ("bounded distribution", "two-point set"). `claims_exceed_evidence = false`.

## Relevance to the questions
- **(v) Q5 invariant measures.** Uniqueness of the stationary law for a 1-Lipschitz, non-injective system with constant weights (Thm 3.5). The law is explicit and absolutely continuous with respect to Lebesgue (the density is (1/Eθ)Pr{θ > x}, [P] reader from eq. (2)). Atom exclusion by mass propagation along an infinite orbit graph (Lemma 4.1). Hypotheses: non-lattice support, i.e. an irrationality (arithmetic) condition, and compact support. No contraction on average, no smoothness. Nothing on state-dependent weights or on λ-preserving maps.
- **(vi) Q6 gaps.** Nothing in L². The only rate is polynomial, O(ε⁻³ log(1/ε)) steps for ε-accuracy, for badly approximable α (Thm 5.4). That is the signature of **no spectral gap** and is controlled by continued-fraction (Diophantine) data, like rates for irrational rotations. Consistent in spirit with lean-egf's proof that SO(2) rotations have no gap.
- **(vii) Q7 ergodicity without a gap.** Without contraction, uniqueness comes from (a) a shrinking mechanism (folding), (b) density of orbits (irrationality), and (c) exchangeability (Thm 2.2). For EGF's bijective isometries, (a) is impossible, so the method does not survive. Only the atom-propagation argument (Lemma 4.1) and the orbit-density input carry over in form (reader). No regularity of weights is discussed (weights are constant). No Doeblin, Harris or TV: all convergence is weak-*.
- **(viii) Q8 / Lean.** *Provable from Mathlib:* Theorem 2.2 (exchangeability of i.i.d. sequences under finite permutations, `Measure.pi`/`Measure.infinitePi` and `MeasurePreserving` for coordinate permutations; Cauchy sequences in a complete metric space). Lemma 3.1 / Cor. 3.2 (orbit of x under |α − ·|, |β − ·| equals {nα ± x mod β}; density from `AddCircle` / `Real.denseRange_...` irrational-rotation density). The negative lemma: for bijective isometries, diam of forward images is constant. *Named cited Prop:* Letac's principle (hypotheses: backward iterates converge a.s. to a start-independent limit; conclusion: its law is the unique stationary law and every initial law converges weak-*). Irrelevant to EGF beyond context. *F-status:* F1–F6 all **silent** (constant weights, non-measure-preserving maps).

## Contradictions and tensions
- [[diaconis1999iterated]]: builds on DF's Theorem 1 and their invitation to study Lipschitz-one systems; consistent. DF's Steinsaltz remark (contraction on a recurrent set) and this paper's folding are both non-injective substitutes for contraction.
- [[barnsley1988invariant]], [[gelfert2017random]]: the three papers share one atom-exclusion pattern: an atom propagates along orbits with mass bounded below and contradicts finite total mass (Lemma 4.1 here, Thm 2.9 there, Lemma 2 in Gelfert–Stenflo). Consistent.
- [[gelfert2017random]]: its isometric case (circle maps conjugate to rotations) is exactly where synchronization fails and folding-type shrinking is impossible, matching the reader's remark that this paper's method needs non-injective maps. Consistent.
- [[berkes2023random]]: constant-weight random walks on the circle by multiples of α, with weak convergence at polynomial, Diophantine-dependent rates and no L² gap. This is the same qualitative phenomenon as Thm 5.4 here (rate governed by the continued fraction of α). Consistent.
- [[chatterjee2025spectral]], [[conze2013ergodicity]]: no overlap. The Diophantine-dependent polynomial rate here is the probabilistic counterpart of the absence of a gap for rotation-type dynamics; consistent with CG's (SG) failing for abelian/rotation actions.

## Open questions
- Does Mattingly's independent treatment ([M], 2001 preprint) give a different, perhaps contraction-in-a-new-metric, mechanism that might apply to non-folding maps?
- Is there a Wasserstein or L² formulation of Thm 5.4's rate that makes the Diophantine dependence explicit (as for circle rotations)?

## Leads for next round
- term: Letac's principle; backward iteration; Lipschitz number one; folding maps; exchangeability argument for backward convergence; synchronization; badly approximable / bounded partial quotients rates.
- cited: [L] G. Letac 1986, "A contraction principle for certain Markov chains and its applications", Contemp. Math. 50, 263–273; [M] J. Mattingly 2001 preprint, "Contractivity and ergodicity of the random map x ↦ |x − θ|"; [D-F] Diaconis & Freedman 1999, SIAM Rev. 41; [F] Feller vol. II (explicit stationary law).
- author: G. Letac; J. Mattingly; P. Diaconis.
