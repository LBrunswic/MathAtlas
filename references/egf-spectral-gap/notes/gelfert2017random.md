# gelfert2017random — Random iterations of homeomorphisms on the circle

Katrin Gelfert, Örjan Stenflo
Modern Stochastics: Theory and Applications 4 (3) (2017) 253–271 · doi:10.15559/17-VMSTA86 · arXiv:1710.00565 · `pdf/gelfert2017random.pdf` — the archived text is arXiv v2 (31 Oct 2017), which carries the journal's header and pagination (open access, CC BY).

**Tier: T2** — peer-reviewed (MSTA), complete short proofs. The authors state that the two headline corollaries are not new: the synchronization trichotomy follows from Malicet [17], and uniqueness was first proved by Malicet and given a direct proof by Szarek–Zdunik [22]. That is independent confirmation of the results, not of this paper's proofs. Modest venue; consistent with [[diaconis1999iterated]] and [[barnsley1988invariant]] on the contractive baseline (Remark 3).
**Relevance: 2** — It answers the brief's question: **place-dependent probabilities do not enter.** "IFS with probabilities" means a constant, non-degenerate probability vector p. Its value for round 4 is the **isometric case** (Cor. 1 case 3, Cor. 2): for a minimal circle IFS whose maps are conjugate to rotations, the invariant measure is unique and rotation-invariant, proved by arguments (atoms, preserved distances) that break exactly when the weights depend on the state. Q5 and Q7, circle only.
**Read:** full text (arXiv v2 = journal version, 19 pp.).

## Summary
For a finite family F of homeomorphisms of the circle S¹ = ℝ/ℤ, chosen i.i.d. with a fixed non-degenerate probability vector p, the paper studies the Markov chain Zₙˣ = f_{Iₙ}∘⋯∘f_{I₁}(x). Proposition 1 makes the system non-expansive on average: take an invariant measure µ⁻ of the inverse system (F⁻¹, p) and use the metric ρ(x, y) = min{µ⁻[x, y], µ⁻[y, x]}, equivalently conjugate by its distribution function Φ⁻. Theorem 1 says that for a forward-minimal, non-expansive-on-average system, ρ(Zₙˣ, Zₙʸ) converges a.s. to an element of L, the closed set of distances preserved by every map (Lemma 1: L = {0, 1/k, …} or all of [0, 1/2]). Corollary 1 is a trichotomy for forward-and-backward-minimal systems: synchronization, factorization through an order-k symmetry, or invariance (all maps conjugate to isometries). Corollary 2 gives uniqueness of the invariant probability in all three cases. Propositions 2 and Corollary 4 describe the inverse system's invariant measure as an average of uniform measures on k random points.

## Key points
- [V] The probabilities are constant: (F, p) is an "IFS with probabilities" when p is a non-degenerate probability vector, pⱼ > 0, and T h(x) = Σⱼ pⱼ h(fⱼ(x)) (§2.1, p. 255). No place-dependent weights appear anywhere in the paper.
- [V] Existence is free: weak Feller ⇒ every IFS with probabilities on S¹ has an invariant probability (Remark 1, p. 256).
- [V] Contractive on average ⇒ attractive and unique stationary law, with exponential weak-* convergence (e.g. in Wasserstein, citing Stenflo's survey [20]); "Far less is known for non-expansive systems" (Remark 3, p. 256).
- [V] Lemma 1 (p. 258): the set L(F, ρ) of distances preserved by all maps is either finite, {0, 1/k, …, ⌊k/2⌋/k}, or all of [0, 1/2], in which case every map is an isometry for ρ.
- [V] Lemma 2 (p. 259): if F is forward minimal, every invariant probability is non-atomic with full support. [P] Proof: take a point x of maximal mass; invariance gives µ({x}) = Σⱼ pⱼ µ({fⱼ⁻¹x}), so every preimage has the same maximal mass. The set of such points is finite and backward invariant, contradicting minimality. **This uses Σⱼ pⱼ = 1 at the preimages, i.e. constant p.**
- [P] Lemma 3 (p. 259–260): for forward-minimal (F, p), every invariant probability is s-invariant (invariant under rotation by s) for each s ∈ L(F, d). The proof again uses µ(I) = Σⱼ pⱼ µ(fⱼ⁻¹(I)) with constant pⱼ.
- [V] Proposition 1 (p. 260): for backward-minimal (F, p) and µ⁻ invariant for (F⁻¹, p), ρ(x, y) = min{µ⁻[x, y], µ⁻[y, x]} is a metric and (F, p) is non-expansive on average for ρ. [P] The one-line proof is Σⱼ pⱼ µ⁻(fⱼ[x, y]) = µ⁻[x, y], which is invariance of µ⁻ with **constant** weights (p. 261).
- [V] Theorem 1 (p. 261): forward minimal + non-expansive on average for ρ ⇒ ρ(Zₙˣ, Zₙʸ) converges a.s. to an L-valued random variable. [P] The proof is a bounded supermartingale argument plus a "nice points" argument using minimality (pp. 262–265).
- [V] Corollary 1 (pp. 261–262), forward and backward minimal: exactly one of (1) synchronization, d(Zₙ(x, ω), Zₙ(y, ω)) → 0 a.s.; (2) factorization through an order-k homeomorphism commuting with all maps; (3) invariance: all maps are conjugate, by one common map, to isometries, and the common invariant measure is uniquely invariant for (F, p).
- [V] Corollary 2 (p. 265): every forward-and-backward-minimal IFS with probabilities of circle homeomorphisms has a unique invariant probability. The authors state this is not new (Malicet [17]; direct proof via equicontinuity in Szarek–Zdunik [22]). In the isometric case, Lemma 3 makes the invariant measure invariant under all rotations, hence Lebesgue (p. 266).
- [V] Corollary 3 (p. 266): empirical measures along a single trajectory converge weak-* a.s. to the unique invariant measure (Breiman's ergodic theorem for Feller chains). [P] No convergence of the laws Tⁿ*δₓ is claimed in the isometric case, where synchronization fails and point masses rotate.
- [V] Remark 8 (p. 262): exponential convergence in the synchronizing case is conjectured ("seems plausible"), not proved.
- [P] Reader for EGF: the translation-only EGF family on 𝕋¹ (rotations R_{bᵢ}) with constant weights is case (3) when the family is minimal (e.g. some bᵢ irrational). Lebesgue is then the unique invariant probability, but there is no synchronization and no rate. The paper's arguments use circle order and monotonicity and do not extend to 𝕋^d or S² as written.

## Verified quotes
> "We show how such systems can be analyzed in terms of iterated function systems with probabilities which are non-expansive on average." — p. 253, Abstract

> "If p is non-degenerate, that is, if pj > 0 for every j = 1, . . . , N , then we call the pair (F, p) an IFS with probabilities." — §2.1, p. 255

> "Hence, any IFS with probabilities (F, p) has at least one invariant probability measure." — §2.1, Remark 1, p. 256

> "It is well known that a Markov chain (Znx )n≥0 generated by an IFS with probabilities (F, p) which is contractive on average has an attractive (and hence unique) stationary distribution." — §2.1, Remark 3, p. 256

> "Far less is known for non-expansive systems." — §2.1, Remark 3, p. 256

> "If L = L(F, ρ) is infinite, then L = [0, 1/2]. All IFS maps are then isometries (with respect to ρ)." — §3.1, Lemma 1, p. 258

> "If F is forward minimal then µ+ is nonatomic and has full support." — §3.2, Lemma 2, p. 259

> "is a metric on S1 and (F, p) is non-expansive on average with respect to ρ." — §3.2, Proposition 1, p. 260

> "Then ρ(Znx , Zny ) converges almost surely to an L-valued random variable for any x, y ∈ S1 , where L = L(F, ρ)." — §3.2, Theorem 1, p. 261

> "3) (invariance) All maps fj are conjugate (with a common conjugation map) to an isometry (with respect to d). There exists a probability measure which is ... invariant for all maps fj , j = 1, . . . , N , and hence also uniquely invariant for (F, p)." — §3.2, Corollary 1, pp. 261–262

> "Using techniques from [17, Theorem D] it seems plausible that it should be possible to prove that convergence is exponential" — §3.2, Remark 8, p. 262

> "The following result about uniqueness of invariant probability measures is not new and was, to the best of our knowledge, first proved in [17]." — §3.2, p. 265

> "Any IFS (F, p) with probabilities of homeomorphisms on S1 which is forward and backward minimal has a unique invariant probability measure µ+ ." — §3.2, Corollary 2, p. 265

> "Case L = [0, 1/2]. In this case, by Lemma 1 all maps in G are isometries (with respect to d). By Lemma 3, any invariant probability measure is s-invariant for any s ∈ [0, 1/2], which implies that ν+ must be the Lebesgue measure." — §3.2, proof of Corollary 2, p. 266

> "A simple sufficient condition for an IFS of circle homeomorphisms to be both forward and backward minimal is that at least one of the maps has a dense orbit." — §3.1, p. 257

## Methods and evidence
- Data / setting: finite IFS of homeomorphisms of S¹ (orientation-reversing maps allowed), i.i.d. choice with a constant non-degenerate p; forward and/or backward minimality.
- Baselines: Antonov's synchronization theorem; Malicet 2017 (random walks on Homeo(S¹)); Szarek–Zdunik 2016/17; Kleptsyn–Nal'skii 2004; Furstenberg 1963/1973; Ghys; Navas; Stenflo's 2012 survey of average-contractive IFS.
- Evaluation: proofs only.
- Artifacts: none.

## Limitations and caveats
- **Constant probabilities only**; the abstract's "iterated function systems with probabilities" means a fixed vector p. Every key identity (Lemma 2, Lemma 3, Prop. 1) uses µ(I) = Σⱼ pⱼ µ(fⱼ^{±1}I) with weights independent of position.
- Circle only: the proofs use the cyclic order (intervals, distribution functions as conjugacies). No statement for 𝕋^d, d ≥ 2, or S².
- In the isometric case there is uniqueness but no convergence of Tⁿ*δₓ and no rate; Remark 8's exponential rate in the synchronizing case is a conjecture.
- The authors say Corollaries 1 and 2 are not new (Malicet, Szarek–Zdunik); the contribution is the non-expansive-on-average viewpoint.
- The abstract says "minimal"; Theorem 1 needs forward minimality and the corollaries need forward **and** backward minimality. Minor looseness, `claims_exceed_evidence = false`.

## Relevance to the questions
- **(v) Q5 invariant measures.** With constant weights on minimal circle IFS: existence (Feller), uniqueness (Cor. 2), non-atomic with full support (Lemma 2), Lebesgue in the isometric case (Cor. 2, case L = [0, 1/2]). Hypotheses: minimality (topological), constant positive p; no contraction, no smoothness, no Diophantine condition. **Reader on state-dependent weights:** with p = α(x), invariance of an atom reads µ({x}) = Σⱼ αⱼ(fⱼ⁻¹x) µ({fⱼ⁻¹x}). At a point of maximal mass this forces Σⱼ αⱼ(fⱼ⁻¹x) ≥ 1, the F2 quantity, so Lemma 2's contradiction is lost unless Σⱼ αⱼ∘fⱼ⁻¹ ≤ 1 there. For λ-preserving fⱼ, ∫ Σⱼ αⱼ∘fⱼ⁻¹ dλ = 1, so "≤ 1 everywhere" (continuous α) means "= 1", i.e. λ already invariant. Outside that case, an atomic invariant measure carried by one orbit (a walk on the orbit ≅ ℤ with drift towards a point) is not excluded by anything in this paper. That is the random-walk-in-a-rotation-environment picture of the brief's dictionary. Such atomic stationary measures do occur for continuous symmetric weights on R_{±α} (Brémont, Chevallier; `[S]` via [[czudek2025simple]]), and are excluded for C^s weights ([[czudek2025simple]] Thm 1(3)).
- **(vi) Q6 gaps.** Nothing: no L² statement, no rate in the isometric case, an exponential rate only conjectured in the synchronizing case (Remark 8).
- **(vii) Q7 ergodicity without a gap.** For constant weights, minimality alone gives uniqueness and pathwise ergodic averages (Cors. 2–3), including for isometries. The method (supermartingale for a µ⁻-metric, preserved distances, rotation-invariance) needs constant weights at three places (Lemma 2, Lemma 3, Prop. 1). It does not survive state-dependent weights as written. No positivity-beyond-p > 0, Dini, Hölder or BV conditions are discussed. No Doeblin, Harris or TV: convergence is weak-* or almost sure, compatible with atomic kernels.
- **(viii) Q8 / Lean.** *Provable from Mathlib:* Lemma 1 (structure of the closed set of simultaneously preserved distances on `AddCircle`); Lemma 2 (atom exclusion: finite measure, maximal-mass points form a finite set, bijectivity, minimality; `MeasureTheory.Measure` with `Finset` arguments). The reader's variant of Lemma 2 with weights αⱼ(x), under Σⱼ αⱼ∘fⱼ⁻¹ ≤ 1, is a small Lean target that ties atom exclusion to F2. Corollary 2, isometric case, for rotations: an invariant measure of a minimal rotation family with constant positive weights is rotation-invariant, hence Haar on `AddCircle`. The rotation-invariant ⇒ Haar step is `MeasureTheory.Measure.IsAddHaarMeasure` uniqueness. *Named cited Prop:* Corollary 2 (hypotheses: finite IFS of homeomorphisms of S¹, constant pⱼ > 0, forward and backward minimal; conclusion: a unique invariant Borel probability). *F-status:* **F1** silent. **F2** silent in the paper; the reader's extension of Lemma 2 shows F2's quantity is the exact obstruction to its atom argument. **F3** silent. **F4** silent. **F5** silent. **F6** silent (constant weights; λ is invariant in the isometric case).

## Contradictions and tensions
- [[barnsley1988invariant]]: consistent. BDEG's Corollary to Prop. 3.9 (non-expansive maps, primitive T, **constant** pᵢ ⇒ uniform convergence) and this paper's isometric case 3 both need constant weights; neither treats state-dependent weights on isometries. Same atom-exclusion pattern (BDEG Thm 2.9 under p ≥ δ and distinct word-images).
- [[diaconis1999iterated]]: Remark 3 here restates DF's contractive-on-average theorem; DF's §6.2 says K = 1 needs other tools, and minimality plus preserved distances is such a tool on the circle. Consistent.
- [[abrams2025iterated]]: same atom-propagation pattern (their Lemma 4.1). Their folding mechanism is exactly what is unavailable in case 3 here (isometries never synchronize). Consistent.
- [[conze2013ergodicity]], [[bekka2016spectral]]: for constant weights and rotations of the circle (abelian), uniqueness holds while there is no spectral gap (CG: (SG) fails for SO(2), consistent with lean-egf). This paper gives the uniqueness half without L² tools. Consistent.
- [[kontoyiannis2011geometric]], [[roberts1997geometric]]: no TV framework used, consistent with their inapplicability to atomic kernels.
- [[conze2000marches]], [[czudek2025simple]], [[dolgopyat2019invariant]]: the state-dependent version of this paper's isometric case 3 (R_{±α} with weights p(x)). There, uniqueness can **fail**: continuous symmetric weights give several, atomic, stationary measures on the circle (Brémont, Chevallier, via czudek), and analytic weights give non-uniqueness on 𝕋^d, d ≥ 2 (czudek Thm 1(2)). It holds under BV conditions in d = 1 (CG 2000). This confirms that the constant-p hypothesis behind this paper's Lemma 2, Lemma 3 and Prop. 1 is load-bearing, not cosmetic.
- [[berkes2023random]]: constant-weight random walks on the circle by multiples of α, i.e. case 3 here with a rate. Weak convergence is polynomial and Diophantine-dependent, with no L² gap. Consistent with the absence of any rate claim in case 3.

## Open questions
- Does Malicet's [17] or Szarek–Zdunik's [21, 22] approach (equicontinuity, the e-property) extend to **state-dependent** weights on minimal isometric circle IFS? This is the circle case of Q7 and the same gap as in [[barnsley1988invariant]]'s §3 route.
- For two rotations R_{±β} on S¹ with a continuous weight α(x), when does an invariant measure absolutely continuous to Lebesgue exist? This is the random walk in a quasi-periodic environment; the paper is silent. The question is answered elsewhere in the KB: [[conze2000marches]] (density formula, BV weights) and [[dolgopyat2019invariant]] (necessary and sufficient conditions on a strip).

## Leads for next round
- term: forward/backward minimal IFS; synchronization (Antonov's theorem); non-expansive on average; e-property / equicontinuous Markov operators; preserved distances; random walks on Homeo(S¹); random walk in a quasi-periodic (rotation) environment; environment viewed from the particle.
- cited: [17] D. Malicet, "Random walks on Homeo(S¹)", Comm. Math. Phys. (arXiv:1412.8618); [21] T. Szarek & A. Zdunik, "Stability of iterated function systems on the circle", Bull. LMS 48 (2016) 365–378; [22] Szarek & Zdunik, "The Central Limit Theorem for function systems on the circle", arXiv:1703.10465; [14] Kleptsyn & Nal'skii 2004, Funct. Anal. Appl. 38; [20] Ö. Stenflo, "A survey of average contractive iterated function systems", J. Difference Equ. Appl. 18 (2012); [16] Le Jan 1987, AIHP B 23; [13] Golenishcheva-Kutuzova, Gorodetski, Kleptsyn & Volk 2014; [18] Meyn & Tweedie (stochastically stable chains).
- the state-dependent continuation of this paper's isometric case (walks along rotation orbits) is already in the KB: [[conze2000marches]], [[dolgopyat2019invariant]], [[czudek2025simple]] (which restates Sinai 1999, Kaloshin–Sinai 2000, Brémont, Chevallier). Not yet in the KB (reader's recollection, to verify): V. Kaloshin & Ya. G. Sinai, "Simple random walks along orbits of Anosov diffeomorphisms" (2000), i.e. EGF family (a) with Φ = A^{±1}, a cat map; S. M. Kozlov (environment viewed from the particle, averaging).
- author: D. Malicet; T. Szarek; A. Zdunik; V. Kleptsyn; Ö. Stenflo; Ya. G. Sinai; V. Kaloshin; J. Brémont; D. Dolgopyat; I. Goldsheid.
