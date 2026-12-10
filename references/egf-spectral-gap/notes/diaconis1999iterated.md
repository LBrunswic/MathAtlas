# diaconis1999iterated — Iterated Random Functions

Persi Diaconis, David Freedman
SIAM Review 41 (1999) 45–76 (volume and pages as cited in [[abrams2025iterated]] ref. [D-F]) · doi:10.1137/s0036144598338446 · `pdf/diaconis1999iterated.pdf` — **the archived file is the authors' draft dated 3 May 1998, hosted at https://www.stat.berkeley.edu/~aldous/205B/511.pdf, not the SIAM Review 41 (1999) text.** The two were not compared; the draft's abstract matches the KB abstract word for word. Page numbers below are the draft's.

**Tier: T1** — peer-reviewed survey (SIAM Review, 695 citations); its Theorem 1 / 5.1 (contraction on average ⇒ unique stationary law, geometric rate in the Prokhorov metric) is the standard baseline that [[abrams2025iterated]] builds on and that [[gelfert2017random]] (Remark 3) and [[barnsley1988invariant]] (Thm 2.1, place-dependent form) agree with. Caveat: read in the 1998 draft, not the journal text.
**Relevance: 2** — Q7: it marks the boundary of the contraction method. Lipschitz constant 1 fails its condition (Examples 6.1, 6.2), and it gives two worked place-dependent examples on [0,1]: one with an explicit uniform invariant law, one with absorption and non-uniqueness. Q5: the law of pure types and Bernoulli convolutions as the standard source of singular stationary laws. Nothing on L² gaps or measure-preserving group actions.
**Read:** full text of the draft (§§1–6 in full; §7, Dirichlet random measures, skimmed).

## Summary
A Markov chain on a state space S is realised by iterating i.i.d. random functions f_θ, θ ~ µ, with µ **independent of the current state**. If the f_θ are Lipschitz with E log K_θ < 0 (contraction on average), plus moment (algebraic-tail) conditions, the **backward** compositions f_{θ1}∘⋯∘f_{θn}(x) converge a.s. at a geometric rate to a limit independent of x. Its law is the unique stationary distribution, and the forward chain converges to it geometrically in the Prokhorov metric (Thm 1 = Thm 5.1, Prop. 5.1). The survey covers affine recursions (Bougerol–Picard), fractal images, Propp–Wilson coupling from the past, queues, autoregressions, Beta walks and Dirichlet random measures. Section 6.2 gives examples showing what fails without contraction, including two with Lipschitz constant 1. Place-dependent move probabilities are mentioned only in a remark (§2.1).

## Key points
- [V] The draft is dated "3 May 1998" (p. 1). Its abstract states the unifying idea: iterates of random Lipschitz functions converge if the functions are contracting on the average (Abstract, p. 1).
- [V] The move measure µ is fixed: "For now, µ does not depend on x." (§1, p. 1). Place dependence appears only in the §2.1 remark below.
- [V] Theorem 5.1 (= Theorem 1 under stronger moment conditions). Assume (5.1) K_f has an algebraic tail, (5.2) ρ[f(x₀), x₀] has an algebraic tail, and (5.3) ∫ log K_f µ(df) < 0. Then (i) there is a unique invariant probability π; (ii) ρ[Pⁿ(x,·), π] ≤ A_x rⁿ with 0 < r < 1; (iii) r does not depend on n or x, and A_x < a + bρ(x, x₀). Here ρ on laws is the **Prokhorov metric**, not total variation (§5.2, p. 17). [P] The integral in (5.3) is garbled in the extraction; read from context and Theorem 1 (p. 2).
- [V] Mechanism: the forward process moves ergodically, the backward process converges (§1, p. 3). Uniqueness (Cor. 5.1) is a coupling argument: two copies started from two stationary laws merge, because ρ(Xₙ(x), Xₙ(y)) ≤ (Π K_{fⱼ}) ρ(x, y) (Lemma 5.3, Lemma 5.5) (§5.2, pp. 18–19, [P]).
- [V] **Place-dependent probabilities** (§2.1 remark, p. 5), for the chain on (0,1) that moves to ux with probability p or to x + u(1 − x) otherwise (u uniform): if p(x) = x the stationary distribution is uniform; if p(x) = 1 − x the process converges to 0 or 1 almost surely, with chance x of converging to 1 from x. Theorem 1 "is not in force" when p depends on x and "can be extended … but further conditions are needed."
- [P] Reader on the p(x) = 1 − x example: the weights vanish at the boundary (p(1) = 0, 1 − p(0) = 0), so δ₀ and δ₁ are both stationary. This is a non-uniqueness example caused by weights **not bounded below**, even though the maps are contractions (Lipschitz constant u < 1).
- [V] Example 6.1 (S = [0,1], f(x) = x, g(x) = 2x mod 1, µ{f} = µ{g} = 1/2): "some sort of contracting property is needed". Backward iterates converge only from binary rationals, and there are infinitely many distinct stationary probabilities; K_f = 1, K_g = 2 (§6.2, p. 24).
- [V] Example 6.2 (ℤ/N, f(j) = j, g(j) = j + 1 mod N, µ{f} = µ{g} = 1/2): the backward process does not converge, yet the chain is aperiodic and irreducible, so the uniform law is the unique stationary distribution with an exponential rate of convergence. In the path metric both maps have K_f = K_g = 1, so (5.3) is violated (§6.2, p. 25). **This is a lazy rotation, i.e. an isometric family with constant weights, where uniqueness and a geometric rate hold for reasons outside the contraction method** (finite-state Perron–Frobenius).
- [V] Remark (§6.2, p. 26): something can be done when all Lipschitz constants are 1 provided the maps are genuinely contracting on a recurrent set (Steinsaltz's locally contractive IFS; the maps there are not injective on [−2, 2]).
- [V] Remark (iv) (§5.2, p. 23): every Markov kernel on a Polish space is induced by iterated random functions with a **fixed** µ (via the inverse distribution function G(x, θ), θ uniform), and continuity of the f_θ is much more delicate (Blumenthal–Corson, Quas, Dubischar).
- [P] Reader on Remark (iv) applied to EGF: P_α is the iterated random function f_θ(x) = Φ_{i(x,θ)}(x), θ uniform on [0,1], where i(x, θ) is the index whose cumulative-weight interval [Σ_{j<i}αⱼ(x), Σ_{j≤i}αⱼ(x)) contains θ. The state dependence moves into **discontinuous** maps, so Theorem 5.1 (which needs Lipschitz f_θ) cannot be applied to the re-encoded system.
- [V] Law of pure types and singular stationary laws (§2.5, pp. 9–10): for Xₙ₊₁ = aXₙ ± 1 with equal weights, mixtures cannot arise and discrete laws are ruled out; π is Lebesgue measure on [−2, 2] if a = 1/2, singular if 0 < a < 1/2, singular also for a = (√5 − 1)/2 (Erdős), and absolutely continuous for almost all a in [1/2, 1] (Solomyak 1995). [P] The value of a in the Erdős case is garbled (the √ sign is lost) and was read from context.

## Verified quotes
> "3 May 1998" — p. 1

> "There is a simple unifying idea: the iterates of random Lipschitz functions converge if the functions are contracting on the average." — p. 1, Abstract

> "For now, µ does not depend on x." — §1, p. 1

> "the forward process moves ergodically through S, while the backward process converges to a limit." — §1, p. 3

> "Although we will not pursue this idea, the probability p of moving to (0, x) from x can even be allowed to depend on x. For example if p(x) = x, the stationary distribution is uniform. However, Theorem 1 is not in force when p(x) depends on x." — §2.1, p. 5

> "For instance, if p(x) = 1 − x, the process converges to 0 or 1 almost surely: if the starting state is x, the chance of converging to 1 is x." — §2.1, p. 5

> "Theorem 1 can be extended to cover µ that depend on x, but further conditions are needed." — §2.1, p. 5

> "By the “law of pure types”, mixtures cannot arise; and discrete measures can be ruled out too." — §2.5, p. 9

> "If a = 1/2, then π is just Lebesgue measure on [−2, 2]. If 0 < a < 1/2, then π is singular." — §2.5, p. 9

> "There was a real breakthrough when Solomyak (1995) proved that π is absolutely continuous for almost all values of a in [1/2, 1]" — §2.5, p. 10

> "(i) There is a unique invariant probability π." — §5.2, Theorem 5.1, p. 17

> "(ii) There is a positive, finite constant Ax and an r with 0 < r < 1 such that ρ[Pn (x, ·), π] ≤ Ax rn for all n = 1, 2, . . . and x ∈ S." — §5.2, Theorem 5.1, p. 17

> "In (ii) and (iii), ρ is the Prokhorov metric (Definition 5.1)." — §5.2, p. 17

> "This construction is always possible if (X, B) is “Polish”, that is, a Borel subset of a complete separable metric space." — §5.2, Remark (iv), p. 23

> "The question is more subtle—and the regularity conditions much more technical—if it is required that the fθ (·) be continuous." — §5.2, Remark (iv), p. 23

> "This example shows that some sort of contracting property is needed to get a result like Theorem 5.1." — §6.2, Example 6.1, p. 24

> "Furthermore, there are infinitely many distinct stationary ... probabilities: if ζ1 , ζ2 , . . . is a stationary 0–1 valued process" — §6.2, Example 6.1, p. 24

> "Since Kf = 1 and Kg = 2, condition (5.3) fails." — §6.2, Example 6.1, p. 24

> "This example has a unique stationary distribution but the backward process does not converge." — §6.2, Example 6.2, p. 25

> "On the other hand, the chain is aperiodic and irreducible, so there is a unique stationary distribution (the uniform), and there is an exponential rate of convergence." — §6.2, Example 6.2, p. 25

> "Relative to this metric, f and g are Lipschitz, with Kf = Kg = 1; condition (5.3) is violated." — §6.2, Example 6.2, p. 25

> "Something can be done even when all the Lipschitz constants are 1, provided the functions are genuinely contracting on a recurrent set." — §6.2, Remark, p. 26

> "These functions have Lipschitz constant 1. But, as a team, they are genuinely contracting on the interval [−2, 2]." — §6.2, Remark, p. 26

## Methods and evidence
- Data / setting: complete separable metric spaces; i.i.d. Lipschitz random maps with a fixed move measure; examples on ℝ, ℝ^d, [0,1], finite posets (Ising), queues, spaces of probability measures.
- Baselines: Dubins–Freedman 1966, Hutchinson 1981, Barnsley–Elton 1988, Elton 1990, Arnold–Crauel 1992, Letac 1986 (backward-iteration principle), Bougerol–Picard 1992, Furstenberg 1963, Propp–Wilson 1996/98, Steinsaltz 1997/98.
- Evaluation: self-contained proofs of Thm 5.1 and Prop. 5.1 (§5); worked examples and counterexamples (§6); simulations shown as figures only.
- Artifacts: none.

## Limitations and caveats
- Version: the 3 May 1998 draft, not the SIAM Review text. Page numbers and possibly wording differ from the journal.
- **Constant weights only.** The single place-dependent remark (§2.1) is an example and a warning, not a theorem; the further conditions are not stated (they are those of [[barnsley1988invariant]]).
- **Contraction on average is necessary for the method.** For bijective isometries K_f = 1 for every f, so ∫ log K_f = 0 and (5.3) fails. Backward compositions of isometries are isometries, so they cannot converge to a limit independent of x unless S is a point (reader). EGF's families are therefore outside Theorem 5.1 even with constant weights.
- Convergence is in the Prokhorov metric (weak-*), never in total variation for the chain on S. That is compatible with EGF's atomic kernels, but no L² statement is made.
- Some extracted formulas (integrals in Theorem 1 and (5.3), √ signs) are garbled; their content was read from surrounding text.
- The abstract's "simple unifying idea" matches Theorem 5.1, which adds explicit moment conditions. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(v) Q5 invariant measures.** Existence and uniqueness via contraction on average (Thm 5.1), unavailable for isometries. Place-dependent example: p(x) = x has an explicit uniform stationary law; p(x) = 1 − x has two absorbing points (non-uniqueness from weights not bounded below). Singular invariant laws are generic even for very nice contracting IFS (Bernoulli convolutions, a < 1/2 and the golden-ratio case); the law of pure types forbids mixtures. Non-uniqueness with K = 1 and an expanding map (Example 6.1: infinitely many stationary laws). No bound on a density with respect to a reference measure.
- **(vi) Q6 gaps.** Nothing in L². Theorem 5.1's rate is geometric in the Prokhorov metric, a Wasserstein-type contraction rate rather than a spectral gap. Example 6.2 is the finite isometric case where an exponential rate holds: lazy rotation on ℤ/N, constant weights. Its rate comes from finite-state Perron–Frobenius, not from contraction, and it is the finite analogue of EGF's translation families with an identity map. No reversibilization, comparison or perturbation statement.
- **(vii) Q7 ergodicity without a gap.** The paper's answer for Lipschitz constant 1 is negative for the method (Examples 6.1–6.2) and positive only under local contraction on a recurrent set (Steinsaltz). The place-dependent remark shows a lower bound on the weights is needed (p(x) = 1 − x). No Dini/Hölder/BV conditions are discussed. Whether a softmax head would meet them is not addressed. For isometries nothing of the method survives (reader, see Limitations). No Doeblin, Harris or TV argument is used, so the atomic-kernel obstruction is not the issue; the lack of contraction is.
- **(viii) Q8 / Lean.** *Definitions:* `IteratedRandomFunction` (a measurable family f : Θ → S → S with a law µ on Θ), forward and backward compositions, the Lipschitz constant K_f. *Provable from Mathlib:* Lemma 5.3 (ρ(Xₙx, Xₙy) ≤ ΠK ρ(x, y)) by induction. Cor. 5.1 uniqueness by coupling, given an a.s. merging statement (`MeasureTheory.Measure.pi` / `Measure.infinitePi` for i.i.d. sequences, `ProbabilityTheory.Kernel`). Example 6.2 on `ZMod N` (finite-state, `Matrix` / Perron–Frobenius or Fourier on `ZMod N`); this is a sanity target in the style of lean-egf's circle results. The one-line negative lemma: for bijective isometries, the backward compositions are isometries, so they cannot converge to a constant. *Named cited Prop:* Theorem 5.1 with hypotheses (5.1)–(5.3) and conclusions (i)–(iii) as in Key points; context only, EGF violates (5.3). *F-status:* **F1** silent. **F2** silent (no invariance-density formula). **F3** silent. **F4** silent. **F5** silent. **F6** consistent in spirit: uniqueness (here from contraction) comes with no control on absolute continuity (Bernoulli convolutions are singular for a < 1/2), but the paper does not discuss lower bounds on weights versus densities.

## Contradictions and tensions
- [[barnsley1988invariant]]: consistent and complementary. DF's "further conditions are needed" for place-dependent µ are exactly Barnsley et al.'s Dini modulus and lower bound on the probability of contracting (Thm 2.1). Both need contraction on average and both work in the weak-* topology.
- [[abrams2025iterated]]: builds directly on DF Theorem 1 and Letac's backward-iteration principle, and handles one Lipschitz-one family. Its maps fold intervals (non-injective), so it is not a counterexample to the reader's remark that nothing survives for bijective isometries.
- [[gelfert2017random]]: its Remark 3 restates DF's contractive-on-average uniqueness. Its non-expansive circle theory (constant p) is the kind of K = 1 situation DF's §6.2 says needs other tools.
- [[chatterjee2025spectral]]: DF's Example 6.2 (lazy rotation on ℤ/N, exponential convergence) and Chatterjee's deterministic rotation (never mixes, γ ~ 1/N) are the two sides of the laziness issue for isometric finite chains. Consistent.
- [[kontoyiannis2011geometric]], [[roberts1997geometric]]: DF never use TV on S (only in §7 on spaces of measures), consistent with the KM note's remark that TV frameworks are vacuous for deterministic-map chains.
- [[szarek2003invariant]]: Szarek's place-dependent uniqueness theorems (extending Barnsley et al. to Polish spaces) are among the "further conditions" DF allude to, still under contraction on average. Consistent.
- [[conze2000marches]], [[czudek2025simple]], [[dolgopyat2019invariant]]: the place-dependent, K = 1 regime outside DF's method (two rotations R_{±α} with weights p(x)). Uniqueness there depends on BV/smoothness and on the dimension, and it fails for some continuous (d = 1) or analytic (d ≥ 2) weights. DF's §2.1 warning that place dependence needs further conditions is borne out more strongly for isometries. Consistent.
- [[conze2013ergodicity]]: no overlap. CG's measure-preserving group actions have K = 1 for every generator, so DF's method gives nothing there; CG's L² route is the one that works.

## Open questions
- What are the "further conditions" for place-dependent µ in DF's own framework? The answer is presumably [[barnsley1988invariant]] and later work of Stenflo and Kaijser; DF do not state them.
- Is there a backward-iteration (Letac-principle) argument for isometric families in a *quotient* or *fibered* sense (e.g. synchronization modulo a compact group), giving uniqueness for EGF rotations? [[gelfert2017random]]'s factorization case is the circle instance.

## Leads for next round
- term: iterated random functions; backward iteration / Letac's principle; contraction on average; Prokhorov metric; algebraic tail; coupling from the past; locally contractive IFS (Steinsaltz); representation of Markov kernels by random (continuous/smooth) maps; law of pure types; Bernoulli convolutions.
- cited: Letac 1986, Contemp. Math. 50 (contraction principle); Barnsley & Elton 1988, Adv. Appl. Prob. (place-dependent extension lead); Elton 1990, Stoch. Proc. Appl. 34 (multiplicative ergodic theorem for Lipschitz maps); Arnold & Crauel 1992 (IFS and multiplicative ergodic theory); Steinsaltz 1997 (Zeno's walk, PTRF 107) and 1998 (locally contractive IFS); Kifer 1986 (*Ergodic Theory of Random Transformations*); Blumenthal & Corson 1970/71; Quas 1991 (representation by smooth maps); Dubischar 1997; Dubins & Freedman 1966; Furstenberg 1963; Chamayou & Letac 1991; Jessen & Wintner 1935; Solomyak 1995; Peres & Solomyak 1996/98.
- author: D. Steinsaltz; G. Letac; J. Elton; Y. Kifer; Ö. Stenflo (later surveys of average-contractive IFS).
