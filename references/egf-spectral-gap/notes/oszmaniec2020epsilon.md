# oszmaniec2020epsilon — Epsilon-nets, unitary designs and random quantum circuits

Michał Oszmaniec, Adam Sawicki, Michał Horodecki
arXiv 2020 (v3, 31 Oct 2021) · arXiv:2007.10885 · published as IEEE Trans. Inf. Theory 68(2):989–1015 (2022) according to reference [21] of [[sowik2023calculable]] · `pdf/oszmaniec2020epsilon.pdf` (arXiv v3; the published version was not compared)

**Tier: T3** — Peer-reviewed (IEEE TIT 2022, per a citing paper). The core design ⇒ net theorems (Theorems 2–5) are proved with explicit constants, and [[sowik2023calculable]] reuses them; that would be T2. The tier is lowered because the headline "inverse-free" claims (Results 4–5, Theorems 6–7, Remark 6) silently need G⁻¹G to generate a dense subgroup. For every uniform two-gate set the expander norm is 1 at every degree t ≥ 1 (reader's derivation), so the stated bounds are vacuous and the universality criterion of Remark 6 misclassifies. The Solovay–Kitaev constant is existential (Varjú).
**Relevance: 3** — Q3 (it identifies the harmonic-truncation quantity with the t-design "expander norm" δ(ν,t) and shows that a finite-degree bound gives ε-nets, not a full gap); Q1 (norm gaps on restricted spaces; the norm reduction for non-symmetric measures, and where its non-symmetric claims fail); Q4 (a finite-degree universality test, and Lean-friendly operator lemmas).
**Read:** Full text, §I–IX and Appendix XI A (the translation of Varjú's theorem). §X and Appendix XI B–E, the Dirac-delta construction, were skimmed.

## Summary
The paper relates two notions on the group of unitary channels U(d) ≅ PU(d).
- **Definitions.** An ε-net is a set within diamond-type distance ε of every channel. ν is a δ-approximate t-expander if ‖T_{ν,t} − T_{μ,t}‖_∞ ≤ δ for the moment operator T_{ν,t} = ∫U^{⊗t}⊗Ū^{⊗t}dν.
- **Proposition 1.** The expander norm δ(ν,t) equals the norm of the averaging operator T_ν restricted to the balanced polynomials of degree ≤ t, minus the Haar projector: δ(ν,t) = 1 − g(ν,t). So a "t-design" bound is exactly a harmonic-truncation bound.
- **Theorems 2–3.** With an explicit polynomial approximation of the Dirac delta (Theorem 1), exact t-designs and δ-approximate t-expanders with t ≳ 5d^{5/2}τ(ε,d)/ε and δ ≲ (ε^{3/2}/…)^{d²−1} have supports forming ε-nets.
- **Theorems 4–5 (converse and lower bounds).** An ε-net carries an ensemble that is a 2εt-approximate t-expander. The required degree is ≳ 1/ε and ≳ d².
- **Applications.** Proposition 2: iterating a δ-approximate t-expander O(d² log(1/ε)/(1−δ)) times gives an ε-net. Varjú's Theorem 6, restated with existential t0 and D, gives a non-constructive "inverse-free" Solovay–Kitaev theorem (Theorem 6) and design bounds for local and parallel random circuits (Theorem 7). Remark 6 gives a universality test.

## Key points
- [V] The paper studies gaps on restricted spaces (degree ≤ t), "rather then on the full space of functions on the unitary group" (§I).
- [V] Notions: g(T_ν) := 1 − ‖T_ν|L²₀(U(d))‖_∞, the norm gap on mean-zero functions; g(ν,t), the same on H_t (balanced polynomials of degree ≤ t in U and Ū); and the expander norm δ(ν,t) := ‖T_{ν,t} − T_{μ,t}‖_∞ (§II eq. (2.4), §V eq. (5.2)).
- [V] Proposition 1: ‖T_μ|_{H_t} − T_ν|_{H_t}‖_∞ = ‖T_{μ,t} − T_{ν,t}‖_∞, so δ(ν,t) = 1 − g(ν,t). The proof matches irreducible constituents of H_t and of U^{⊗t}⊗Ū^{⊗t} (§V).
- [P] For d = 2, U(2) ≅ PU(2) ≅ SO(3), and U⊗Ū = spin 0 ⊕ spin 1. H_t is the sum of the SO(3) irreps of degree ℓ ≤ t, so δ(ν,t) = max_{1≤ℓ≤t}‖π_ℓ(ν)‖. This is the KB's degree-t harmonic truncation of P on L²₀(S²), and it is the same quantity as gap_t in [[sowik2023calculable]] (reader's identification).
- [V] Fact 1: if ν is a δ-approximate t-expander, then ν^{∗l} is a δ^l-approximate t-expander (§V).
- [V] Fact 2 (Szarek): volume bounds for balls in U(d) with absolute constants C = 9π and c = 1/87 (§VI eq. (6.9)).
- [P] Theorem 3: a δ-approximate t-expander with t ≥ 5(d^{5/2}/ε)τ(ε,d), C = 9π, and δ below an explicit (ε^{3/2}/…)^{d²−1} has support forming an ε-net in the distance D (§VII). This is only a covering statement.
- [P] Reader's computation: for d = 2 the degree threshold 5d^{5/2}τ(ε,d)/ε is 1559 at ε = 0.1 and 328 at ε = 1/(2√2). It uses the reading of τ that reproduces the t0 column of [[sowik2023calculable]] Table 1 exactly.
- [V] Theorem 4: an ε-net S carries an ensemble {ν_i, V_i} (weights = Haar measure of a Voronoi-type partition) that is a 2εt-approximate t-expander and an εt-approximate t-design in diamond norm (§VII). The weights are constructed, not the gate set's own.
- [P] Theorem 5 (lower bounds): the degree of an exact t-design whose support is an ε-net must grow at least like 1/ε for fixed d and like d² for fixed ε (§VII, eqs. (7.24)–(7.25); the constants are garbled in extraction).
- [V] Lemma 4 (norm reduction): δ(ν_G,t)² = δ(ν_{GG†},t), hence ½·g(ν_G ∗ ν_{G†},t) ≤ g(ν_G,t) ≤ g(ν_G ∗ ν_{G†},t) (§IX, eqs. (9.1)–(9.2)). This is the C*-identity, as in [[varju2013random]] §2.1.
- [V] Theorem 5 of §VIII is Varjú's Theorem 6 restated: for an arbitrary probability measure ν on U(d) there exist t0 and D > 0 (depending only on d) with ‖T_{ν,t} − T_{μ,t}‖ ≤ 1 − (1 − δ(ν,t0))/(D log² t) for t > t0. "The gap … cannot decreases faster than log^{−2}(t)." Both t0 and D are existential (§VIII; Appendix XI A).
- [P] Appendix XI A translates Varjú's scale r (Killing-form norm of the highest weight) to the degree t through ‖λ‖ ≤ a·t, with a = max weight norm of U⊗Ū depending only on d. Varjú's A is replaced by 2 uniformly, a valid weakening since A ≤ 2 (§XI A).
- [V] Theorem 6 (inverse-free Solovay–Kitaev): l ≥ A(log³(1/ε) + B)/(1 − δ(ν_G,t0)), with A, B depending on d (§VIII). The open-problems list concedes that this Solovay–Kitaev constant is unknown (§IV).
- [V] Section V asserts that g(T_ν) "can be greater than zero iff the support of the measure includes a set of universal gates". Section IX asserts "since G is universal g(ν_G,t0) and hence C(G) is nonzero" (§V, §IX).
- [P] **Counterexample to both assertions** (reader's derivation; compare round-1 Q1.2 and Q1.4). Let G = {a, b} be universal with ν_G uniform. On the adjoint constituent (t = 1), T_{ν,1} acts on traceless X as ½(aXa† + bXb†). Take X = the traceless part of b†a, which is non-zero because a and b are distinct channels. X commutes with b†a, so aXa† = bXb†, and the restricted norm is 1. Hence δ(ν_G,t) = 1 and g(ν_G,t) = 0 for every t ≥ 1, although G is universal.
  - The same holds whenever {g_j⁻¹g_i} generates a non-dense subgroup.
  - Consequences: Theorem 6's bound is vacuous for such G, and the constant C(G) of Theorem 7 vanishes, since GG† = {e, ab⁻¹, ba⁻¹} is abelian.
  - Remark 6's test, which says universal iff δ(ν_G,t) < 1, declares every universal pair non-universal.
  - The fix is to require G⁻¹G (or GG†) to generate a dense subgroup, or to use a lazy measure (identity in the support).
- [V] Remark 6 (universality test): a gate set with dim Comm{U⊗Ū} = 2 is universal iff it is a δ-approximate t-expander with δ < 1 at the t of (8.1) with ε = 1/(2√2); otherwise it generates a finite group (Lemma 4.8 of [37]) (§VIII). [P] With the fix above (apply it to G ∪ G†, or to a lazy measure) this is a finite-degree certificate of density.
- [V] Context: the earlier random-circuit design results of Brandão–Harrow–Horodecki needed symmetric, algebraic gate sets because they rely on Bourgain–Gamburd (§I).

## Verified quotes
> "here we study spectral gaps on restricted spaces rather then on the full space of functions on the unitary group"

> "We define the gap of Tν as: g(Tν ) := 1 − kTν |L20 (U(d)) k∞ ."

> "We note that the so-defined function can be greater than zero iff the support of the measure includes a set of universal gates."

> "We define a gap for Tν |Ht analogously as for Tν and denote it by g(ν, t)."

> "and consequently we have δ(ν, t) = 1 − g(ν, t), where δ(ν, t) is the expander norm of ν."

> "The quantity δ(t, ν) := kTν,t − Tµ,t k∞ is sometimes called expander norm of ν."

> "Fact 1. If ν is a δ-approximate t-expander, then ν ∗l is a δ l -approximate t-expander."

> "where C = 9π and c = 1/87."

> "Theorem 3 (δ-approximate t-expanders define ... Suppose that a measure ν on U(d) is a δ-approximate unitary t-expander with"

> "Then, there exists an ensemble E = {νi , Vi }, with Vi ∈ S, which forms: (a) ... t-approximate t-design (see Eq. (2.6)); (b) 2 ... t-approximate t-expander."

> "Then, t(d, ... ) must scale faster than 1 ... (for fixed d). Moreover, for fixed ... and increasing d the degree t(d, ... ) scales at least like d2 ."

> "Lemma 4 (Bounds on the spectral gap without assuming a symmetric gate-set). Let G be arbitrary finite gate set"

> "δ(νG , t)2 = δ(νGG † , t)"

> "Theorem 5 (Slow decay of the spectral gap). Let ν be arbitrary probability measure on U(d). Then, there exist a natural number t0 and a constant D > 0 (depending only on d) such that for all natural t > t0 we have"

> "In other words the gap of the random walk generated by ν cannot decreases faster"

> "Theorem 8 (Theorem 6 in [1]). For every semisimple compact connected Lie group G, there are numbers c and r0 such that the following holds. Let ν be an arbitrary probability measure on G. Then gapr (G, ν) ≥ c gapr0 (G, ν) log−2 (r) ."

> "It is clear that maxα kαkU(d) = a depends only on the"

> "Theorem 6 (Non-constructive inverse-free Solovay-Kitaev). Let G ⊂ U(d) be a universal gate-set in U(d) (not"

> "Explicit constant in SK theorem: Unlike in all other results, our version of Solovay-Kitaev theorem contains an unknown constant depending on the dimension and the gate set."

> "Now, since G is universal g(νG , t0 ) and hence C(G) is nonzero."

> "gate-set G satisfying the necessary condition is universal iff it is a δ-approximate t-expanders with δ < 1 and t given"

> "Otherwise G generates a finite group (this follows from Lemma 4.8 of [37])."

> "Importantly, our gate sets need not to be symmetric (i.e. contains"

> "Importantly, both of these requirements are crucial as the arguments of [2] heavily rely on the work by Bourgain and Gamburd [20]."

> "that G is symmetric (i.e. V ∈ G implies V −1 ∈ G) are not relevant."

> "For this reason we can identify U(d) with the projective unitary group"

## Methods and evidence
- Data / setting: the group of unitary channels U(d) ≅ PU(d) with the metric D(U,V) = min_φ‖U − e^{iφ}V‖_∞ and Haar measure. Measures ν on it, moment operators T_{ν,t} on (ℂ^d)^{⊗2t}, and the averaging operator T_ν on L²(U(d)).
- Baselines: Harrow–Recht–Chuang (gap ⇒ log-depth nets); Varjú (existential poly-log gap); Bourgain–Gamburd (uniform gap, algebraic and symmetric); Brandão–Harrow–Horodecki (random circuits form designs); the Dawson–Nielsen Solovay–Kitaev algorithm.
- Evaluation: proofs. The constants in Theorems 1–5 are explicit (C = 9π, c = 1/87, τ(ε,d)). The Solovay–Kitaev and random-circuit constants are existential. No numerics.
- Artifacts: none.

## Limitations and caveats
- **No full gap from finite degree.** Every quantitative result goes finite degree ⇒ ε-net (covering). The only statement about all degrees is Varjú's poly-log decay with existential t0, D. Nothing certifies g(ν) = 1 − ‖T_ν|L²₀‖ > 0 from finitely many degrees, and the authors list the Solovay–Kitaev constant as an open problem.
- **The non-symmetric claims are overstated** (reader's derivation; see Key points). For uniform measures on gate sets G whose quotients G⁻¹G generate a non-dense subgroup (every two-element set, for instance), δ(ν_G,t) = 1 for all t ≥ 1.
  - That covers the §V claim (gap > 0 ⇔ universal support), the C(G) ≠ 0 step in Theorem 7, the bound of Theorem 6, and Remark 6's criterion.
  - The abstract's "our gate sets need not to be symmetric" is therefore supported only under an unstated aperiodicity hypothesis, or for lazy measures. factor.claims_exceed_evidence = true.
  - The *statements* of Theorem 6 and Result 4 may still be true for two-gate sets, by applying the argument to ν^{∗2}. The proof as written gives nothing.
- Theorem 4's ensemble uses Voronoi weights, not the gate set's own (uniform) weights. So "ε-nets define designs" says nothing about the averaging operator EGF actually uses.
- Theorem 5 of §VIII drops Varjú's group-dependent exponent A (≤ 2) and writes log^{−2}. That is a valid weakening, not an error.
- Read from arXiv v3. The IEEE TIT version (per [[sowik2023calculable]] ref. [21]) was not compared; it may have fixed the non-symmetric statements.

## Relevance to the questions
- **(i) Notion.** Norm gaps: g(ν) on L²₀ and g(ν,t) on degrees ≤ t. Proposition 1 proves g(ν,t) = 1 − δ(ν,t), with δ the t-design expander norm, i.e. the maximum of finitely many block norms. For d = 2 this is the degree-≤t harmonic truncation of P on L²₀(S²) (reader's identification).
  - Non-symmetric: δ(ν,t)² = δ(ν̃∗ν,t) (the C*-identity), which is correct. The claim that universality of supp ν suffices for g > 0 is false (counterexample in Key points). The correct criterion for the *norm* gap is that the quotients {g_j⁻¹g_i} generate a dense subgroup, consistent with round-1 Q1.2.
  - The paper never considers the one-sided or the spectral-radius notion.
- **(ii) Constants.**
  - For no concrete gate set.
  - The explicit constants are those of the design ⇒ net theorems: Szarek's C = 9π and c = 1/87, and the threshold t ≥ 5(d^{5/2}/ε)τ(ε,d) (reader's evaluation for d = 2: 1559 at ε = 0.1, 328 at ε = 1/(2√2)).
  - The Solovay–Kitaev constant and Varjú's t0, D are existential.
- **(iii) Computation.**
  - What finite computation certifies here: a certified upper bound δ(ν,t*) ≤ δ* < 1 on the finitely many block norms of degree ≤ t* yields (Theorem 3, Proposition 2) that words of length l = O(d² log(1/ε)/(1 − δ*)) form an ε-net, and (Remark 6, corrected) that the group is dense.
  - Side: it is an upper bound on block norms, i.e. a lower bound on the truncated gap g(ν,t*). It gives **no** lower bound on the full gap g(ν). Computing more degrees only gives upper bounds on g(ν).
  - The answer to "can the full gap on L²₀(SU(d)) be certified from finitely many degrees" is: not by this paper. Only ε-net and density properties are obtained.
- **(iv) Lean.**
  - Definitions: `expanderNorm ν t := ‖P|_{⊕_{1≤ℓ≤t} H_ℓ}‖`, and `IsApproxDesign ν t δ`.
  - Mathlib-provable:
    1. Fact 1, δ(ν^{∗l},t) ≤ δ(ν,t)^l, by submultiplicativity and T_νT_μ = T_μ.
    2. Lemma 4's C*-identity.
    3. The **two-map obstruction**: for P = ½(f∘Φ₁ + f∘Φ₂), if some non-zero mean-zero f has f∘Φ₁ = f∘Φ₂ then ‖P|L²₀‖ = 1. On S²: f(x) = ⟨x, axis(Φ₂Φ₁⁻¹)⟩, as in round 1. A cheap, general **upper** bound on the gap that explains why the two-rotation family needs a power or a lazy step.
  - Named cited Props, if wanted:
    1. Theorem 3, with hypotheses on (d, ε, t, δ) and conclusion "supp ν is an ε-net".
    2. Remark 6 in corrected form. Hypotheses: G ⊂ PU(d) finite with dim Comm{U⊗Ū : U ∈ G} = 2. Conclusion: ⟨G⟩ dense iff δ(ν_{G∪G†}, t*) < 1 at t* = 5(d^{5/2}/ε)τ(ε,d), ε = 1/(2√2).
    For lean-egf this offers a finite-computation route to the density hypothesis of the BG/BdS Props for algebraic rotations. But for SO(3) the classical argument (infinite order, non-commuting, closed subgroups of SO(3)) is simpler.
  - Not useful for a certified lower bound on the S² gap.

## Contradictions and tensions
- [C: vs benoist2014spectral, bekka2015spectral] Section V's "g > 0 iff the support includes a set of universal gates" and Section IX's "since G is universal g(ν_G,t0) … is nonzero" contradict the round-1 finding (Q1.4) that any two rotations a, b of S² give ‖P|L²₀‖ = 1, via f(x) = ⟨x, axis(ab⁻¹)⟩ ([[benoist2014spectral]] note). They also contradict the criterion that ‖P‖ < 1 iff ⟨Φᵢ⁻¹Φⱼ⟩ has no almost-invariant vectors ([[bekka2015spectral]], [[varju2013random]] notes). The adjoint-block computation in Key points is the PU(d) version of the same obstruction. Round 1 is confirmed and this paper's claim refuted, for uniform two-gate sets.
- Confirms [[varju2013random]]: Theorem 6 restated with existential t0, D (Varjú's c, r₀), A replaced by 2, and the same norm reduction (Lemma 4 = Varjú §2.1). The round-1 note's caveat that Varjú's Theorem 6 is vacuous for non-symmetric ½(δ_a + δ_b) is exactly the gap in Theorems 6–7 here.
- Consistent with [[bourgain2012spectral]]: BG's uniform gap needs algebraic entries and symmetry, which this paper sets out to avoid, at the cost of poly-log decay.
- Consistent with [[sowik2023calculable]], which takes C_b = 9π and the τ(ε,d) threshold from Theorem 3 / Proposition 2 here. The t0 column there reproduces exactly from eq. (6.16) here (reader's check).
- Consistent with [[gamburd1999spectra]] and [[varju2013random]] on the object: the per-block norms of π_ℓ(ν) are the computable quantity, and the gap is their infimum over ℓ.

## Open questions
- Does the IEEE TIT version restrict Results 4–5 to gate sets with G⁻¹G dense, or to lazy measures?
- An explicit Solovay–Kitaev constant for general (non-symmetric) universal sets, listed by the authors as open.
- Optimal scaling t ≃ d² for fixed ε (conjectured in §IV).
- Is there any converse "ε-net at all scales with log-length words ⇒ uniform gap" for the gate set's own weights? Theorem 4 changes the weights, so it does not answer this.

## Leads for next round
- term: "expander norm"; "δ-approximate t-expander"; "tensor product expander"; "moment operator"; "polynomial approximation of the Dirac delta on U(d)"; "inverse-free Solovay–Kitaev"; "universality criterion via commutant of U⊗Ū".
- cited: [1] Varjú 2013 (Theorem 6; Lemma 5); [37] Sawicki–Karnas, Universality of single-qudit gates (Lemma 4.8: universal-or-finite dichotomy); [38] Sawicki–Karnas, Criteria for universality of quantum gates (PRA 2017); [45] Szarek, metric entropy (volume constants); [31] the source of the "Theorem 5 in [31]" Hilbert–Schmidt-net result (t ≃ d³/ε²); [30] the "specific gate sets with log(1/ε) scaling" reference; [2] Brandão–Harrow–Horodecki, local random circuits are approximate designs; [46] exact t-designs of bounded support (Theorem 11).
- author: Adam Sawicki, Michał Oszmaniec, Michał Horodecki; Jonas Haferkamp and Aram Harrow (designs and gaps; see [[anshu2026depth]]).
- next round: a search for "inverse-free Solovay-Kitaev" follow-ups and corrections; "Bourgain Gamburd non-symmetric gate set spectral gap"; "explicit Solovay-Kitaev constant".
