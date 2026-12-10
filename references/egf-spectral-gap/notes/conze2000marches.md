# conze2000marches — Marches en milieu aléatoire et mesures quasi-invariantes pour un système dynamique

Jean-Pierre Conze, Yves Guivarc'h
Colloquium Mathematicum 84/85 (2000), part 2, 457–480 (received 2 Sept. 1999, revised 6 Jan. 2000) · doi:10.4064/cm-84/85-2-457-480 · `pdf/conze2000marches.pdf` (the journal typeset version, in French; the quotes below are French and verbatim)

**Tier: T1** — peer-reviewed (Colloq. Math.), complete proofs. Its Theorem 3.1 is used as a building block by [[czudek2025simple]] (§5.1, §2), which also restates its circle result correctly. Its density formula and its uniquely-ergodic existence result coincide with those that [[dolgopyat2019invariant]] obtained independently for m = 1 (consensus). Small imprecisions: in Thm 5.6, existence is attributed to Prop. 4.1, but it really comes from the Schauder–Tikhonov argument before it; the typeset integral signs are lost in extraction.
**Relevance: 3** — Q5 (existence, uniqueness, absolute continuity and singularity of the invariant measure of P_α for Γ = ℤ, with a density formula), Q7 (bounded variation vs. continuity of the weights for uniqueness; positivity used for ergodicity), Q8 (F2, F3 and F6 in the two-map case).
**Read:** full text (24 pp., French)

## Summary
The paper studies the Markov operator P f(x) = p(x) f(Tx) + q(x) f(T⁻¹x), with T an invertible map of a compact metric space and p, q > 0 continuous, p + q = 1. This is the "environment viewed from the particle" chain of a nearest-neighbour random walk on ℤ in the environment (p(Tᵏx))ₖ. It is exactly an EGF operator with two maps, Φ₁ = T and Φ₂ = T⁻¹, and state-dependent weights α₁ = p, α₂ = q. The P-invariant probabilities are quasi-invariant for T. The authors link P ν = ν to the quasi-invariance equation (E) T⁻¹ν = hν with h = p/(q∘T).
For a T-invariant ergodic µ, Thm 3.1 shows that a P-invariant measure equivalent to µ exists iff one of two summability conditions holds (a drift) or h is an integrable multiplicative coboundary (no drift). In the drift case the density is an explicit series. For uniquely ergodic T, the drift case always has a unique invariant probability, with a density; in the centred case every invariant probability solves (E) (Thm 3.6).
For an irrational rotation of the circle with log h of bounded variation and zero mean, the solution of (E) is unique, through a Denjoy–Koksma argument (Thm 5.6, Cor. 5.8). It is nevertheless **singular** for suitable data: analytic p with a Liouville angle (§5.2), or a two-valued p for **every** irrational angle (§5.3). With p only continuous, uniqueness fails (Brémont's atomic examples). The last remark says that Sine's 1979 claim of an equivalent invariant measure for random rotations with continuous positive weights is incorrect.

## Key points
- [V] Setting: P f(x) = p(x) f(Tx) + q(x) f(T⁻¹x) on a compact metric X, T invertible and continuous, p, q continuous, > 0, p + q = 1. The law of the environment viewed from the particle at time n is Pⁿν₀ (§1). This confirms the brief's dictionary for Γ = ℤ: P_α with Φ₁ = T, Φ₂ = T⁻¹ is the environment chain of a random walk in the dynamically defined environment pₖ = p(Tᵏx).
- [V] §2 treats the general finite-range form P f = Σⱼ pⱼ(x) f(Tʲx), with pⱼ ≥ 0 continuous, Σ pⱼ = 1 and p₁, p₋₁ > 0. By Markov–Kakutani at least one P-invariant probability exists, and it is quasi-invariant for T (§2.1).
- [V] Transfer operator: for ν quasi-invariant with T⁻¹ν = βν, the adjoint is P*f(x) = Σⱼ pⱼ(T⁻ʲx) β₋ⱼ(x) f(T⁻ʲx) (2.1.2). P-invariance of ν is the identity 1 = (p∘T⁻¹)(β⁻¹∘T⁻¹) + (q∘T)β, ν-a.e. (3.1.1). With β = 1 (ν = µ T-invariant) this is 1 = p∘T⁻¹ + q∘T, i.e. **F2** for two maps (§2.1, §3, proof of Thm 3.1).
- [V] Prop. 2.3: let ν be quasi-invariant and ergodic for T. If a finite P-invariant measure φν equivalent to ν exists, it is unique in the class of ν, P is ergodic in L¹(φν), and the Cesàro means of Pᵏf converge ν-a.e. and in L¹(φν). The proof: P1_A = 1_A together with p₁ > 0 and p₋₁ > 0 makes A T-invariant (§2). This is **F3** for Γ = ℤ.
- [V] Lemma 2.2: if ν is extremal among P-invariant probabilities, T is ergodic for the class of ν (§2).
- [V] Reversibility: if T² is ergodic for ν, P is self-adjoint in L²(ν) iff ν solves (E), and then β = p/(q∘T). Stein's theorem then gives Pⁿf → ν(f) in L²(ν) and ν-a.e. for every f ∈ L²(ν) (§3). This is convergence **without a rate**, not a gap.
- [V] Theorem 3.1(2): let µ be T-invariant and ergodic. A P-invariant measure equivalent to µ exists iff (i) Σₖ ∫hₖ dµ < ∞ (so ∫log h dµ < 0), or (ii) Σₖ ∫hₖ⁻¹ dµ < ∞ (so ∫log h dµ > 0), or (iii) h = (φ∘T)/φ with φ > 0 µ-integrable (so ∫log h dµ = 0). In cases (i)/(ii), ν = p⁻¹ z µ with z = Σₖ≥₀ a₋ₖ or Σₖ≥₀ aₖ, where a = (q/p)∘T and aₖ is its multiplicative cocycle (§3; z solves z = 1 + a·(z∘T)). [P] The displayed density formula is garbled in the extraction; the recursion and the statement of cases (i)–(iii) are verified.
- [V] Theorem 3.1(1): an extremal P-invariant ν that does **not** solve (E) is non-atomic and equivalent to an ergodic T-invariant probability (§3).
- [V] Proposition 3.3: an extremal **atomic** P-invariant probability solves (E). It lives on one orbit, with ν({Tⁿx}) ∝ hₙ(x), and such a measure exists iff Σ_{k∈ℤ} hₖ(x) < ∞ (§3).
- [V] Corollary 3.4 (i.i.d. environment, p depending on the first coordinate, not a.s. 1/2): an absolutely continuous P-invariant probability exists iff E(p/q) < 1 or E(q/p) < 1. In particular there is none when E(log(p/q)) = 0 (§3).
- [V] Corollary 3.5 and the remark after it treat subshifts of finite type with Gibbs measures (hence Anosov maps). An a.c. invariant probability exists iff a transfer-operator spectral radius ϱ(log(p/q) + g) < 1, or ϱ(log(q/p) + g) < 1, or p/q is a Hölder coboundary. For p = θ^λ/(1 + θ^λ), with log θ not cohomologous to a function of constant sign, some λ gives **no** invariant measure equivalent to the Gibbs measure (§3). This partly answers Sinai's Anosov question quoted in [[dolgopyat2019invariant]].
- [V] Theorem 3.6 (T uniquely ergodic with measure µ): (1) if ∫log(q/p) dµ ≠ 0, the P-invariant probability is **unique** and has a density with respect to µ. (2) If ∫log(q/p) dµ = 0, every P-invariant measure solves (E). It has a density iff h = (φ∘T)/φ with φ > 0 µ-integrable, and it is unique if φ⁻¹ is bounded (§3).
- [V] In general the solutions of (E) are singular with respect to µ (§4). For continuous h, (E') T⁻¹ν = c h ν has solutions (Schauder–Tikhonov). Under unique ergodicity the only eigenvalue is c = exp(−∫log h dµ) (Prop. 4.1). (E) has a solution if inf over ergodic µ of ∫log h dµ = 0 (Prop. 4.2).
- [V] Continuity alone does not give uniqueness. By Brémont's construction, for every irrational rotation there is a continuous h with Σₖ hₖ(x) < ∞ at every rational x. Each rational x then carries an extremal **atomic** P-invariant probability (§4, Remark 4).
- [V] Proposition 4.3: if T is uniquely ergodic and h is a continuous coboundary h = (φ∘T)/φ (with φ⁻¹ bounded), then φ is µ-integrable and (∫φ dµ)⁻¹ φ µ is the unique solution of (E) (§4).
- [V] Theorem 5.6: for an irrational rotation T_α of the circle and log h of bounded variation with zero integral, (E) has a **unique** probability solution. The proof shows that the class of ν is T_α-ergodic, using Denjoy–Koksma (|Σ_{k<qₙ} φ(x + kα) − qₙ∫φ| ≤ Var(φ)) to bound the Radon–Nikodym derivatives on dynamical intervals (§5, Prop. 5.7).
- [V] Corollary 5.8: if T_α is irrational and h = p/(q∘T) is of bounded variation, then P ν = ν has a **unique**, non-atomic solution, and (1/n)Σ_{k<n} Pᵏf → ν(f) **uniformly** for continuous f. If ∫log h dλ = 0 and h is not a λ-integrable coboundary, ν is **singular**; otherwise ν has the density of Thm 3.1 (§5). Remark 5.9: the same holds if log h is cohomologous, through a continuous transfer function, to a zero-mean BV function.
- [V] Example 5.2 (analytic weights): p(x) = ½ + t sin(2πx), 0 < t < ½, with p/q "symmetric". For Liouville-type α (continued-fraction digits with sup θ_t^{2n} aₙ = ∞) the invariant measure is **singular** to Lebesgue, although h is analytic and p ≥ ½ − t > 0 (§5.2).
- [V] Example 5.3: h = 2 on [0, ½) and ½ on [½, 1), i.e. p = 2/3 on one half of the circle and 1/3 on the other. log h defines an ergodic cocycle, so ν is **singular for every irrational α** (§5.3).
- [V] Prop. 5.5: if log h is BV with zero mean and not a measurable coboundary, there are points x₀, x₁ with (1/n)Σ hₖ(x₀) → ∞ and (1/n)Σ hₖ(x₁) → 0 (§5).
- [V] §5.10: the quasi-invariant ν of a rotation is the image of Lebesgue under the conjugacy of a C¹ circle diffeomorphism φ with φ′ = h∘θ. Ergodicity of ν then follows from Herman's theory.
- [V] §6, Prop. 6.1: a walk on ℝ with moves +α, −α, +1 (α irrational) and continuous weights rᵢ(x), with r₁/r₂ 1-periodic and log(r₁/r₂) BV of zero mean, has **at most one** invariant probability. Remark 3: these constructions show that Sine's claim ([25], Israel J. Math. 1979) of an invariant measure equivalent to Lebesgue for random rotations with continuous positive weights on the circle is **incorrect** (§6).
- [V] Chronology: received 2 Sept. 1999, so it **predates** [[conze2013ergodicity]] (arXiv 2011) and is not a follow-up to its Open Question 3. That question (§5 there) does not cite this paper. The paper cites Sinai's "Simple random walks on tori" as a preprint ([24]) (§1, references).

## Verified quotes
> "The invariant measures for a Markovian operator corresponding to a random walk, in a random stationary one-dimensional environment defined by a dynamical system, are quasi-invariant measures for the system." — p. 457, Abstract

> "considérons sur l’espace X la marche qui fait passer de x à T x, resp. T −1 x, avec la probabilité p(x), resp. q(x). L’opérateur markovien correspondant est défini par" — §1

> "Si l’environnement x ∈ X est initialement distribué suivant la probabilité ν0 , la loi de “l’environnement vu de la particule” à l’instant n est définie sur C(X) par" — §1

> "Signalons également un travail récent [24] de Ya. Sinai sur les marches aléatoires “simples” sur le tore." — §1

> "où les pj sont des fonctions continues ≥ 0, de somme 1 et telles que p1 et p−1 soient strictement positives." — §2.1

> "L’opérateur P étant markovien, le théorème de Markov–Kakutani assure l’existence sur X d’au moins une mesure de probabilité P -invariante ν. Une telle mesure est quasi-invariante pour l’action de T ." — §2.1

> "Si la mesure ν est extrémale parmi les mesures de probabilité P -invariantes, la transformation T est ergodique vis-à-vis de (la classe de) ν." — §2, Lemme 2.2

> "Soit ν une mesure quasi-invariante ergodique pour T . S’il existe une mesure (finie) invariante pour P équivalente à ν, de densité notée φ, cette mesure est unique dans la classe de ν, l’opérateur P est ergodique dans L1 (φν)" — §2, Prop. 2.3

> "implique, compte tenu de l’hypothèse p1 > 0 et p−1 > 0, que, si x ∈ A, alors T x ∈ A et T −1 x ∈ A." — §2, proof of Prop. 2.3

> "En effet toute mesure quasi-invariante solution de (E) pour ce choix de h est une mesure P -invariante." — §3

> "Supposons que T 2 soit ergodique pour ν. L’opérateur P est un opérateur auto-adjoint dans L2 (ν) si, et seulement si, ν est solution de (E) et dans ce cas β = p/T q." — §3

> "Nous avons alors, d’après un théorème de E. Stein (cf. [16], p. 190), la convergence de la suite des itérées (P n f )n≥1 vers ν(f ) en norme L2 (ν) et ν-p.p., pour toute fonction f dans L2 (ν)." — §3

> "Si ν n’est pas solution de l’équation de quasi-invariance (E), elle est non atomique et il existe une mesure de probabilité µ T -invariante ergodique équivalente à ν" — §3, Thm 3.1(1)

> "Soit µ une mesure T -invariante ergodique. Il existe une mesure ν P -invariante équivalente à µ si , et seulement si , l’une des trois conditions suivantes est vérifiée :" — §3, Thm 3.1(2)

> "h (donc aussi p/q) est un cobord multiplicatif de la forme h =" — §3, Thm 3.1(2)(iii)

> "1 = T −1 p T −1 β −1 + T q β, ν-p.p." — §3, (3.1.1)

> "nous obtenons (avec a = T (q/p)) la relation" — §3, proof of Thm 3.1

> "z = 1 + aT z, ν-p.p." — §3, (3.1.3)

> "La mesure µ = φ−1 ν est donc une mesure finie T -invariante équivalente à ν." — §3, proof of Thm 3.1

> "ν est concentrée sur l’orbite de x et donnée, à un facteur près, par ν({T n x}) = hn (x) pour n ∈ Z." — §3, Prop. 3.3

> "On suppose que p ne dépend que de la première coordonnée (environnement aléatoire indépendant) et n’est pas presque sûrement égal à 1/2." — §3, Cor. 3.4

> "Alors il existe une mesure de probabilité P -invariante absolument continue par rapport à π si , et seulement si , les conditions (i) ou (ii) suivantes sont réalisées : (i) E(p/q) < 1, (ii) E(q/p) < 1." — §3, Cor. 3.4

> "En particulier , si E(log(p/q)) = 0, ou si E(p/q) > 1 et E(log(p/q)) < 0, ou si E(q/p) > 1 et E(log(p/q)) > 0, il n’y a pas de mesure de probabilité P -invariante absolument continue par rapport à π." — §3, Cor. 3.4

> "Il en résulte que si log θ n’est pas homologue dans la classe des fonctions höldériennes à une fonction de signe constant, il existe des valeurs de λ pour lesquelles, p et q étant définies par (3.5.1), il n’existe pas de mesure P -invariante équivalente à une mesure de Gibbs donnée." — §3, remark after Cor. 3.5

> "Soit T uniquement ergodique sur X, d’unique mesure invariante µ." — §3, Thm 3.6

> "il existe une unique mesure de probabilité ν P -invariante; cette mesure possède une densité par rapport à µ" — §3, Thm 3.6(1)

> "alors toute mesure ν invariante par P est solution de l’équation (E), c’est-à-dire vérifie T −1 ν = hν, avec h = p/T q." — §3, Thm 3.6(2)

> "la mesure ν a une densité par rapport à µ si , et seulement si , h est un cobord multiplicatif de la forme h = T φ/φ, φ étant une fonction mesurable > 0 µ-intégrable. Si φ−1 est bornée, la solution ν de (E) est unique." — §3, Thm 3.6(2)

> "Notons que les mesures ν sont en général singulières par rapport à µ." — §4

> "Elle ne s’étend pas au cas général des fonctions continues." — §4, Remarque (4)

> "il existe une fonction h continue telle que, pour tout x rationnel" — §4, Remarque (4)

> "D’après le lemme (3.3), pour une telle fonction, il existe alors, pour chaque x rationnel, une mesure ν atomique P -invariante extrémale solution de (E)." — §4, Remarque (4)

> "Si h ne vérifie pas ces conditions, alors toute mesure de probabilité ν solution de (E) est singulière par rapport à µ." — §4

> "avec 0 < t < 1/2. Notons" — §5.2

> "Comme les qn associés à α ne sont pas consécutivement pairs, on peut construire des α, du type Liouville, pour lesquels la condition précédente n’est pas vérifiée." — §5.2

> "On obtient ainsi des exemples de mesures ν singulières par rapport à la mesure de Lebesgue telles que Tα−1 ν = hν, avec une fonction h analytique." — §5.2

> "Soit h défini par h(x) = 2 pour 0 ≤ x < 1/2, et h(x) = 1/2 pour 1/2 ≤ x < 1. Pour tout α irrationnel, le cocycle défini par log h est ergodique et la mesure ν est donc singulière. Ici la singularité de la mesure est une propriété indépendante de l’irrationnel α." — §5.3

> "Cet exemple correspond à un milieu “presque périodique” pour lequel on a : sur une moitié du cercle p = 2/3, q = 1/3, et sur l’autre moitié p = 1/3, q = 2/3." — §5.3

> "Si Tα est une rotation irrationnelle sur le cercle et h telle que log h soit à variation bornée et d’intégrale nulle, il existe une unique mesure de probabilité ν sur le cercle solution de l’équation" — §5, Thm 5.6

> "La remarque (4) suivant la proposition (4.2) montre que l’unicité n’est pas toujours vérifiée sous la seule hypothèse de continuité de h." — §5, proof of Thm 5.6

> "Si h = p/T q est à variation bornée, alors l’équation P ν = ν a une unique solution, qui est une mesure non atomique," — §5, Cor. 5.8

> "Dans le cas où log h dλ = 0 et h n’est pas un cobord λ-intégrable, ν est singulière. Dans le cas contraire, ν a une densité donnée par le théorème (3.1)." — §5, Cor. 5.8

> "Notons également que, si h > 0 est majorée ainsi que son inverse, h est à variation bornée si et seulement si log h est à variation bornée." — §5, Remarque 5.9

> "Si la fonction r1 /r2 est 1-périodique et si log(r1 /r2 ) est à variation bornée d’intégrale nulle sur le cercle, il existe au plus une mesure de probabilité µ invariante par R." — §6, Prop. 6.1

> "Cette construction montre qu’une affirmation de [25], sur l’existence d’une mesure équivalente à la mesure de Lebesgue pour des rotations aléatoires avec des poids continus > 0 sur le cercle, est incorrecte." — §6, Remarque (3)

> "R. S i n e, On invariant probabilities for random rotations, Israel J. Math. 33 (1979), 384–388." — p. 480, ref. [25]

> "Received 2 September 1999;" — p. 480

## Methods and evidence
- Data / setting: Γ = ℤ acting by one invertible map T (and T⁻¹); weights p, q continuous and > 0 (BV allowed on the circle). The cases studied are a general compact metric space, an i.i.d. shift, a mixing SFT with a Gibbs measure, a uniquely ergodic T, an irrational circle rotation, and a three-move walk on ℝ.
- Method: a reduction of P ν = ν to the quasi-invariance equation T⁻¹ν = hν. Existence comes from fixed-point theorems (Markov–Kakutani, Schauder–Tikhonov) and Cesàro ratios of the cocycle hₙ. The dichotomies use ergodic-theoretic tools (Hopf and Chacon–Ornstein ratio theorems, recurrence of zero-mean ergodic sums, Peres's maximal lemma). Uniqueness on the circle uses Denjoy–Koksma, singularity uses ergodic cocycles and small divisors (Fourier coefficients of log γ). **No Doeblin minorization, no Harris recurrence, no total-variation argument**: the kernels are atomic and the arguments never need a density for Kⁿ.
- Baselines / evaluation: not applicable (pure mathematics). Examples are explicit.
- Artifacts: none.

## Limitations and caveats
- Only Γ = ℤ (one map and its inverse; §2 allows finite-range jumps Tʲ but the main theorems are for the two-term operator). Nothing is said about two or more independent maps, non-abelian groups, or EGF's SL₂(ℤ)/S² families.
- No L² spectral gap, no rate: the convergence statements are Cesàro (Prop. 2.3, Cor. 5.8, uniform for BV on the circle) or Stein's L²/a.e. convergence in the reversible case, without rates.
- The density in Thm 3.1 is given as a series. Bounds on it (above/below) are not stated, apart from the integrability condition. Upper and lower bounds in the uniquely ergodic drift case are a reader's derivation (see Relevance).
- Extraction loses integral signs and some formula layout. The density formula ν = p⁻¹ z µ is checked against the proof (φ = p⁻¹ z, (3.1.3)), but the display itself is not quotable.
- The Thm 5.6 proof cites Prop. 4.1 for existence. Existence really comes from the Schauder–Tikhonov paragraph combined with Prop. 4.1 (c = 1 when ∫log h = 0). This is cosmetic.
- The caller's framing ("follow-up to conze2013's Open Question 3") is chronologically wrong. This paper is 11 years earlier and answers the Γ = ℤ case of the question before it was asked.

## Relevance to the questions
- **(v) Q5 invariant measures.** For two maps T, T⁻¹ with weights p, q > 0 continuous:
  - Existence of an invariant probability: always (Markov–Kakutani).
  - Existence of one equivalent to the T-invariant µ (= λ in EGF), Thm 3.1(2): iff a **drift** summability condition holds (Σ∫hₖ^{±1} dµ < ∞, forcing ∫log h ≠ 0), or, in the **centred** case ∫log(p/q) dµ = 0, iff h = p/(q∘T) is a µ-integrable multiplicative coboundary (a cohomological equation).
  - Explicit density in the drift case: dλ̂/dλ ∝ p⁻¹ Σₖ≥₀ Πⱼ₌₁ᵏ (q/p)(Tʲx), or its mirror image.
  - Uniqueness: Thm 3.6(1) (uniquely ergodic T, drift); Thm 5.6 / Cor. 5.8 (irrational rotation, log h BV).
  - Counterexamples: singular λ̂ for analytic p and Liouville α (§5.2); singular λ̂ for a two-valued p and every irrational α (§5.3); atomic invariant measures and non-uniqueness for continuous h (Brémont, §4 Rem. 4); no equivalent measure for some Gibbs/SFT data (Cor. 3.5 remark).
  - Reader's derivation, not in the paper: for uniquely ergodic T and continuous p, the drift series converges uniformly, so dλ̂/dλ is continuous with m ≤ dλ̂/dλ ≤ M. This is consistent with [[dolgopyat2019invariant]] §6.2.3, which states continuity.
- **(vi) Q6 gaps.** Nothing on L² gaps, spectral radius or comparison inequalities. The only L² statement: reversible iff (E), then Stein's theorem gives Pⁿf → ν(f) in L²(ν) and a.e. (no rate).
- **(vii) Q7 ergodicity / mixing without a gap.**
  - Positivity p₁, p₋₁ > 0 gives ergodicity in the class of any equivalent invariant measure (Prop. 2.3).
  - On the circle, **bounded variation** of log h (equivalently of h when h is bounded above and below, Rem. 5.9) gives uniqueness and uniform convergence of Cesàro means. Continuity alone does not (Brémont).
  - Positivity, BV and even analyticity do **not** give absolute continuity.
  - A smooth softmax head on the circle is BV, so the uniqueness half applies. Whether λ̂ ~ λ depends on drift, or in the centred case on an arithmetic (Diophantine) condition on α through the cohomological equation.
  - The method is built for isometries (rotations), so the isometric setting is not an obstacle for it. It is genuinely one-dimensional (Denjoy–Koksma).
- **(viii) Q8 / Lean.**
  - Definitions:
    - the quasi-invariance equation `Measure.map T⁻¹ ν = ν.withDensity h`;
    - the multiplicative cocycle hₙ;
    - the two-map operator as a `ProbabilityTheory.Kernel` K(x,·) = p(x)δ_{Tx} + q(x)δ_{T⁻¹x}.
  - Provable from Mathlib (`Measure.map`, `withDensity`, `lintegral_map`, kernel composition):
    - F2 in the form (3.1.1) with β = 1;
    - Prop. 3.3 (atomic invariant measures live on an orbit with weights hₙ(x));
    - the invariant-set argument of Prop. 2.3 (P1_A = 1_A and p, q > 0 ⇒ A is T-invariant), which is F3.
  - Carry as named cited Props:
    - Thm 3.1(2): hypotheses µ T-invariant ergodic, p, q > 0 measurable; conclusion: ∃ ν ~ µ P-invariant ⇔ (i) ∨ (ii) ∨ (iii);
    - Thm 3.6: T uniquely ergodic, p, q continuous > 0; drift ⇒ unique invariant probability, absolutely continuous;
    - Cor. 5.8: T_α irrational rotation, h BV ⇒ unique invariant probability, non-atomic, singular iff centred and not an integrable coboundary.
  - F-status:
    - **F2 confirmed** [V] (3.1.1);
    - **F3 confirmed** for Γ = ℤ [V] (Prop. 2.3 and its proof);
    - **F6 confirmed** [V] (§5.3: p ∈ {1/3, 2/3}, bounded below, ν singular for every irrational α; Rem. (3) §6). F6 is **sharpened**: a drift gives an equivalent λ̂, and for uniquely ergodic T it is the only invariant probability (Thm 3.6(1));
    - F1, F4 and F5: silent.

## Contradictions and tensions
- [[conze2013ergodicity]] (same authors, 2011/2013) poses state-dependent weights as Open Question 3 without citing this paper, which had already solved the Γ = ℤ case (existence/singularity of the invariant measure). The two agree on ergodicity ⇔ ergodicity of the action for positive weights (F3).
- [[dolgopyat2019invariant]] agrees: its m = 1 transient density (6.6) is this paper's z/p formula, and its §6.2.3 (uniquely ergodic, asymmetric ⇒ continuous density) is Thm 3.6(1) with continuity added. DG do not cite this paper and credit the "if" direction to Alili 1999 and Kaloshin–Sinai 2000 (priority tension only, no mathematical disagreement).
- [[czudek2025simple]] uses Thm 3.1 in its proofs and restates Cor. 5.8 accurately ("log p/(q∘R_α) continuous of bounded variation ⇒ uniquely ergodic" in d = 1). It shows that the higher-dimensional analogue of Cor. 5.8 fails, even for analytic weights.
- [[berkes2023random]] (constant weights on the circle) does not interact with this paper. It is the constant-weight base case P_w for Γ = ℤ, and P_w has no L² gap there (reader's remark). So the comparison of F5 gives nothing in this paper's setting.
- With [[kontoyiannis2011geometric]] / [[roberts1997geometric]]: those TV/Lyapunov frameworks are vacuous here (atomic kernels), consistent with this paper's purely ergodic-theoretic methods.
- Round-4 IFS notes [[barnsley1988invariant]], [[szarek2003invariant]], [[diaconis1999iterated]]: their uniqueness theorems for place-dependent weights need contraction on average, which rotations fail. This paper gets uniqueness for isometries by another mechanism: BV plus Denjoy–Koksma (Thm 5.6), or drift plus unique ergodicity (Thm 3.6(1)). The two are complementary, with no contradiction. It agrees with [[bahsoun2005position]] on F2 (the transfer operator (2.1.2) with β = 1). It is silent on the F4/F5 comparisons of [[dyer2006markov]] and [[choi2017metropolis]]: for Γ = ℤ rotations the comparison operator P_w has no L² gap, so F5 transfers nothing here.

## Open questions
- Does a P_w with an L² spectral gap (non-amenable Γ, e.g. EGF's SL₂(ℤ) or dense algebraic S² rotations) rule out the singular examples of §5? Reader's remark, not in the paper: the pathologies here all live where P_w has no gap (Γ = ℤ), and a perturbation of a transfer operator with a gap would give λ̂ ~ λ with L² density for α close to constant.
- Explicit upper/lower bounds on dλ̂/dλ in the drift case (needed for F5) are not stated.
- The finite-range case Σⱼ pⱼ f(Tʲx) is only partly treated (§2). [[dolgopyat2019invariant]] covers it via the strip.

## Leads for next round
- term: "équation de quasi-invariance", "cobord multiplicatif", "cocycle ergodique", "Denjoy–Koksma", "random rotations with continuous weights", "milieu effectif", "transfer operator of a random walk in random environment".
- cited: [25] R. Sine, "On invariant probabilities for random rotations", Israel J. Math. 33 (1979) 384–388 (the claim refuted here: get it, it is the closest to EGF's "random rotations with positive continuous weights"). [4] J. Brémont, Rennes 1999 (continuous h with atomic invariant measures). [24] Ya. Sinai, "Simple random walks on tori" (= sinai1999simple). [11] M. Herman, IHES 1979 (ergodicity of Lebesgue for circle diffeomorphisms, used in §5.10). [13] Kozlov 1985 (Prop. 2.3 "classical result"). [9] Guivarc'h–Hardy 1988 (transfer operators on SFT). [20] M. F. Norman 1972, *Markov Processes and Learning Models* (reflecting-barrier criterion for invariant measures of place-dependent random translations, §6 Rem. 2).
- author: N. Chevallier (quasi-invariant measures on 𝕋^d, 2004, cited by [[czudek2025simple]]); J. Brémont; J.-P. Conze; Y. Guivarc'h.
- forward: who cites this paper on non-abelian Γ (e.g. "random walks in random environment on groups", "environment seen from the particle" for free/hyperbolic groups).
