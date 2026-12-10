# rost1971markoff — Markoff-Ketten bei sich füllenden Löchern im Zustandsraum

Hermann Rost
Annales de l'Institut Fourier 21(1) (1971) 253–270 · doi:10.5802/aif.366 · `pdf/rost1971markoff.pdf` (Numdam scan; `text/rost1971markoff.txt` is an OCR whose formulas are badly garbled: symbols such as μ, ν, ≤, ∧ and indices are mostly lost; the German prose is usable)

**Tier: T2** — peer-reviewed (Annales de l'Institut Fourier), complete proofs, the source of the "filling scheme" (Auffüllschema) after Chacon–Ornstein. Not T1 here: nothing in this KB yet reproduces or uses it, and the reader could only reconstruct its formulas from garbled OCR.
**Relevance: 3** — Q9, plan row 2: the general-state-space criterion for which target laws ν are reachable from μ by a stopping time (an order on excessive functions), proved for any positive L¹-contraction with **no irreducibility, minorization, transience or recurrence assumption**. Its filling identity is the conservation equation in general state space ([D]). It says **nothing** about the mean stopping time.
**Read:** full text (18 pp.; proofs of Props. 3–4 and Lemma 2 followed only at the level of the prose, since their formulas are illegible in the OCR).

## Summary
Given a positive operator T of norm ≤ 1 on L¹(E, 𝔅, m) (m σ-finite) and two finite measures μ, ν ≪ m, Rost studies the Chacon–Ornstein **filling scheme**. The mass μ is pushed around by T and fills the "holes" laid out by ν. At each step the part of μₙT that meets the remaining holes is used up, the rest moves on: μ₀ = (μ − ν)⁺, ν₀ = (μ − ν)⁻, μₙ₊₁ = (μₙT − νₙ)⁺, νₙ₊₁ = (μₙT − νₙ)⁻. Two questions: is μ used up (‖μₙ‖ → 0), and is ν filled (νₙ ↓ 0)? The answers are potential-theoretic. ν is filled iff ⟨μ, g⟩ ≤ ⟨ν, g⟩ for every excessive g (0 ≤ Sg ≤ g, S = T*) (Satz 2). Equivalently, the Chacon–Ornstein ratio limit D(ν, μ) is ≤ 1 (Satz 3). μ is used up iff ⟨μ, f⟩ ≤ ⟨ν, f⟩ for every bounded subharmonic f (0 ≤ f ≤ Sf) (Satz 1, Cor. 1). Part 3 transfers everything to a substochastic kernel P on a measurable space, where the scheme is realised by a stopping time. ν is the law of X_τ on {τ < ∞} for some stopping time of the chain started at μ iff the excessive-function order holds (Satz 2a). Under the subharmonic condition, τ is a.s. finite and the stopped submartingales are uniformly integrable (Satz 1a and Corollary).

## Key points
- [V] General setting (Einleitung): (E, 𝔅, m) σ-finite, T a positive operator of norm at most 1 on L¹(m), S its adjoint on L^∞, extended to positive functions by monotone convergence. Measures are elements of the cone of finite m-absolutely-continuous measures (Einleitung; §1).
- [P] Definition 1 (filling scheme): μ₀ = (μ − ν)⁺, ν₀ = (μ − ν)⁻, μₙ₊₁ = (μₙT − νₙ)⁺, νₙ₊₁ = (μₙT − νₙ)⁻, n ≥ 0. Reconstructed from garbled OCR; consistent with the prose ("Zu jedem Zeitpunkt n wird der Anteil μₙ₋₁P ∧ νₙ₋₁ … zum Auffüllen verbraucht") (§1, Def. 1).
- [V] Interpretation: the mass μ, pushed around in E by the operator P over time, strives to fill the "holes" distributed according to ν. Translated from "die Masse μ, die im Laufe der Zeit vom Operator P im Raum E herumgeschoben wird, ist bestrebt, die 'Löcher', die nach ν verteilt sind, aufzufüllen" (Einleitung).
- [V] The two problems: (1) whether μ is used up in the filling, lim‖μₙ‖ = 0, and whether ⟨μₙ, f⟩ → 0 for a wide class of (not only bounded) f; (2) whether ν is completely filled, lim νₙ = 0 (Einleitung).
- [V] "The solution of the problem can be given potential-theoretically" (Einleitung).
- [P] Prop. 1: (νₙ) decreases, and so do the norms ‖μₙ‖ for n ≥ 1; (b) ν − νₙ = μ − μ₀ + Σ_{k=0}^{n−1}(μₖT − μₖ₊₁). The OCR shows "/z - ^" for μ − μ₀; the n = 0 case forces it (§1, Prop. 1).
- [V] Prop. 2(b), interpretation: the "fillable part" ν − ν_∞ of ν, taken by itself, is filled completely and exactly as fast as ν (§1).
- [V] Definitions: f is S-excessive if 0 ≤ Sf ≤ f; subharmonic if 0 ≤ f ≤ Sf < ∞; 𝔉 is a cone of subharmonic functions satisfying conditions (F.1)–(F.3) (§1).
- [V] Lemma 1 is an optimal-stopping theorem (Meyer [4], Ch. III). Definition 2 introduces an order μ ≺ ν ("Auseinanderziehen", pulling apart of masses): ν is obtained from μ by killing with weights dᵢ ∈ [0, 1] along the T-orbit. That is, ν is a stopped law of μ ([P] for the formula ν = μ(1 − d₀) + (μd₀)T(1 − d₁) + …) (§2, Def. 2).
- [V] **Satz 1** (with (F)): the following are equivalent: (I) ⟨μ, f⟩ ≤ ⟨ν, f⟩ for all f ∈ 𝔉; (II) ⟨ν′, f⟩ = lim ⟨ν − νₙ + μₙ, f⟩ for all f ∈ 𝔉, where ν′ = ν − ν_∞; (III) lim ⟨μₙ, f⟩ = 0 for all f ∈ 𝔉 with ⟨ν′, f⟩ < ∞. (II)–(III) are the analogue of uniform integrability of a submartingale (§2, Satz 1).
- [V] **Satz 1, Corollary 1**: ⟨μ, f⟩ ≤ ⟨ν, f⟩ for all f ∈ L^∞ with 0 ≤ f ≤ Sf is necessary and sufficient for lim‖μₙ‖ = 0 (μ used up) (§2).
- [V] **Satz 2**: ⟨μ, g⟩ ≤ ⟨ν, g⟩ for all excessive g is necessary and sufficient for ν_∞ = 0 (ν completely filled) (§2, Satz 2).
- [P] **Satz 3**: ν_∞ = 0 iff D(ν, μ) ≤ 1, D(ν, μ) = lim (ν + νT + … + νTⁿ)/(μ + μT + … + μTⁿ), whose existence is the Chacon–Ornstein ergodic theorem. The proof splits E into its dissipative part D and its conservative part C (Hopf decomposition) and uses the σ-algebra of S-invariant subsets of C (§2, Satz 3).
- [V] Method: a direct, constructive decomposition using little more than the monotone (lattice) structure of L¹₊ and 𝔉, without embedding the cones into topological vector spaces (no Hahn–Banach) (§2, after Cor. 2).
- [V] Part 3: a substochastic transition kernel P on a measurable space (E, 𝔅), no reference measure. "All notions and proof ideas transfer completely analogously", from the filling scheme and (F) to Satz 1 and 2 (§3).
- [P] Realisation by a stopping time: on a rich enough probability space, for every sequence of measures with μ₀ ≤ μ and μₙ₊₁ ≤ μₙP there is a stopping time τ with μₙ(A) = Pr_μ(X_n ∈ A; τ > n) (formula garbled) (§3).
- [V] **Satz 2a**: for finite measures μ, ν: (I) ⟨μ, g⟩ ≤ ⟨ν, g⟩ for all P-excessive g ⇔ (II) in a suitable Markov chain with initial law μ there is a stopping time τ (τ = ∞ allowed) such that ν is the distribution of X_τ on {τ < ∞} (§3).
- [V] **Satz 1a, Corollary**: if the class 𝔉 contains the bounded subharmonic functions, condition (I) implies that the stopping time of (II) is a.s. finite (§3). [P] Satz 1a(II): X_τ on {τ < ∞} has a law ν′ ≤ ν, and f(X_{τ∧n}) is a uniformly integrable submartingale for f ∈ 𝔉 with ⟨ν′, f⟩ < ∞.
- [P] Satz 4: under the excessive order, D(X_n) converges a.s. along paths, and ⟨μ, e⟩ = ⟨ν, e⟩ (e = probability of infinite lifetime) iff the limit is 1 a.s. on infinite lifetime. Uses Akcoglu–Sharpe [1] (§3).
- [P] **Absent:** no statement on E τ, on rates, on L² or spectral quantities, and no optimality claim (minimal mean or minimal residual time) for the filling-scheme stopping time (whole paper).
- [D] **Conservation equation.** If μₙ → 0 and X := Σₖ μₖ is a finite measure, letting n → ∞ in Prop. 1(b) gives μ + XT = (ν − ν_∞) + X. This is EGF's flow matching F_init + F_out π = F_term + F_out with F_out = X, the filled part ν − ν_∞ playing F_term. Through the realisation μₙ(A) = Pr_μ(X_n ∈ A; τ > n), X(A) = E #{n < τ : X_n ∈ A} is the exit-frequency (occupation) measure, and **E τ = Σₙ ‖μₙ‖ = X(E)**. The reader's derivation.
- [D] **Reachability is automatic for EGF.** Assume an ergodic family preserving a probability λ, with T = the transfer operator on L¹(λ) and S = the Koopman operator P. If 0 ≤ Pg ≤ g, then g ∧ c is excessive and ∫(g∧c − P(g∧c)) dλ = 0, so g ∧ c is P-invariant, hence constant. So excessive functions are constants, and likewise bounded subharmonic functions. Rost's conditions reduce to μ(E) ≤ ν(E). For any two λ-a.c. probability laws, Satz 2 and Cor. 1 then give that ν is filled, μ is used up, and τ < ∞ a.s.: an **exact** stopping time from F_init to F_term always exists. **Its mean Σₙ‖μₙ‖ can be infinite**, and Rost does not control it. The reader's derivation.

## Verified quotes
> "Man definiert nun, nach einer Idee von Chacon und Omstein (Lemma 1 in [2]), die folgende Doppelfolge von Massen" — §Einleitung, p. 253

> "Die anschauliche Deutung dieses Schemas ist die eines Auffullvorgangs : ... die im Laufe der Zeit vom Operator P im Raum E herumgeschoben wird, ist bestrebt, die "Locher", die nach v verteilt sind, aufzufullen." — §Einleitung, p. 253

> "der Rest wird weitergeschoben und, wenn moglich, zum Fullen der ubriggebliebenen Locher" — §Einleitung, p. 253

> "Die hier gestellte Aufgabe ist es, zu untersuchen, ob 1) p. sich beim Auffullvorgang verbraucht" — §Einleitung, p. 253

> "2) v ganz aufgefullt wird" — §Einleitung, p. 253

> "Set also jetzt (E , 8 , m) ein a-finiter Massraum, T ein positiver Operator der Norm hochstens 1 in L1 == L1 (E , » , m)" — §Einleitung, p. 254

> "Es stellt sich heraus, dass die Losung des Problems «potentialtheoretisch" gegeben werden kann" — §Einleitung, p. 254

> "(Die Existenz des Grenzwerts ist bekanntlich der Inhalt des beruhmten individuellen Ergodensatzes von Chacon-Ornstein [2])." — §Einleitung, p. 254

> "der Kegel L\ der endlichen w-totalstetigen positiven Masse in (E ,»), versehen mit der ubiichen Verbandsstruktur" — §1, p. 255

> "DEFINITION 1. - Wenn ^, v^.L\, so wird als zugehoriges Auffilllschema erne Doppelfolge" — §1, p. 255

> "wenn man v - v^ als den "auffullbaren Teil von v" ansieht, so wird dieser Anteil, fur sich allein genommen, vollstandig und ebenso schnell wie v aufgefullt" — §1, p. 257

> "Es sei ® der Kegel der S-exzessiven Funktionen ; dabei heisst / S-exzessiv (oder kurz exzessiv) wenn 0 < S/</ ;" — §1, p. 257

> "0 < / < S / < o o , / e » , d.h. die /E » sind subharmonisch" — §1, p. 257, condition (F.1)

> "das als Satz vom optimalen Stoppen (vgl. [4], Kap. Ill) bezeichnet werden kann, sowie die nachstehende Definition des, "Auseinanderziehens" von Massen" — §2, p. 259

> "das dazugehorige Auffullschema ; set v' = v - v^. Dann sind gleichbedeutend die Aussagen" — §2, Satz 1, p. 261

> "Aussage (II) und (III) stellen hierin ein Analogon zur gleichmassigen Integrabilitat eines geeigneten Submartingals dar (siehe Teil 3)." — §Einleitung, p. 254

> "als Auffullschema gegeben sind, so ist ... fur alle /GL 00 mit 0<f<Sf notwendig und hinreichend fur lim ||^||=0." — §2, Satz 1, 1. Corollar, p. 262

> "Der Vorteil des hier eingeschlagenen Verfahrens besteht darin, auf einem direkten, konstruktiven Weg die Zerlegung von v zu erreichen, ohne viel mehr als die "monotone Struktur" von L^ und f zu benutzen" — §2, p. 264

> "so ist die Bedingung ... fur alle exzessiven g notwendig und hinreichend fur v^ = 0." — §2, Satz 2, p. 264

> "Es bezeichne D bzw. C den dissipativen bzw. konservativen Teil von E." — §2, proof of Satz 3, p. 266

> "Wir betrachten jetzt einen messbaren Raum (E, ») und darin einen substochastischen Ubergangskern P" — §3, p. 267

> "Samtliche Begriffsbildungen und Beweisideen der Arbeit lassen sich volkommen analog auf diese Situation ubertragen, angefangen vom Auffullschema, den Forderungen (F) bis zu den Satzen 1 und 2." — §3, p. 267

> "Man iiberlegt sich leicht, dass man das System (ft , (®^)) so reich wahlen kann" — §3, p. 267

> "dann ist aquivalent ... fur alle P-exzessiven g ; ... in einer geeigneten Markoff-Kette (X^)^ zur Startverteilung ^ gibt es eine Stoppzeit r < oo, derart dass v Verteilung von X^ in {r < 00} ist." — §3, Satz 2a, p. 268

> "COROLLAR. — Wenn S die beschrankten subharmonischen Funktionen enthalt, dann folgt aus Bedingung (I), dass die in (II) beschriebene Stoppzeit r Pr^ -fast sicher endlich ist," — §3, p. 268

> "Manuscrit re^u Ie 6 juin 1970" — p. 270

## Methods and evidence
- Data / setting: positive L¹-contractions on a σ-finite measure space (§§1–2); substochastic kernels on a measurable space and the associated Markov chains with stopping times (§3). No topology, irreducibility, recurrence or transience is assumed; the conservative/dissipative split appears only inside the proof of Satz 3.
- Baselines: Chacon–Ornstein 1960 [2] (ratio ergodic theorem; the filling idea is their Lemma 1); Meyer 1965/1966 [4], [5] (optimal stopping, equilibrium potentials, "Probabilités et potentiel"); Akcoglu–Sharpe 1968 [1]; Dynkin–Juschkewitsch [3]; Rost 1970 [6] (representing an order of measures by stopping times).
- Evaluation: proofs only; no examples.
- Artifacts: none.

## Limitations and caveats
- **OCR.** Almost every formula is garbled: μ appears as "^", "p.", "/z" or "JLI"; ν as "v" or "^"; ≤ as "<" or "«"; ∧ as "A". The definitions and Prop. 1(b) were reconstructed by the reader from the prose and the n = 0 consistency check, and are graded `[P]`. The theorem statements' prose is verbatim. Translations in Key points are the reader's.
- **Qualitative only.** The paper decides whether a law is reachable by a stopping time and whether the stopped process is uniformly integrable. It never estimates E τ, the speed at which ‖μₙ‖ → 0, or anything L²/spectral. For EGF this is the decisive gap: reachability is free ([D] above), and the whole question is the mean.
- **No optimality claim.** The paper does not claim that the filling-scheme stopping time minimises E τ (or a residual expectation) among stopping times with the same target. A minimality property of Rost's filling scheme is known in the later literature (the reader's recollection, not verified in this KB: Rost, Séminaire de Probabilités X, 1976, "minimal residual expectation"). It must not be cited from this paper.
- The KB record was found by a web query naming "Rost 1971, *The stopping distributions of a Markov process*, Inventiones". That is a **different** 1971 paper by Rost (Invent. Math. 14). This one, its metadata and its text agree with each other (Annales de l'Institut Fourier 21(1)), so there is no citation mismatch, but the Inventiones paper is still unread.
- The abstract (the paper's first paragraph) promises a potential-theoretic answer to both questions, and Satz 1–3 deliver exactly that. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(ix) Q9 trajectory length.**
  - *Filling scheme* `[V]`/`[P]`: the general-state-space prototype of the "filling rule". Reachability of ν from μ by a stopping time ⇔ ⟨μ, g⟩ ≤ ⟨ν, g⟩ for all excessive g, the balayage/potential order (Satz 2, 2a). μ used up ⇔ the same order on bounded subharmonic functions (Satz 1, Cor. 1).
  - *Assumptions:* any positive L¹-contraction, or any substochastic kernel. **No irreducibility, no minorization, no transience or recurrence, no finiteness, no reversibility.** It survives for atomic kernels on a non-atomic space, because the L¹(m) formulation only ever pushes m-absolutely-continuous measures.
  - *EGF* `[D]`: λ-preserving and ergodic implies that excessive and bounded subharmonic functions are constants, so every λ-a.c. F_term is reachable exactly from every λ-a.c. F_init with τ < ∞ a.s. **But E τ = Σₙ‖μₙ‖ is not controlled.** Combining with the conservation identity above ([D]) and the ergodic uniqueness argument of [[beveridge2010exit]] (Relevance (ix)): E τ < ∞ for some stopping time ⇔ Gφ is essentially bounded below (φ = f_init − f_term). The minimal mean is −ess inf Gφ: an L^∞ quantity that the L² gap does not supply.
  - *Recurrence* matters only in reverse. In a transient (dissipative) chain, e.g. translations of ℝ² (EGF's non-compact family (c)), the excessive functions are genuine potentials, and Rost's order becomes a real restriction on ν.
  - Green / Neumann series: only implicitly, through the equilibrium potential e_A (the least excessive majorant of 1_A) and Σₖ⟨μ₀T_Aᵏ, 1_A⟩ in Lemma 3. No norm bounds.
  - Non-reversible mixing: nothing.
- **(x) Q10 sample complexity.** Nothing.
- **(xi) Q11 / Lean.**
  - *Definable from Mathlib:* the filling scheme is definable on finite measures through the Jordan decomposition `MeasureTheory.SignedMeasure.toJordanDecomposition` (`Mathlib/MeasureTheory/VectorMeasure/Decomposition/Jordan.lean:200`) and kernel pushforward (`Measure.bind`).
  - *Provable:* Prop. 1(b) (a telescoping identity) and the [D] limit identity μ + XT = (ν − ν_∞) + X, giving lean-egf a constructive non-negative solution of flow matching whenever Σ‖μₙ‖ < ∞.
  - *[D] fact:* excessive ⇒ constant for an ergodic λ-preserving family. It needs `Ergodic` and λ-invariance, already in lean-egf (`ergodic_of_hasBGSpectralGap`).
  - *Not in Mathlib at the pin* (grep): the Chacon–Ornstein ratio ergodic theorem and the Hopf decomposition of a Markov operator (`MeasureTheory.Conservative` exists only for self-maps, `Mathlib/Dynamics/Ergodic/Conservative.lean`). Satz 2a's stopping-time realisation would need `MeasureTheory.IsStoppingTime` and `ProbabilityTheory.Kernel.traj`. Not worth carrying as a named Prop for EGF: the reachability it gives is trivial there, and EGF's sampler already realises any finite outflow.
  - *V1–V5:* silent. Indirectly V2: exact matching may be impossible with finite mean, which is why V2's ε-truncation is needed.

## Contradictions and tensions
- [[brunswic2026universality]] — apparent tension, resolved by the mean. Its Thm 76 says exact flow matching with **L²** outflows fails for some pair of L² densities. Rost (with the [D] reduction for ergodic λ-preserving families) says an **exact stopping time always exists**. Both hold: Rost's stopping time may have infinite mean, i.e. an exit measure (outflow) of infinite mass or not in L². Rost decides existence; the finiteness of E τ = Σₙ‖μₙ‖ is exactly what Brunswic's L^∞ hypothesis (Thm 21) buys.
- [[levin2008markov]], [[korolev2026stop]] — finite-state (Lemma 10.5, Thm 24.14) and continuous-state (Thm 3.6) statements of the conservation equation and of the sup-type minimal mean. Rost supplies the existence side these take for granted.
- [[beveridge2010exit]] — agreement. Prop. 1(b) summed is Pitman's conservation equation (their (1.4)) in general state space, with exit measure Σₙ μₙ [D]. In a finite irreducible chain Rost's excessive order is vacuous (all targets reachable), which is why the finite theory never states it.
- [[choi2018hitting]] — Choi names the Skorokhod embedding problem as the continuous-time relative and cites Obłój's survey. Rost's paper is the discrete general-state version of that existence question. Choi does not cite Rost.
- [[kontoyiannis2011geometric]], [[roberts1997geometric]], [[rudolf2018perturbation]] — complementary. Those frameworks need ψ-irreducibility, V-uniformity, a Doeblin/Wasserstein contraction, or point-mass starts, all vacuous for EGF's atomic kernels (recorded in their notes). Rost's L¹(m) formulation needs none of them and applies to EGF as is. It delivers existence only, not rates.
- [[lovasz1995exact]] — related only through the filling idea: Lovász–Winkler's rules are constructed on finite chains, and that paper does not cite Rost or Chacon–Ornstein.

## Open questions
- Does Rost's filling-scheme stopping time minimise E τ among all stopping times from μ to ν in general state space? If so, min E τ = Σₙ‖μₙ‖ would be computable by iterating the scheme, giving an algorithmic handle on the L^∞ quantity −ess inf Gφ. Not stated here.
- For an EGF family with an L² gap and bounded densities f_init, f_term: is Gφ always essentially bounded below, or can it be unbounded? Deterministic moves give no L² → L^∞ smoothing, so neither direction is obvious.
  - [D] A heuristic for unboundedness (the reader's, unproved). Suppose the family has a finite invariant orbit O, e.g. the fixed point 0 of a linear SL₂(ℤ) family, or rational points when the translations are rational. Then for continuous φ, Lⁿφ(x) tends on O to the orbit average of φ, which is generally ≠ 0 = ∫φ dλ. Near O, a hyperbolic walk needs about log(1/d(y, O)) steps to escape, which suggests |Gφ(y)| of order log(1/d(y, O)). That is unbounded, yet in every L^p. If so, exact flow matching between smooth densities would have **infinite minimal mean length** while the L² gap holds, and only ε-approximate matching (V2) would be available. To check against the round's families (what "every translation" means for the minimal moves).

## Leads for next round
- term: Auffüllschema / filling scheme; Chacon–Ornstein filling lemma; excessive / subharmonic functions; balayage order of measures; Skorokhod embedding for Markov chains; stopping distributions; equilibrium potential (Gleichgewichtspotential); minimal residual expectation; Hopf decomposition (conservative/dissipative parts).
- cited: [2] Chacon & Ornstein 1960, "A general ergodic theorem", Illinois J. Math. 4, 153–160 (the filling lemma, Lemma 1); [6] Rost 1970, "Darstellung einer Ordnung von Massen durch Stoppzeiten", Z. Wahrscheinlichkeitstheorie verw. Geb. 15, 19–28; [1] Akcoglu & Sharpe 1968, "Ergodic theory and boundaries", Trans. AMS 132, 447–460; [4] Meyer 1965, "Théorie ergodique et potentiels", Ann. Inst. Fourier 15, 89–102; [5] Meyer 1966, *Probabilités et potentiel*.
- not cited here but needed: Rost 1971, "The stopping distributions of a Markov process", Invent. Math. 14, 1–16 (the target of the original query; already in the KB as candidate `rost1971stopping`, deferred to round 6); Baxter & Chacon 1974 (potentials of stopped distributions); Rost 1976, Sém. Prob. X (minimality of the filling-scheme stopping time); Pitman 1977, Adv. Appl. Probab. 9 (occupation measures, cited as [14] in [[beveridge2010exit]]); Obłój 2004, Probab. Surveys 1 (Skorokhod embedding survey, cited in [[choi2018hitting]]).
- author: H. Rost; R. V. Chacon; D. S. Ornstein; P.-A. Meyer; J. R. Baxter.
