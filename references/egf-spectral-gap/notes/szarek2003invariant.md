# szarek2003invariant — Invariant measures for nonexpansive Markov operators on Polish spaces

Tomasz Szarek
Dissertationes Mathematicae 415 (2003) · doi:10.4064/dm415-0-1 · `pdf/szarek2003invariant.pdf` — the extracted text begins at "PART I / 1. Introduction". It has no title page and no abstract; the abstract was read from the KB metadata.

**Tier: T2** — a peer-reviewed memoir (Dissertationes Math.) with complete proofs. §9 says much of it reorganises the author's earlier papers ([58, 59, 62]). Its IFS theorems extend Lasota's and Barnsley–Demko–Elton–Geronimo's results, which are standard. None of it is reproduced inside this KB yet. There are minor cross-reference typos (e.g. the proof of Cor. 2.4.1).
**Relevance: 2** — Q5: an invariant distribution always exists for Feller operators on a compact space (Thm 5.1), but nothing is said on absolute continuity. Q7: it states the Dini / Hölder / Lipschitz conditions on place-dependent weights exactly, and every uniqueness theorem it proves for place-dependent IFS needs **contraction on average**, which λ-preserving maps never satisfy (reader's lemma below). It does not cover isometries with non-constant weights.
**Read:** Chapters 1–6 in full (definitions, nonexpansiveness, tightness, Theorems 5.1–5.5, IFS §§6.1–6.3, and the statements of §6.4). Chapter 7 read for its hypotheses (§§7.1–7.2). Chapter 8 and the capacity proofs skimmed.

## Summary
The memoir studies Markov operators P acting on Borel measures on a Polish space, with dual U on bounded functions. The organising hypothesis is **nonexpansiveness** in the Fortet–Mourier (bounded-Lipschitz) norm, ‖Pµ₁ − Pµ₂‖_FM ≤ ‖µ₁ − µ₂‖_FM. Equivalent-metric versions ("essentially nonexpansive") are allowed. Combined with concentration properties (locally concentrating, concentrating, semi-concentrating), it gives tightness of orbits (Ch. 4), hence existence of an invariant distribution, and under concentration, uniqueness and asymptotic stability, i.e. weak convergence of Pⁿµ for every µ (Ch. 5). Part II applies this to iterated function systems with **place-dependent probabilities** p_i(x) (Ch. 6), to stochastically perturbed dynamical systems (Ch. 7) and to Poisson-driven SDEs (Ch. 8), and estimates the Ledrappier capacity of the invariant measures. For IFS, nonexpansiveness is obtained by building a new metric φ∘ρ from a functional inequality ω(t) + φ(r(t)) ≤ φ(t). Here ω is a modulus of continuity of the weights and r is an average-contraction function with r(t) < t. This is solvable under Dini, Hölder or Lipschitz conditions on ω. The flagship IFS result (Thm 6.3.3) extends Barnsley–Demko–Elton–Geronimo to Polish spaces.

## Key points
- [V] The Fortet–Mourier norm is the supremum over f with |f| ≤ 1 and Lip(f) ≤ 1, and FM convergence of distributions is weak convergence. P is nonexpansive if ‖Pµ₁ − Pµ₂‖_FM ≤ ‖µ₁ − µ₂‖_FM. It is asymptotically stable if there is a stationary µ* with ‖Pⁿµ − µ*‖_FM → 0 for every µ (§2.1, §2.3).
- [V] Theorem 3.1: if P is weakly continuous, it is Feller. If moreover U maps the FM unit ball F into itself, P is nonexpansive (§3).
- [V] Theorem 5.1: a weakly continuous, tight Markov operator admits an invariant distribution. The proof is Krylov–Bogolyubov: Cesàro averages plus Prokhorov (§5). [P] On a compact X every family of distributions is tight. An IFS with continuous p_i and S_i is Feller (§6.1). So **every** such system on a compact space has an invariant distribution: existence is free, absolute continuity is not addressed.
- [V] Theorem 5.2: nonexpansive + locally concentrating + bounded-set recurrence (4.3) ⇒ a **unique** invariant distribution. Theorem 5.3: nonexpansive + concentrating ⇒ unique and asymptotically stable. Theorem 5.4: a two-measure concentration condition ⇒ ‖Pⁿµ₁ − Pⁿµ₂‖_FM → 0. Theorem 5.5 (called the main result in §1): nonexpansive + semi-concentrating ⇒ an invariant distribution exists and the ω-limit set is tight. Remark 5.1: "essentially nonexpansive" suffices throughout (§5).
- [V] The author says nonexpansiveness is essential to the existence proofs. It can be dropped under ergodic conditions on compact sets (ref. [57], Stettner) (§1).
- [V] Section 6.1 setting: continuous S_i : X → X and **continuous** p_i(x) ≥ 0 with Σ p_i = 1. The dual is Uf(x) = Σ_i p_i(x) f(S_i(x)), exactly EGF's P_α (§6.1).
- [V] Lemma 6.2.1: **constant** p_i with Σ p_i ρ(S_i x, S_i y) ≤ ρ(x, y) ⇒ nonexpansive (§6.2). [P] Isometries with constant weights satisfy this with equality. So the constant-weight EGF operators on S² (rotations, geodesic metric) and the translation families on 𝕋^d are FM-nonexpansive, and Thm 5.3 reduces their uniqueness and stability to "concentrating". The memoir does not draw this conclusion.
- [V] "The nonexpansiveness of iterated function systems is especially difficult to obtain." (§6.2).
- [V] Lemma 6.2.2 (place-dependent weights). Assume Σ_i |p_i(x) − p_i(y)| ≤ ω(ρ(x, y)) (6.2.9) and Σ_i p_i(x)ρ(S_i x, S_i y) ≤ r(ρ(x, y)) (6.2.10). If (ω, r) satisfies one of the following, the IFS is essentially nonexpansive. Case I: ω Dini and r(t) = ct with c < 1. Case II: ω Hölder and r(t) < t, tangent to the diagonal allowed. Case III: ω Lipschitz and 0 < r(t) < t with Schwartzman's integral condition. The proof solves ω(t) + φ(r(t)) ≤ φ(t) for a concave φ and uses the metric φ∘ρ (§6.2).
- [P] **For isometries r(t) = t**, and then (6.2.2) reads ω(t) + φ(t) ≤ φ(t), which forces ω ≡ 0, i.e. constant weights. So Lemma 6.2.2 never covers isometric moves with non-constant weights. This is the reader's reading of (6.2.2); the memoir never mentions isometries.
- [V] Theorem 6.3.1 (Lasota): constant p_i, Lipschitz S_i, Σ p_i L_i < 1 ⇒ a unique invariant distribution, asymptotically stable (§6.3).
- [V] Theorem 6.3.2: (6.2.9)–(6.2.10) with (ω, r) as in Cases I–III, plus the overlap condition Σ p_i(x)p_i(y) > 0 over the i with ρ(S_i x, S_i y) ≤ r(ρ(x, y)) ⇒ asymptotically stable (§6.3).
- [V] Theorem 6.3.3 (extends Barnsley et al. [3] to Polish spaces): Σ|p_i(x) − p_i(y)| ≤ ω(ρ), the **geometric-mean contraction** Π_i ρ(S_i x, S_i y)^{p_i(x)} ≤ r(ρ(x, y)), Dini (which forces r(t) = ct with c < 1), Lipschitz S_i, and p_i ≥ δ > 0 ⇒ asymptotically stable (§6.3).
- [V] The drift step needs strict contraction ("Obviously r(1) < 1", proof of Lemma 6.3.1). Chapter 7 likewise assumes the average contractivity condition (7.1.4–7.1.5) (§6.3, §7.1).
- [P] Section 6.4 estimates capacity, CapL(µ*) ≤ log p / log c, for the unique invariant measure of a contracting place-dependent IFS. Thm 6.4.4 gives the similarity case. These invariant measures are fractal-type, the opposite of the λ̂ ~ λ EGF needs (§6.4).
- [V] §9: Theorems 4.1–4.4 reformulate refs. [59, 62], and Section 6.2 comes from refs. [58, 62] (§9).

## Verified quotes
> "It is worth pointing out that this assumption is essential to our proofs of the existence of an invariant measure. Nonexpansiveness may be omitted if we assume that Markov processes satisfy some ergodic conditions on compact sets (see for instance [57])." — §1

> "The first results concerning the existence of invariant measures were proved for compact spaces (see [29])." — §1

> "This scheme works smoothly only when the phase space X is compact." — §1

> "The main result, Theorem 5.5, ensures the existence of an invariant measure for a nonexpansive operator satisfying the semi-concentrating condition." — §1

> "where F ⊂ C(X) consists of all functions such that |f (x)| ≤ 1 and |f (x) − f (y)| ≤ %(x, y) for arbitrary x, y ∈ X." — §2.1

> "is equivalent to the weak convergence of (µn )n≥1 to µ ." — §2.1

> "A Markov operator P is called nonexpansive if ... kP µ1 − P µ2 kFM ≤ kµ1 − µ2 kFM" — §2.3

> "P is called asymptotically stable if there exists a stationary distribution µ ? such that" — §2.3

> "An operator P is called concentrating if for every ε > 0 there exist C ∈ Bb (X) with diam C ≤ ε and α > 0 such that" — §2.3

> "An operator P is called semi-concentrating if for every ε > 0 there exist C ∈ C ε and α > 0 such that" — §2.3

> "Proof. Fix ε > 0. In Lemma 2.4.1 we have proved that there exists B ∈ Bb (X) such that" — §2.4, proof of Cor. 2.4.1

> "Moreover , if the operator U : B(X) → B(X) given by (2.2.2) satisfies U (F) ⊂ F, then P is nonexpansive." — §3, Thm 3.1

> "Theorem 5.1. Let P be a Markov operator. Assume that P is continuous in the weak topology. If P is tight, then P admits an invariant distribution." — §5

> "Theorem 5.2. Let P be a nonexpansive and locally concentrating Markov operator. Assume that for every µ ∈ M1 and every ε > 0 there is A ∈ Bb (X) such that (4.3) holds. Then P admits a unique invariant distribution." — §5

> "Theorem 5.3. Let P be a nonexpansive and concentrating Markov operator. Then P admits a unique invariant distribution. Moreover , P is asymptotically stable." — §5

> "Theorem 5.4. Let P be a nonexpansive Markov operator. Assume that for every ε > 0 there is a number α > 0 having the following property: for every µ 1 , µ2 ∈ M1 there exists A ∈ Bb (X) with diam A ≤ ε and n0 ∈ N such that" — §5

> "Theorem 5.5. Let P : Mfin → Mfin be a nonexpansive and semi-concentrating Markov operator. Then (i) P admits an invariant distribution," — §5

> "Remark 5.1. Theorems 5.2, 5.3, 5.4 and 5.5 still hold if it is only assumed that P is essentially nonexpansive." — §5

> "This class of processes under the name “systems with a complete connection” was already introduced by Mihoc and Onicescu in 1935 [45]." — §1

> "We assume that pi , i = 1, . . . , N , are continuous functions." — §6.1

> "We take this formula as the precise formal definition of our process." — §6.1

> "Since U f ∈ C(X) for f ∈ C(X), the operator P is a Feller operator." — §6.1

> "Let pi : X → R+ , i = 1, . . . , N , be constants. If Si : X → X, i = 1, . . . , N , satisfy" — §6.2, Lemma 6.2.1

> "then the iterated function system (S, p)N is nonexpansive." — §6.2, Lemma 6.2.1

> "The nonexpansiveness of iterated function systems is especially difficult to obtain." — §6.2

> "ω(t) + ϕ(r(t)) ≤ ϕ(t), where r, ω ∈ Φ0 are given functions." — §6.2, (6.2.2)

> "Case I: Dini condition. Assume that ω satisfies the Dini condition, i.e.," — §6.2

> "If r(t) = ct, 0 ≤ c < 1, then the function" — §6.2, Case I

> "But this stronger assumption allows us to replace r(t) = ct where c < 1 by some functions tangent to the diagonal at t = 0. Assume namely that r ∈ Φ0 , r(t) < t and" — §6.2, Case II

> "Namely, Schwartzman [54] has shown that any continuous function r : R+ → R satisfying" — §6.2, Case III

> "0 < r(t) < t for t > 0," — §6.2, Case III (6.2.8)

> "|pi (x) − pi (y)| ≤ ω(%(x, y))" — §6.2, (6.2.9)

> "pi (x)%(Si (x), Si (y)) ≤ r(%(x, y))" — §6.2, (6.2.10)

> "If the pair (ω, r) satisfies the conditions formulated in one of cases I–III, then the system (S, p)N is essentially nonexpansive." — §6.2, Lemma 6.2.2

> "The following theorem was proved by A. Lasota (see [33]). In his proof he used the double contraction principle." — §6.3

> "pi Li < 1," — §6.3, (6.3.1)

> "then the corresponding Markov operator P given by (6.1.2) admits a unique invariant distribution. Moreover , P is asymptotically stable." — §6.3, Thm 6.3.1

> "Obviously r(1) < 1." — §6.3, proof of Lemma 6.3.1

> "Let an iterated function system (S, p)N satisfy conditions (6.2.9) and (6.2.10). If the pair (ω, r) satisfies the conditions formulated in one of cases I–III and" — §6.3, Thm 6.3.2

> "where the summation is taken over all i ∈ {1, . . . , N } such that %(Si (x), Si (y)) ≤ r(%(x, y)), then the system (S, p)N is asymptotically stable." — §6.3, Thm 6.3.2

> "We finish this section with the observation that our last theorem extends the well known result due to Barnsley et al. (see [3]) to Polish spaces." — §6.3

> "[%(Si (x), Si (y))]pi (x) ≤ r(%(x, y))" — §6.3, (6.3.18)

> "Assume that the pair (ω, r) satisfies the Dini condition. Moreover , assume that S i , i = 1, . . . , N , are Lipschitzean and pi (x) ≥ δ, x ∈ X, i = 1, . . . , N , for some δ > 0. Then the system (S, p)N is asymptotically stable." — §6.3, Thm 6.3.3

> "Further, since the pair (ω, r) satisfies the Dini condition, r(t) = ct with c < 1." — §6.3, proof of Thm 6.3.3

> "In the case when Si : X → X are similarities and pi : X → R+ , i = 1, . . . , N , are constants, Theorems 6.4.1 and 6.4.3 may be summarized in the following way" — §6.4

> "(iv) The average contractivity condition, i.e.," — §7.1

> "Theorems 4.1–4.4 are a reformulation of results proved in [59, 62]." — §9

> "Results presented in Section 6.2 have been proved in [58, 62]." — §9

## Methods and evidence
- Data / setting: Markov operators on measures on Polish spaces; IFS with continuous place-dependent probabilities; stochastically perturbed systems with a density p(x, t); Poisson-driven SDEs in Banach spaces.
- Baselines: Lasota–Yorke 1994 (lower-bound technique, concentrating operators, locally compact case, ref. [39]); Lasota's double-contraction theorem (ref. [33]); Barnsley–Demko–Elton–Geronimo 1988 (ref. [3]); Komorowski 1992 (ref. [31]).
- Evaluation: proofs only. Nothing is quantitative: asymptotic stability comes without a rate.
- Artifacts: none.

## Limitations and caveats
- **No isometric place-dependent case.** Every uniqueness or stability theorem for IFS with non-constant weights (Lemma 6.2.2, Thms 6.3.2, 6.3.3, 6.4.x) assumes strict average contraction, r(t) < t or c < 1. Isometries give r(t) = t, so they are excluded. With constant weights, isometric IFS are nonexpansive (Lemma 6.2.1), but concentration must then be proved separately, and the memoir does not.
- Only weak (FM) convergence and existence/uniqueness are treated. There are no densities, no absolute continuity, no L², no rates. The invariant measures in the examples are fractal (§6.4).
- Partly a compilation: §9 attributes Theorems 4.1–4.4 and §6.2 to the author's earlier papers. The metadata abstract's "new sufficient conditions" is fair for the memoir as a whole, since Thms 3.1–3.2 and Ch. 7 are new per §9. `claims_exceed_evidence = false`.
- Cross-reference typo: the proof of Cor. 2.4.1 cites "Lemma 2.4.1" for what Lemma 2.4.2 proves (quoted).
- The "e-property" / equicontinuity approach that later work by the same school uses for non-contracting systems does **not** appear in this memoir (searched: no occurrence of "equicontinu" or "e-property").

## Relevance to the questions
- **(v) Q5 invariant measures.**
  - *Existence*: yes, for continuous α_i and Φ_i on a compact X, by Thm 5.1. Tightness is trivial there and P_α is Feller (§6.1). This gives **some** invariant probability, possibly singular.
  - *Absolute continuity / density bounds*: nothing.
  - *Uniqueness*: only under nonexpansiveness plus concentration, and for place-dependent IFS only under strict average contraction (r(t) < t), never met by EGF (reader's lemma below).
  - *Hypotheses used*: continuity (Dini / Hölder / Lipschitz modulus ω) and positivity or overlap of the weights, contraction on average of the maps. No arithmetic or reversibility condition.
  - *Counterexamples*: none in the memoir. The KB has them for isometric moves under exactly this memoir's weight conditions: [[czudek2025simple]] Thm 1(2), with analytic positive symmetric weights on translations of 𝕋^d, d ≥ 2, has ≥ 2 ergodic stationary measures; [[conze2000marches]] §4 (Brémont) has atomic invariant measures for continuous weights on circle rotations.
- **(vi) Q6 gaps.** Nothing: no L², spectral or rate statement.
- **(vii) Q7 ergodicity / mixing without a gap.**
  - *Weight conditions*: (6.2.9) with ω Dini (Case I), Hölder (II) or Lipschitz (III); positivity p_i ≥ δ (Thm 6.3.3) or overlap Σ p_i(x)p_i(y) > 0 (Thm 6.3.2). A smooth softmax head on a compact X is Lipschitz, hence Hölder and Dini, and is bounded below, so it **meets every weight condition**. What fails is the **contraction** side.
  - **Reader's lemma (no λ-preserving family contracts on average).** Let (X, d) be compact, λ a Borel probability that is not a Dirac mass, every Φ_i λ-preserving, and α_i ≥ 0 measurable with Σα_i = 1. Then no continuous r with r(t) < t for t > 0 satisfies (6.2.10): Σ_i α_i(x)d(Φ_i x, Φ_i y) ≤ r(d(x, y)) for all x, y. *Proof.* Put D(x) = ∫d(x, y)dλ(y). By invariance, UD(x) = Σ_i α_i(x)∫d(Φ_i x, Φ_i y)dλ(y) ≤ ∫r(d(x, y))dλ(y). Hence D − UD ≥ ∫(d − r∘d)dλ(·), which is continuous and > 0, so ≥ m > 0 on X. By positivity and U1 = 1, Uⁿ D ≤ D − nm. This contradicts Uⁿ D ≥ 0. ∎
  - *Same lemma, geometric form.* If λ and d are invariant under a transitive group (S² with geodesic metric; 𝕋^d with flat metric, which includes SL_d(ℤ) moves since only λ and d need the symmetry), then E(x) = ∫log d(x, y)dλ(y) is a finite constant e. Then (6.3.18) with r(t) = ct gives e ≤ log c + e, so c ≥ 1, and Thm 6.3.3 is excluded too.
  - *Conclusion*: the whole contraction-on-average branch of this literature (Barnsley et al., Lasota, Szarek Ch. 6–7) is unavailable for EGF, with constant **or** place-dependent weights. With constant weights, the nonexpansive-plus-concentration route (Lemma 6.2.1 + Thm 5.3) remains.
- **(viii) Q8 / Lean.**
  - *Definitions*: P_α on measures as `Measure.bind` with the kernel x ↦ Σ_i α_i(x)δ_{Φ_i x} (`ProbabilityTheory.Kernel`, `Kernel.Invariant`). Its dual Uf = Σ_i α_i·f∘Φ_i.
  - *Provable from Mathlib*: the reader's no-contraction lemma above. It needs `MeasurePreserving.integral_comp`, monotonicity and linearity of the finite-sum operator, continuity of a parametric integral, and `IsCompact.exists_isMinOn`; it is elementary. It is worth having as a **negative** lemma that records why the IFS literature does not apply.
  - *Named cited Prop (Thm 5.1, compact case)*: X a compact metric space, P a Feller Markov operator ⇒ ∃ an invariant probability. In Mathlib this needs weak compactness of probability measures on a compact metric space; the KB's `rounds/mathlib-inventory.md` does not record it, so check before relying on it.
  - *F-status*: F1–F5 silent. **F6 consistent** [P]: the weight lower bound p_i ≥ δ enters only alongside contraction and yields stability, never density bounds.

## Contradictions and tensions
- [[bahsoun2005position]] — the mirror image. Bahsoun–Góra need **expansion** on average (Σ p_k/|τ_k′| < 1) for an a.c.i.m. This memoir needs **contraction** on average for uniqueness. EGF's λ-preserving moves sit exactly between, and neither applies.
- [[rudolf2018perturbation]] — agreement. Both rest on a Lipschitz/Wasserstein contraction coefficient: τ(P) < 1 there, r(t) < t here. Both are unavailable for EGF: the reader's lemma here, the test-function argument in that note.
- [[conze2013ergodicity]] — its §5 Question 3 (state-dependent weights) is not answered here for isometries.
- [[kontoyiannis2011geometric]], [[roberts1997geometric]], [[wang2013criteria]] — no overlap. This memoir works with weak convergence of measures, they with TV/V-norm/L² geometric ergodicity, and none of them reaches atomic isometric kernels.
- [[barnsley1988invariant]] — consensus. Thm 6.3.3 here is its Cor. 2.2 (log-average contraction, Dini weights, p_i ≥ δ) moved to Polish spaces. Both note that the softmax-type weight conditions are met and the contraction condition is not.
- [[diaconis1999iterated]] (ref. [10] here, "to be published") — consensus on the boundary. DF's Examples 6.1–6.2 show that Lipschitz constant 1 breaks the contraction method, the same exclusion as r(t) = t here. Their lazy rotation on ℤ/N has a unique law for finite-state reasons, outside both theories.
- [[abrams2025iterated]] — consistent. Lipschitz number one is handled there by **folding** (non-injective maps), which the reader's lemma here does not forbid. For bijective λ-preserving maps both notes conclude that the method cannot transfer.
- [[gelfert2017random]] — complementary. On the circle it builds a metric in which an IFS of homeomorphisms is non-expansive on average, from the inverse system's invariant measure, and gets uniqueness for minimal systems, including isometric ones. Its cited Szarek–Zdunik proof uses equicontinuity, the non-contracting route this memoir lacks. Weights are constant there.
- [[czudek2025simple]], [[conze2000marches]] — **the gap is real, not a technicality.** For translations of 𝕋^d with analytic, positive, symmetric weights there can be two ergodic stationary measures (czudek Thm 1(2)). For circle rotations with merely continuous weights there are atomic invariant measures (Brémont, via conze2000marches §4). These are exactly the weight conditions (Lipschitz/Dini, positivity) under which this memoir proves uniqueness for contracting maps. With isometric moves they do not suffice. Existence (Thm 5.1 here; Markov–Kakutani there) agrees.

## Open questions
- Is P_α nonexpansive in the FM norm of **some** metric equivalent to the geodesic one, when α is non-constant and the Φ_i are isometries? Lemma 6.2.2 cannot give it, because ω > 0 and r(t) = t. No impossibility proof is known to the reader either.
- For constant weights, Lemma 6.2.1 + Thm 5.3 reduce weak asymptotic stability of EGF's S² families to "concentrating". Is that easier to certify than an L² gap? It would give qualitative equidistribution of Pⁿδ_x, never a rate.

## Leads for next round
- term: "e-property", "e-chain", equicontinuous Markov operators. Not in this memoir; reader's background: Szarek, "Feller processes on nonlocally compact spaces" (Ann. Probab. 2006), and Komorowski–Peszat–Szarek, "On ergodicity of some Markov processes" (Ann. Probab. 2010). Unverified here. This is the non-contracting route of the same school, and the e-property is automatic for constant-weight isometries. KB-sourced instance: Szarek–Zdunik, "Stability of iterated function systems on the circle", Bull. LMS 48 (2016) 365–378, cited as [21] in [[gelfert2017random]]. It proves uniqueness via equicontinuity, with constant weights.
- term: "asymptotic stability" Markov operator; "lower bound technique"; "concentrating Markov operator"; Fortet–Mourier / bounded-Lipschitz norm; "systems with complete connections" (Iosifescu–Theodorescu, ref. [27]; Mihoc–Onicescu, ref. [45]).
- cited: ref. [39] Lasota–Yorke, "Lower bound technique for Markov operators and iterated function systems", Random Comput. Dynam. 2 (1994). Ref. [57] Stettner 1994, ergodic conditions on compact sets, which can replace nonexpansiveness. Ref. [55] Sine 1974, weakly almost periodic Markov operators, relevant for equicontinuous (isometric) systems. Ref. [49] Norman 1968, distance-diminishing learning models, which are place-dependent. Ref. [3] Barnsley–Demko–Elton–Geronimo 1988. Ref. [11] Dubins–Freedman 1966. Refs. [58], [62] Szarek 2000/2003 (the originals of §6.2).
- author: T. Szarek; A. Lasota; K. Horbacz; J. Myjak; T. Komorowski; Ö. Stenflo.
