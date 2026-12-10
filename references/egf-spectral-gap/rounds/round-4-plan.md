# Round 4 plan — state-dependent weights αᵢ(x) (DEC-305 (1), T-egf-alpha-litreview)

Round 4 extends the KB to a new question set. Rounds 1–3 were near saturation for Q1–Q4
(`round-3-summary.md`), and every gap theorem they read is for **constant** weights, i.e. a random
walk of a group. This round reads the literatures that treat the operator

  P_α f(x) = Σᵢ αᵢ(x) f(Φᵢ x),  Φᵢ invertible and λ-preserving (affine maps of 𝕋^d, rotations of S²),
  αᵢ > 0 measurable, Σᵢ αᵢ = 1 (a softmax head),

and its dual transfer operator L_α h(y) = Σᵢ (αᵢ h)(Φᵢ⁻¹ y) on densities.

Derived from:
- `SYNTHESIS.md`, "What the literature does not settle", item 5;
- conze2013ergodicity §5 Question 3 `[V]`: "One can extends this framework by choosing the maps a ∈ A
  according to a weight µ(x, a) depending on x ∈ X and consider the corresponding Markovian model.";
- round-2 plan row 13, which found nothing under "place-dependent probabilities" + "spectral gap";
- the four questions and the validation facts F1–F6 of T-egf-alpha-litreview / T-egf-alpha-lean-plan
  (`papers/egf/programme/roadmap.toml`).

## Questions (added to the KB's Q1–Q4)

- **Q5 — invariant measures.** Existence, uniqueness and absolute continuity of an invariant probability
  λ̂ for P_α when the Φᵢ preserve λ and are not contractions; bounds on dλ̂/dλ. (λ is invariant iff
  Σᵢ αᵢ∘Φᵢ⁻¹ = 1 a.e.; Theorem B.1 of v2 needs a finite invariant λ̂ equivalent to λ.)
- **Q6 — gaps relative to λ̂.** One-sided, norm and spectral-radius gaps of P_α on L²₀(λ̂); comparison
  with the constant-weight operator P_w when αᵢ ≥ c·wᵢ (Dirichlet-form comparison for non-reversible
  chains; additive and multiplicative reversibilizations); perturbation of a gap for α near constant.
- **Q7 — ergodicity and convergence without a gap.** Which positivity, continuity (Dini) or
  bounded-variation conditions on α give uniqueness, ergodicity or mixing in the place-dependent setting,
  and which of them a softmax head on a compact space meets.
- **Q8 — formal proof.** Anything in Lean or another prover on Markov operators with place-dependent
  weights, invariant measures of kernels, or Dirichlet-form comparison.

## Key observation guiding the search (a `[D]` to be sourced or refuted)

P_α is the **environment-viewed-from-the-particle** chain of a random walk on Γ = ⟨Φᵢ⟩ whose jump law at
the environment x is (αᵢ(x))ᵢ. For Γ = ℤ (Φ₁ = T, Φ₂ = T⁻¹) this is the classical random walk in a
random (here: dynamically defined) environment. That literature (Kozlov; Sinai; Conze–Guivarc'h;
Kaloshin–Sinai; Dolgopyat–Goldsheid; Zeitouni's notes) studies exactly Q5: when the environment chain has
an invariant measure absolutely continuous with respect to λ. The reversible subclass is the random
conductance model, whose invariant measure is explicit.

## Rows

Budget: about 15 papers read, tagged `r4#n`; screening as strict as round 2 (a paper is included only if
it answers a row).

| # | derived from (key point / gap / lead, with key) | strategy | query or seeds | what would change our view |
|---|---|---|---|---|
| 1 | SYNTHESIS gap 5; conze2013ergodicity Q3; the key observation above | terminology expansion | "environment viewed from the particle" invariant measure absolutely continuous; "random walk in random environment" dynamical system / quasi-periodic; Kozlov; Sinai "simple random walks on tori"; Kaloshin–Sinai (Anosov); Dolgopyat–Goldsheid (strip, ergodic environments); Brémont; Zeitouni's notes | a theorem giving existence (or non-existence) of λ̂ ≪ λ for isometric moves with state-dependent weights, with conditions and density bounds (smoothness via a cohomological equation; singularity when a drift condition fails) |
| 2 | Q5, reversible subclass; F5's density bounds | terminology expansion | "random conductance model" survey; "environment seen from the particle" reversible; Kipnis–Varadhan | an explicit λ̂ = (π/∫π)λ when α has detailed-balance form αᵢ = cᵢ/π, so m, M of F5 are read off the conductances |
| 3 | conze2013ergodicity Q3 is the people's own follow-up | people | Conze–Guivarc'h "marches en milieu aléatoire" "mesures quasi-invariantes"; Guivarc'h; Conze | their treatment of exactly the place-dependent model (quasi-invariant measures for a dynamical system) |
| 4 | Q5/Q7: the IFS literature named in the target | named-work + terminology | Barnsley–Demko–Elton–Geronimo 1988 (place-dependent probabilities); Elton 1987; Kaijser; Stenflo (uniqueness, surveys); Diaconis–Freedman "Iterated random functions" | uniqueness/ergodicity theorems and their hypotheses (contraction on average, Dini continuity, positivity), and what survives without contraction; counterexamples to uniqueness |
| 5 | Q5: transfer operators with position-dependent weights | terminology expansion | "random maps with position dependent probabilities" (Góra–Boyarsky; Bahsoun); "absolutely continuous invariant measure" random map position-dependent | an a.c.i.m. theorem whose expansion hypothesis Σ pᵢ/|τᵢ′| < 1 is or is not met by isometries (|τ′| = 1, the borderline) |
| 6 | Q5/Q7: Markov operators on measures, non-expansive maps | named-work + terminology | Lasota–Mackey; Szarek "nonexpansive Markov operators"; Lasota–Yorke "lower bound technique"; "e-chain"; asymptotic stability Markov operators | existence/uniqueness of invariant measures for non-expansive (isometric) place-dependent systems |
| 7 | Q7: isometric case on S¹ and compact spaces | terminology + adversarial | random homeomorphisms / rotations of the circle with place-dependent probabilities (Gelfert–Stenflo; Szarek–Zdunik; Malicet); g-measures (Keane; Walters; Johansson–Öberg; Berger–Hoffman–Sidoravicius) for regularity conditions | uniqueness for isometries with continuous / Dini / BV weights, or non-uniqueness examples with continuous positive weights |
| 8 | Q6: F4 and F5 (Dirichlet forms, constants c·m/M) | named-work | Diaconis–Saloff-Coste 1993 comparison (reversible chains; random walks on groups); Dyer–Goldberg–Jerrum–Martin "Markov chain comparison"; fill1991eigenvalue (in KB, deferred); choi2017metropolis (in KB, deferred); Montenegro–Tetali | a published comparison inequality gap(P) ≥ (a/A)·gap(P′) with different stationary laws, its validity for non-reversible chains (real part of the Dirichlet form; P*P), and the exact constants |
| 9 | Q6: perturbation when α is near constant | terminology | perturbation spectral gap Markov operator; Mitrophanov sensitivity; Rudolf–Schweizer Wasserstein perturbation; Keller–Liverani stability; Kartashov | an L² perturbation bound for the gap and for the invariant density usable without Doeblin |
| 10 | Q6/Q7: quasi-compactness of transfer operators with weights | adversarial | Ionescu-Tulcea–Marinescu; Hennion "noyaux lipschitziens"; Hennion–Hervé; Doeblin–Fortet inequality iterated function systems place-dependent | a spectral gap of P_α on a Hölder/Lipschitz space without contraction (expected: none; the Doeblin–Fortet constant is 1 for isometries) |
| 11 | Q7: Doeblin / minorization (adversarial) | adversarial | minorization condition / Doeblin for kernels with finitely many atoms; "total variation" convergence fails iterated random functions isometries | confirmation that atomic kernels on non-atomic spaces never satisfy minorization or converge in total variation, so only L²/weak notions remain |
| 12 | Q6/Q2: random walks on compact groups or homogeneous spaces with state-dependent laws | gap filling | "position-dependent" / "state-dependent" random walk compact group spectral gap; Markov chain homogeneous space non-constant weights; "random walk" "stationary measure" "place dependent" compact group | any L² gap theorem for non-constant weights on a compact group or homogeneous space |
| 13 | Q8 | gap filling + web | formalization Markov chains invariant measure (Lean, Isabelle/HOL, Coq); Mathlib `ProbabilityTheory.Kernel.Invariant`; iterated function system formalization | an existing formal development of place-dependent Markov operators, invariant measures of kernels, or Dirichlet-form comparison |
| 14 | saturation | citation snowballing | `KB chain … --round 4 --max-tier 2 --min-relevance 2 --status read --to-round 5 --min-votes 2` | share of top chain candidates already in the KB (round-5-style check; candidates are left for round 5) |

## Validation facts to confirm, refute or source (from T-egf-alpha-lean-plan)

- **F1** decomposition P_α = c·P_w + (1−c)·P_β when αᵢ ≥ c·wᵢ.
- **F2** invariance criterion λ P_α = λ ⇔ Σᵢ αᵢ∘Φᵢ⁻¹ = 1 a.e., with a ZMod 3 witness.
- **F3** ergodicity for positive weights transfers to any λ̂ ~ λ (already proved in lean-egf).
- **F4** Re⟨P_α f, f⟩_λ̂ = ‖f‖² − ½Σᵢ∫αᵢ|f∘Φᵢ − f|² dλ̂ and ‖P_α f‖² = ‖f‖² − ½∫Σᵢⱼ αᵢαⱼ|f∘Φᵢ − f∘Φⱼ|² dλ̂.
- **F5** comparison: one-sided gap ≥ (c·m/M)·gap(P_w) when mλ ≤ λ̂ ≤ Mλ; squared-norm gap ≥ (c²m/M)·(1 − ‖P_w‖²).
- **F6** what the lower bound on α buys: ergodicity yes, density bounds no.
