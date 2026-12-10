# Context for round-4 readers: state-dependent weights αᵢ(x) (answer Q5–Q8 against this)

Read `rounds/reader-brief.md` first for the EGF setting of rounds 1–3. Round 4 changes one thing: the
weights now depend on the state.

- **The operator.** X is 𝕋^d or S² (or an abstract probability space (X, λ)); Φ₁…Φ_p are invertible maps
  that preserve λ (affine maps of 𝕋^d with linear part in SL_d(ℤ), rotations of S²): **isometries or
  automorphisms, never contractions**. The weights αᵢ : X → (0, 1] are measurable (in EGF a softmax head,
  hence continuous, even smooth, and bounded below on a compact X), with Σᵢ αᵢ = 1. The Markov operator
  is P_α f(x) = Σᵢ αᵢ(x) f(Φᵢ x), its kernel K(x, ·) = Σᵢ αᵢ(x) δ_{Φᵢ x}, and the dual (transfer)
  operator on densities is L_α h(y) = Σᵢ (αᵢ h)(Φᵢ⁻¹ y).
- **What changes from constant weights.** λ is P_α-invariant iff Σᵢ αᵢ∘Φᵢ⁻¹ = 1 λ-a.e. In general it is
  not, and the relevant invariant measure λ̂ is unknown: it may fail to exist as an absolutely
  continuous measure, be singular, or have unbounded density. EGF's universality theorem (v2 Thm B.1)
  needs a **finite invariant λ̂ equivalent to λ** for which the kernel is ergodic. Ergodicity for
  positive weights is already proved in lean-egf (for λ, hence for any λ̂ ~ λ).
- **A useful dictionary (to be confirmed or refuted by the papers).** P_α is the
  *environment-viewed-from-the-particle* chain of a random walk on the group Γ = ⟨Φᵢ⟩ whose jump law at
  the environment x is (αᵢ(x))ᵢ. For Γ = ℤ (Φ₁ = T, Φ₂ = T⁻¹) this is a random walk in a dynamically
  defined random environment; for detailed-balance weights it is the random conductance model. It is
  also an iterated function system with place-dependent probabilities whose maps are isometries, so
  average contraction fails.
- **Atomic kernels.** Kⁿ(x, ·) is finitely supported, so it is singular to λ for every n: Doeblin
  minorization, Harris recurrence and total-variation convergence are not available for non-atomic λ.
  Say whether a paper's method needs any of them.

## Facts the Lean plan expects (confirm, refute, or source them; else they stay `[D]`)

- **F1** αᵢ ≥ c·wᵢ (0 < c < 1, w a constant probability vector) ⇒ P_α = c·P_w + (1−c)·P_β with
  βᵢ = (αᵢ − c wᵢ)/(1 − c) admissible.
- **F2** λ P_α = λ ⇔ Σᵢ αᵢ∘Φᵢ⁻¹ = 1 a.e. (the density of λ P_α is Σᵢ αᵢ∘Φᵢ⁻¹).
- **F3** positive weights: ergodicity for λ ⇔ for any λ̂ ~ λ.
- **F4** for a P_α-invariant λ̂: Re⟨P_α f, f⟩_λ̂ = ‖f‖² − ½Σᵢ∫αᵢ|f∘Φᵢ − f|² dλ̂, and
  ‖P_α f‖²_λ̂ = ‖f‖² − ½∫Σᵢⱼ αᵢαⱼ|f∘Φᵢ − f∘Φⱼ|² dλ̂ (Dirichlet forms of the additive and the
  multiplicative reversibilization).
- **F5** comparison: if mλ ≤ λ̂ ≤ Mλ and αᵢ ≥ c wᵢ, the one-sided gap of P_α on L²₀(λ̂) is ≥ (c·m/M) times
  that of P_w on L²₀(λ); the squared-norm gap 1 − ‖P_α‖² ≥ (c²·m/M)(1 − ‖P_w‖²).
- **F6** a lower bound on α buys ergodicity but no density bounds on dλ̂/dλ, which are the crux.

## What to write

Follow the note template exactly. After *Limitations and caveats*, add a section
**`## Relevance to the questions`** with these items (say "nothing" when the paper says nothing):
- **(v) Q5 invariant measures.** Existence, uniqueness, absolute continuity of an invariant probability;
  the hypotheses used (contraction on average? expansion? smoothness of the weights? an arithmetic or
  Diophantine condition? reversibility / a cohomological equation?); any explicit density formula or
  bound on dλ̂/dλ; counterexamples (singular invariant measures, non-uniqueness).
- **(vi) Q6 gaps.** Any L² gap, spectral radius or norm statement for state-dependent weights or for the
  environment chain; comparison inequalities with their **exact constants** (as `[V]` quotes); the
  reversibilization used; perturbation bounds.
- **(vii) Q7 ergodicity / mixing without a gap.** The regularity conditions on the weights (positivity,
  Dini, Hölder, bounded variation, ℓ² variation) and what they buy; whether a smooth softmax head on a
  compact space meets them; whether the method survives for isometries.
- **(viii) Q8 / Lean.** Definitions, theorems plausibly provable from Mathlib (name the area:
  `ProbabilityTheory.Kernel`, `Measure.bind`, `withDensity`, `Lp`, inner products), or named cited Props
  with exact hypotheses and conclusion; and the status of F1–F6 that the paper bears on
  (confirmed `[V]` with the quote, refuted, or silent).

Under *Contradictions and tensions*, link the existing notes the paper confirms or contradicts
(especially conze2013ergodicity, chatterjee2025spectral, kontoyiannis2011geometric, roberts1997geometric,
wang2013criteria, bekka2016spectral), and the other round-4 notes as they appear.

## Concurrency rule (round 3's incident)

Several readers work at once and `kb.py set` and `kb.py verify-quotes` both rewrite `refs.jsonl`. Run
**every** kb.py command that writes through the shared lock, exactly like this:

```
flock /tmp/egf-kb-r4.lock python3 <skill>/scripts/kb.py verify-quotes <kb> <key>
flock /tmp/egf-kb-r4.lock python3 <skill>/scripts/kb.py set <kb> <key> -a ...
```

`kb.py show` and reading files need no lock. Never run `search`, `add`, `chain`, `fetch` or `render`.
