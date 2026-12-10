# degenne2025markov — Markov kernels in Mathlib's probability library

Rémy Degenne
arXiv 2025 (v2, 23 Apr 2026; cs.DL) · arXiv:2510.04070 · `pdf/degenne2025markov.pdf`

**Tier: T3** — unreviewed preprint (`preprint_only`). Its claims are about code written by the author and merged into Mathlib, where it passed Mathlib's code review and is in daily use (`artifacts`). The names it gives are checkable against Mathlib source. The reader spot-checked `Kernel`, `Kernel.withDensity`, `Kernel.rnDeriv`, `Measure.bind` and the kernel `+`/`≤` in lean-egf's Mathlib copy, and they are there. The paper describes; it makes no mathematical claim beyond formalized theorems. Its abstract matches its body. It is not peer-reviewed, which caps it at T3, as for [[jeong2026formalizing]].
**Relevance: 2** — Q8 only. It is the citable description of the Mathlib kernel API that lean-egf's `egfKernel` and the statements of F1/F2 are written in: `ProbabilityTheory.Kernel`, `IsMarkovKernel`, `Kernel.comp`, `Measure.bind`, `Measure.withDensity`, `Kernel.withDensity`, `Kernel.rnDeriv`, kernel `+` and `≤`. It says **nothing** about invariant measures, kernels as operators on L², ergodicity, Markov chains beyond Ionescu-Tulcea, or place-dependent weights. Q5–Q7: nothing.
**Read:** full text (arXiv v2, 33 pp.).

## Summary
The paper documents the design of Markov kernels in Mathlib's probability folder (about 10 000 lines in `Probability/Kernel`). A kernel is a structure bundling a measurable map X → Measure Y, with typeclasses for Markov, finite and s-finite kernels. The paper presents composition of kernels (`Kernel.comp`) and of a kernel with a measure (the Giry-monad `Measure.bind`), parallel composition, product, composition-product, and the copy–discard / Markov-category structure. Its main formalized theorems are the disintegration theorem for finite kernels (standard Borel targets) and a jointly measurable Radon–Nikodym theorem for finite kernels. Both are proved through a martingale-limit construction of kernel densities. On top of these come conditional distributions (`condDistrib`), the conditional-expectation kernel, posterior kernels with Bayes' formula, a kernel-based definition of independence and conditional independence, sub-Gaussian random variables with respect to a kernel, and kernel versions of entropy and KL divergence. The conclusion names, as missing, the link between Ionescu-Tulcea path spaces and Markov-chain structure.

## Key points
- [V] A kernel is the structure `Kernel X Y` with fields `toFun : X → Measure Y` and `measurable′`. The declaration name is `ProbabilityTheory.Kernel`, and its integrals determine it (`ext_fun_iff`) (§2).
- [V] Kernel classes are typeclasses `[IsMarkovKernel κ]`, `[IsFiniteKernel κ]`, `[IsSFiniteKernel κ]`. σ-finite kernels are deliberately not implemented (§2.1).
- [V] Deterministic kernels (x ↦ Dirac at X(x)), identity, copy, discard and constant kernels are described. The paper gives no Lean name for the deterministic kernel (§2.1).
- [V] Composition `Kernel.comp` (η ∘ₖ κ) is defined through `Measure.bind`, the Giry-monad bind, which is the paper's κ ∘ₘ µ. Composition is associative and the identity kernel is neutral (§2.2).
- [V] Constructions that need s-finiteness (parallel composition, `Kernel.withDensity`) return the default value 0 outside their hypotheses. That moves the hypotheses into the lemmas (§2.2, §3).
- [V] `Measure.withDensity` (f · µ) and `Kernel.withDensity` (f · η for jointly measurable f : X → Y → ℝ≥0∞ and s-finite η) exist. A non-measurable f gives 0 (§3).
- [V] Kernels are ordered pointwise: κ ≤ η iff κ(x)(B) ≤ η(x)(B) for all x and all measurable B. Kernel addition κ + η is used in the code (`rnDerivAux κ (κ + η)`, `withDensity (κ + η)`) (§3, §3.1).
- [V] Theorem 3.3 (Radon–Nikodym for kernels), `Kernel.rnDeriv` / `Kernel.rnSingularPart`: if X is countable or Y countably generated, then finite κ, η decompose as κ = (dκ/dη)·η + κ_⊥η with a jointly measurable density (§3).
- [V] Theorem 3.2 (disintegration), `Kernel.condKernel` / `IsCondKernel`: if Z is standard Borel and X is countable or Y countably generated, every finite kernel X ⇝ Y × Z disintegrates (§3).
- [V] `posterior` (κ†µ) and `posterior_eq_withDensity` (Bayes) are formalized (§3.3).
- [V] Independence, conditional independence (`Kernel.IndepFun`, `CondIndepFun`) and sub-Gaussianity (`HasSubgaussianMGF`, `Kernel.HasSubgaussianMGF.add_compProd`) are defined with respect to a kernel and a measure (§4–5).
- [V] Ionescu-Tulcea is in Mathlib (Marion), and `Measure.infinitePi` is built from it. The lemmas that turn a sequence of kernels into Markov-chain conditional-independence properties of the path space are "not yet implemented" (§7.2, §8).
- [V] Scale: around 10000 lines in `Probability/Kernel`, around 4000 in `Probability/Independence`, around 2500 in `Probability/Moments`. The links point to Mathlib commit dd465758525e4dcf29027e0ebc5d8fd552be361f (§1).
- [P] Absent from the text (checked by a full read and a grep for "invariant", "ergodic", "stationary", "L2", "operator"): invariance of a measure under a kernel, kernels acting as operators on L^p, spectral notions, ergodicity, irreducibility, reversibility. Kernels act on functions only through integrals (`ext_fun_iff`, the composition formula) (whole paper).

## Verified quotes
> "A Markov kernel κ : X ⇝ Y is a function from a measurable space X to the set of probability measures on a measurable space Y satisfying a measurability condition." — §1

> "The development of kernels, their properties and the disintegration theorem consist of around 10000 lines of code in the Probability/Kernel folder" — §1

> "Results about independence can be found in the Probability/Independence folder (around 4000 lines of code)" — §1

> "the definition of sub-Gaussian random variables is in Probability/Moments (around 2500 lines together with properties of moment generating functions)" — §1

> "commit dd465758525e4dcf29027e0ebc5d8fd552be361f" — §1 (footnote)

> "We introduced a definition ProbabilityTheory.Kernel in MATHLIB as the following structure:" — §2

> "So Kernel X Y is the code for what we write X ⇝ Y in this text." — §2

> "Kernels are fully specified by their action on measurable functions." — §2

> "theorem ext_fun_iff : κ = η ↔ ∀ x f, Measurable f →" — §2

> "Those three properties are denoted by typeclasses [IsMarkovKernel κ], [IsFiniteKernel κ] and [IsSFiniteKernel κ] respectively." — §2.1

> "There is a fourth class of kernels that is mentioned in the literature but that we did not implement in MATHLIB: σ-finite kernels." — §2.1

> "A random variable X : X → Y can be seen as a kernel DX : X ⇝ Y that maps x to the Dirac measure at X (x). Such a kernel is called a deterministic kernel and is a Markov kernel." — §2.1

> "Kernels can be assembled in various ways. The first of those is the composition, which from κ : X ⇝ Y and η : Y ⇝ Z produces a kernel η ◦k κ : X ⇝ Z (Kernel.comp)." — §2.2

> "This is defined as the bind in the Giry monad [Gir82], which was implemented prior to our work (Measure.bind)." — §2.2

> "The composition η ◦k κ is then defined as the kernel such that for all x, (η ◦k κ)(x) = η ◦m κ(x)." — §2.2

> "A composition of Markov kernels is a Markov kernel, and finite and s-finite kernels are also stable by composition." — §2.2

> "In MATHLIB, the parallel composition is defined for all kernels, but it is set to the default value 0 if either kernel is not s-finite." — §2.2

> "Composition of kernels is associative, ξ ◦k (η ◦k κ) = (ξ ◦k η) ◦k κ, and the name “identity kernel” is justified by the fact that it is a neutral element for that composition" — §2.2

> "If Z is a standard Borel space and either X is countable or Y has a countably generated σ-algebra, then every finite kernel X ⇝ Y × Z admits a disintegration." — §3, Theorem 3.2

> "we define a measure denoted by f · µ, the measure with density f with respect to ... for all measurable sets B of Y (Measure.withDensity)." — §3

> "the kernel f · η : X ⇝ Y (Kernel.withDensity) such that" — §3

> "In MATHLIB we extend the definitions to functions that may not be measurable, by using the default value 0 is f is not jointly measurable." — §3

> "Theorem 3.3 (Radon-Nikodym). Suppose that either X is countable or Y has a countably generated σ-algebra. Let κ, η : X ⇝ Y be finite kernels." — §3

> "For two kernels κ, η : X ⇝ Y , we write κ ≤ η if for all x ∈ X and measurable set B of Y , κ(x)(B) ≤ η(x)(B)." — §3.1

> "In the Radon-Nikodym Theorem 3.3, we do not have the condition κ ≤ η. We thus apply rnDerivAux to κ and κ + η, which satisfy that condition." — §3.1

> "We also use rnDerivAux to define the singular part (Kernel.rnSingularPart)" — §3.1

> "lemma posterior_eq_withDensity (h_ac : ∀m ω ∂ µ, κ ω ≪ κ ◦m µ) :" — §3.3

> "We introduced a new definition using kernels (Kernel.IndepFun) and then define both types of independence as particular cases." — §4

> "The main application of the Ionescu-Tulcea theorem in MATHLIB is to define the product measure of an infinite family of probability measures (Measure.infinitePi)" — §7.2

> "For example, we can describe a Markov chain by a sequence of kernels that depend only on the last state (and not on the whole history), and we can feed that sequence to the Ionescu-Tulcea theorem to obtain a probability space." — §8

> "But the lemmas required to turn a structure on the sequence of kernels into conditional independence properties in the probability space are not yet implemented." — §8

## Methods and evidence
- Data / setting: Lean 4 + Mathlib, `Probability/Kernel`, `Probability/Independence` and `Probability/Moments`. The links pin Mathlib commit dd46575. Section 6 (entropy, KL) describes work in the PFR and TestingLowerBounds repositories. Of it, only `klDiv` is in Mathlib.
- Baselines: comparison with kernel formalizations in Isabelle/HOL [HMS23] and Rocq [ACS25]. Neither treats disintegration or conditional distributions (§7.1).
- Evaluation: formal proofs (kernel-checked in Mathlib). No timing or size measurements beyond the line counts.
- Artifacts: Mathlib itself (public).

## Limitations and caveats
- Conceded by the author: σ-finite kernels are not implemented. Conditional independence is defined only on standard Borel spaces. Associativity of the composition-product is awkward to state because of product types. Markov-chain structure on Ionescu-Tulcea path spaces is missing (§2.1, §4, §2.2, §8).
- Not stated by the paper but relevant here: the paper names **no** invariance, reversibility, irreducibility or ergodicity notion and **no** L²-operator view of kernels. Mathlib had or later gained some of these. The reader checked lean-egf's Mathlib copy (`lean-egf/.lake/packages/mathlib`, commit fabf563, 15 Jun 2026); see (viii). Those names are **not** sourced by this paper, so cite the Mathlib source for them, not this note.
- The default-0 convention for `Kernel.withDensity` and parallel composition is a trap for F1/F2-style statements. A density that is not proved jointly measurable silently yields the zero kernel, so every lemma must carry the measurability hypothesis.
- The paper's notation κ ◦m µ / η ◦k κ is the PDF rendering of Mathlib's `∘ₘ` / `∘ₖ` (the code snippets show "◦m"). The underlying names are `Measure.bind` and `Kernel.comp`.

## Relevance to the questions
- **(v) Q5 invariant measures.** Nothing.
- **(vi) Q6 gaps.** Nothing.
- **(vii) Q7 ergodicity / mixing without a gap.** Nothing.
- **(viii) Q8 / Lean.** The paper is the reference for the vocabulary, not for any theorem on Markov operators.
  - *egfKernel.* lean-egf's `egfKernel` (`EGF/Defs.lean`, the structure literal at the `egfKernel` definition) is built exactly as the paper describes: `toFun s := ∑ i, ENNReal.ofReal (α i s) • Measure.dirac (Φ i s)` plus `measurable'`. `IsEGFPolicy.isMarkovKernel` supplies the paper's `IsMarkovKernel` instance.
  - *F1 (kernel arithmetic).* From the paper: kernel addition `κ + η` and the pointwise order `κ ≤ η` (§3.1). F1's hypothesis αᵢ ≥ c wᵢ says that c·K_w ≤ K_α in that order. `Kernel.rnDeriv` (Thm 3.3) gives dK_α/dK_w when K_α ≪ K_w. *Reader, checked in Mathlib source, not in the paper:* `Kernel` has `Zero`, `Add`, `SMul ℕ`, `AddCommMonoid` and `PartialOrder` instances (`Probability/Kernel/Defs.lean`), but **no ℝ≥0∞-scalar action**. So F1 must be stated in one of two ways. (a) Pointwise in `Measure S`, which has ℝ≥0∞-smul: ∀ x, K_α x = c • K_w x + (1 − c) • K_β x. That follows from `egfKernel`'s `toFun` by distributing the finite sum. (b) As kernels, by redefining P_α = Σᵢ `Kernel.withDensity (Kernel.deterministic (Φ i) _) (fun x _ ↦ ofReal (α i x))`. Then F1 is `Kernel.withDensity_sub_add_cancel` (hypothesis ∀ a, g a ≤ᵐ[κ a] f a, conclusion withDensity κ (f − g) + withDensity κ g = withDensity κ f), together with `Kernel.withDensity_add_right`.
  - *F2 (λ.bind P_α = λ.withDensity …).* The left side is the paper's P_α ∘ₘ λ = `Measure.bind λ P_α` (§2.2). The right side is `Measure.withDensity` (§3). *Reader, from Mathlib source:* `ProbabilityTheory.Kernel.Invariant κ μ` is **defined** as `μ.bind κ = μ` (`Probability/Kernel/Invariance.lean`). So F2 reads `Kernel.Invariant (egfKernel Φ α _ _) λ ↔ (∑ᵢ αᵢ∘Φᵢ⁻¹ = 1 λ-a.e.)`. The proof route uses `Measure.ext` on measurable sets, `Measure.bind_apply`, a finite-sum lintegral, `MeasureTheory.MeasurePreserving.lintegral_comp` for each Φᵢ, `withDensity_apply`, then `MeasureTheory.withDensity_eq_iff` and `withDensity_one` for the "iff".
  - *Other Mathlib names a Lean plan can use* (reader, from Mathlib source, not in the paper): `Kernel.IsReversible κ π` (detailed balance on measurable sets) with `IsReversible.invariant`, for the conductance-form / F4 reversible case; `Kernel.IsIrreducible φ κ` (Meyn–Tweedie φ-irreducibility, via `(κ ^ n) a A > 0`); `Kernel.deterministic`; `Kernel.sum`; `Kernel.deterministic_comp_eq_map` / `Measure.deterministic_comp_eq_map`. Nothing in Mathlib's `Probability/Kernel` treats a kernel as an operator on `Lp`, so the L² Markov operator P_α on L²(λ̂) and its adjoint must still be built by hand (as lean-egf does for constant weights).
  - **F-status:** F1–F6 are all **silent** as mathematics. The paper supplies the API in which F1 (kernel `+`, `≤`, `Kernel.withDensity`, `Kernel.rnDeriv`) and F2 (`Measure.bind`, `Measure.withDensity`) would be stated.

## Contradictions and tensions
- [[jeong2026formalizing]] — complementary. That note is the KB's template for a Lean *certificate checker* (linear algebra, exact rationals). This paper supplies the *measure-theoretic* side (kernels, bind, densities) that the EGF statements need. No conflict.
- [[boulanger2022dirichlet]] — that paper's Lemma 3.1 (Dirichlet-form identity for a Markov kernel invariant for its reference measure) is the kind of statement this API would host. Stating it needs `Measure.compProd` (µ ⊗ₘ κ, §2.2) or `Measure.bind` plus Fubini. This paper itself formalizes no such identity.
- No disagreement with any note in the KB. The paper makes no claim about Markov operators, gaps or invariant measures.

## Open questions
- Should lean-egf redefine `egfKernel` as a finite sum of `Kernel.withDensity` of deterministic kernels? F1 and its comparison statements would then come from Mathlib's withDensity lemmas instead of from the `toFun` literal. Alternatively, keep the literal and prove a pointwise lemma.
- Does a Mathlib PR or a downstream project define the L² Markov operator of a kernel with an invariant measure (a contraction on `Lp 2 μ`), or ergodicity of a kernel? The paper is silent. A targeted Mathlib/Zulip search is needed.
- [Höl17] formalized Markov chains in Isabelle/HOL. Does it include stationary distributions or ergodic theorems that a Q8 answer should cite?

## Leads for next round
- term: `ProbabilityTheory.Kernel.Invariant`; `Kernel.IsReversible`; `Kernel.IsIrreducible`; "Markov operator" Lean / Mathlib; "ergodic Markov kernel" formalization; Giry monad; Markov categories; Ionescu-Tulcea in Mathlib.
- cited: [Mar25] E. Marion, "A Formalization of the Ionescu-Tulcea Theorem in Mathlib", arXiv:2506.18616 (path measures of Markov chains). [Höl17] J. Hölzl, "Markov chains and Markov decision processes in Isabelle/HOL", J. Autom. Reasoning 59 (2017) (Q8, another prover). [ACS25] Affeldt–Cohen–Saito, s-finite kernels in Rocq. [HMS23] Hirata–Minamide–Sato, quasi-Borel spaces in Isabelle. [YD23] Ying–Degenne, Doob's martingale convergence in Mathlib. [LD24] Luccioli–Degenne, TestingLowerBounds (f-divergences, data-processing inequality: a possible entropy route to ergodicity of P_α). [Fri20] Fritz and [CJ19] Cho–Jacobs (Markov categories).
- author: Rémy Degenne, Etienne Marion, Kexing Ying and Matteo Cipollina (listed authors of Mathlib's `Probability/Kernel/Invariance.lean`, which holds `Kernel.Invariant` and `Kernel.IsReversible`), Bryan Wang (`Probability/Kernel/Irreducible.lean`), Johannes Hölzl.
