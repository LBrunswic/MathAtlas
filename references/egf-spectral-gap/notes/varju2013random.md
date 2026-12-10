# varju2013random — Random walks in compact groups

Péter P. Varjú
Documenta Mathematica 2013 (vol. 18) · doi:10.4171/dm/423 · arXiv:1209.1745 · `pdf/varju2013random.pdf` (arXiv v3, 14 Aug 2015)

**Tier: T1** (raised from T2 in round 2: independently confirmed, see Contradictions and tensions) — Peer-reviewed (Documenta Math.). Complete proofs, used in the author's own [35] (random walks on Euclidean isometries) and consistent with [[bourgain2012spectral]] and [[gamburd1999spectra]]. Not independently reproduced. Constants c, r₀ are existential.
**Relevance: 3** — Q3 (it defines exactly the truncated gap gap_r = 1 − max_{0<|v|≤r} ‖π_v(μ)‖, proves a finite-truncation ⇒ all-scales bound with a poly-log loss, and states the uniform version as an open question); Q1 (correct norm reduction of non-symmetric μ to symmetric μ̃*μ; a Lipschitz-function gap without algebraicity); Q2 (no explicit constant for any family).
**Read:** Full text: §1, §2.1, §3 (strategy and end of proof), §4 (Corollary 7, Lemmas 18–19).

## Summary
The paper bounds how fast the law of a product X_l⋯X_1 of i.i.d. random elements of a compact group approaches Haar measure. The gap is the norm gap gap(G,μ) = 1 − ‖Reg°_G(μ)‖. Two settings are treated.
- **Profinite groups.** Theorem 3 gives an inductive poly-log gap: if quotients are quasirandom and the "simple" layers have poly-log gaps, then every quotient does (Corollary 4 for SL_d(ℤ/qℤ)).
- **Compact semisimple Lie groups.** Here the gap is truncated by representation size: gap_r(G,μ) = 1 − max_{0<|v|≤r} ‖π_v(μ)‖. Theorem 6: for an *arbitrary* probability measure μ, gap_r(G,μ) ≥ c·gap_{r₀}(G,μ)·log^{−A} r, with c, r₀, A depending only on G and A ≤ 2. So a positive gap on finitely many representations propagates to all of them with at most a poly-log decay.

The proof is the Sarnak–Xue/Gowers high-multiplicity idea: dim(π)·λ² ≤ χ(μ*μ), implemented by an induction on r using the order ⪯ on class functions. Corollary 7 gives, for any μ with supp(μ̃*μ) generating a dense subgroup, a gap for Lipschitz functions that degrades poly-logarithmically in the Lipschitz norm, with no algebraicity needed. Bourgain–Gamburd's uniform gap (gap_r ≥ c for algebraic S) is cited as stronger but requiring algebraicity. Whether gap_r ≥ c·gap_{r₀} holds uniformly is posed as an open question.

## Key points
- [V] Notion (finite case): gap(G,S) := 1 − ‖Reg°_G(μ_S)‖, and for a general μ, gap(G,μ) := 1 − ‖Reg°_G(μ)‖, the norm on the orthocomplement of constants (§1.1).
- [V] Notion (compact Lie, harmonic truncation): for r > 1 and finite S ∋ 1 generating a dense subgroup, gap_r(G,S) := 1 − max_{0<|v|≤r} ‖π_v(μ_S)‖. Here π_v is the irreducible representation with highest weight v. This is "the spectral gap at scale 1/r" (§1.5).
- [V] Non-symmetric reduction via norms: since Reg°(μ̃*μ) = Reg°(μ)*Reg°(μ), ‖Reg°(μ̃*μ)‖ = ‖Reg°(μ)‖². Hence gap(μ̃*μ) ≥ gap(μ) ≥ gap(μ̃*μ)/2, "roughly proportional", and the theorems reduce to symmetric μ (§2.1; reused in §3 and §4).
- [V] Theorem 6: for every semisimple compact connected Lie group G there are c, r₀, A such that for every probability measure μ, gap_r(G,μ) ≥ c·gap_{r₀}(G,μ)·log^{−A} r. A is given by Table 1 and "A ≤ 2 for all groups" (§1.5).
- [P] For type A₁, i.e. SU(2) and SO(3) and hence S², Table 1 gives A = 1 + 2/(n+1) = 2. So the decay is log^{−2} r (§1.5, Table 1).
- [P] Constants c and r₀ depend only on G but are not computed. r₀ is "sufficiently large (depending on E and G)", and the proof sets C₀ = C·gap_{Cr₀}(G,μ)^{−1} (§3, end of proof).
- [V] Lemma 5 relates diameter at scale ε to gap_r in both directions, with a constant depending only on G (§1.5; proof in §4).
- [V] Solovay–Kitaev gives diam_ε(SU(2), S) < log³ ε⁻¹. Theorem 6 recovers this and gives a better gap than any diameter-based bound via Lemma 5 (§1.5).
- [V] Bourgain–Gamburd ([3, Cor. 1.1], [6, Thm 1]) give gap_r(G,S) ≥ c, uniform in r, "for some constant c depending on G and S" when S ⊂ SU(d) is algebraic. Varjú: "the assumption on algebraicity is essential for the proof", and its removal is "a very interesting open problem" (§1.5).
- [V] Open question: are there c, r₀ depending only on G with gap_r(G,μ) ≥ c·gap_{r₀}(G,μ) for all μ? This is the uniform finite-truncation ⇒ full-gap principle (§1.5).
- [V] Corollary 7: G compact Lie with semisimple identity component, and μ a probability measure such that supp(μ̃*μ) generates a dense subgroup. Then ‖∫ φ(h⁻¹g) dμ(h)‖₂ < 1 − c·log^{−A}(‖φ‖_Lip + 2) for every Lipschitz φ with ‖φ‖₂ = 1 and ∫φ = 0, with c depending only on μ (§1.5, proof §4).
- [V] Lemma 19 is the harmonic-truncation tool. With H_r the sum of the constituents of highest weight ≤ r, there is a non-negative approximate identity f_r ∈ H_r with ∫ f_r = 1, ‖f_r‖₂ ≤ C r^{dim G/4} and ∫ f_r(g) dist(g,1) ≤ C/√r. It is used to approximate a Lipschitz φ by f_r * φ ∈ H_r with sup error ≤ C‖φ‖_Lip/√r (§4).
- [V] Key inequality (finite case): dim(π)·λ² ≤ χ_G(μ*μ) for an eigenvalue λ of symmetric Reg(μ) whose eigenvector lies in an irreducible π. It is credited to Sarnak–Xue and Bourgain–Gamburd. GJS [19] gave the compact-Lie replacement "based on direct calculation with characters" (§1.3, §1.5).

## Verified quotes
> "We define by gap(G, S) := 1 − kReg◦G (µS )k the spectral gap of the random walk on G generated by S."

> "Then we write gap(G, µ) := 1 − kReg◦G (µ)k."

> "Let r > 1 be a number, and S ⊂ G a finite set which contains 1 and generates a dense subgroup. Define the spectral gap at scale 1/r with respect to S by gapr (G, S) := 1 − max kπv (µS )k."

> "Theorem 6. For every semi-simple compact connected Lie group G, there are numbers c, r0 and A such that the following holds. Let µ be an arbitrary probability measure on G. Then gapr (G, µ) ≥ c · gapr0 (G, µ) · log−A r."

> "In particular, A ≤ 2 for all groups."

> "This shows that the spectral gap of µ e ∗ µ is roughly proportional to that of µ, hence it suffices to prove the theorem for the first one."

> "The assumption on symmetricity is not an essential one."

> "for some constant c depending on G and S. Their argument is likely to carry over to arbitrary semi-simple compact Lie groups, however the assumption on algebraicity is essential for the proof. It is a very interesting open problem whether this assumption can be removed."

> "Moreover, we raise the following question: Is it true that there are numbers c, r0 depending only on G such that gapr (G, µ) ≥ c · gapr0 (G, µ) for all probability measures µ on G?"

> "Corollary 7. Let G be a compact Lie group with semi-simple connected component. Let µ be a probability measure on G such that supp (e µ ∗ µ) generates a dense subgroup in G. Then there is a constant c > 0 depending only on µ such that"

> "where A depends on G and is the same as in Theorem 6."

> "where they obtain the bound diamε (SU(2), S) < log3 ε−1 . Our theorem provides the same bound for the diameter of SU(2). On the other hand, our spectral gap bound in Theorem 6 beats anything that could be obtained from a diameter bound via Lemma 5."

> "We write Hr ⊂ L2 (G) for the sum of those constituents which have highest weight v with |v| ≤ r. In the next lemma we construct an approximate identity in Hr ."

> "This idea goes back to Sarnak and Xue [32] and it is also one of the major steps in the work of Bourgain and Gamburd [2] on estimating spectral gaps"

> "A replacement for (3) was given by Gamburd, Jacobson and Sarnak [19] and it appeared in various forms in [3] and [6], as well. However, these are based on direct calculation with characters rather than on multiplicities of eigenvalues."

> "Then there is a constant C > 0 depending only on G such that for any ε > 0"

> "Then we pick r0 to be sufficiently large (depending on E and G) so that all of the above arguments are valid with r1 ≥ r0 ."

## Methods and evidence
- Data / setting: pure mathematics. Profinite groups (quasirandom, with a partition of the finite-index normal subgroups) and semisimple compact connected Lie groups with an arbitrary Borel probability measure.
- Baselines: Solovay–Kitaev (diameter log³), Dolgopyat (weaker than poly-log gap), Gamburd–Shahshahani and Dinai (diameter bounds for SL₂(ℤ/pⁿℤ)), Bourgain–Gamburd (uniform gap for algebraic generators).
- Evaluation: full proofs; the exponent A is computed per Dynkin type (Table 1).
- Artifacts: none.

## Limitations and caveats
- c and r₀ in Theorem 6, and c in Corollary 7, are existential. The final bound depends on μ only through gap_{r₀}(G,μ), but r₀ itself is not explicit, so the theorem cannot be fed a finite certified computation as it stands.
- The bound decays like log^{−A} r. It never yields a uniform spectral gap on L²_0(G), and the paper says so implicitly by posing the uniform version as an open question.
- The truncated gap is a norm gap. For non-symmetric μ such as EGF's ½(δ_a + δ_b), gap_r(G,μ) = 0 for some r ≥ 1, because ‖π_v(μ)‖ = 1 on any block where ab⁻¹ fixes a vector (e.g. the 3-dimensional block). So Theorem 6 is vacuous for μ and must be applied to μ^{*2} or another power (reviewer's observation; see [[benoist2014spectral]]).
- The abstract ("poly-log estimates ... for compact semi-simple Lie groups") matches Theorem 6. No claims_exceed_evidence.

## Relevance to the questions
- **(i) Notion.** Norm gap gap(G,μ) = 1 − ‖Reg°(μ)‖ and its harmonic truncation gap_r = 1 − max over blocks of highest weight ≤ r. The paper reduces non-symmetric to symmetric through ‖Reg°(μ̃*μ)‖ = ‖Reg°(μ)‖², which is correct for norms. This is the correct form of the reduction that [[benoist2014spectral]] attempts with spectral radii.
  - Corollary 7 is a Lipschitz-restricted gap: the only hypothesis is that supp(μ̃*μ) generates a dense subgroup, with no algebraicity.
  - EGF consequence (reviewer's derivation, unchecked constants): rotations preserve Lipschitz constants and averaging does not increase them, so iterating Corollary 7 gives ‖Pⁿf‖₂ ≤ L·exp(−c·n^{1/(A+1)}) for mean-zero f with Lipschitz constant L, once ‖Pⁿf‖₂ ≪ L. That is stretched-exponential decay, exp(−c n^{1/3}) on SO(3)/S², for every rotation family whose μ̃*μ (or μ̃^{*m}*μ^{*m}) generates a dense subgroup, algebraic or not.
  - This is weaker than r(P|L²_0) < 1 (C-30) but needs no algebraicity. For the dense non-algebraic case it is the best result in the KB so far.
- **(ii) Constants.** Only the exponent A is explicit: A ≤ 2 for all groups, and A = 2 for SU(2)/SO(3) (type A₁). c, r₀ and the Corollary 7 constant are existential. There is no constant for any concrete family.
- **(iii) Computation.** This is the theoretical backbone of harmonic truncation. gap_{r₀} is a finite computation: the norms of finitely many blocks π_v(μ), i.e. Wigner-D blocks of degree ≤ r₀ on SO(3). Theorem 6 says it controls every gap_r, with a log^{−A} r loss.
  - Side of the bound: a certified upper bound on ‖π_v(μ)‖ for |v| ≤ r₀ gives a *lower* bound on gap_{r₀}, and through Theorem 6 a lower bound on gap_r, but only with the unknown c and r₀ and never uniformly in r. Computing blocks beyond r₀ only gives upper bounds on gap_r for larger r.
  - Lemma 19 quantifies truncation error for Lipschitz test functions: ‖f_r*φ − φ‖_∞ ≤ C‖φ‖_Lip/√r. That is what a Rayleigh-quotient upper bound on the gap needs when the test function is Lipschitz but not band-limited.
  - The open question "is gap_r ≥ c·gap_{r₀} uniform?" is exactly the missing tail bound that would let a finite certified block computation certify a uniform gap.
- **(iv) Lean.**
  - *Definitions:* `gapAtScale r μ := 1 − max_{0<|v|≤r} ‖π_v(μ)‖`. On SO(3), v ranges over degrees l = 1..r of spherical harmonics or Wigner-D blocks. On T^d the analogue is max over Fourier modes 0 < |k| ≤ r of |Σ α_i e^{2πi⟨k,b_i⟩}| for translations. For affine maps x ↦ A_i x + b_i the action permutes modes k ↦ A_iᵀk, so blocks are not invariant, and this per-block definition does not apply directly to EGF (a).
  - *Mathlib-provable:*
    1. The norm reduction ‖T*T‖ = ‖T‖² (C*-identity), hence gap(μ̃*μ) ≥ gap(μ) ≥ gap(μ̃*μ)/2.
    2. A block-diagonal operator has norm equal to the supremum of the block norms (orthogonal direct sum), so gap(μ) = inf_r gap_r(μ).
    3. The diameter/gap lemma for finite groups.
    The Peter–Weyl decomposition L²(G) = ⊕ π_v^{dim π_v} is only partially in Mathlib; for S² one would need spherical harmonics, not in Mathlib v4.31 as far as this reader knows.
  - *Named cited Props.* Theorem 6: hypotheses G compact connected semisimple, μ a probability measure; conclusion ∃ c > 0, r₀, A ≤ 2, ∀ r ≥ 1, gap_r(μ) ≥ c·gap_{r₀}(μ)·log^{−A} r. Corollary 7: hypotheses as stated; conclusion the Lipschitz gap.
  - *Application:* for EGF (b) with non-algebraic dense rotations, Corollary 7 yields poly-log/stretched-exponential mixing of Lipschitz observables. That is the honest replacement for a spectral-gap claim when algebraicity fails.

## Contradictions and tensions
- **Round-2 re-tier (T2 → T1):** its gap-at-scale theorem is the engine of [[sowik2023calculable]] Thm 1 and of [[montealegremora2021certifying]] Prop 13; both, and [[oszmaniec2020epsilon]], confirm that its constants are existential.
- [C: vs benoist2014spectral] Both reduce non-symmetric μ to symmetric. Varjú does it with norms (correct). Benoist–de Saxcé Remark 1 does it with spectral radii, and its "only if" half fails for μ = ½(δ_a+δ_b). No theorem-level conflict.
- [[wang2013criteria]] (reviewer derivation (a) there) makes the same norm reduction, ‖P|H₀‖² = ‖P*P|H₀‖ with P*P the averaging operator of μ̌*μ. Consistent.
- [[bourgain2012spectral]] gives a uniform gap (gap_r ≥ c for all r) for algebraic generators; Varjú gives a non-uniform poly-log bound for all μ. Consistent: Varjú cites BG as the stronger result under the extra hypothesis.
- [[gamburd1999spectra]] uses the same per-block quantity (‖ẑ(π_N)‖ for SU(2)). Varjú credits GJS with the character-based replacement for the multiplicity inequality (3). Consistent.

## Open questions
- Uniform version: gap_r(G,μ) ≥ c(G)·gap_{r₀(G)}(G,μ) for all μ (posed in §1.5). If true with explicit c, r₀, a finite certified block computation would certify a uniform gap.
- Remove algebraicity from Bourgain–Gamburd (posed in §1.5).
- Explicit c and r₀ in Theorem 6 for SO(3): the proof's constants are in principle trackable (Weyl dimension formula, Lemma 13's tensor-product multiplicities), but nobody has done it as far as this paper shows.

## Leads for next round
- term: "spectral gap at scale" / "gap_r"; "quasirandom group" (Gowers); "Solovay–Kitaev"; "poly-log spectral gap"; "high multiplicity / Sarnak–Xue"; "diameter at scale ε".
- cited: [17] Dolgopyat, On mixing properties of compact group extensions of hyperbolic systems (Israel J. Math. 2002, Thms A.2–A.3) — an earlier gap estimate for compact groups; [10] Breuillard, Random walks on Lie groups (survey/preprint); [33] de Saxcé, Trou dimensionnel ... via les séries de Fourier; [35] Varjú, Random walks in Euclidean space (arXiv 1205.3399) — directly relevant to EGF family (c), translations and rotations of ℝ^d; [13] Diaconis–Saloff-Coste, Comparison techniques for random walks on finite groups; [14] Dawson–Nielsen, Solovay–Kitaev algorithm; [21] Gowers, Quasirandom groups; [32] Sarnak–Xue.
- author: P. Varjú; E. Lindenstrauss and Varjú (self-similar measures, isometries of ℝ^d); E. Breuillard; D. Dolgopyat.
- next round: search for "random walks in Euclidean space Varjú" (for EGF (c)) and for "effective spectral gap SO(3) explicit constant" or "quantitative Solovay–Kitaev spectral gap".
