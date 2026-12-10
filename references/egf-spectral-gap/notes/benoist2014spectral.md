# benoist2014spectral — A spectral gap theorem in simple Lie groups

Yves Benoist, Nicolas de Saxcé
Inventiones mathematicae 2016 (vol. 205) · doi:10.1007/s00222-015-0636-2 · arXiv:1405.1808 · `pdf/benoist2014spectral.pdf` (arXiv v1, 8 May 2014; the published version was not read)

**Tier: T1** — Peer-reviewed (Inventiones). It generalizes and agrees with [[bourgain2012spectral]] and is used downstream (Lindenstrauss–Varjú [11]). Caveat: Remark 1, which reduces non-symmetric μ to symmetric μ, is false as stated (see Limitations). The symmetric theorem is unaffected.
**Relevance: 3** — Q1 (spectral radius as the gap notion, and a gap ⟺ almost-Diophantine characterization), Q2 (all compact simple Lie groups, algebraicity read on Ad g), Q4 (a cleaner named Prop for SO(3)).
**Read:** Full text (arXiv v1, 20 pp.).

## Summary
For a Borel probability measure μ on a connected compact simple Lie group G, the paper defines "μ has a spectral gap" as: the spectral radius of T_μ f(x) = ∫ f(xg) dμ(g) on L²_0(G) is < 1. Theorem 1.1/2.3 shows this is equivalent to μ being almost Diophantine: μ^{*n} gives mass ≤ e^{−c₂n} to the e^{−C₁n}-neighbourhood of every proper closed connected subgroup. The hard direction follows the Bourgain–Gamburd scheme. de Saxcé's product theorem gives L²-flattening (Lemma 2.5), iterated to ‖(μ^{*C log 1/δ})_δ‖₂ ≤ δ^{−1/4} (Lemma 2.8). Then high multiplicity (dim V_λ ≥ c‖λ‖, by Weyl's dimension formula) turns flattening into a uniform bound on the Fourier coefficients μ̂(λ) for large λ (Lemma 2.9). Theorem 1.2/3.1: an adapted μ, meaning one whose support generates a dense subgroup, with Ad g algebraic for every g in the support, is almost Diophantine and so has a spectral gap. The ingredients are random matrix products over local fields with a reduction to proximal representations (Proposition 3.2) and the effective arithmetic Nullstellensatz (Proposition 3.11). All constants are existential.

## Key points
- [V] Notion: μ has a spectral gap iff the spectral radius of T_μ on L²_0(G) is < 1 (Definition 2.1, §1). The definition is stated for arbitrary Borel probability measures, not necessarily symmetric.
- [V] Theorem 1.1 = Theorem 2.3: on a connected compact simple Lie group, a Borel probability measure has a spectral gap iff it is almost Diophantine (§1, §2).
- [V] Definition 2.2 (almost Diophantine): constants C₁, c₂ > 0 such that, for n large and every proper closed connected subgroup H, μ^{*n}(H^{(e^{−C₁n})}) ≤ e^{−c₂n} (§2).
- [V] Theorem 1.2: if μ is adapted and Ad g has algebraic entries in a fixed basis of the Lie algebra for every g in supp μ, then μ is almost Diophantine and therefore has a spectral gap. Neither symmetry nor finite support is assumed (§1, Theorem 3.1).
- [V] Remark 1 asserts that r(T_μ) < 1 iff r(T_μ T_μ̌) = r(T_{μ*μ̌}) < 1, and uses this to reduce Theorem 2.3 to symmetric μ. Remark 3 repeats the reduction for Theorem 3.1 and adds a reduction to finitely supported measures (§2, §3).
- [P] The reviewer finds the "only if" half of Remark 1 false (Limitations). The theorem for non-symmetric μ survives through a different reduction (Relevance (i)).
- [V] The "trivial" direction, spectral gap ⇒ almost Diophantine, uses ‖1_{H^{(2δ)}}‖₂ ≪ δ^{(d−p)/2}, where p = dim H (§2).
- [P] The end of the proof (Lemma 2.9) is harmonic: Parseval over highest weights λ, with multiplicity dim V_λ. For ‖λ‖ ≤ cδ⁻¹ the approximate identity satisfies ‖P̂_δ(λ) − Id‖_op ≤ 1/2, and dim V_λ ≥ c‖λ‖. Together these give ‖μ̂(λ)^{C log 1/δ}‖²_op ≪ δ^{1/2} for e^{−C}cδ⁻¹ ≤ ‖λ‖ ≤ cδ⁻¹. Large representations are controlled by flattening plus dimension. The finitely many small λ need r(μ̂(λ)) < 1 individually, which follows from adaptedness (§2, Lemma 2.9).
- [V] Lemma 2.9 ends with "the spectral radius of T_μ in L²_0(G) is equal to the supremum of all RS(μ̂(λ)) for λ ≠ 0" (§2).
- [P] That equality holds for normal (e.g. self-adjoint) blocks. For non-normal blocks a direct sum can have spectral radius larger than the supremum of the blocks' radii, so the step is sound only for symmetric μ, which is the case the paper has reduced to (§2).
- [V] Proposition 3.2 (transience of closed subgroups): for adapted, finitely supported, symmetric μ there is κ = κ(μ) with μ^{*n}(H) ≤ e^{−κn} for every proper closed subgroup H and n ≥ n₀. Finite H ∩ Γ is handled by Selberg's lemma and Kesten's theorem (non-amenability). Infinite H ∩ Γ is handled by proximal strongly irreducible representations over local fields (Lemma 3.3) together with Benoist–Quint's random-matrix theorem (Theorem 3.4) (§3.1).
- [V] Proposition 3.11 (from a closed subgroup to a small neighbourhood): there are C₁ = C₁(S) and n₀ such that the e^{−C₁n}-neighbourhood of H_{L₀}, intersected with the word ball B_Γ(n), lies in a proper closed subgroup. The proof uses the effective arithmetic Nullstellensatz (Masser–Wüstholz [12]) with sizes ≤ q^{Cn}, where q = q(S) bounds the denominators (§3.2).
- [P] Effectivity: κ(μ) comes from Theorem 3.4 (existence only), C₁(S) from the Nullstellensatz through q(S) and the number field, and C₀(μ) and the flattening ε from the product theorem. No constant is computed (§2–§3).

## Verified quotes
> "If µ is a Borel probability measure on G, we say that µ has a spectral gap if the spectral radius of the corresponding operator on L20 (G) – the space of mean-zero square integrable functions on G – is strictly less than 1."

> "Definition 2.1. We say that a probability measure µ on G has a spectral gap if the spectral radius of the averaging operator Tµ on the space L20 (G) is strictly less than one."

> "Theorem 1.1. Let G be a connected compact simple Lie group and µ be a Borel probability measure on G. Then µ has a spectral gap if and only if it is almost Diophantine."

> "Theorem 1.2. Let G be a connected compact simple Lie group and U a fixed basis for its Lie algebra. Let µ be an adapted probability measure on G and assume that for any g in the support of µ, the matrix of Ad g in the basis U has algebraic entries. Then µ is almost Diophantine, and therefore has a spectral gap."

> "A measure µ on the compact simple Lie group G is called adapted if its support generates a dense subgroup of G."

> "It is not known whether every adapted probability measure on the compact simple Lie group G is almost Diophantine, but it is natural to conjecture a affirmative answer to this question."

> "Remark 1. The spectral radius of the averaging operator Tµ on L20 (G) is less than one if and only if the spectral radius of Tµ Tµ̌ = Tµ∗µ̌ is less than one. This shows that it will be enough to prove the Theorem 2.3 in the case µ is symmetric."

> "Remark 3. We have already explained in Remark 1 that it is enough to prove such a theorem for a symmetric measure µ."

> "As the spectral radius of Tµ in L20 (G) is equal to the supremum of all RS(µ̂(λ)) for λ 6= 0, this finishes the proof."

> "The end of the proof of Theorem 2.3 relies on the high-multiplicity of irreducible representations in the regular representation L2 (G)."

> "Proposition 3.2. Let µ be an adapted finitely supported symmetric probability measure on a connected compact simple Lie group G. Then, there exists a constant κ = κ(µ) such that for n ≥ n0 , for any proper closed subgroup H < G, µ∗n (H) ≤ e−κn ."

> "the uniform exponential decay of µ∗n (H) = µ∗n (Γ ∩ H) is a direct consequence of Kesten’s Theorem [8, Corollary 3] since Γ is not amenable."

> "Lemma 2.8. Let µ be a symmetric almost Diophantine measure on a connected compact simple Lie group G. There exists a constant C0 = C0 (µ) such that for any δ = e−C0 n > 0 small enough,"

> "Proposition 3.11. Let G be a connected compact simple group and Γ a dense subgroup generated by a finite set S of algebraic elements of G. There exist a constant C1 = C1 (S) and an integer n0 such that for any integer n ≥ n0 , for any proper subspace L0 < g, there exists a proper closed subgroup H1 < G such that"

> "This second part is based on an application of the effective arithmetic Nullstellensatz, and relies crucially on the algebraic assumption on the elements of the support of µ."

> "In the case G is the group SO(n) of rotations of the Euclidean space of dimension n, Theorem 1.2 is used by Lindenstrauss and Varjú [11] to study absolute continuity of self-similar measures defined by isometries of the Euclidean space described by matrices with algebraic coefficients."

## Methods and evidence
- Data / setting: pure mathematics. A connected compact simple Lie group G and a Borel probability measure μ on it. The algebraic case additionally fixes a basis U of Lie(G) and requires Ad g to be algebraic in it.
- Baselines: [[bourgain2012spectral]] for SU(d), [4] Bourgain–Gamburd for SU(2). Inputs are de Saxcé's product theorem [14], Tao's noncommutative BSG [15], Benoist–Quint's random-matrix theorem [3], Masser–Wüstholz's effective Nullstellensatz [12] and Tits [16].
- Evaluation: complete proofs, modulo the cited inputs. It flags an alternative route via Breuillard's superstrong approximation [7].
- Artifacts: none.

## Limitations and caveats
- No explicit constant: κ(μ), C₁(S), C₀(μ) and the flattening ε are all existential.
- **Remark 1 is false as stated (reviewer's finding, arXiv v1; not checked against the published version).** Since T_{μ*μ̌} = T_μ T_μ* is positive self-adjoint, r(T_{μ*μ̌}) = ‖T_μ‖². Remark 1 therefore claims r(T_μ) < 1 ⟺ ‖T_μ‖ < 1. The "if" direction is true (r ≤ ‖·‖). The "only if" direction fails.
  - Counterexample: μ = ½(δ_a + δ_b) with a ≠ b ∈ SO(3) algebraic and ⟨a,b⟩ dense. Then μ*μ̌ = ¼(2δ_e + δ_t + δ_{t⁻¹}) with t = ab⁻¹. Its support generates a cyclic group whose closure lies in a torus T_t. Any f ∈ L²_0 that is right-T_t-invariant (e.g. f(x) = φ(x·axis(t)) with φ ∈ L²_0(S²)) is fixed, so ‖T_μ‖ = 1.
  - Yet r(T_μ) < 1, by the reduction in Relevance (i) combined with Theorem 1.2 in the symmetric case.
  - The same μ is almost Diophantine while μ*μ̌ is not, since (μ*μ̌)^{*n} lives on a torus. So the route "almost Diophantine μ ⇒ almost Diophantine μ*μ̌" behind Remark 1 also fails.
  - The theorems still hold for non-symmetric μ, but through μ^{*n}*μ̌^{*n} for suitable n rather than μ*μ̌.
- The closing step of Lemma 2.9 ("spectral radius ... equal to the supremum of all RS(μ̂(λ))") is valid for symmetric μ, the only case in which it is used. It is not valid for arbitrary non-normal blocks.
- The abstract ("spectral gap property for dense subgroups generated by algebraic elements in any compact simple Lie group") matches Theorem 1.2. No claims_exceed_evidence.

## Relevance to the questions
- **(i) Notion.** The notion is the spectral radius r(T_μ|L²_0) < 1, exactly what EGF's correction C-30 asks for, and the theorem is stated without symmetry. The paper also proves gap ⟺ almost Diophantine, a quantitative non-concentration condition near proper subgroups. Implications between notions, for non-symmetric μ, all **reviewer's derivations, not in the paper**:
  1. ‖T_μ‖ < 1 ⇒ r(T_μ) < 1 always.
  2. The converse fails: for EGF's non-symmetric two-rotation family μ = ½(δ_a + δ_b), ‖P|L²_0‖ = 1 exactly, while r(P|L²_0) < 1 if a, b are algebraic and generate a dense subgroup. So no norm-based (one-step contraction) argument can prove C-30 for that family. A power P^n with ‖P^n‖ < 1 is required.
     - Concrete witness on S², for P f = α f∘a + (1−α) f∘b with any weight α ∈ (0,1): the degree-1 harmonic f(x) = ⟨x, u⟩, with u the axis of ab⁻¹, satisfies f∘a = f∘b, so ‖Pf‖ = ‖f‖. This is a test function, i.e. the upper-bound side: it certifies that the norm gap is 0.
  3. One-sided ⟨Pf,f⟩ ≤ c‖f‖² is the gap of the symmetrization (μ+μ̌)/2. It holds here by Bourgain–Gamburd but implies neither of the above.
  4. Reduction that rescues Theorem 1.2 for non-symmetric μ. Let K_n be the closed subgroup generated by supp(μ^{*n} * μ̌^{*n}) = S^n S^{−n}. Since xs(ys)⁻¹ = xy⁻¹, the K_n increase. Their union is normalized by S, because s·xy⁻¹·s⁻¹ = (sx)(sy)⁻¹, so its closure is a closed normal subgroup of the simple group G, hence equal to G. In SO(3), a classification of closed subgroups then gives some n with K_n = G. For two generators, n = 2 suffices when t = ab⁻¹ has infinite order: K_2 contains t and ata⁻¹, whose tori differ unless a and b both normalize T_t.
  5. The symmetric theorem applied to μ^{*n}*μ̌^{*n} gives ‖P^n‖² = ‖P^n (P^n)*‖ < 1, hence r(P) ≤ ‖P^n‖^{1/n} < 1.
  6. Compare [[varju2013random]], whose norm-gap reduction gap(μ̃*μ) ≥ gap(μ) ≥ gap(μ̃*μ)/2 is correct because it is stated for norms.
- **(ii) Constants.** None explicit. Constants depend on μ and on S, through the number field and the denominators q(S); the result gives existence only.
- **(iii) Computation.** No computation. The harmonic structure is useful for an estimator, though. The proof isolates finitely many "small" highest weights, each with r(μ̂(λ)) < 1 by adaptedness, and controls all large weights uniformly through dim V_λ ≥ c‖λ‖ and flattening. A certified estimator would compute the small blocks (an upper bound on the norm of each block, i.e. a gap lower bound per block) and would need an *explicit* large-λ tail bound. This paper proves one exists but does not provide it.
- **(iv) Lean.** A named Prop better suited to EGF (b) than the SU(d) form, because algebraicity is stated on the SO(3) matrix itself (Ad g for SO(3) is the standard 3-dimensional representation up to basis). Statement: G = SO(3); μ = Σ α_i δ_{g_i} a finitely supported probability measure with g_i ∈ SO(3) having algebraic entries and ⟨supp μ⟩ dense. Conclusion: r(T_μ|L²_0(SO(3))) < 1. For μ symmetric, the Prop can be stated in the self-adjoint norm form ∃ ε > 0, ‖T_μ f‖ ≤ (1−ε)‖f‖ on L²_0. The non-symmetric case then follows inside Lean by the reduction in (i).
  - That reduction needs Gelfand's formula, in Mathlib as `spectrum.gelfand_formula`, or just r ≤ ‖T^n‖^{1/n}. It also needs ‖T‖² = ‖TT*‖ (C*-identity, `CStarRing`), and a group-theoretic lemma: K_n is dense for some explicit n. For two given rotations the lemma can be checked concretely, e.g. that ab⁻¹ has infinite order and that a does not preserve its axis.
  - Passing from L²_0(SO(3)) to L²_0(S²) is a restriction to the right-SO(2)-invariant subspace, which only lowers norms and spectral radii of the restricted operator.

## Contradictions and tensions
- [C: vs parzanchevski2017super] Parzanchevski–Sarnak §5.1 exhibit, on L²_0(PU(2)) = L²_0(SO(3)) (a compact simple G), a non-symmetric finitely supported measure with r(T_μ|L²_0) = 1/√k < 1 but ‖T_μ|L²_0‖ = 1, i.e. r(T_μ T_μ̌) = 1. That is a published counterexample to the "only if" half of Remark 1, independent of the reviewer's ½(δ_a + δ_b) example.
- [[bekka2015spectral]] (reviewer's extension there) finds the same norm-1 / radius-<1 split for the affine {S, T} family on 𝕋². Same phenomenon on a non-compact-group action.
- [C: vs varju2013random] Varjú reduces non-symmetric to symmetric through norms (gap(μ̃*μ) vs gap(μ)), which is correct. Benoist–de Saxcé reduce through spectral radii (Remark 1), whose "only if" half is false (see Limitations). The two papers do not contradict each other on any theorem, only on the validity of this reduction step.
- [[bourgain2012spectral]] proves the symmetric norm form for SU(d). This paper generalizes it to every compact simple G, with the gap stated as a spectral radius. They agree on the symmetric case.
- [[gamburd1999spectra]] (Kesten, §4) shows a gap requires non-amenable Γ_z. This paper uses Kesten in the same way, for finite H ∩ Γ in Proposition 3.2. Consistent.

## Open questions
- Is every adapted μ on a compact simple G almost Diophantine (equivalently, does it have a gap)? The paper conjectures yes. It is open, and the algebraic hypothesis is the only known route.
- Does the published (Inventiones) version of Remark 1 differ from arXiv v1? Check before citing the non-symmetric case.
- Explicit κ(μ) and C₁(S) for concrete families such as EGF's: is any effective version available, for instance via Breuillard's superstrong approximation [7] or Lindenstrauss–de Saxcé [10]?

## Leads for next round
- term: "almost Diophantine measure"; "adapted measure"; "transience of closed subgroups"; "proximal strongly irreducible representation over a local field"; "effective arithmetic Nullstellensatz"; "discretized product theorem"; "superstrong approximation".
- cited: [14] N. de Saxcé, A product theorem in simple Lie groups (GAFA 2015); [13] de Saxcé, Trou dimensionnel dans les groupes de Lie semisimples compacts via les séries de Fourier (J. Anal. Math. 2013) — the high-multiplicity lemmas; [3] Benoist–Quint, Random walks on reductive groups (book); [7] Breuillard, Approximate groups and superstrong approximation (2014); [10] Lindenstrauss–de Saxcé, Hausdorff dimension and subgroups of SU(2); [11] Lindenstrauss–Varjú, Random walks in the group of Euclidean isometries and self-similar measures; [12] Masser–Wüstholz (effective Nullstellensatz); [8] Kesten 1959.
- author: N. de Saxcé, Y. Benoist, J.-F. Quint, E. Breuillard, P. Varjú, E. Lindenstrauss.
- next round: search for "spectral gap non-symmetric measure compact group spectral radius" and for "random walk non-symmetric spectral gap norm versus spectral radius", to see whether the Remark-1 issue is discussed anywhere.
