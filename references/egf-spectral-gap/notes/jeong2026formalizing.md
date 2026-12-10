# jeong2026formalizing — Formalizing Flag Algebras in Lean

Gyeongwon Jeong, Seonghun Park, Jihoon Hyun, Sang-il Oum, Hongseok Yang
arXiv 2026 (v2, 14 Oct 2026, cs.LO) · arXiv:2607.23500 · `pdf/jeong2026formalizing.pdf`

**Tier: T3** — unreviewed preprint, but with a public, Software-Heritage-archived Lean artifact (tag v1.0) whose theorems are kernel-checked and axiom-audited, timings over five runs, and a paper-to-declaration table. The peer-review factor is missing, and nobody else in this KB has reproduced it; that is what keeps it below T2. Its claims about its own Lean code are as checkable as a paper's claims can be.
**Relevance: 3** — Q4 (the closest existing template for a Lean 4 checker of "cI − B ⪰ 0": an exact rational LDLᵀ lemma, the ℚ → ℝ cast inside it, kernel `decide +kernel` evaluation, an explicit trust boundary, and a reflection layer joining computable data to specification-level definitions); Q3 (which side such a certificate gives).
**Read:** full text: §§1, 4–5, 7, 9–11, Appendices A–B in full; §§2–3, 6, 8 (flag-algebra theory, lower bounds, ensemble meta-theory) read for structure only.

## Summary
The paper formalizes Razborov's flag-algebra method for finite simple graphs in Lean 4 on Mathlib. It has three layers. A specification layer holds flags, densities, the quotient algebra, positive homomorphisms, random extensions and the downward operator. A reflection layer holds computable graph representations with adequacy theorems tying them to the specification. A tactic (`flag_certificate`) reads a Flagmatic SDP certificate and builds a Lean proof of the density bound. Positive semidefiniteness of each certificate matrix is proved through a single library lemma, `posSemidef_real_of_LDLt`. It takes an exact rational factorization M = L·diag(d)·Lᵀ with d ≥ 0, checked by `decide +kernel`, and concludes that the real cast of M is PSD. The PSD fact is then consumed by a lemma that adds the downward quadratic form to an inequality. All seven certificates are checked entirely in the kernel, so they depend only on the three standard axioms; the two largest needed a bit-mask graph encoding to get there. Matrix sizes are small (blocks of dimension at most 8); run time is dominated by combinatorial density identities, not by the PSD checks.

## Key points
- [V] Scope and trust claim: a Lean 4 formalization built on Mathlib, plus a tactic turning SDP certificates into Lean proofs. "The certificate serves only as candidate data; Lean checks every fact the proof uses." (Abstract)
- [V] **The PSD lemma** (§5.2): `theorem posSemidef_real_of_LDLt {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℚ} {d : Fin n → ℚ} (hd : ∀ i, 0 ≤ d i) (hM : M = L * Matrix.diagonal d * Lᵀ) : (ratMatrixToReal M).PosSemidef`. It lives at `Automation/Matrix/PosSemiDef.lean:73` in the artifact (Table 4; the attribution of that location to this lemma comes from the row order of the scrambled table, so it is [P]).
- [P] Reader's note: the lemma's hypotheses do not require L to be triangular or unit. Any rational L with nonnegative d suffices. The tactic happens to produce a square, unit lower-triangular L (§5.2).
- [V] **Where the cast happens**: "The entrywise Q-to-R cast, written ratMatrixToReal, happens inside the lemma, so the factorization itself stays in exact rational arithmetic." (§5.2)
- [V] Checking: both hypotheses become concrete decidable statements about literals, d ≥ 0 entrywise and an equality of finite matrices over ℚ. `decide +kernel` evaluates them; "no eigenvalue or floating-point calculation enters." A wrong L or d is rejected (§5.2).
- [V] **Trust boundary**: the reconstruction of M_t from the certificate is not verified, "but it cannot affect validity: the matrix proved positive semidefinite is the one used in Part 4, and a wrong matrix makes the final calculation fail." Neither the certificate nor the tactic is trusted; tactic failures only leave the proof incomplete (§5.2, §5.3).
- [V] Certificate format: Flagmatic stores rational Q′_t, R_t with M_t = R_t Q′_t R_tᵀ (R_t possibly rectangular, Q′_t a smaller symmetric matrix chosen positive definite). The authors instead re-certify each M_t with their own LDLᵀ witness (§5.2). The numerical SDP output is converted to exact rationals by Flagmatic, outside Lean (§5.1).
- [V] Consumer lemma: `forbidLEWith_add_QuadraticForm` takes `(M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef)` and adds the downward quadratic form vᵀMv to the right side of an inequality (§5.2). The real PSD fact is the interface between the certificate and the mathematics.
- [V] Kernel vs native: `decide +kernel` "adds nothing to what must be trusted, but it is slow"; `native_decide` "also trusts Lean's compiler" (§4.4). All seven certificate files are checked by `decide +kernel`, and the final theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (§5.3, App. A).
- [V] Matrix sizes: Mantel has a single 2 × 2 block. The Erdős pentagon certificate has three blocks of dimensions 8, 6 and 5. The K5-free and C5-free edge-density certificates each have four 8 × 8 blocks (§5.4).
- [V] Where the cost is: the pentagon certificate needs 2,832 pair-density identities, and the K5- and C5-free ones 10,332 and 8,172. For the last two, kernel evaluation on the edge-set representation "did not finish in acceptable time" (at first only `native_decide` worked). A bit-mask encoding (a graph as one natural number) brought them into the kernel (§4.4, §9).
- [V] Timings (App. A, Table 3): Lean 4 v4.27.0, Intel Core i7-14700K (20 cores), 64 GB RAM, Windows 11. Median of five runs per whole file: Mantel 16.0 s; pentagon 2659 s; K5-free 1583 s; C5-free 1062 s. Peak RAM 42.3, 29.5 and 26.7 GB for the last three. The range is within 4.1% of the median. [P] Each time covers the whole file (enumeration, density lemmas, PSD checks, expansion, main theorem). **The PSD checks are not timed separately**, so the paper gives no budget for the LDLᵀ check alone.
- [V] Full build: 157 minutes from a clean state with Mathlib prebuilt (8,083 build jobs), peak 43.3 GB for a single file (App. B).
- [V] Pins: Lean 4 v4.27.0 and Mathlib commit a3a10db0e9d6 (tag v4.27.0) (App. B).
- [V] Size: 197 files, 75,740 lines in total (Table 5). [P] The certificate-checking component is 18 files, 3,935 lines (Table 5, read by column).
- [V] Reflection pattern: a computable program paired with an adequacy theorem saying its output agrees with the abstract definition. A specification-level goal is rewritten with the adequacy theorem and closed by `decide +kernel` (§4, §4.2). This follows Cohen et al.'s refinement methodology (§9).
- [V] Other Lean 4 certificate work named (§10):
  - Morrison's `sos` tactic (github.com/leanprover/sos): an external SDP solver gives a floating-point Gram matrix, which is rounded to rationals and verified "through a rational LDL⊤ factorization, the same check that we apply".
  - Davey et al.'s local flag algebras record the SDP-certificate and literature bridges "as named assumptions".
  - Spiegel's computational flag algebras in Lean (ongoing).
- [V] Side of the bound in their setting: "The certificate establishes only the upper bound" (the Turán-density upper bound); lower bounds need separate constructions (§5.4).
- [V] Limits: the cost "grows quickly with the host size". The certificates use hosts on at most five vertices, and the next goal is hosts on eight vertices (§9, §11).
- [V] AI assistance: most metaprogramming (generation commands, the certificate tactic, the certificate-file script) was developed with Claude Code (Use of AI Assistance).

## Verified quotes
> "We formalize the method for finite simple graphs in Lean 4, building on Mathlib." — §Abstract

> "On top of this theory, we build verified computation of flag densities and a tactic that turns certificates found by semidefinite programming into Lean proofs. The certificate serves only as candidate data; Lean checks every fact the proof uses." — §Abstract

> "All density theorems reported here depend only on the standard axioms of Lean’s logic." — §Abstract

> "This is the idea of reflection: for each such operation, a program that carries out the calculation, paired with a theorem saying that the program’s output agrees with the abstract definition." — §4

> "Evaluation by decide +kernel happens inside Lean’s kernel and adds nothing to what must be trusted, but it is slow. The faster alternative, native decide, compiles the computation to native code and therefore also trusts Lean’s compiler." — §4.4

> "For the two largest, which need 10,332 and 8,172 pair-density identities, kernel evaluation with this representation did not finish in acceptable time, so these certificates could at first be checked only with native decide." — §4.4

> "The idea is to represent a graph by a single natural number, on which the kernel computes much faster than on finite sets of edges." — §4.4

> "The permutations are found outside Lean by an unverified script and only checked by the kernel." — §4.4

> "An SDP solver finds numerical matrices satisfying these conditions, after which Flagmatic converts them into exact rational matrices." — §5.1

> "For each SDP block, the certificate stores rational matrices Q′t and Rt with Mt = Rt Q′t Rt⊤ , where Rt may be rectangular and Q′t is a smaller symmetric matrix." — §5.2

> "Our verification uses a different, equally elementary witness. Every PSD obligation is discharged through one library lemma, based on an exact rational LDL⊤ factorization:" — §5.2

> "theorem posSemidef_real_of_LDLt {n : N} {M L : Matrix (Fin n) (Fin n) Q} {d : Fin n → Q} (hd : ∀ i, 0 ≤ d i) (hM : M = L * Matrix.diagonal d * L⊤ ) : (ratMatrixToReal M).PosSemidef := ..." — §5.2

> "The entrywise Q-to-R cast, written ratMatrixToReal, happens inside the lemma, so the factorization itself stays in exact rational arithmetic." — §5.2

> "To use it, the tactic reconstructs Mt from Q′t and Rt , computes a factorization Mt = Lt diag(dt )L⊤ t with Lt square and unit lower triangular" — §5.2

> "Both hypotheses of the lemma are then concrete decidable statements about literals, the non-negativity of every entry of dt and an equality of finite matrices over Q, and decide +kernel has the Lean kernel evaluate them; no eigenvalue or floating-point calculation enters." — §5.2

> "An Lt or dt that does not factor Mt is therefore rejected. The reconstruction of Mt from the certificate is not itself verified, but it cannot affect validity: the matrix proved positive semidefinite is the one used in Part 4, and a wrong matrix makes the final calculation fail." — §5.2

> "(M : Matrix (Fin n) (Fin n) R) (hM : M.PosSemidef) (v : FlagAlgebraVec σ n)" — §5.2

> "Neither the certificate nor the tactic that reads it is trusted for the validity of the result." — §5.3

> "The custom tactics are unverified programs, and their dependence on the shape of elaborated expressions affects robustness, but a tactic failure only leaves the proof incomplete." — §5.3

> "The final theorems therefore depend only on the three standard axioms of Lean’s logic, propext, Classical.choice, and Quot.sound." — §5.3

> "Mantel is a hand-checkable baseline: its single 2 × 2 SDP block is the square of Example 2.10. The Erdős pentagon certificate has three blocks, of dimensions 8, 6, and 5, and the K5 - and C5 -free edge-density certificates each use four blocks of 8 × 8 matrices." — §5.4

> "The certificate establishes only the upper bound." — §5.4

> "Our separation follows the refinement methodology of Cohen et al. [6], and it appears independently in the concurrent formalization of local flag algebras [7], which likewise separates a noncomputable specification from a computable representation." — §9

> "At that size, the enumeration of Section 4.3 and the bit-mask encoding of Section 4.4 keep the finite identities manageable: the Erdős pentagon certificate needs 2,832 pair-density identities, and the K5 -free and C5 -free edge-density certificates need 10,332 and 8,172, all evaluated in the kernel." — §9

> "The cost grows quickly with the host size." — §9

> "Their formalization machine-checks the new bounds of both papers, while recording the steps that bridge to SDP certificates and to cited literature, required by some bounds, as named assumptions documented result by result." — §10

> "Morrison’s sos tactic in Lean 4 [24] uses an external semidefinite solver to find a floating-point Gram matrix, rounds it to rational data, and verifies the resulting sums-of-squares decomposition through a rational LDL⊤ factorization, the same check that we apply to the matrices of a flag-algebra certificate." — §10

> "The most immediate is to verify larger certificates, up to hosts on eight vertices, the largest that Flagmatic 1.5 supported for graphs." — §11

> "Most of the metaprogramming, including the generation commands of Section 4.3, the certificate-checking tactic of Section 5, and the script that writes the certificate files, was developed with the help of Claude Code." — §Use of AI Assistance

> "Table 3 reports compilation time and peak memory for the seven certificate files of Section 5.4, compiled with Lean 4 (v4.27.0) on an Intel Core i7-14700K (20 cores) with 64 GB of RAM under Windows 11." — §A

> "Each measurement covers the complete source file: flag enumeration, generation of the pair-density and multiplication lemmas, the PSD checks of the certificate, the objective expansion, and the main theorem." — §A

> "The table reports the median time and the range of the five runs." — §A

> "16.0 15.9 75.9 133.4 2659 1583 1062" — §A, Table 3, Time (s) column

> "42.3 29.5 26.7" — §A, Table 3, RAM (GB) column, last three rows

> "The artifact pins Lean 4 v4.27.0 in lean-toolchain and Mathlib at commit a3a10db0e9d6 (tag v4.27.0) in lake-manifest.json." — §B

> "From a clean state with Mathlib prebuilt, this sequence took 157 minutes on the machine of Section A (8,083 build jobs), with a peak of 43.3 GB for a single file." — §B

> "Automation/Matrix/PosSemiDef.lean:73" — §B, Table 4

> "Total 197 75,740 2,533 1,235" — §B, Table 5

## Methods and evidence
- Data / setting: Lean 4 v4.27.0, Mathlib a3a10db0e9d6. Seven Flagmatic certificates (host sizes N ∈ {3, 4, 5}, 1–4 SDP blocks, forbidden graphs K3, K4, K5, C5), used as produced, with no minimisation of blocks or dimensions.
- Baselines: none in the benchmarking sense. Correctness is by kernel check. Most bounds have classical proofs (Turán), and the authors use them as tests of increasing size.
- Evaluation: whole-file compile time and peak memory, median and range over five runs per file (range ≤ 4.1% of the median); whole-library build time once. No separate timing of the PSD (LDLᵀ) step.
- Artifacts: github.com/taeyool/lean-flag-algebras-release, tag v1.0, commit 439d3e64e02f, Apache 2.0, Software Heritage archived. Paper-to-declaration table (Table 4). No `sorry`, no axiom declarations; axiom checks list only the three standard axioms.

## Limitations and caveats
- The PSD obligations are tiny (≤ 8 × 8, rational entries produced by Flagmatic). The paper says nothing about how the kernel `decide` check of M = L·diag(d)·Lᵀ scales with dimension or with the bit size of the rationals. A spectral-gap block for S² at degree ℓ has dimension 2ℓ + 1, and a torus box has dimension (2R + 1)² − 1. Both are well past what was tested.
- The lemma is stated over ℚ only. Blocks of EGF's ±π/4 rotations on S² have entries in ℚ(√2), and complex Fourier blocks with translations have root-of-unity phases. Either the lemma is generalised (another exactly computable ordered field, or complex Hermitian matrices), or a rational enclosure is certified and a perturbation lemma added (reader's assessment).
- The certified statement is PSD (non-strict). Exact arithmetic means no margin is needed, unlike the floating-point route of [[martindorel2016reflexive]]. The catch is that a near-singular certificate must still be rounded to an *exactly* PSD rational matrix; Flagmatic does this outside Lean (§5.1).
- `Matrix.PosSemidef` changes between Mathlib versions. The KB's Mathlib inventory notes that lean-egf's pin is finsupp-based, so the lemma's proof may need adapting (reader's assessment; not checked against the artifact).
- Abstract versus body: the abstract's claims (kernel-checked, standard axioms only, the certificate as untrusted data) match §5.3 and App. B. The one unverified component, the reconstruction of M_t, is disclosed and argued harmless. No overclaim found.
- Unreviewed preprint (v2, October 2026); the meta-theory of §8 was autoformalized and its full proofs are deferred to a companion paper. Neither affects the PSD machinery.

## Relevance to the questions
- **(i) Notion.** None; the paper is about PSD matrices in flag algebras. Reader's translation: for a finite symmetric block B (the symmetrisation (P + P*)/2 on an invariant finite-dimensional subspace), an exact certificate cI − B = L·diag(d)·Lᵀ, d ≥ 0, is a certificate of the **one-sided** bound ⟨Bf, f⟩ ≤ c‖f‖² on that block, i.e. EGF's `HasBGSpectralGap` notion restricted to it.
  - The two-sided bound needs a second certificate for cI + B.
  - In a non-orthonormal basis with Gram matrix G and P-matrix M on an invariant subspace, the norm needs c²G − MᵀGM ⪰ 0.
  - None of these bounds the spectral radius of a non-normal block.
- **(ii) Constants.** None for spectral gaps.
- **(iii) Computation.** An exact rational LDLᵀ is checked in the kernel; floating point never enters the proof. **Side:** it certifies PSD exactly, so for cI − B it gives λ_max(B) ≤ c, a certified **lower bound on the gap of the blocks checked**.
  - On S² the degree-ℓ blocks are P-invariant (P = ⊕ P_ℓ). A certificate for ℓ ≤ L gives a full lower bound min(1 − c, tail) only together with an analytic tail bound for ℓ > L, which is still Gap 3 of round 1.
  - On T² a box of Fourier modes is not P-invariant (A^{−T} moves frequencies out), so a box certificate bounds nothing about the full operator from below.
  - Test vectors inside any block give upper bounds on the gap (reader's derivation, [P]).
- **(iv) Lean.** What a lean-egf estimator can take, and what it must build.
  - **Reuse the lemma shape verbatim.** Hypotheses: d ≥ 0 and the matrix identity, both decidable over an exactly computable field. Conclusion: PSD of the cast to ℝ. Then a consumer lemma: "PSD ⇒ quadratic-form inequality on the span". Here that would be `(c • G − B).PosSemidef → ∀ f ∈ span, ⟨P f, f⟩ ≤ c ‖f‖²`, provable from Mathlib's `Matrix.PosSemidef`, `posSemidef_iff_dotProduct_mulVec` and the L² inner product. Mathlib's `LDL` only decomposes a matrix already known PosDef (inventory §5), so this certifying converse is new code. It is short and elementary.
  - **Reuse the trust architecture.** An untrusted script (Python or Julia SDP / LDL) emits literals. The tactic inserts them. `decide +kernel` checks them. The matrix reconstruction can stay unverified as long as the matrix proved PSD is syntactically the one consumed downstream.
  - **Reuse the reflection pattern.** A computable block matrix plus an adequacy theorem stating that it is the matrix of P on the block. On S², reader's derivation [P]: polynomials of degree ≤ L restricted to S² form a rotation-invariant space (= ⊕_{ℓ≤L} H_ℓ). The Gram matrix of monomials is rational, since E[x^{2a}y^{2b}z^{2c}] = (2a−1)!!(2b−1)!!(2c−1)!!/(2a+2b+2c+1)!! for the uniform probability on S². The ±π/4 rotations act with entries in ℚ(√2). So the blocks are exact without Wigner-D matrices, which Mathlib lacks.
  - **Must build:** (a) the generalisation of the lemma to ℚ(√2), or rational enclosures plus a perturbation lemma (λ_max(B) ≤ λ_max(B̃) + ‖B − B̃‖, which follows from Rayleigh quotients without min-max); (b) the L²₀ setting and P as an operator (inventory gaps 1–2); (c) the tail beyond the truncation, which no source supplies.
  - **Performance budget.** Unknown beyond 8 × 8. The paper's evidence is that the kernel is fast enough for small rational matrices and that representation choice (one natural number instead of a Finset) decided feasibility for large finite computations. Budget a representation-engineering step before blocks of dimension ~100.

## Contradictions and tensions
- **Confirms round 1** (round-1 summary Q3.4 and the [[martindorel2016reflexive]] note (iv)), which suggested, as an unsourced reader's derivation, that "in Lean, an exact rational LDLᵀ is the simpler route". This paper and Morrison's Lean 4 `sos` tactic (§10) do exactly that. The suggestion is now `[V]` as Lean practice, at small sizes.
- **Answers an open question of [[netzer2014kazhdan]]** (whether QᵗQ could be replaced by an exact LDLᵀ with a nonnegative rational diagonal). Yes, and Lean 4 code does it. Notably, Flagmatic already supplies a structurally PSD factorization R Q′ Rᵀ, and the authors still re-certify with LDLᵀ (§5.2).
- **Tension with [[martindorel2016reflexive]]**, not a contradiction. Martin-Dorel–Roux argue that exact rational verification can blow up and use floating-point Cholesky with a proved error bound (margin required). Jeong et al. stay exact (no margin). Their matrices are ≤ 8 × 8, too small to test the blow-up claim, so the choice for EGF block sizes is open.
- **Contrast with [[kaluba2018certifying]]**, which absorbs a residual using interval arithmetic. Here there is no residual, because the matrix proved PSD is exactly the matrix used. A spectral-gap estimator whose block entries are irrational (√2) would reintroduce a residual, and then Kaluba–Nowak's or Martin-Dorel–Roux's absorption step is needed.
- **Confirms the inventory** (`mathlib-inventory.md` §5): Mathlib's `LDL` decomposes but does not certify. The certifying lemma lives in this external repository, not in Mathlib.
- **Confirms the `native_decide` trust caveat** in the [[martindorel2016reflexive]] note (iv): the authors removed `native_decide` everywhere to keep only the standard axioms (§4.4; Acknowledgments).

## Open questions
- How does `decide +kernel` on M = L·diag(d)·Lᵀ scale with n and with denominator size? Morrison's `sos` repository may report sizes; this paper does not.
- Is `posSemidef_real_of_LDLt` stated for an arbitrary ordered field with a cast, or for ℚ only? The paper shows ℚ. Would a ℚ(√2) version be decidable in the kernel at acceptable cost?
- Could the "named assumptions" practice of Davey et al. (§10) be checked against lean-egf's named-Prop convention? It is the same design, applied there to SDP bridges.
- For non-symmetric EGF blocks, is it better to certify the symmetrisation (one-sided), the Gram form c²G − MᵀGM (norm), or a Lyapunov form (radius)? All three are PSD checks of the same kind.

## Leads for next round
- term: proof by reflection / adequacy theorem; `decide +kernel` vs `native_decide`; bit-mask encoding for kernel evaluation; exact rational LDLᵀ certificate; refinement methodology; named assumptions for SDP bridges.
- cited: [24] K. Morrison, "Harrison's sum-of-squares decision procedure for nonlinear real arithmetic in Lean 4", github.com/leanprover/sos, commit fb7ae4176090 (26 Aug 2026), the Lean 4 SOS/LDLᵀ checker; [7] Davey–Hurley–de Joannis de Verclos–Kang–Volec, "Local flag algebras", arXiv:2607.12461 (Lean formalization with named assumptions); [29] C. Spiegel, "Computational flag algebras in Lean" (talk, 2 June 2026); [6] Cohen–Dénès–Mörtberg, "Refinements for free!" (CPP 2013); [16] Harrison, "Verifying nonlinear real formulas via sums of squares" (TPHOLs 2007); [30] Subercaseaux et al., empty hexagon number (ITP 2024, Lean, certificate checking); [11] C. Freer, Graphons in Lean 4; [19] Jeong et al., tetrahedron Turán density, arXiv:2609.27495 (a larger certificate, possibly a later scaling data point).
- author: Hongseok Yang, Sang-il Oum (KAIST/IBS); Kim Morrison (Lean FRO); Christoph Spiegel; Jan Volec.
