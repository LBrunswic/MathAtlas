# martindorel2016reflexive — A reflexive tactic for polynomial positivity using numerical solvers and floating-point computations

Érik Martin-Dorel, Pierre Roux
CPP 2017 (6th ACM SIGPLAN Conf. on Certified Programs and Proofs), pp. 90–99, 2017 (the KB lists 2016) · doi:10.1145/3018610.3018622 · HAL hal-01510979 · `pdf/martindorel2016reflexive.pdf` (author version)

**Tier: T2** — peer-reviewed (CPP). Released Coq development (ValidSDP) and OCaml oracle (OSDP). Benchmarked against five other tools. The core soundness lemma (Rump 2006, Cor. 2.4) was formalized earlier (Roux 2016). Not independently replicated within this KB.
**Relevance: 2** — Q3/Q4: the template for checking a floating-point Cholesky (PSD) certificate inside a proof assistant with a rigorous rounding-error bound, and so for certifying a one-sided Rayleigh bound on a finite symmetric block. It says nothing about spectral gaps themselves.
**Read:** full text, including Table 1 (garbled in the text extraction; columns not reliably attributable).

## Summary
Polynomial positivity is relaxed to sum-of-squares: p = zᵀQz with Q ⪰ 0, where Q is found by an untrusted floating-point SDP solver. The solver's Q satisfies the linear constraints only up to δ. Instead of rounding Q to an exact rational solution, which is costly because rational coefficients blow up, the method checks three things: that p's monomials lie in the monomial base; a bound δ on the coefficient mismatch; and that Q − sδI is positive *definite*. By Property 1 this last condition makes Q + E ⪰ 0 for every perturbation E with |E_ij| ≤ δ, so p is SOS. Positive definiteness is checked by a floating-point Cholesky factorization of a matrix whose diagonal is lowered by an explicit constant c (Rump 2006, Cor. 2.4): if the floating-point Cholesky succeeds, the exact matrix is positive definite. All of this is formalized in Coq (Mathcomp matrices, Flocq floating-point, SsrMultinomials), refined to executable code with CoqEAL, and packaged as a reflexive tactic `validsdp`. Solvers (CSDP, SDPA, Mosek) are untrusted oracles. The tactic proves benchmarks that rational-arithmetic tools cannot, but runs 10–50× slower than the native OCaml checker because floats are emulated.

## Key points
- [V] Main idea: floating-point over-approximations can give proofs much more cheaply than exact rational rounding, whose rational coefficients may blow up; rounding errors must be formally accounted for (Abstract, §1).
- [V] Validation method (§2.4): (1) symbolic check that p's monomials lie in the base zᵀz; (2) bound δ on the mismatch between p's coefficients and those of zᵀQz (done in rational arithmetic in the Coq development); (3) check Q − sδI ⪰ 0 (established by proving positive definiteness), where s is the size of Q. Total cost is Θ(s³) floating-point operations, small compared with the SDP solve.
- [V] Property 1 (`posdef_check_itv_correct`): if Q − sδI is PSD then Q + E is PSD for every E with |E_ij| ≤ δ (§2.4.2). Reader's note: this is the Gershgorin-type perturbation step that turns an approximate certificate into an exact one.
- [V] Theorem 1 = Rump 2006, Cor. 2.4 (`corollary_2_4_with_c_upper_bound`): for a floating-point format with relative error ε and absolute (underflow) error η, and 2(s+2)ε < 1, if M is symmetric with nonnegative diagonal and M̃ equals M off the diagonal with M̃_ii ≤ M_ii − c, where c := ((s+1)ε/(1−(2s+2)ε))·tr(M) + 4(s+1)(2(s+2) + max_i M_ii)η, then success of the floating-point Cholesky of M̃ implies M is positive definite (§2.4.2; formula partly garbled, read from the display).
- [V] Binary64 constants: ε = 2⁻⁵³ (≈ 10⁻¹⁶), η = 2⁻¹⁰⁷⁵ (≈ 10⁻³²³). For s ≤ 1000 and entries of order 1, c ≤ 10⁻¹⁰, negligible against sδ ≈ 1000 × 10⁻⁸ = 10⁻⁵ (Remark 3).
- [V] The method only proves inequalities that hold with a margin (p + ε < q). This is inherent in floating-point rounding (§1.1). It is also incomplete: it may fail even when p is SOS, if Q is too near the boundary of the PSD cone (Remark 5, Fig. 1).
- [V] Skeptical architecture: OCaml (OSDP, 6.2 kloc OCaml + 1.2 kloc C) and the SDP solvers are untrusted oracles. The Coq Boolean checker `soscheck_eff_wrapup` is proved correct, and its `true` implies 0 ≤ p (§4.1–4.2).
- [V] Size of the Coq development: 13.6 kloc in total, of which 5.1 kloc is the Cholesky proof (from Roux 2016), 3.0 kloc the executable refinement, 1.3 kloc the refinement of CoqInterval floats, 2.2 kloc multivariate polynomials and 2.0 kloc the tactic (§4.3).
- [V] Performance: ValidSDP commonly costs 10–50× the OCaml checker, mostly because emulated floating-point arithmetic is about three orders of magnitude slower than hardware. Native floats in the Coq kernel could give one or two orders of magnitude (§5). `native_compute` was slower than `vm_compute` here, because the large Q matrices had to be compiled as source (§5).
- [V] Benchmarks: global-optimization problems, Flyspeck 6-variable inequalities, and loop-invariant problems, run with a 900 s limit on a Core i5-4460S at 2.9 GHz (Table 1, §5). [P] The text extraction of Table 1 is too garbled to attribute timings to columns reliably; no per-problem number is reused here.

## Verified quotes
> "However, this verification often turns out to be very costly, as rational coefficients may blow up during computations." — §Abstract

> "Nevertheless, overapproximations with floating-point arithmetic can be enough to obtain proofs at a much lower cost." — §Abstract

> "In contrast, the tactic presented in this paper will usually only be able to prove inequalities satisfied within some margin (i.e., inequalities p < q such that p + ε < q holds for some ε > 0). This is inherent in the floating-point arithmetic roundings." — §1.1

> "Property 1 (posdef_check_itv_correct in Coq). For any Q ∈ Rs×s and δ ∈ R, if" — §2.4.2

> "then for any E ∈ {M | ∀i, j, |Mi,j | ≤ δ}," — §2.4.2

> "Thus, we are left having to prove that a given matrix Q − sδI is positive semidefinite instead of Q itself. We use a Cholesky decomposition to do so." — §2.4.2

> "If M is not positive semidefinite, the Cholesky decomposition fails by attempting to take the square root of a negative value. The execution of the algorithm requires Θ(s3 ) arithmetic operations." — §2.4.2

> "Theorem 1. (Rump 2006, Corollary 2.4) (corollary_2_4_with_c_upper_bound in Coq) Assume a floating-point format F with relative error ε and absolute error η." — §2.4.2

> "then if the floating-point Cholesky decomposition of" — §2.4.2

> "For instance, for the IEEE754 (IEEE Computer Society 2008) binary64 format with rounding to nearest5 , ε = 2−53 (≃ 10−16 ) and η = 2−1075 (≃ 10−323 )." — §2.4.2, Remark 3

> "Moreover, for typical values (s ≤ 1000 and elements of M of order of magnitude 1), c ≤ 10−10 . This is negligible in front of sδ ∼ 1000 × 10−8 = 10−5 which means that the incompleteness of this positive-definiteness check is not an issue in practice." — §2.4.2, Remark 3

> "Thus, the whole validation method takes Θ(s3 ) floating-point operations which in practice constitutes a very small overhead compared to the time taken by the SDP solver to compute Q." — §2.4.2

> "Of course, this method is incomplete (c.f., Figure 1) and may fail to provide a proof even when a polynomial is actually SOS." — §2.4.2, Remark 5

> "The proof of Theorem 1 was already formalized in Coq in a previous work (Roux 2016)." — §2.4.2, Remark 4

> "The Coq proofs of the results presented in this section rely on the Mathcomp library (Gonthier et al. 2008) for matrices, on the Flocq library (Boldo and Melquiond 2011) for the formalization of floating-point arithmetic and on SsrMultinomials (Bernard et al. 2016) for multivariate polynomials." — §2.5

> "It is worth noting that all this OCaml code and the underlying SDP solvers are only used as untrusted oracles, just making the main proof ingredients available to the formally verified Coq tactic discussed in the remainder of this section." — §4.1

> "It amounts to 13.6 kloc, that can be decomposed as 5.1 kloc for the proof of the Cholesky decomposition algorithm (borrowed from (Roux 2016))," — §4.3

> "The table then indicates that our Coq tactic commonly incurs a factor ten to fifty overhead." — §5

> "However, most of this overhead comes from the emulation of floating-point arithmetic that is typically three orders of magnitude slower than native operations performed by the hardware floating-point unit." — §5

> "Finally, one can notice that all computations in our tactic are performed with the vm_compute instead of the more recent native_compute mechanism (Boespflug et al. 2011)." — §5

> "Table 1 presents the results on a Core i5-4460S CPU clocked at 2.9 GHz." — §5

> "“—” indicates either that a tool is not applicable or that it failed to produce a proof within the time limit (900 s)." — §5, Table 1

## Methods and evidence
- Data / setting: Coq 8.5; Mathcomp, Flocq, SsrMultinomials, CoqEAL (refinement), BigQ, CoqInterval floats emulated as binary64 (no overflow), FMapAVL; external SDP solvers CSDP, SDPA(-GMP/-DD), Mosek through OSDP.
- Baselines: PVS/Bernstein, Monniaux–Corbineau 2011 (not verified), NLCertify (verified and unverified), HOL Light/Taylor (Solovyev–Hales), and OSDP itself (unverified, same algorithm).
- Evaluation: wall-clock times on about 40 benchmarks (n ≤ 8 variables, degree ≤ 30) with a 900 s limit. Includes known-false benchmarks, where failure is the expected result. Single run, no variance reported.
- Artifacts: ValidSDP Coq development (sourcesup.renater.fr/validsdp) and OSDP (cavale.enseeiht.fr/osdp).

## Limitations and caveats
- Margin required: only strict inequalities with slack can be proved. A spectral bound would have to be certified as c > λ_max + margin, not sharply.
- Incomplete near the PSD-cone boundary. Bad conditioning or non-strict feasibility makes the check fail (Remark 5).
- Performance is dominated by emulated floats (10–50×), and `native_compute` does not help because the certificates are large terms. The authors point to native kernel floats as the fix.
- Step 2 (the coefficient mismatch δ) actually uses rational arithmetic in the Coq code (footnote 7), not interval floats.
- The paper is about polynomial positivity; applying it to spectral gaps is the reader's extrapolation.
- Abstract versus body: "able to formally address positivity problems that would otherwise be untractable" is supported qualitatively by Table 1 and §5 ("seem out of reach for other methods"). The garbled table prevents checking which problems those are.

## Relevance to the questions
- **(i) Notion.** None; the paper is about positive semidefiniteness. Reader's translation: for a finite symmetric block B (for example the symmetrized restriction (P + P*)/2 of an EGF operator to a finite set of Fourier modes or spherical-harmonic degrees), a certificate that cI − B ≻ 0 is a certificate of the **one-sided** Rayleigh bound ⟨Bf, f⟩ < c‖f‖² on that block. That is EGF's `HasBGSpectralGap` notion restricted to the block. A two-sided bound needs a second certificate, for cI + B ≻ 0. The norm of a non-symmetric block needs c²I − BᵀB ≻ 0, i.e. the Gram matrix.
- **(ii) Constants.** None for spectral gaps. Numerical constants of the method: binary64 ε = 2⁻⁵³, η = 2⁻¹⁰⁷⁵; diagonal correction c ≤ 10⁻¹⁰ for s ≤ 1000 with O(1) entries.
- **(iii) Computation.** This is a sound, incomplete certification of positive definiteness by floating-point Cholesky with a *proved* a-priori rounding-error bound (Rump), plus a perturbation lemma (Property 1) that absorbs the solver's residual δ. **Side of the bound:** it certifies M ≻ 0, i.e. a lower bound on λ_min(M). For M = cI − B this is an upper bound on the top of B's spectrum, and so a **lower bound on the gap of the truncated block**. The tail (all other modes) must be bounded separately and analytically. Cost Θ(s³) per check, s = block size.
- **(iv) Lean.** A Lean analogue would need: (a) a floating-point model with a rounding-error theory (Flocq has no Lean counterpart in Mathlib that I know of; Lean core `Float` is opaque to the kernel, and `native_decide` adds the `Lean.ofReduceBool` trust assumption). Alternatives are emulated dyadic or rational arithmetic, evaluated by kernel `decide` (slow) or by `native_decide`. (b) Rump's Cor. 2.4 as a Lean theorem, or a simpler exact route: compute an LDLᵀ with rational or dyadic L, D outside Lean, then check inside Lean, exactly, that D ≥ 0 entrywise and that the residual R = M − LDLᵀ satisfies a Gershgorin/Frobenius bound ‖R‖ < min margin. This needs no floating-point theory, only `Matrix.PosSemidef` plus a norm bound on R (reader's suggestion; Property 1 is the same idea with δ). (c) Property 1 is elementary and provable from Mathlib (`Matrix.PosSemidef`, Gershgorin `eigenvalue_mem_ball`, or a direct quadratic-form estimate). The paper's 5.1 kloc for the Cholesky error proof in Coq sizes the floating-point route; the 10–50× slowdown from emulated floats is a warning for in-kernel evaluation.

## Contradictions and tensions
- [[netzer2014kazhdan]] and [[kaluba2018certifying]] turn an approximate SDP solution into an exact certificate by rounding a Gram square root to rationals, projecting exactly, and absorbing the residual with a group-ring lemma (Kaluba–Nowak: residual in interval arithmetic). Martin-Dorel–Roux argue that exact rational verification can blow up, and instead keep floating-point Cholesky with a proved a-priori error bound plus the perturbation lemma (Property 1). Not a contradiction: both follow "approximate certificate + residual-absorption lemma" (Property 1 here plays the role of Netzer–Thom's Lemma 2.1). They differ in the arithmetic used for the final check. [[netzer2014kazhdan]]'s open question (an exact LDLᵀ with nonnegative rational diagonal instead of QᵗQ) is the route suggested under (iv) here.

## Open questions
- Successor work: did ValidSDP move to the native primitive floats Coq later added (Coq 8.11), and how large a matrix can it then certify? This bears on block sizes for S² harmonics (dimension 2ℓ+1 per degree) and for torus mode boxes.
- Is there a Lean 4 port, or a Lean library for verified PSD/Cholesky certificates, e.g. inside an SOS or Positivstellensatz tactic?
- For EGF's non-symmetric P, is it better to certify the symmetrized block (one-sided notion), the Gram matrix BᵀB (norm), or a Lyapunov-type inequality PᵀXP ≺ ρ²X with X ≻ 0 (spectral radius)? The last is a standard LMI certificate for r(P) < ρ that the same machinery could check (reader's suggestion).

## Leads for next round
- term: verified positive-definiteness check; floating-point Cholesky with a-priori error bound; Rump's verification methods; skeptical versus autarkic proof approach; data refinement (CoqEAL); primitive floats in Coq; SOS certificate rounding; Lyapunov LMI for spectral radius.
- cited: Rump 2006, "Verification of positive definiteness" (BIT), Cor. 2.4; Rump 2010, "Verification methods" (Acta Numerica); Roux 2016, "Formal proofs of rounding error bounds, with application to an automatic positive definiteness check" (JAR); Roux–Voronin–Sankaranarayanan 2016 (validating numerical SDP solvers, SAS); Harrison 2007 (REAL_SOS, HOL Light); Monniaux–Corbineau 2011 (Positivstellensatz witnesses in degenerate cases); Magron 2014 (NLCertify); Solovyev–Hales 2013 (Flyspeck verify_ineq); Cohen–Dénès–Mörtberg 2013 (CoqEAL refinements); Boldo–Melquiond 2011 (Flocq).
- author: Pierre Roux; Érik Martin-Dorel; Guillaume Melquiond; Victor Magron; Siegfried Rump.
