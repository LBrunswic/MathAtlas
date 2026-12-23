# Knowledge base — working in `lean-egf`

What working in this library is like: conventions, patterns, pitfalls. Read before you start;
propose an entry when you finish, if you learned something the next session would otherwise
rediscover. One fact per entry. `lean-causal/kb/INDEX.md` holds the hub's older entries (the
docstring contract is its `0006`; weakest hypotheses `0007`; no quiet weakening `0011`).

| id | kind | entry |
|---|---|---|
| [0001](entries/0001-wave-0.md) | convention | Wave 0: Mathlib only; GFNBoundsLean is a template, not a dependency, until a ruling |
| [0002](entries/0002-tv-calculus.md) | pattern | Defects of a generative flow are truncated differences of finite measures; the TV calculus needs no SignedMeasure |
| [0003](entries/0003-truncation.md) | pattern | From L²(λ̂) decay of densities to TV decay without comparing λ and λ̂: truncate first |
| [0004](entries/0004-abel-truncated-difference.md) | pitfall | `abel` fails on measure expressions containing a truncated difference |
| [0005](entries/0005-tendsto-trans-eq.md) | pitfall | `h.trans_eq` on a Tendsto resolves to LE.le.trans_eq |
| [0006](entries/0006-lambda-names.md) | convention | Names: `lam` is λ, `lamHat` is λ̂, `pushIter π n μ` is μπⁿ |
| [0007](entries/0007-posterior-is-backward-policy.md) | pattern | Mathlib's posterior is the backward policy |
| [0008](entries/0008-change-of-variables-as-measures.md) | pattern | Change of variables on ℝⁿ as an equality of measures |
| [0009](entries/0009-pin-api-and-infty.md) | pitfall | At this pin: lintegral_finsetSum, zero_le, and the ∞ of open scoped ContDiff |
| [0010](entries/0010-cheap-counterexamples-on-r.md) | pattern | Cheap measure counterexamples on ℝ: translations and restricted Lebesgue |
| [0011](entries/0011-ionescu-tulcea-chain.md) | pattern | A homogeneous chain by Ionescu-Tulcea, and a sampler with a randomized stopping time |
| [0012](entries/0012-tv-without-signed-measure.md) | pattern | Total variation without SignedMeasure: tvDist := tvMass/2 |
| [0013](entries/0013-pin-pitfalls-kernel.md) | pitfall | At this pin: Kernel.piecewise needs DecidablePred; mul_le_mul_left multiplies on the right |
| [0014](entries/0014-pinsker-and-kappa-hat.md) | pattern | Pinsker with Mathlib's klDiv: EGF.pinsker; inference at κ̂ |
| [0015](entries/0015-scope-in-8000-and-pitfalls.md) | pitfall | The ledger reads SCOPE from the first 8000 characters; two measure pitfalls |
| [0016](entries/0016-nonsingular-moves-inflow.md) | pattern | F_in ≪ λ for an EGF from nonsingular moves; Haar null sets without the Jacobian |
| [0017](entries/0017-universality-plug-in-bool.md) | pattern | The universality plug-in (IsUniversalPolicy → IsUniversalFamilyEps); cheap counterexamples on Bool |
| [0018](entries/0018-loss-kl-and-reversed-flow.md) | pattern | The KL-weakFM loss: KL between densities, computable KLs on Bool, the reversed flow |
| [0019](entries/0019-universality-from-ergodicity.md) | pattern | Universality from ergodicity alone (Cesàro, von Neumann); necessity with no invariant measure |
| [0020](entries/0020-torus-haar-without-jacobian.md) | pattern | Haar measure on UnitAddTorus without a Jacobian; the global probability instance on UnitAddCircle |
| [0021](entries/0021-group-action-notions.md) | convention | Group-action notions live in EGF.TorusFamilies; IsGroupErgodic is ErgodicSMul without the invariance |
| [0022](entries/0022-family-is-image-of-model.md) | pattern | A paper's parameterized family is the image of a model, never a membership predicate |
| [0023](entries/0023-sphere-toolkit.md) | pattern | Spheres, SO(n), SU(d) and S¹: the toolkit of EGF.SphereFamilies; name instances on matrix groups |
| [0024](entries/0024-mixing-under-invariance.md) | pattern | Mixing under invariance; deterministic kernels are never summably mixing; OQ-47's vacuous reading |
| [0025](entries/0025-pin-pitfalls-families.md) | pitfall | Pitfalls at this pin from the families and mixing targets |
| [0026](entries/0026-fourier-torus-global-volume.md) | pattern | Fourier analysis on the torus with the global volume (AddCircleMulti's local Haar measure) |
| [0027](entries/0027-torus-ergodicity-without-gap.md) | pattern | Ergodicity on tori without a spectral gap; NoAtoms of volume on AddCircle is not an instance |
| [0028](entries/0028-integer-matrices-sl2z.md) | pattern | Integer matrices without periodic vector; SL₂(ℤ) = ⟨S, T⟩; an irreducible cubic |
| [0029](entries/0029-so-n-toolkit.md) | pattern | SO(n): named instances, transitivity on the sphere, the SO(3) computations |
| [0030](entries/0030-transitive-action-ergodic.md) | pattern | Ergodicity of a transitive compact-group action by Fubini; dense subgroups through aestabilizer |
| [0031](entries/0031-def-egf-of-record.md) | convention | def:egf of record is EGF.IsEGFErgodic; invariance under quasi-measure-preserving generators |
| [0032](entries/0032-cheap-witnesses-circle-atoms.md) | pattern | Cheap witnesses on the circle and on atoms |
| [0033](entries/0033-pin-pitfalls-tori-sphere-def.md) | pitfall | Pitfalls at this pin from the tori, sphere-density and def:egf targets (symmDiff precedence) |
| [0034](entries/0034-double-cover-su2-so3.md) | pattern | The double cover SU(2) → SO(3) by explicit quadratic formulas; its kernel and surjectivity |
| [0035](entries/0035-density-lift-central-cover.md) | pattern | Density lifts through a finite central cover by connectedness (no −1 among the generators) |
| [0036](entries/0036-spectral-gap-transfer.md) | pattern | Transferring a one-sided spectral gap from SU(2) to S² through the Haar pushforward |
| [0037](entries/0037-algebraic-real-to-complex.md) | pitfall | Algebraic numbers: real IsAlgebraic ℤ to complex IsAlgebraic ℚ; a `convert` instance trap |
| [0038](entries/0038-pin-pitfalls-spectral-gap-so3.md) | pitfall | Pitfalls at this pin from the SO(3) spectral-gap target (integral_finsetSum, Haar maps) |
| [0039](entries/0039-scaffold-name-clash-sweep.md) | pitfall | Scaffold modules can clash with the strict library at graduation; sweep their axioms by hand |
| [0040](entries/0040-spectral-gap-operator-api.md) | pattern | L²₀, Koopman and Markov averages as operators; the integral-free adjoint of a Koopman operator |
| [0041](entries/0041-gelfand-radius-real-spectrum.md) | pattern | The Gelfand radius as a number; an empty real spectrum and its witness (C-79) |
| [0042](entries/0042-burger-cone-lemma-usage.md) | pattern | Burger's cone lemma: the sum form downstream, shear images, the (m', m) swap, SL₂(ℤ) names |
| [0043](entries/0043-sphere-integration-gaussian.md) | pattern | Polar coordinates on EuclideanSpace and Gaussian moments without integrability |
| [0044](entries/0044-computable-polynomials-decide.md) | pitfall | MvPolynomial is noncomputable: list presentations, decide +kernel, #guard; MvPolynomial pitfalls |
| [0045](entries/0045-pin-pitfalls-spectral-gap.md) | pitfall | Deprecated continuous-linear-map lemmas, linear_combination's import, push_neg, the section linter |
| [0046](entries/0046-transfer-operator-bridges.md) | pattern | The transfer operator on L²₀; bridges from HasBGSpectralGap, HasSpectralGap and γₙ to the operator notions |
| [0047](entries/0047-complexify-l2-finite-witnesses.md) | pattern | Complexification of L² by hand (reLp, imLp); finite witnesses on ZMod 3 |
| [0048](entries/0048-refutation-pattern-no-kazhdan.md) | pattern | Refutations: no Kazhdan pair kills N1–N5; realToL2; fixed vectors in odd SO(n); Fubini on EuclideanSpace |
| [0049](entries/0049-pin-pitfalls-spectral-gap-2.md) | pitfall | Timeouts with operators on L2Zero; the ∫ binder; deprecated finset_sum lemmas |
| [0050](entries/0050-torus-refutations.md) | pattern | Refutations on tori: fixed frequency, infinite orbit, invariant character, the slab witness for two moves |
| [0051](entries/0051-torus-fourier-api.md) | pattern | Torus Fourier basis on the global volume; L²₀ ≅ ℓ²(ℤᵈ∖0); affine moves as phase × permutation; rational test polynomials |
| [0052](entries/0052-relations-difference-words-cesaro.md) | pattern | P*P and Pᵐ as Markov operators; self-adjoint ‖Tⁿ‖ = ‖T‖ⁿ; the Cesàro bound 2/(n(1−c)); the lazy chain |
| [0053](entries/0053-loss-landscape-rays.md) | pattern | The KL-weakFM loss along rays from the zero flow; derivatives for eq15, squared, alg1; the mass symmetry |
| [0054](entries/0054-torus-domination.md) | pattern | Translations never increase ‖P₀ⁿ‖; one-sided gap at b = 0 ⇒ norm gap for every b (symmetric families) |
| [0055](entries/0055-certificates-sides.md) | pattern | Certificates and the side each bounds; the decidable LDLᵀ checkers; ‖P₀‖ ≥ 7/8 for the minimal four moves |
| [0056](entries/0056-norm-gap-from-one-sided.md) | pattern | Norm gap on S² from one-sided BG at SU(2) via the difference family; cited Props, [S]/[D] tiers |
| [0057](entries/0057-dense-rotations-niven.md) | pattern | Density in SO(3) from quarter turns and a non-integral trace; the R6 and R3 families |
| [0058](entries/0058-burger-torus-constants.md) | pattern | Explicit T² gaps: (3−2√2)/8 for Burger families, 23/2640 for {S^±1, T^±1}, every translation (superseded: 1807/94400, entry 0082) |
| [0059](entries/0059-sphere-tests-qsqrt2.md) | pattern | Exact ℚ(√2) arithmetic, rotations checked in SO(3), certified lower bounds on ‖P₀‖ on S² |
| [0060](entries/0060-estimator-torus.md) | pattern | The executable torus estimator: decide +kernel certificates, Burger sum form, power words for {S, T}, rational shifts |
| [0061](entries/0061-alpha-invariance.md) | pattern | State-dependent weights: S_α, L_α, F2 (λ invariant iff S_α = 1 a.e.), iterates without invariance, the AlphaCycle3 witness |
| [0062](entries/0062-bds-symmetric-prop.md) | pattern | A cited Prop is an instance of what the source proves: BdS symmetric, the m-word reduction, Remark 1, the BG route on S² |
| [0063](entries/0063-alpha-kozlov.md) | pattern | Kozlov for EGF policies: invariant λ̂ ≪ λ equivalent, unique, ergodic; B.1 from λ̂ ≪ λ; pure types under Barnsley's hypothesis |
| [0064](entries/0064-alpha-lambda-preserving.md) | pattern | λ-preserving state-dependent weights: the split c π_w + (1 − c) π_β, gaps linear in c, C-30's criterion for α(x) |
| [0065](entries/0065-sg-cited-cg.md) | pattern | Conze–Guivarc'h Cor. 3.12 proved: Gelfand radius < 1 iff no almost-invariant vectors and no non-trivial eigencharacter constant on the moves |
| [0066](entries/0066-quant-torus.md) | pattern | Quantitative universality from an explicit gap: truncated outflows, TV from an L² density, the T² constants, the Green operator |
| [0067](entries/0067-quant-stopping.md) | pattern | The sampler's length exactly: E tau + D(S) = F_out(S)/F_init(S) + 1, equality under ergodicity, truncation at t |
| [0068](entries/0068-quant-estimate.md) | pattern | Sample sizes for Algorithm 1's loss estimate: Hoeffding on path functionals, unbiased for the truncated occupation |
| [0069](entries/0069-alpha-dirichlet.md) | pattern | Dirichlet and variance forms relative to an invariant measure, gap comparison c m/M, and mixing from a bounded density |
| [0070](entries/0070-alpha-near-constant.md) | pattern | Near-constant weights: rho + delta < 1 gives the invariant density by a Neumann series, uniqueness, decay and universality |
| [0071](entries/0071-quant-linfty.md) | pattern | No L-infinity theory for EGF kernels: total variation 1 from every point at every step, no bounded inverse, beside an L2 gap |
| [0072](entries/0072-sg-gabber-galil.md) | pattern | The exact norm sqrt(3)/2 on the torus for shears by m, m' with abs(m m') >= 4, by weighted AM-GM, sharp at zero translations |
| [0073](entries/0073-sg-estimator-sphere.md) | pattern | The spectral-gap estimator on the sphere: density from traces, radius bounds from a two-term recurrence, kernel costs |
| [0074](entries/0074-alpha-conductance.md) | pattern | Edge-symmetric conductances: an explicit reversible invariant measure and the gap 1 - (a/A)(1 - r), the softmax form |
| [0075](entries/0075-quant-exact.md) | pattern | Exact outflows: the Green solution, the least mass, and by the closed graph a bounded source with none on the torus |
| [0076](entries/0076-quant-families.md) | pattern | Quantitative universality family by family: one rate constant K per policy, the ablation's torus families, the sphere conditionally |
| [0077](entries/0077-alpha-torus.md) | pattern | State-dependent weights on the torus: three classes with a certified gap at the minimal four moves, and non-constant instances |
| [0078](entries/0078-alpha-limits.md) | pattern | What positive weights do not give: an ergodic EGF on the circle with no finite equivalent invariant measure, no contraction on average, no irreducibility |
| [0079](entries/0079-sg-cited-kesten.md) | pattern | Norms on the torus from the regular representation, under named cited Props; a published theorem refuted by a finite certificate |
| [0080](entries/0080-quant-mse.md) | pattern | Path averages along one chain: exact variance through the transfer, burn-in error, pseudo-spectral gap, Hoeffding under a cited Prop |
| [0081](entries/0081-quant-alpha.md) | pattern | Quantitative universality for state-dependent weights: change of reference measure (r, D, K), three classes at the minimal four moves |
| [0082](entries/0082-sg-four-moves-sharp.md) | pattern | The minimal four moves' gap pinned to within 0.0004: weights by cell above, the Stern-Brocot tree below; the unit shears exactly |
| [0083](entries/0083-alpha-universal-criterion.md) | pattern | Universality is a Liouville property: bounded superharmonic functions constant, no invariant measure needed |
| [0084](entries/0084-quant-lower-bound.md) | pattern | Lower bounds on the expected sampling time: the factor M is needed, log M for arbitrary weights |
| [0085](entries/0085-alpha-not-universal.md) | pattern | Ergodic, positive continuous weights, lambda-preserving moves, and not universal: a drifting tower |
| [0086](entries/0086-sg-torus-dim.md) | pattern | Gaps on T^d from planar blocks covering the coordinates: 1 - (1 - c)/ceil(d/2), no property (T) |
| [0087](entries/0087-quant-exact-generic.md) | pattern | One source without exact outflow for countably many translations: Baire on the sources, a dense G_delta that may be null |
| [0088](entries/0088-alpha-density-tails.md) | pattern | Moments of the invariant density for state-dependent weights: odds contraction and reverse Hoelder, informative near uniform |
| [0089](entries/0089-quant-sharp-constants.md) | pattern | The worked constants on T^2 at the sharp gaps 1807/94400 and (3 - 2 sqrt 2)/4, old and new |
| [0090](entries/0090-alpha-torus-sink.md) | pattern | A floor on the weights is not enough on T^2: the torus sink at a common fixed point, drift in [0, infinity] |
| [0091](entries/0091-quant-uniform-cost.md) | pattern | The cost of lambda-preserving weights: entry flux below, the clipped Green solution above, no log M |
| [0092](entries/0092-quant-exact-steering.md) | pattern | Exact flow matching with state-dependent weights: edge flows, stopping by descent, duality with characters |
| [0093](entries/0093-quant-source-head.md) | pattern | A constant backward policy: one scalar function V, defect linear in V, log M instead of M |
| [0094](entries/0094-quant-uniform-log.md) | pattern | Lower bounds on E tau by a clipped dual function: uniform weights need M log(1/epsilon) for a centred square |
| [0095](entries/0095-quant-source-head-general.md) | pattern | One scalar function from a general source: epsilon-universal, the factor M_0 by time reversal |
| [0096](entries/0096-quant-finite-parameters.md) | pattern | Families with finitely many continuous parameters are not exactly universal: Baire among continuous sources |
| [0097](entries/0097-quant-two-heads.md) | pattern | Two scalar functions give exact flows without inverse moves: iterate on the residual |
