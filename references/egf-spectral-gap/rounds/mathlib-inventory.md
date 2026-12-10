# Mathlib inventory for a Lean spectral-gap estimator (Q4)

Read-only search of Mathlib at the lean-egf pin (`lean-egf/.lake/packages/mathlib`, commit
`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`) and of `lean-egf/EGF/`, 2026-12-09, by a mathlib-scout
agent for this review. Every name below was read in the source at that commit; paths are relative to
the Mathlib root unless prefixed `lean-egf/`. Line numbers are as found (± a few lines where marked ~).

## 1. Spectral theory of bounded operators
- `spectralRadius 𝕜 a : ℝ≥0∞` — `Mathlib/Analysis/Normed/Algebra/Spectrum.lean:53` (with `spectrum`, `resolventSet`, compactness).
- `spectrum.spectralRadius_le_nnnorm` — same file :225 (ρ ≤ ‖a‖, any normed field incl. ℝ; needs `NormOneClass`, i.e. `Nontrivial E`).
- `spectrum.spectralRadius_le_pow_nnnorm_pow_one_div 𝕜 a n` — :243: ρ(a) ≤ ‖a^(n+1)‖^(1/(n+1)) (× ‖1‖ factor). **The certifiable upper bound ρ ≤ ‖Pⁿ‖^{1/n}, valid over ℝ.** Liminf form ~:269.
- `spectrum.gelfand_formula` = `spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius` — `Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean:122`. **ℂ-Banach algebras only.** No complexification in Mathlib (only a TODO, `Rayleigh.lean:180`).
- `ContinuousLinearMap.spectralRadius_eq_nnnorm (hT : IsSelfAdjoint T)` — `Mathlib/Analysis/InnerProductSpace/Rayleigh.lean:182`, `[RCLike 𝕜]`: **ρ = ‖T‖ for self-adjoint T on a real or complex Hilbert space.**
- `IsSelfAdjoint.spectralRadius_eq_nnnorm`, `IsStarNormal.spectralRadius_eq_nnnorm` — `Mathlib/Analysis/CStarAlgebra/Spectrum.lean:117,135` (C*-algebras, so ℂ).
- Self-adjoint spectrum real: `IsSelfAdjoint.mem_spectrum_eq_re` (`CStarAlgebra/Spectrum.lean`~176); `LinearMap.IsSymmetric.conj_eigenvalue_eq_self` (`InnerProductSpace/Spectrum.lean:94`).
- Unitary spectrum on the circle: `spectrum.subset_circle_of_unitary` (`CStarAlgebra/Spectrum.lean:89`).
- Order vs spectrum: `le_algebraMap_iff_spectrum_le`, `algebraMap_le_iff_le_spectrum` (`.../ContinuousFunctionalCalculus/Unital.lean:1058,1063`; CFC, so ℂ in practice).
- Rayleigh (`Mathlib/Analysis/InnerProductSpace/Rayleigh.lean`): `ContinuousLinearMap.rayleighQuotient` (:56), `rayleighQuotient_le_norm` (:112), `norm_eq_iSup_rayleighQuotient (hT : T.IsSymmetric) : ‖T‖ = ⨆ x, |T.rayleighQuotient x|` (:120), `IsSelfAdjoint.hasEigenvector_of_isMaxOn/isMinOn` (:276,:295), `LinearMap.IsSymmetric.hasEigenvalue_iSup_of_finiteDimensional` (:325).
- Finite-dimensional spectral theorem: `LinearMap.IsSymmetric.eigenvalues` (`InnerProductSpace/Spectrum.lean:279`), `Matrix.IsHermitian.eigenvalues`, `.spectral_theorem` (`Mathlib/Analysis/Matrix/Spectrum.lean:65,141`), `spectrum_real_eq_range_eigenvalues` (:210).
- Compact self-adjoint: `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot` (`InnerProductSpace/Spectrum.lean`~443) — Koopman averages are not compact, so of limited use.
- Adjoint: `ContinuousLinearMap.adjoint` (`InnerProductSpace/Adjoint.lean:114`), `isSelfAdjoint_iff'` (:258), `LinearIsometry.adjoint_comp_self` (:1046), `Unitary.linearIsometryEquiv` (:944).
- Positivity: `ContinuousLinearMap.IsPositive` (`InnerProductSpace/Positive.lean:266`).
- **Absent:** numerical range; spectral theorem for bounded non-compact self-adjoint operators; Rayleigh-sup-is-spectrum in infinite dimension; min-max / Courant–Fischer; real Gelfand formula; complexification.

## 2. L², Koopman operators, ergodicity, kernels
- Koopman operator: `MeasureTheory.Lp.compMeasurePreserving` (`Mathlib/MeasureTheory/Function/LpSpace/Basic.lean:556`), `coeFn_compMeasurePreserving` (:567), `norm_compMeasurePreserving` (:572), `compMeasurePreserving_comp` (:592), `compMeasurePreserving_iterate` (:606), `Lp.compMeasurePreservingₗᵢ` (:627, a `→ₗᵢ`). **Absent:** an `≃ₗᵢ` for invertible maps; "adjoint of Koopman = Koopman of inverse".
- Group actions on Lp: `DomMulAct` (`.../LpSpace/DomAct/Basic.lean:36`), continuity `Lp.instContinuousSMulDomMulAct` (`.../DomAct/Continuous.lean:53`).
- L² inner product: `MeasureTheory.L2.inner_def` (`Mathlib/MeasureTheory/Function/L2Space.lean:139`), `L2.inner_indicatorConstLp_one` (:226). Constants `Lp.const`, `Lp.constL` (`.../LpSpace/Indicator.lean:230,273`). **Absent:** an L²₀ / mean-zero subspace.
- `condExpL2` (`.../ConditionalExpectation/CondexpL2.lean:69`).
- Von Neumann mean ergodic theorem: `ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection (f) (hf : ‖f‖ ≤ 1)` (`Mathlib/Analysis/InnerProductSpace/MeanErgodic.lean:89`) — qualitative, no rate.
- `MeasurePreserving` (`Mathlib/Dynamics/Ergodic/MeasurePreserving.lean:45`), `Ergodic` (`Dynamics/Ergodic/Ergodic.lean:49`), `ErgodicSMul` (`Dynamics/Ergodic/Action/Basic.lean:43`), `AddCircle.ergodic_zsmul_add` (`Dynamics/Ergodic/AddCircle.lean:127`). **Absent:** any link between ergodicity and an L² spectral property.
- Kernels: `ProbabilityTheory.Kernel`, `IsMarkovKernel` (`Mathlib/Probability/Kernel/Defs.lean:55,147`), `Kernel.Invariant` (`Probability/Kernel/Invariance.lean:39`). **Absent:** kernel as an L² operator.
- Measure preservation: `measurePreserving_mul_left`/`add_left` (`MeasureTheory/Group/Measure.lean:81`), `measurePreserving_smul` (`MeasureTheory/Group/Action.lean:180`), `AddMonoidHom.measurePreserving` (`.../Measure/Haar/Unique.lean`~930, compact, continuous surjective hom: the route to x ↦ Ax on T^d), `LinearIsometryEquiv.measurePreserving` (`.../Haar/InnerProductSpace.lean:151`).

## 3. Fourier analysis on the circle and tori
- Circle (`Mathlib/Analysis/Fourier/AddCircle.lean`): `fourier` (:123), `orthonormal_fourier` (:271), `fourierCoeff` (:297), `fourierBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 haarAddCircle)` (:410), `hasSum_fourier_series_L2` (:432), Parseval `tsum_sq_fourierCoeff` (:452).
- Tori (`Mathlib/Analysis/Fourier/AddCircleMulti.lean`): `UnitAddTorus d` (`Topology/Instances/AddCircle/Real.lean:52`), `mFourier` (:49), `mFourier_add` (:58), `mFourierCoeff` (:246), `mFourierBasis` (:265), `hasSum_mFourier_series_L2` (:285), Parseval `hasSum_sq_mFourierCoeff` (:300). Volume is a local instance; the project bridges it (`lean-egf/EGF/ToriMinimal.lean:97`).
- Finite abelian groups: `AddChar.complexBasis` (`.../Fourier/FiniteAbelian/PontryaginDuality.lean:125`).
- **Absent:** the action of x ↦ x + b or x ↦ Ax on Fourier coefficients (the project has `mFourier_comp_torusAffine`, `lean-egf/EGF/ToriMinimal.lean:132`); anything on SL_d(ℤ) duality.

## 4. Spheres, SO(3), SU(2), Haar, representations
- `Matrix.unitaryGroup`, `specialUnitaryGroup`, `orthogonalGroup`, `specialOrthogonalGroup` (`Mathlib/LinearAlgebra/UnitaryGroup.lean:60,255,295,315`).
- Haar: `Measure.haarMeasure` (`MeasureTheory/Measure/Haar/Basic.lean:517`), uniqueness of probability Haar `isHaarMeasure_eq_of_isProbabilityMeasure` (`.../Haar/Unique.lean:691`).
- Sphere: `Measure.toSphere` (`Mathlib/MeasureTheory/Constructions/HaarToSphere.lean:52`). **Absent:** its rotation invariance (project: `measurePreserving_rotSphere`, `lean-egf/EGF/SphereFamilies.lean:227`), a normalized sphere probability.
- Quaternions `ℍ` (`Mathlib/Analysis/Quaternion.lean`). **Absent:** unit quaternions → SO(3), SU(2) ≅ S³ (project: `su2ToSO3`, `lean-egf/EGF/SpectralGapSO3.lean:149`); compactness of SO(n), SU(d) (project instances).
- Representations: `FDRep` (`RepresentationTheory/FDRep.lean:64`), characters and Schur orthogonality **for finite groups** (`FDRep.char_orthonormal`, `RepresentationTheory/Character.lean:129`), `ContRepresentation` (`RepresentationTheory/Continuous/Basic.lean:45`).
- **Absent:** Peter–Weyl; compact-group characters; irreducibles of SU(2)/SO(3); Wigner D-matrices; spherical harmonics; Legendre polynomials on [−1,1] (only `shiftedLegendre`, `RingTheory/Polynomial/ShiftedLegendre.lean`).

## 5. Finite-dimensional certification
- `Matrix.PosSemidef`, `Matrix.PosDef` (`Mathlib/LinearAlgebra/Matrix/PosDef.lean:59,161`; finsupp-based at this pin — use `posSemidef_iff_dotProduct_mulVec` :297, `PosSemidef.of_dotProduct_mulVec_nonneg` :308, `posDef_iff_dotProduct_mulVec` :426), `posSemidef_conjTranspose_mul_self` (:356).
- Spectrum links (`Mathlib/Analysis/Matrix/PosDef.lean`): `IsHermitian.posSemidef_iff_eigenvalues_nonneg` (:34), `posDef_iff_eigenvalues_pos` (:71).
- Loewner order: `Matrix.le_iff : A ≤ B ↔ (B − A).PosSemidef` (`Mathlib/Analysis/Matrix/Order.lean:57`, `open scoped MatrixOrder`).
- LDL: `Mathlib/Analysis/Matrix/LDL.lean` — `LDL.lower`, `LDL.diag`, `LDL.lower_conj_diag` (needs `S.PosDef` as input: it decomposes, it does not certify).
- Gram: `Matrix.gram`, `posSemidef_gram` (`Mathlib/Analysis/InnerProductSpace/GramMatrix.lean:40,83`).
- Gershgorin: `eigenvalue_mem_ball` (`Mathlib/LinearAlgebra/Matrix/Gershgorin.lean:30`).
- Matrix ℓ² operator norm: `Matrix.toEuclideanCLM` (`Mathlib/Analysis/CStarAlgebra/Matrix.lean:102`), scoped `Matrix.Norms.L2Operator` (:264), `l2_opNorm_def` (:184).
- Stochastic matrices `Matrix.rowStochastic` (`LinearAlgebra/Matrix/Stochastic.lean:46`); no Perron–Frobenius.
- Numerics: `norm_num` for `Real.sqrt` (`Mathlib/Tactic/NormNum/RealSqrt.lean:60`), π bounds (`Mathlib/Analysis/Real/Pi/Bounds.lean:155–210`), `linarith`, `nlinarith`, `positivity`, `bound`, `linear_combination`; `polyrith` is dead (header points to `grobner`). Interval prototype `NonemptyInterval` with arithmetic (`Mathlib/Order/Interval/Basic.lean`, `Mathlib/Algebra/Order/Interval/Basic.lean`), exact, no tactic integration. Floats: `Mathlib/Data/FP/Basic.lean`, experimental model only.
- **Absent:** Cholesky; Sylvester's criterion; Rayleigh-based matrix eigenvalue bounds; Courant–Fischer.

## 6. Groups, amenability, property (T), expanders, random walks
- Følner: `IsFoelner`, `IsFoelner.amenable` (`Mathlib/MeasureTheory/Group/FoelnerFilter.lean:93,198`) — the only amenability content; no `Amenable` class.
- `SimpleGraph.lapMatrix`, `posSemidef_lapMatrix`, `card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix` (`Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean:67,121,221`); `SimpleGraph.mulCayley` (`.../Cayley.lean:36`).
- `FreeGroup`, `SemidirectProduct` (`Mathlib/GroupTheory/SemidirectProduct.lean:46`), `Matrix.SpecialLinearGroup`, `ModularGroup.S`, `ModularGroup.T` (`Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean:623,627`), `SpecialLinearGroup.SL2Z_generators : closure {S, T} = ⊤` (`Mathlib/LinearAlgebra/Matrix/FixedDetMatrices.lean:271`).
- **Not found:** Kazhdan, property (T), expander, spectral gap, Cheeger, random walk, Markov chain, mixing time, Ramanujan, Alon–Boppana, Kesten.

## 7. lean-egf (already built)
- `EGF.HasBGSpectralGap` (`lean-egf/EGF/SphereFamilies.lean:426`), `BourgainGamburdTheorem1` (:313), `heckeOp` (:304), `ergodic_of_hasBGSpectralGap` (:447), `not_hasBGSpectralGap_sphere_two` (:638); `hasBGSpectralGap_sphere_three` (`SpectralGapSO3.lean:660`), `HasBGSpectralGap.smul_measure` (:503), `hasBGSpectralGap_map_orbit` (:524).
- Tori: `HasAlmostInvariantVectors`, `HasSpectralGap` (`TorusFamilies.lean:309,316`), `BekkaGuivarchTheorem5` (:481), `spectral_gap_tori` (:487), `torusAffine` (:115), `measurePreserving_torusAffine` (:188), `torusUniformKernel` (:796); Fourier: `mFourier_comp_torusAffine` (`ToriMinimal.lean:132`), `mFourierCoeff_eq_of_invariant` (:145), `ergodic_torusAffine_of_noPeriodic` (:306), `matS`/`matT`/`catMat` (:417–423).
- Mixing (`MixingCriteria.lean`): `isSummablyL2Mixing_of_pow_contraction` (:344; ‖Tᴺ‖² ≤ c < 1 on L²₀ and λ invariant), `HasOneSidedSpectralGap` (:652), `HasNoAlmostInvariantVectors` (:659), `HasTwoSidedSpectralGap` (:686), `mixingCoeff_one_lt_one_of_reversible` (:698), `isSummablyL2Mixing_of_reversible` (:784), `not_spectralGapRemarkPrinted` (refutes "spectrum away from 1 ⇒ exponential mixing").
- Groups: `su2ToSO3` (`SpectralGapSO3.lean:149`), `suHaar`, `soHaar`, `egfKernel` (`Defs.lean:201`), `integral_egfKernel` (`SphereFamilies.lean:392`).
- No numeric spectral-gap computation exists anywhere in the project.

## Gaps an estimator must build (scout's list, condensed)
1. L²₀(μ) as a Hilbert space and P = Σ αᵢ Uᵢ as a CLM on it, with bridges to the project's raw-function definitions.
2. Adjoint of Koopman = Koopman of the inverse (hence P self-adjoint for symmetric families).
3. The spectral-radius route over ℝ: `ContinuousLinearMap.spectralRadius_eq_nnnorm` (self-adjoint) or `spectrum.spectralRadius_le_pow_nnnorm_pow_one_div` (any P); Gelfand's formula needs ℂ.
4. No infinite-dimensional spectral theorem/min-max: certificates must be norm bounds ‖Pᴺ|L²₀‖ ≤ c or Rayleigh bounds with `norm_eq_iSup_rayleighQuotient`.
5. Harmonic analysis: torus Fourier-block decomposition by orbits of Aᵀ on frequencies (+ tail); for S²/SO(3)/SU(2) everything (Peter–Weyl, spherical harmonics, Wigner D) is absent.
6. Certified finite linear algebra: PSD/LDL/Gram/Gershgorin exist; Cholesky, Sylvester, Rayleigh matrix bounds, Courant–Fischer absent.
7. Numerics: no float/interval integration with tactics.
8. No Kazhdan/(T)/expander/amenability notions; SL₂(ℤ) = ⟨S, T⟩ exists.
9. Markov kernels as L² operators absent: use the finite sum-of-compositions form.

---

## Round 5 (2026-12-10): concentration, stopping times, Markov chains, Neumann series

Read-only search of the same pin (`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`, confirmed by
`git rev-parse HEAD`) and of the hub (`lean-egf/EGF/`, `lean/GFNBounds/`), 2026-12-10, by a
mathlib-scout agent for round 5 (Q11). Every name was read in the source. The master re-checked
`HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` (SubGaussian.lean:780, inside
`namespace HasSubgaussianMGF` from :615), `hasSubgaussianMGF_of_mem_Icc` (:860),
`meas_ge_le_variance_div_sq` (Variance.lean:399) and `lintegral_stopTime` (lean-egf
EGF/Sampling.lean:1379). Mathlib paths are relative to the Mathlib root.

### 1. Markov, Chebyshev, variance
- `MeasureTheory.meas_ge_le_lintegral_div` — `Mathlib/MeasureTheory/Integral/Lebesgue/Markov.lean:104`: μ{ε ≤ f} ≤ (∫⁻ f)/ε for `f : α → ℝ≥0∞` AE-measurable, ε ≠ 0, ∞. `mul_meas_ge_le_lintegral₀` (:50), `mul_meas_ge_le_lintegral` (:57).
- `MeasureTheory.mul_meas_ge_le_integral_of_nonneg` — `Mathlib/MeasureTheory/Integral/Bochner/Basic.lean:1119` (the bare `mul_meas_ge_le_integral` does not exist at the pin).
- `MeasureTheory.mul_meas_ge_le_pow_eLpNorm` — `Mathlib/MeasureTheory/Function/LpSeminorm/ChebyshevMarkov.lean:33` (variants :45, :52).
- `ProbabilityTheory.meas_ge_le_variance_div_sq` — `Mathlib/Probability/Moments/Variance.lean:399`: μ{c ≤ |X − E X|} ≤ Var X / c², `MemLp X 2`, `IsFiniteMeasure`. `meas_ge_le_evariance_div_sq` (:382).
- `evariance` (:58), `variance` (:64); `IndepFun.variance_add` (:408), `IndepFun.variance_sum` (:424, pairwise independence), `variance_sum_pi` (:449), `variance_sum'` (:287), `variance_const_mul` (:205), `variance_le_sq_of_bounded` (:501). Var of an i.i.d. average is not packaged.

### 2. Sub-Gaussian MGFs, Hoeffding, Chernoff (`Mathlib/Probability/Moments/SubGaussian.lean`)
- `ProbabilityTheory.HasSubgaussianMGF X c μ` (:606): exp(tX) integrable for all t, mgf X μ t ≤ exp(c t²/2). Kernel version :142.
- `HasSubgaussianMGF.measure_ge_le` (:704): μ.real{ε ≤ X} ≤ exp(−ε²/(2c)) (one-sided; `HasSubgaussianMGF.neg` :646 for the other tail).
- Hoeffding's lemma: `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` (:842); `hasSubgaussianMGF_of_mem_Icc` (:860): X ∈ [a, b] a.e. ⇒ X − E X has constant ((b − a)/2)².
- Hoeffding's inequality: `HasSubgaussianMGF.sum_of_iIndepFun` (:768); `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` (:780): μ.real{ε ≤ Σᵢ∈s Xᵢ} ≤ exp(−ε²/(2Σ cᵢ)); `measure_sum_range_ge_le_of_iIndepFun` (:787). Bounded i.i.d. Hoeffding exp(−2ε²/(n(b − a)²)) = the composition of :860 and :780 (no single lemma).
- Products: `iIndepFun_pi` (`Probability/Independence/Basic.lean:892`), `iIndepFun_infinitePi` (`Probability/Independence/InfinitePi.lean:127`); `HasSubgaussianMGF.of_map` (:649), `congr_identDistrib` (:669).
- Azuma–Hoeffding: `HasCondSubgaussianMGF` (:549); `measure_sum_ge_le_of_hasCondSubgaussianMGF` (:932), `[StandardBorelSpace Ω]`, adapted Y, conditional sub-Gaussian increments.
- Chernoff via mgf (`Mathlib/Probability/Moments/Basic.lean`): `measure_ge_le_exp_mul_mgf` (:429), `measure_le_le_exp_mul_mgf` (:451), `measure_ge_le_exp_cgf` (:461), `iIndepFun.mgf_sum` (:378), `iIndepFun.cgf_sum` (:393).

### 3. Laws of large numbers, i.i.d. products
- `ProbabilityTheory.strong_law_ae` (`Mathlib/Probability/StrongLaw.lean:788`, pairwise independent, identically distributed, Banach-valued); `strong_law_ae_real` (:598); `strong_law_Lp` (:832). No weak law by name; no rate.
- CLT: `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum` (`Mathlib/Probability/CentralLimitTheorem.lean:79`), qualitative, no Berry–Esseen.
- `iIndepFun` (`Independence/Basic.lean:136`), `IdentDistrib` (`IdentDistrib.lean:71`), `Measure.pi` (`MeasureTheory/Constructions/Pi.lean:212`), `Measure.infinitePi` (`Probability/ProductMeasure.lean:356`), `infinitePi_eq_pi` (:510).

### 4. Stopping times, martingales
- `MeasureTheory.IsStoppingTime` (`Mathlib/Probability/Process/Stopping.lean:75`), τ : Ω → WithTop ι; `stoppedValue` (:788), `stoppedProcess` (:824), `IsStoppingTime.min/.max/.add` (:362, :351, :421), `integrable_stoppedValue` (:1187).
- `Martingale`, `Submartingale`, `Supermartingale` (`Probability/Martingale/Basic.lean:53, 65, 59`).
- Optional stopping, **bounded times only**: `Submartingale.expected_stoppedValue_mono` (`Probability/Martingale/OptionalStopping.lean:43`); `stoppedValue_min_ae_eq_condExp` (`OptionalSampling.lean:195`); Doob's maximal inequality `maximal_ineq` (`OptionalStopping.lean:154`).
- Hitting times `hittingBtwn` (`Probability/Process/HittingTime.lean:56`), `hittingAfter` (:65) and their stopping-time lemmas (:401, :417).
- P(τ > t) ≤ E τ / t: no stopping-time lemma; apply `meas_ge_le_lintegral_div` to the cast of τ. E τ = Σ P(τ > n): absent from Mathlib, present in the hub as `lintegral_stopTime` (lean-egf EGF/Sampling.lean:1379).

### 5. Markov chains, kernels, TV
- Ionescu-Tulcea: `Kernel.partialTraj` (`Probability/Kernel/IonescuTulcea/PartialTraj.lean:102`), `partialTraj_comp_partialTraj` (:185), `Kernel.traj` (`.../Traj.lean:518`), `Kernel.trajMeasure` (:762), `condExp_traj` (:719), `condDistrib_trajMeasure` (:787). Kernels are history-dependent; a time-homogeneous chain is the pattern of lean-egf `GenerativeFlow.pathLaw` (EGF/Sampling.lean:825).
- Iterated kernels: `Monoid (Kernel α α)` (`Probability/Kernel/Composition/Comp.lean:237`), `Kernel.pow_add` (:249), `pow_add_apply_eq_lintegral` (:253), `pow_succ_apply_eq_lintegral` (:259).
- `Kernel.Invariant` (`Probability/Kernel/Invariance.lean:39`), `Kernel.IsReversible` (:60), `IsReversible.invariant` (:65), `Kernel.IsIrreducible` (`Kernel/Irreducible.lean:56`).
- Mean ergodic theorem for Hilbert contractions (`Analysis/InnerProductSpace/MeanErgodic.lean:89`); no pointwise ergodic theorem, no ergodic theorem for chains.
- **Absent**: a TV distance on measures (only `VectorMeasure.variation`), Pinsker, mixing times, spectral-gap or rate theorems for kernels.

### 6. Operator side
- Neumann series in a complete normed ring: `HasSummableGeomSeries` (`Analysis/SpecificLimits/Normed.lean:268`), `geom_series_mul_neg` (:312), `geom_series_eq_inverse` (:339), `Units.oneSub` (:331), `isUnit_one_sub_of_norm_lt_one` (:352), `tsum_geometric_le_of_norm_lt_one` (:293: ‖Σ xⁿ‖ ≤ ‖1‖ − 1 + (1 − ‖x‖)⁻¹, so (1 − ‖x‖)⁻¹ for operators via `NormOneClass`, `Analysis/Normed/Operator/Basic.lean:329`); `NormedRing.inverse_one_sub` (`Analysis/Normed/Ring/Units.lean:98`), `inverse_one_sub_nth_order'` (:112). No direct lemma ‖(1 − x)⁻¹‖ ≤ (1 − ‖x‖)⁻¹.
- `ContractingWith` (`Topology/MetricSpace/Contracting.lean:37`), `fixedPoint` (:272), `dist_fixedPoint_le` (:284), `apriori_dist_iterate_fixedPoint_le` (:293), `fixedPoint_lipschitz_in_map` (:307).
- `eLpNorm_le_eLpNorm_of_exponent_le` (`MeasureTheory/Function/LpSeminorm/CompareExp.lean:97`, probability space), `MemLp.mono_exponent` (:116); `eLpNorm_comp_measurePreserving` (`LpSeminorm/Basic.lean:867`), `Lp.norm_compMeasurePreserving` (`LpSpace/Basic.lean:572`).
- **Absent**: Riesz–Thorin, Marcinkiewicz (only the three-lines theorem, `Analysis/Complex/Hadamard.lean`), L^p contraction of a Markov kernel (use Jensen, `ConvexOn.map_integral_le`, `Analysis/Convex/Integral.lean:199`).

### 7. In the hub
- lean-egf: `EGF.tvMass` (EGF/Universality.lean:104), `EGF.tvDist` (EGF/Sampling.lean:486), `tvDist_eq_iSup` (:506), `tvDist_triangle` (EGF/SamplingCorollaries.lean:178), `tvDist_withDensity` (:494) and a copied Pinsker; `EGF.pushIter` (EGF/Defs.lean:340); `EGF.sampling_theorem` (EGF/Sampling.lean:1636); `EGF.main_quantitative_sampling` (:1678); `EGF.tvMass_construction` (EGF/Universality.lean:273) and `tvMass_construction_cesaro` (EGF/UniversalityErgodic.lean:1234); `GenerativeFlow.pathLaw` (EGF/Sampling.lean:825), `stopTime` (:1072), `expectedTau` (:557), `lintegral_stopTime` (:1379); `EGF.minimalMoves_normGap` (EGF/SpectralGap/BurgerTorus.lean:1158), `EGF.minimalMoves_gaps` (:1314); `OneSidedGap` (EGF/SpectralGap/Operators.lean:425), `NormGap` (:460); in EGF/SpectralGap/Relations.lean `norm_cesaro_le` (:804), `OneSidedGap.exists_inverse_one_sub` (:835, ‖(I − T)⁻¹‖ ≤ 1/(1 − c)), `OneSidedGap.existsUnique_poisson` (:894), `integral_cesaro_transfer_sq_le` (:1133), `exists_poisson_transferOp₀` (:1199).
- GFNBounds: `GFNBounds.Core.Mixing.S` (lean/GFNBounds/Core/Mixing.lean:138), `Mixing.B` (:123), `Mixing.beta` (:119); `GFNBounds.Core.lem_sigma_mixing` (lean/GFNBounds/Core/SigmaMixing.lean:510); finite-state `sampling_theorem` (lean/GFNBounds/Core/Sampling.lean:484) and general (lean/GFNBounds/Core/SamplingGeneral.lean:646).

### Round-5 summary
- **Reusable now**: i.i.d. Hoeffding (by composition), Azuma–Hoeffding, Chernoff, Chebyshev, Markov; path measures (`Kernel.trajMeasure`); stopping times with bounded optional stopping; Neumann series and contraction fixed points; L^p monotonicity on a probability space; the hub's TV, sampling, truncated-Neumann and one-sided-gap Poisson results.
- **Absent at the pin**: Bernstein, Bennett, McDiarmid, Efron–Stein; any Markov-chain concentration; Wald's identity; optional stopping for unbounded times; a time-homogeneous chain object and the Markov property for one kernel; TV distance and Pinsker (the hub has both); Riesz–Thorin; L^p contraction of a kernel; mixing times.
