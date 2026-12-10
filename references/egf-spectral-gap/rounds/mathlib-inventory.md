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
