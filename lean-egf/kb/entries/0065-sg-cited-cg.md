---
id: 0065
title: Conze–Guivarc'h Cor. 3.12 proved: Gelfand radius < 1 iff no almost-invariant vectors and no non-trivial eigencharacter constant on the moves
kind: pattern
created: 2026-12-22
---
Found by T-egf-sg-cited-cg (EGF/SpectralGap/CitedConzeGuivarch.lean) and its audit (AUDIT-1 minor).
- Conze-Guivarc'h Cor. 3.12 is proved (EGF.spectralRadiusLt_iff): Gelfand radius < 1 iff HasSpectralGap and no eigencharacter chi != 1 constant on the moves; for families with a Burger/Kazhdan certificate and trivial eigencharacters this gives C-30's notion for EVERY positive constant weights with no cited Prop (gaps_torus_of_noPeriodic, gaps_twoMoves).
- Approximate to exact eigenvectors without Schmidt or Jones-Schmidt: unimodular phases phaseLp f = e^{i arg f} (Complex.norm_mul_exp_arg_mul_I), |f| close to 1 from the Kazhdan pair via |1 - r| <= ||a - r 1|| (no Pythagoras), quotients u conj(v) almost invariant, phases s_k = prod sigma_j, cauchySeq_of_le_geometric_two.
- An approximate eigenvalue on the unit circle from not SpectralRadiusLt: spectrum.exists_nnnorm_eq_spectralRadius plus spectralRadius_complex_eq_gelfandRadius, then the Relations.lean range argument with the contraction lemma (T* y = conj z y, |z| = 1, ||T|| <= 1 gives T y = z y).
- Pitfalls at this pin: OneSidedGap/noGap lemmas stated on avgOp time out at isDefEq against markovOp₀ or TorusFamily.op unless alpha and U are given explicitly (state an avgOp-typed `have` first); Circle smul on functions needs Circle.smul_def before Pi.smul_apply; a def with no instance use (absLp) does not include [IsProbabilityMeasure], one using MemLp.of_bound (phaseLp) does, so `omit` only on the former's lemmas; RCLike.ofReal_sum (not Complex.ofReal_sum) for avgOp's casts.
- bgConditionII_of_finite_orbit factors the second half of EGF.isGroupErgodic_of_not_bgConditionII (FamiliesOfRecord.lean:205), which could be rewritten to use it at graduation.
