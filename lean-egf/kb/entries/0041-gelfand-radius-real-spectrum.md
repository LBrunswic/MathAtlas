---
id: 0041
title: The Gelfand radius as a number, and an empty real spectrum (C-79)
kind: pattern
created: 2026-12-10
---
Found by T-egf-sg-operators. Over ℝ the spectrum can be empty, so 'spectral radius < 1' must be Gelfand's.
- Gelfand radius as a number: gelfandRadius T := iInf k, (|T^(k+1)|₊ : ℝ≥0∞)^(((k+1 : ℕ) : ℝ)⁻¹). ENNReal.rpow_inv_lt_iff + ENNReal.rpow_natCast + (ofReal_norm _).symm turn |T^m|^(1/m) < ofReal r into 0 < r and |T^m| < r^m. Over ℂ, equality with spectralRadius by ge_of_tendsto on spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius, which needs `import Mathlib.Analysis.Normed.Algebra.GelfandFormula` (EGF does not pull it); ContinuousLinearMap.spectralRadius_eq_nnnorm needs Mathlib.Analysis.InnerProductSpace.Rayleigh. Define 'radius < r' with a conjunct 0 < r: r^m alone accepts a negative r at even m.
- An empty real spectrum from a polynomial identity: spectrum.subset_polynomial_aeval (any field) with p = X^2 + X + 1 and spectrum.zero_eq (nontrivial algebra; spectrum.of_subsingleton otherwise). A real isometry witness: multiplication by omega = exp(2 pi i / 3) on ℂ as a real Hilbert space (omega • (1 : ℂ →L[ℝ] ℂ)); omega^2 + omega + 1 = 0 from Complex.isPrimitiveRoot_exp and IsPrimitiveRoot.geom_sum_eq_zero, |omega| = 1 from IsPrimitiveRoot.norm'_eq_one (import Mathlib.RingTheory.RootsOfUnity.Complex).
