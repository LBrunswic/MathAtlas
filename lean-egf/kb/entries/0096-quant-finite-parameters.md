---
id: 0096
title: Families with finitely many continuous parameters are not exactly universal: Baire among continuous sources
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-finite-parameters (EGF/Quant/FiniteParameters.lean).
- Counting parameters against exact universality: let T^d, d >= 1, be the torus with Lebesgue measure lambda, delta > 0 and D : Theta -> L1(lambda) norm-continuous with Theta sigma-compact. The continuous densities g with |g - 1| <= delta and class in 1 + D(Theta) are meagre for the uniform distance: a compact set of L1 cannot contain (1 - t) g + t + s cos(2 pi k x_0) for all k >= 1 (densities near g for small t and s > 0), which are at least s/2 apart in L1 (EGF.isNowhereDense_contSources_of_isCompact). Taking the sources in C(T^d) and the compactness in L1 gives a continuous missed source even when the functions D(theta) are discontinuous.
- L1 continuity of theta -> J_theta o Phi_theta^-1, for functions J_theta on T^d and affine automorphisms Phi_theta with translation continuous in theta: prove theta -> J_theta continuous into L1 by dominated convergence (Theta first countable, continuity in theta for a.e. x, a local integrable bound; no continuity in x), then apply Continuous.compMeasurePreservingLp with the maps bundled in C(X, Y) (EGF.AffineToroidalModel.hasL1ContinuousDivergence_of_edges).
- Exponentials of real trigonometric polynomials are dense in the non-negative cone of L2(T^d): approximate g >= 0 by a continuous h, pass to log(max(h, 0) + s), and carry density in C(T^d, R) through exp with ContinuousMap.continuous_postcomp and image_closure_subset_closure_image (EGF.isDenseNonnegConeL2_exp_trigPoly). For the real polynomials, write an element of the span of UnitAddTorus.mFourier with Finsupp.mem_span_range_iff_exists_finsupp and take real parts.
