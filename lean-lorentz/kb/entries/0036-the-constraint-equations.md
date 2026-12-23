---
id: 0036
title: "The constraint equations, and the equations of Gauss and Codazzi"
kind: pattern
created: 2026-12-23
---
- Vacuum initial data are an InitialData K Sig with SatisfiesVacuumConstraints. In charts: satisfiesVacuumConstraints_iff_chart. On a flat space: flatDataWith_satisfies_iff. From a vacuum development: IsGHD.satisfiesVacuumConstraints. The sign of k does not matter: satisfiesVacuumConstraints_neg_iff.
- To cite the existence half of Theorem 2.6 of Sbierski, take VacuumDevelopmentExists E K; the other half is proved (vacuumLocalTheory_iff_exists). Both, as printed, are VacuumLocalTheory E K, for d ≥ 1.
- Equations of a hypersurface: work in charts with IsNormalAlong B f n z, and covHess_eq (Gauss's formula), deriv_normal_eq (Weingarten), curvature_eq. Metric.IsSpacelikeHypersurface.isNormalAlong gives the hypothesis at each point. No Gaussian coordinates are needed.
- A field of bilinear forms with no signature: formIn T e, with contDiffAt_formIn and formIn_eventuallyEq, the analogues of Metric.coordIn. On T_x use formAt T x: TangentSpace has no norm instance, and formTrace needs one.
- To compute a trace for a given form, find the raised endomorphism with eq_raise, then take LinearMap.trace.
- Test curvature with a slice whose data are known on both sides: hyperboloid_scalarCurvature fixes the sign of the scalar curvature.
