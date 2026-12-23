---
id: 0042
title: "The restart for a quasilinear equation, and a region that does not contain the Cauchy surface"
kind: pattern
created: 2026-12-23
---
- The restart for g(u, du): sliceRestart_isCommonDevelopment (L = U₁ ∩ U₂), sliceRestart_isDevelopmentIn (a region L that need not contain S), IsCausalityOf.sliceRestart (a given cau), WaveData.IsGHD.sliceRestart (GHDs, any g). They take UniqueNear g F; for smooth g and F it is smoothUniqueNear, and the theorems named …_of_prop_4_63 have it discharged.
- A Cauchy surface S that leaves the region L: Causal.Causality.exists_regionOn gives an open W, causally convex, where S ∩ W is inside the development; then apply a theorem that asks S ⊆ O.
- An open subset of an open subspace, read in the space: isCauchySurfaceOn_iff_traceOpens, causallyConvexIn_imageOpens. A metric on U restricted to W ⊆ U: restrictOfLE_isCauchySurfaceOn_iff, restrictOfLE_globallyHyperbolic_iff.
- A GHD (O, u₁) inside U₁, for any g: isGHD_iff_ambient, IsGHD.isCommonDevelopment_iff. The time orientation that IsGHD hides costs nothing when S is connected.
- Before writing that a source leaves something unsaid, check the hypotheses of the theorem it cites at that place.
