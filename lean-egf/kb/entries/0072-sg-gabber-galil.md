---
id: 0072
title: The exact norm sqrt(3)/2 on the torus for shears by m, m' with |m m'| >= 4, by weighted AM-GM, sharp at zero translations
kind: pattern
created: 2026-12-23
---
Found by T-egf-sg-gabber-galil (EGF/SpectralGap/GabberGalilTorus.lean) and its audit (AUDIT-1 minor).
- Exact norm on T^2: for the shears by m, m' with |m m'| >= 4 and inverses, weights 1/4, ||P_b|| <= sqrt(3)/2 for every translation, equality at b = 0 (EGF.SpectralGap.GabberGalilTorus); the upper bound sums 2uv <= g u^2 + g^-1 v^2 move by move and reindexes by burgerPairing, no kernel on Z^2 x Z^2 needed.
- Lower bounds on ||P_0|| without Kesten: a tree embedded in the frequencies (unique parent, three children) with the radial function 3^(-n/2) on M + 2 levels; the inner levels are an eigenvector, so only positivity is needed at the two boundary levels.
- omega on natAbs with four sign splits and nonlinear atoms times out; split it into one-pair lemmas (EGF.shear_pair_lt, _gt, _ge, _up) and feed the products as atoms.
