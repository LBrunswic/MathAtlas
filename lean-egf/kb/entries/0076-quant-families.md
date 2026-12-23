---
id: 0076
title: Quantitative universality family by family: one rate constant K per policy, the ablation's torus families, the sphere conditionally
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-families (EGF/Quant/Families.lean) and its audit (AUDIT-1 minor).
- The defect is convex in the outflow (EGF.tvMass_mix_le): mixing the truncated outflows at N0 m and N0 (m+1) terms removes every ceiling from the length bound, for any N0 (EGF.exists_outflow_of_geometric).
- A rate for a new family is one call: HasQuantRate from a PowContraction, via EGF.TorusFamily.hasQuantRate (complex op), EGF.hasQuantRate_egfKernelConst (any invertible moves, finite measure) or EGF.sphereUniformKernel_hasQuantRate.
- sphereVolume is not a probability: state quantitative results for sphereProb and carry the gap over with EGF.powContraction_transferOp₀_smul.
- norm_num refuses powers above 256: `set_option exponentiation.threshold N in` before the theorem; c^8505 with a 5-digit rational then checks in seconds.
