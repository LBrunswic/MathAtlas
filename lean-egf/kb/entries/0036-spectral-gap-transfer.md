---
id: 0036
title: Transferring a quadratic-form spectral gap from a compact group to a homogeneous space
kind: pattern
created: 2026-12-09
---
Found by T-egf-spectral-gap-so3 (`EGF.hasBGSpectralGap_sphere_three`). The gap is Bourgain–Gamburd's
one-sided bound `EGF.HasBGSpectralGap` (⟨Pf, f⟩ ≤ c‖f‖² on L²₀), not a spectral-radius bound (C-30).
- Write σ = σ(X) • (orbit)₊ Haar (`EGF.sphereVolume_three_eq_smul_map`), prove the gap for
  ν = Haar.map orbit, then scale it (`EGF.HasBGSpectralGap.smul_measure`).
- `integral_map` needs `AEStronglyMeasurable` on ν: obtain it from
  `MeasurePreserving (rotSphere (ρ g)) ν ν`, via `Measure.map_map` and `map_mul_left_eq_self`.
- The symmetry ∫ F(gU)F(U) = ∫ F(g⁻¹U)F(U) is `integral_mul_left_eq_self`, which needs no
  integrability.
- Integrability of F(gU)F(U): `MemLp.comp_measurePreserving (measurePreserving_mul_left)`, then
  `MemLp.integrable_mul` (instance `ENNReal.HolderConjugate.instTwoTwo`).
