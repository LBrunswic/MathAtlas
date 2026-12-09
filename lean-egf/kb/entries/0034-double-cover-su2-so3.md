---
id: 0034
title: The double cover SU(2) → SO(3) without a quaternion API
kind: pattern
created: 2026-12-09
---
Found by T-egf-spectral-gap-so3 (`EGF.su2ToSO3`, EGF/SpectralGapSO3.lean). Mathlib at the pin has no
rotation by unit quaternions.
- Write the rotation by explicit homogeneous quadratic formulas in the real and imaginary parts of
  the first column (`EGF.quatRot`). Multiplicativity is then a polynomial identity that holds
  without |q| = 1: `ext; fin_cases; simp [Matrix.mul_apply, Fin.sum_univ_three]; ring`, after
  rewriting U₀₁ = −conj U₁₀ and U₁₁ = conj U₀₀ (`EGF.su2_entries`).
- Orthogonality and det = 1 close by `linear_combination (s + 1) * h` and
  `linear_combination (s ^ 2 + s + 1) * h` with `h : s = 1`; put `linear_combination` before `ring`
  in a `first` (kb 0025).
- In this arrangement ρ(suDiag t) = rotZ (2t) and ρ(suRot t) = rotX (−2t), so surjectivity is
  `EGF.so3_euler`. The kernel {1, −1} comes from the diagonal entries with `nlinarith`.
