---
id: 0039
title: "The quasilinear equation, its data and its developments"
kind: pattern
created: 2026-12-23
---
- The solutions of (4.61): `Quasilinear.IsSolution g F U u`, `g` covariant. With data: `WaveData.Solves F`, the `sol` of the ERS theorems. A GHD of the paper: `WaveData.IsGHD F U u`, for any `g`. To pass to `Causal.IsDevelopment` for a subluminal `g`: `isGHD_iff`, `isMGHD_iff`, with `cau = waveCausality hsub`; both need `S` connected and m-GHDs also `S` m-acausal.
- `g^{μν} T_{μν}` is `formTrace`; `formTrace_eq_sum` gives it in a basis, `formTrace_smulRight` on `c ℓ ⊗ ℓ`, `formTrace_minkowskiForm` for Minkowski. A function of one linear form is the cheap test of a wave operator (`formTrace_comp_phase`). In infinite dimension the trace is 0.
- Two causalities of `g(u, du)` on an overlap: `ambientCausality_iff_of_eqOn`, from `SameOrientationAt` at one point of each component; for a subluminal `g` and forward orientations `sameOrientationAt_of_forward` gives it everywhere. In terms of `SameFutureOn` (entry 0038): `sameOrientationAt_iff_sameFutureOn`, `sameFutureOn_of_sameOrientationAt`.
- Local uniqueness near a point is a theorem (entry 0041): `Quasilinear.uniqueNear` for `g` C¹ and `F` locally Lipschitz, `Quasilinear.smoothUniqueNear V` for all smooth `g`, `F`. It is false for some continuous `F`: `not_uniqueNear_sqrt`.
