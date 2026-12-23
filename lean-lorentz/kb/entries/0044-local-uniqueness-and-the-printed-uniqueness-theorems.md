---
id: 0044
title: "Local uniqueness in a region, the printed uniqueness theorems, and two developments that differ"
kind: pattern
created: 2026-12-23
---
- `Causal.Causality.LocalUniqueness` for two solutions of (4.61) with the same data, in any region L, S ⊆ L or not: `WaveData.localUniqueness` (`g` C², `UniqueNear g F`). It is the field `localUniq` of `RestartsIn`. Two GHDs have a common one: `WaveData.ers_prop_4_63_printed`, the hypothesis `hlocal` of every theorem named `…_of_prop_4_63`.
- For smooth `g` and `F` use the theorems of `Lorentz.QuasilinearUniqueness` (`WaveData.ers_theorem_4_64`, `ers_remark_4_67`, `ers_corollary_4_68`, `_4_69`, `_4_71`). They ask `IsGHD` and nothing on time orientations.
- A solution on the domain of a connected development with the same data is that development, with nothing asked of its metric: `WaveData.eqOn_of_solves`. One neighbourhood for all solutions: `WaveData.exists_localDevelopment_forall`.
- A smooth local equation of an embedded hypersurface, with zero set exactly the hypersurface and a given transverse direction: `exists_slice_function`. `exists_local_time` is C¹ and vanishes on the hypersurface, perhaps also elsewhere.
- `I⁺(S) = J⁺(S) ∖ S` in a globally hyperbolic open set with Cauchy surface S: `TimeOrientation.ambient_mem_Iplus_iff`.
- Two GHDs of the same data that differ: `spiral_instance_corollary_4_68`. A metric `g(u)` whose time direction turns with `u`, solved by the polar angle. To prove that a domain is a GHD, map a band of Minkowski space onto it conformally: give the band the pulled back metric (same cones, `ambientCausality_le_of_cones`), then `IsMorOn.isEMorphismOn`, `globallyHyperbolicOn_image`, `isCauchySurfaceOn_image_iff`.
