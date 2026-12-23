---
id: 0060
title: "Uniqueness for the vacuum equations: what replaces the cited Theorem 2.6"
kind: pattern
created: 2026-12-23
---
- Uniqueness for `Ric = 0` is a theorem, for `E` of finite dimension: give `vacuumLocalUniqueness` where a theorem asks `VacuumLocalUniqueness E K`, `vacuumCommonDevelopment hK` where it asks `VacuumCommonDevelopment E K`. Both are in `Lorentz/VacuumUniqueness/Local.lean`, which imports the modules that state the propositions: the hypothesis can be removed downstream only.
- On the printed definitions use `GHD.exists_isExtension` (Theorem 2.7), `GHD.existsUnique_isMCGHD` (3.4), `GHD.IsCGHDIn.exists_larger` (3.6), `GHD.IsMCGHD.not_corresponding` (3.13). They are marked and cite nothing.
- What stays cited is existence only, `VacuumDevelopmentExists E K`. Theorem 2.8 needs it: `VacuumDevelopmentExists.exists_isMGHD`; for data that have a development, `GHD.exists_isMGHD` cites nothing.
- Near one point, with no causality and no connectedness: `Metric.IsSpacelikeHypersurface.exists_isometry_of_sameDataAt`. `f ∘ ι = ι'` holds near the point; on all of `ι⁻¹(O)` it is proved for `ι` inducing (`exists_isometry_of_sameDataAt_of_isInducing`).
- To show that a map is isometric from two parametrisations with the same pulled-back metric: `Metric.val_mfderiv_of_pullField_eq`.
- `GHD.IsIsometric` asks that the isometry commute with the embeddings of the data. « Not isometric » in this sense does not say that the two spacetimes are not isometric.
- Two developments of the same data, neither inside the other: `exists_doubleCone` in two charts with the same zero slice. To compare two open developments in one spacetime: `TimeOrientation.IsDevelopmentOf.le_of_isMorOn`.
