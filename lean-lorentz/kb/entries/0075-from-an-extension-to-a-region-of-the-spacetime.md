---
id: 0075
title: "From an extension of a spacetime to one of a region: composition, the end of a curve, the direction of time"
kind: pattern
created: 2026-12-23
---
- An extension of M is one of every region N of M: `TimeOrientation.IsCkExtension.trans`, with N ↪ M as an extension (`maxExt_isCkExtension`, `maxInt_isCkExtension`, `swapExt_isCkExtension`).
- A curve of M over [-1, 0) that ends in N gives one of N over [-1, 0), by a factor in the time, with the same extension property: `IsCkExtension.exists_lift_end`. A limit along γ passes to it by the `Tendsto (fun s ↦ q * s)` that it returns.
- « Without loss of generality future directed »: with an isometry R of M that reverses the time, replace (ι, γ) by (ι ∘ R, R ∘ γ) (`IsCkExtension.comp_isometry`, `PreservesTimeOrientation.reverse_left`). Without such an R the two directions are two cases.
- A theorem on extensions used as a hypothesis: ask it for `Type` only, with the larger manifold as a parameter (`InteriorNotExtends d m g`); `IsCkInextendible.not_isCkExtension` gives every universe. Put « of » and the hypothesis in the name of what follows from it.
