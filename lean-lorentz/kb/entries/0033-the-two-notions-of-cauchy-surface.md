---
id: 0033
title: "The two notions of Cauchy surface, and when they agree"
kind: pattern
created: 2026-12-23
---
- Spacelike, embedded, in a globally hyperbolic open W, metric C² or better: IsTimelikeCauchyOn and ETT's IsCauchySurfaceOn are the same, `Metric.IsSpacelikeHypersurface.isTimelikeCauchyOn_iff` (`_of_class` in finite regularity). State a theorem for the timelike notion, which asks less; convert when an abstract theorem asks ETT's.
- For any set: ETT's = timelike + locally acausal, `TimeOrientation.isCauchySurfaceOn_iff_isTimelikeCauchyOn_and_isLocallyAcausal`. The counterexample without it is nullStep.
- From a development of data: `IsDevelopmentOf.isCauchySurfaceOn`; for a common development, its three surfaces: `IsCommonDevelopment.isCauchySurface_of_isSpacelikeHypersurface`; for a metric on an open set read in the ambient space: `isTimelikeCauchyOn_iff_ambient`.
- To show that an image is locally acausal, transfer « Cauchy surface » by `IsEMorphismOn.isCauchySurfaceOn_image_iff` and use `IsCauchySurfaceOn.isAcausalOn_of_t1_secondCountable` on the open image.
