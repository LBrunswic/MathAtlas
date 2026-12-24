---
id: 1297
title: The smooth structure on a spacetime with particles is a reducible def, not an instance
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-particle-atlas. letI := GX.ParticleAtlas.smoothStructure hA; haveI := GX.ParticleAtlas.isManifold hA; then ContMDiffAt and GX.MetricDomination.LorentzMetric 𝓘(ℝ, ℝ × ℂ) M elaborate. To test smoothness use contMDiffAt_iff with any chart of smoothAtlas A, contMDiffAt_of_time for a function of the static time at a line, isSmoothAt_iff at a regular point. The coordinates printed in § 6.1 of the paper, with all centres, are not an atlas (printed_incompatible).
