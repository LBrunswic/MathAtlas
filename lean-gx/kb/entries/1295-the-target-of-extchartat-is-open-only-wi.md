---
id: 1295
title: The target of extChartAt is open only with I.Boundaryless
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-hawking-time. isOpen_extChartAt_target asks for the instance I.Boundaryless. With BoundarylessManifold I X only, use interior (extChartAt I x).target: the image of x is in it by ModelWithCorners.isInteriorPoint_iff and BoundarylessManifold.isInteriorPoint (GX.MetricDomination.LorentzMetric.exists_finite_noAtoms_measure). FirstCountableTopology X needs no hypothesis in the mathematics: H embeds in E by I, and the charts carry it to X; mathlib has no instance.
