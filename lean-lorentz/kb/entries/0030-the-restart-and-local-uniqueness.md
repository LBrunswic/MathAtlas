---
id: 0030
title: "The restart, local uniqueness of a class, small developments"
kind: pattern
created: 2026-12-23
---
- Local well-posedness is one named hypothesis on a class of metrics: LocalUniqueness E K P. To use it near a point of a level set, take LocalUniqueness.exists_isMorOn: it asks no development, it builds them.
- A class for which it is proved: IsFlatMetric, localUniqueness_flat. Use it to give an instance of a theorem that takes LocalUniqueness.
- A small globally hyperbolic open set with a given spacelike level as Cauchy surface: exists_doubleCone, from a chart whose first coordinate is the function (exists_straightening).
- The slope of the causal vectors in a chart with values in R x K: TimeOrientation.exists_slope, then norm_sub_le_of_le along <=.
- Two maps with the same first jet at a boundary point of the set where one of them is isometric: Metric.eq_of_firstOrderEqAt_foot, along a geodesic that enters the set.
- The past form of a statement on a LorentzStructure: LorentzStructure.reverse, with causality_reverse, isMor_reverse_iff, inClass_reverse_iff.
- To test a theorem against a field of a pinned structure before an instance exists: type_of% (@Field G), for G over the given PreGeometry (campaign/T-loc-vacuum-restart/Probe.lean).
