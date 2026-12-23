---
id: 1168
title: The shape of a de Sitter region with tachyons: RegionShapesTachyon.dsShape; for the input (I1) of bbsthm:thierry use dsShapes with region_hyps
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-shapes-tachyon. GX/BBS/HSRegionShapesTachyon.lean. Σ a compact singular HS-surface, T ∈ A.dsRegions without closed causal curve and, for one ε, without closed extended ε-leaf, T ∩ 𝒮 BTZ-like or in S₂. If T has a BTZ-like point: shape_of_btz, a disc or a sphere. If one end of T is BTZ-like or extreme (IsIsolatedEnd): product_of_isolated, T° ≃ₜ Circle × ℝ. Neither has a hypothesis on the degrees or a cited input. Only when no end is isolated does dsShape ask that no photon have degree ≥ 4 and that the photon components in frontier T be circles; for one given circle beside T, no photon having degree ≥ 4, use shape_of_adjacent. For M compact and connected, no photon of degree ≥ 4 and all the regions such, dsShapes gives ThierryAssembly.DSShapes and DSShapesPrinted from CompactOneManifoldInput. For a compact connected causal Σ whose points of S₂ are positive of record and of non-trivial holonomy, its hypothesis h is region_hyps (MisnerNear.hyps_of_isCausal hA h hp), the photons by PhotonSides.not_highDegree_of_isCausal. dsShape, dsShapes, region_hyps, Hypotheses, instance_btz and thierry_of_hyphyp exist also in GX.RegionShapes: qualify.
