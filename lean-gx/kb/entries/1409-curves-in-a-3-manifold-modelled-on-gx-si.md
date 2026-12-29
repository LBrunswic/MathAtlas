---
id: 1409
title: Curves in a 3-manifold modelled on ℝ × ℂ: GX.SingSubmanifold.IsOneSubmanifold, a smooth embedding of mathlib, is the slice definition; sing_α(M) and a manifold with two types
kind: pattern
created: 2026-12-29
---
Found by T-btz-isom-strong-family. GX/BTZ/SingSubmanifold.lean. mathlib has Manifold.IsSmoothEmbedding (an immersion and a topological embedding) and no submanifold. IsOneSubmanifold n S asks for some C^n structure modelled on ℝ on S with its induced topology for which the inclusion is one; isOneSubmanifold_iff_slices: the same as a chart of the maximal atlas at every point of S in which S is ℝ × {0}, so prove the slices and use the embedding. For an E_{≥0}-manifold the singular set and singType M α, the singular points of type α, are closed and analytic (btzcor_manifold_smooth_manifold_singular), with the charts letI := GX.IsomFamily.eChartedSpace hM; the type is constant near a singular point (exists_slice), and two slices differ by a translation (slice_transition). The disjoint union of two singular (Isom₀(E), E)-manifolds is sumStructure, a reducible definition and not an instance: the cheap way to an example with two types (exists_instance_two_types).
