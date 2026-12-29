---
id: 1419
title: Singular isomorphisms on a subset that is not open (GX.EGeZeroSpears.IsSingIso, inducedAtlas), and how to build or use a spear neighbourhood in an E_{≥0}-manifold
kind: pattern
created: 2026-12-29
---
Found by T-btz-egezero-spear-definitions. GX/BTZ/EGeZeroSpears.lean, namespace GX.EGeZeroSpears. (1) A subset S of a singular manifold has an induced structure, inducedAtlas S, as soon as int(S) is dense and locally connected in S; for a convex set of ℝ × ℂ cut by an open one this is isPortly_interior_convex. A homeomorphism S → T is IsSingIso iff it is an a.e. morphism for the induced structures (isSingIso_iff_induced). (2) To build a spear neighbourhood: isSpearNbhd_of_chart, from an open embedding of an open W ⊇ spear v R, M globally hyperbolic. To use one: IsSpearNbhd.structure_eq, exists_chart (φ is a chart on int U only). (3) Every chart into E₀ carries ≤, not only those that IsNatural names: le_of_chart, by the uniqueness of the natural causality. (4) Two charts into E₀ differ by one translation along an interval of the axis (axis_translation), so a half-axis has no limit in M, Hausdorff or not (axis_noLimit). (5) Pitfall: instance search fails on Causal.MassAModel none, which unfolds to Causal.E0; state the lemma for a : AIdx and apply it at none.
