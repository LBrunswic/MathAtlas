---
id: 1087
title: A de Sitter region whose closure meets a component Z of the non-isolated photons is Z × ℝ off its BTZ-like point: RegionAnnulus.regionOver_of_adjacent
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-region-annulus (GX/BBS/HSRegionAnnulus.lean). Hypotheses: compact singular HS-surface, no photon of degree ≥ 4, no closed causal curve in T, every point of T ∩ A.sing BTZ-like, and a point of Z of sign b in closure T (regionOver_of_end: one half-leaf of sign b ends on Z). RegionOver A T Z b gives, for both foliations, the ends of all the half-leaves of sign b, exactly one leaf for each point of Z, at most one singular point in T, and T ∖ A.sing ≃ₜ Z × ℝ with the leaves as lines, the second component increasing to the future. Z ≃ₜ Circle is asked only by the field annulus. With a photon of degree 4 on Z the bijection fails (degree_needed). If the end is not known use one_end_component; it says x ∈ T, not that x is BTZ-like, which comes from LeafEndsNoTachyon.leaf_ends. To put the BTZ-like point back use AnnulusFill.nonempty_plane_of_isOpen_insert: frontier T ≠ ∅ excludes that both ends reach it.
