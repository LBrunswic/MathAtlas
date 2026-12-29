---
id: 1465
title: A glued slab with its lines is a singular AdS spacetime: cone charts by IsGlueLine and IsLeafGlue, then GX.WedgeGlue.IsSlabGlue.singular_of_lines
kind: pattern
created: 2026-12-29
---
Found by T-bbs-ads-wedge-chart. GX/BBS/AdSMisnerSingular.lean. For a closed set F glued along P by σ (IsLeafGlue, kb 1454) and data H : Δ.IsGlueLine F P Λ σ Φ (kb 1458) with Λ ⊆ F, H.leafHomeo is a homeomorphism of e(𝔢(L)) onto the open set glueNhd; no IsSlopeGlue is needed. IsLeafGlue asks σ P disjoint from P, so a cut along a half-plane that σ preserves is not of this kind. For a slab (IsSlabGlue, kb 1462): spaceStr is the structure whose regular part is regStr; isIso_lineChart; singular_of_lines turns « every point of Λ is in one cone chart » into: a singular AdS spacetime, centred and literal forms too, no interaction, every point of Λ singular and not regular in fact, and uniqueness; spaceStr_unique_of_glue gives the uniqueness from the gluing maps. The circle: GX.exists_arc_devData, the circle of degree 0 of an arc of directions glued along its ends, at p with Q(p) ≥ 0, with developing data from either end. Used for the Misner line (GX.MisnerWedge) and for the light-like wedge (GX.ExtremeWedge).
