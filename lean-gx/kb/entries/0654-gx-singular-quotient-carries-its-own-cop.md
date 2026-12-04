---
id: 0654
title: GX.Singular.Quotient carries its own copy of the flat-cone toolkit (GX.angDist, GX.coneE, 
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s6-spherical-cone. GX.Singular.Quotient carries its own copy of the flat-cone toolkit (GX.angDist, GX.coneE, GX.ConePoint, GX.Cone, GX.segA, GX.abs_arctan_seg_le, GX.Cone.toPlane, GX.exists_addCircle_rep); inside namespace GX an unqualified angDist resolves to GX.angDist even under open Causal (angDist), and ring/linear_combination then treat GX.angDist and Causal.angDist as distinct atoms, so use the GX copies and do not import Causal.Model.Cone.
