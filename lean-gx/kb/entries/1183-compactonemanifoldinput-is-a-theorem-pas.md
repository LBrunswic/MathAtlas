---
id: 1183
title: CompactOneManifoldInput is a theorem: pass GX.CompactOneManifold.compactOneManifoldInput; for the circles of photons use nonisolatedComponents_circle
kind: pattern
created: 2026-12-23
---
Found by T-bbs-compact-one-manifold. A compact connected Hausdorff space every point of which has an open neighbourhood homeomorphic to ℝ is homeomorphic to Circle: CompactOneManifold.nonempty_homeomorph_circle, from HasLines X, which hasLines_of_charts gives (GX/Topology/CompactOneManifold.lean, mathlib only). In every universe compactOneManifoldInput : CompactOneManifoldInput.{u} (GX/BBS/HSPhotonCircles.lean): give it to the theorems that have hI, and to the antecedent inside LeafEndsNoTachyon.boundary_component and MisnerNear.LimitCase. Do not take the hypothesis in a new statement (DEC-327). The file imports HSPhotonGlobal, so HSPhotonGlobal cannot use it; it can import GX/Topology/CompactOneManifold.lean. For the photons on a compact space, no singular photon of degree ≥ 4: nonisolatedComponents_circle; without the condition on the degrees it is false, already for one circle of type .lightlike b c 4 (degree_needed).
