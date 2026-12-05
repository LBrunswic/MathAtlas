---
id: 0880
title: The vertex links of a de Sitter triangle double are GX.DSTriangle.exists_vertexCircle_same
kind: pattern
created: 2026-12-04
---
Found by T-bbs-wbh-circles. The vertex links of a de Sitter triangle double are GX.DSTriangle.exists_vertexCircle_sameCone (two sides in one time cone: BTZ-like, the fixed-point lift of g_i^{±1}) and GX.DSTriangle.exists_vertexCircle_oppCone (opposite cones: the wedge link of the short wedge between [v_{i+1}] and g_i[v_{i+1}], library-negative tachyon of degree 2); GX.DSTriangle.vtx_cone_cases chooses between them.

Audits of T-bbs-wbh-double and T-bbs-wbh-circles:
- GX.DSTriangle.minkB_n_σ (DSTriangleDouble.lean) and GX.DSTriangle.vtx_minkB_n_σ_self (DSTriangleCircles.lean) state the same fact; a later cleanup should keep one, in DSTriangle.lean.
- The kite corollaries dsKite_linkCircle_* drop the ends of the developed period and the range clause. T-bbs-wbh-apex should use the generic exists_vertexCircle_sameCone / exists_vertexCircle_oppCone, which keep them.
