---
id: 1245
title: Two functions of slope < 1 in a static chart: read both in one sector, RadialGraph.HasSlopeLT.read; prove HasSlopeLT at one point, RadialGraph.hasSlopeLT_of_sector
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-radial-graph. GX/Lorentz/RadialGraph.lean. SlicePush.HasSlopeLT says « in some sector ». HasSlopeLT.read gives the C¹ function in any sector that contains the foot of a point of the chart. To prove HasSlopeLT, one point of one sector is enough (hasSlopeLT_of_sector): the condition is open. From a surface: hasSlopeLT_of_graph, the converse of SlicePush.HasSlopeLT.isGraphAt, asks only the C¹ clause at the point. At a singular foot HasSlopeLT is false for every function (hasSlopeLT_false_of_mem_sing); there use strictness. These lemmas are in the namespace GX.RadialGraph.HasSlopeLT, so dot notation on a hypothesis does not find them: write the full name.
