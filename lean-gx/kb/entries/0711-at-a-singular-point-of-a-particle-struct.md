---
id: 0711
title: At every point of a particle structure, exists_staticChartIso gives one 
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s6-pushup. At a singular point of a particle structure, exists_staticChartIso (GX/Lorentz/ParticleGHLocal.lean; it replaced exists_chartIso_static_of_mem_sing, removed by T-gx-particle-chart-dedup) gives, at every point, one static chart into R x X (X locally compact metric geodesic; R x H_alpha at singular points) that is a ChartIso from every Causality of record; transfer local properties through it rather than re-running the ConeSliceLine composition.
