---
id: 0693
title: A Prop hypothesis over time-like circles that mentions staticCausality (SphHemiCone C.cone
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s6-cone-slice-line. A Prop hypothesis over time-like circles that mentions staticCausality (SphHemiCone C.coneAngle) needs the GeodesicSpace instance, hence Fact (0 < C.coneAngle): bind it inside the Prop by haveI := ⟨C.coneAngle_pos_of_timelike hp⟩, and re-create it with haveI in every proof that intros the Prop (it is not in the local context after intro).
