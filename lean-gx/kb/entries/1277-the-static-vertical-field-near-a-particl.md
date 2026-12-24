---
id: 1277
title: The static vertical field near a particle does not depend on the static chart
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-lens-foliation. GX.ParticleSplitting.vel_eq (GX/Lorentz/ParticleSplitting.lean): two static charts about the same time-like line have, near it, the same time up to a constant (line_time) and the same vertical velocity. Near a regular point they do not. So a locally finite average of static verticals, with charts at regular points that avoid the lines, is a time-like field that keeps the lines (exists_vertField).
