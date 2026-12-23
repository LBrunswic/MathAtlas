---
id: 1213
title: To extend a rescaled suspension to the vertex over a subset C of the surface, write {p₀} ∪ suspCone C as the range of Susp.map of the inclusion
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-surgery-key. GX/BBS/SurgeryKey.lean, range_map_subtypeVal, exists_partial_susp. With Susp.isEmbedding_map the map becomes Susp.scaleHomeo of ρ followed by suspCongr φ on Susp C, so the continuity at the vertex is that of scaleHomeo: ρ continuous between two positive constants. partial_susp_reads gives the reading in the cone charts at every other point, for every κ.
