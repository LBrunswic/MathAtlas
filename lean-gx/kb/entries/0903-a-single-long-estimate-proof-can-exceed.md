---
id: 0903
title: A single long estimate proof can exceed the per-declaration heartbeat budget; split it int
kind: pattern
created: 2026-12-04
---
Found by T-bbs-btz-gauge. A single long estimate proof can exceed the per-declaration heartbeat budget; split it into lemmas (band_point, band_ht_lt, band_lt_one_add) rather than raising maxHeartbeats.
