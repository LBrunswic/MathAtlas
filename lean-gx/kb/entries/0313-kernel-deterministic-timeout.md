---
id: 0313
title: Kernel deterministic timeout
kind: pattern
created: 2026-11-29
---
Found by T-bbs-kappa-suspension-vertex. Kernel deterministic timeout: `eq_of_proj_gauge ... rfl` where rfl proves proj (f a) = proj (g b) makes the kernel compare f a with g b first (same head) and unfold reals. Pass the two rfl-lemmas joined by .trans instead.
